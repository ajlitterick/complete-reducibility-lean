import AlgGroups.Structure.G2.Forms.SingularSpan
import Papers.OnRelativeCompleteReducibility.G2.Flags.Stabilizer

/-! # The exceptional invariant line in characteristic two -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H P : Subgroup (Pt k (Fin 7))} {U W : Space k} {x : V k}
  {F D : Set (Space k)} {g : Pt k (Fin 7)}

open Submodule

def middleLine (k : Type u) [Field k] : Space k := span k {axis k 3}

lemma polar_radical (x : V k) :
    x ∈ perp ⊤ ↔ x = x 3 • axis k 3 ∧ 2 * x 3 = 0 := by
  constructor
  · intro h
    have h0 := h (axis k 6) mem_top
    have h1 := h (axis k 5) mem_top
    have h2 := h (axis k 4) mem_top
    have h3 := h (axis k 3) mem_top
    have h4 := h (axis k 2) mem_top
    have h5 := h (axis k 1) mem_top
    have h6 := h (axis k 0) mem_top
    simp [B,-mul_eq_zero] at h0 h1 h2 h3 h4 h5 h6
    refine ⟨?_,h3⟩
    ext i
    fin_cases i <;> simp [h0,h1,h2,h4,h5,h6]
  · rintro ⟨he,hz⟩ y _
    rw [he, B_smul]
    simp [B,-mul_eq_zero]
    rw [← mul_assoc,mul_comm (x 3),hz,zero_mul]

lemma polar_radical_eq (h2 : (2 : k) = 0) : perp (⊤ : Space k) = middleLine k := by
  ext x
  rw [polar_radical, middleLine, mem_span_singleton]
  refine ⟨fun h => ⟨_,h.1.symm⟩, ?_⟩
  rintro ⟨a,rfl⟩
  simp [h2]

/-- The polar radical is fixed pointwise. The quadratic form detects
the middle coordinate there also in characteristic two. -/
theorem Preserves.fix_radical {u : Transform k} (hu : Preserves u) (hx : x ∈ perp ⊤) :
    u x = x := by
  have hh : u x ∈ perp ⊤ := by
    intro y _
    obtain ⟨z,rfl⟩ := u.surjective y
    exact (hu.pair _ _).trans (hx z mem_top)
  obtain ⟨he,h2⟩ := (polar_radical x).mp hx
  obtain ⟨hf,-⟩ := (polar_radical _).mp hh
  have hq := hu.quad x
  conv_lhs at hq => rw [hf,q_smul]
  conv_rhs at hq => rw [he,q_smul]
  have hs : u x 3 ^ 2 = x 3 ^ 2 := by simpa [q] using hq
  have hr : u x 3 = x 3 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · exact h
    · rw [two_mul] at h2
      exact h.trans (neg_eq_of_add_eq_zero_left h2)
  exact hf.trans ((congrArg (fun z => z • axis k 3) hr).trans he.symm)

theorem invariant_iff :
    Invariant U ↔ U = ⊥ ∨ U = ⊤ ∨ (2 : k) = 0 ∧ U = middleLine k := by
  constructor
  · intro h
    by_cases hb : U = ⊥
    · exact .inl hb
    by_cases ht : U = ⊤
    · exact .inr (.inl ht)
    obtain ⟨x,hx,hn⟩ := exists_mem_ne_zero_of_ne_bot hb
    obtain ⟨he,h2⟩ := h.middle ht hx
    have h3 : x 3 ≠ 0 := fun hz => hn (he.trans (by rw [hz,zero_smul]))
    refine .inr (.inr ⟨(mul_eq_zero.mp h2).resolve_right h3,le_antisymm ?_ ?_⟩)
    · intro y hy
      exact mem_span_singleton.mpr ⟨_,(h.middle ht hy).1.symm⟩
    · exact (span_singleton_le_iff_mem _ _).mpr ((U.smul_mem_iff h3).mp (he ▸ hx))
  · rintro (rfl|rfl|⟨h2,rfl⟩) u hu y hy
    · simpa only [mem_bot, map_eq_zero_iff _ u.injective] using hy
    · exact mem_top
    · rw [← polar_radical_eq h2] at hy ⊢
      rwa [hu.fix_radical hy]

lemma FormStabilizer.stable_iff (h : FormStabilizer K) :
    Stable (K.pointsSubgroup (baseSpec k)) {U} ↔ Invariant U := by
  constructor
  · intro hs u hu
    obtain ⟨g,rfl⟩ := (act (k := k) (n := Fin 7)).surjective u
    exact hs U rfl g ((h g).mpr hu)
  · rintro hi _ rfl g hg
    exact hi _ ((h _).mp hg)

/-- The complete lattice of invariant subspaces for the matrix
group. In characteristic two its unique proper nonzero subspace
is the nonsingular line k e₃. -/
theorem stable_splitGroup_iff :
    Stable ((splitGroup k).pointsSubgroup (baseSpec k)) {U} ↔
      U = ⊥ ∨ U = ⊤ ∨ (2 : k) = 0 ∧ U = middleLine k :=
  (splitGroup_points k).stable_iff.trans invariant_iff

theorem char_two_exception (h2 : (2 : k) = 0) :
    middleLine k ≠ ⊥ ∧ middleLine k ≠ ⊤ ∧ ¬ Singular (middleLine k) ∧
      ∀ g ∈ (splitGroup k).pointsSubgroup (baseSpec k), act g (axis k 3) = axis k 3 := by
  have hm : axis k 3 ∈ middleLine k := mem_span_singleton_self _
  refine ⟨fun hb => axis_ne_zero _ (show axis k 3 ∈ (⊥ : Space k) from hb ▸ hm), ?_, ?_, ?_⟩
  · intro ht
    have h : axis k 0 ∈ middleLine k := ht.symm ▸ mem_top
    rw [← polar_radical_eq h2,polar_radical] at h
    simpa using congrFun h.1 0
  · intro hs
    simpa [q] using hs.quad _ hm
  · intro g hg
    rw [← polar_radical_eq h2] at hm
    exact ((splitGroup_points k g).mp hg).fix_radical hm

end SplitG2
