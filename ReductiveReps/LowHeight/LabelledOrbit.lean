import ReductiveReps.LowHeight.HeightFormula
import ReductiveReps.LowHeight.TranslationData

/-!
# The translation module in types E and F

This records the weight information in the construction of
`IsLabelled.exists_form`, using the same module as for the Casimir
divisibility theorem. The nonzero labels are in the indicated orbit.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
local notation "X" => CharLattice k I
local notation:max "H" μ:max => serreHeight I hr hT b μ

open IntVector IsLabelled

variable {r : ℕ} {D : Dat} {a : Fin r → rootSet I hT.isTorus}
  {w : List ℤ} {T : ℤ} {L : List (List ℤ)} {c : Fin r → ℤ} {t : Fin r}
local notation:max "F" x:max => lab hr hT a x

theorem labelled_height (hsc : IsSimplyConnected I hr hT) (ha : IsLabelled b a D)
    (hc : D.LowData c t w L) (x : X) :
    H x = ∑ i, (F x) i * c i := by
  have he := height_formula hsc b 1 (fun y => ∑ i, (F y) i * c i)
    (fun y z => by simp [map_add,add_mul,Finset.sum_add_distrib])
    (fun i hi => by
      obtain ⟨j,rfl⟩ := (ha.supp i).mp hi
      simp only [ha.lab_simple,one_mul]
      exact hc.height j) x
  rwa [one_mul] at he

theorem labelled_cone (ha : IsLabelled b a D) {x y : X}
    {n : Fin r → ℕ} (hn : x - y = ∑ i, (n i : ℤ) • (a i).1) :
    F x - F y = ∑ i, (n i : ℤ) • D.cart r i := by
  rw [← map_sub,hn,ha.lab_sum]

theorem labelled_step (ha : IsLabelled b a D) (hD : D.Valid r) (hf : HasFundamental b)
    (hL : IsOrbit D r w T L) :
    ∃ ω : X, F ω = vec r w ∧ ∀ μ ν : X, Linked b μ ν →
      ∃ ξ : X, ω - ξ ∈ posCone b ∧ (F ξ = 0 ∨ List.ofFn (F ξ) ∈ L) ∧
        Linked b (μ + ω) (ν + ξ) := by
  classical
  -- the highest weight
  obtain ⟨ω, hω⟩ : ∃ ω, lab hr hT a ω = vec r w := by
    choose c hc using fun i : b.support => (ha.supp i.1).1 i.2
    obtain ⟨ω, hω⟩ := hf fun i => vec r w (c i)
    refine ⟨ω, funext fun t => ?_⟩
    have := hω ⟨a t, ha.mem t⟩
    rwa [show c ⟨a t, ha.mem t⟩ = t from ha.inj (hc ⟨a t, ha.mem t⟩)] at this
  have hw0 : ∀ i, 0 ≤ vec r w i := fun i => by
    rw [vec, List.getD_eq_getElem _ _ (by rw [hL.len _ hL.mem]; exact i.2)]; exact hL.pos _ (List.getElem_mem _)
  obtain ⟨m, σ, hσ, _, hl⟩ := (hasSimple_iff_dominant (b := b)).2
    (ha.dominant_iff.2 fun t => by rw [hω]; exact hw0 t : Dominant b ω)
  have hfin : {μ | wt I σ μ ≠ ⊥}.Finite := finite_weights hT σ
  have hrefl : ∀ μ t, lab hr hT a (μ - cor hr hT (a t).1 μ • (a t).1) =
      F μ - (F μ) t • D.cart r t := fun μ t => by
    rw [map_sub, map_zsmul, ha.lab_simple]; rfl
  let S := hfin.toFinset.image (lab hr hT a)
  have hmem : ∀ v, v ∈ S ↔ ∃ μ, wt I σ μ ≠ ⊥ ∧ lab hr hT a μ = v := fun v => by
    simp only [S, Finset.mem_image, hfin.mem_toFinset, Set.mem_ofPred_eq]
  have hS : ∀ v ∈ S, ∀ i, v - v i • D.cart r i ∈ S := fun v hv i => by
    obtain ⟨μ, h1, rfl⟩ := (hmem v).1 hv
    exact (hmem _).2 ⟨_, wt_refl_ne_bot hr hT (a i).2 h1, hrefl μ i⟩
  have hdom : ∀ v ∈ S, (∀ i, 0 ≤ v i) → v = vec r w ∨ v = 0 := fun v hv h0 => by
    obtain ⟨μ, h1, rfl⟩ := (hmem v).1 hv
    obtain ⟨n, hn⟩ := ha.exists_sum (hl.sub_mem μ h1)
    have h3 : vec r w - lab hr hT a μ = ∑ i, (n i : ℤ) • D.cart r i := by rw [← hω, ← map_sub, hn, ha.lab_sum]
    have h4 := hD.sum_mm_le h3
    have hwo : List.ofFn (vec r w) = w := ofFn_vec (hL.len _ hL.mem)
    rcases hL.dom _ (hD.ofFn_mem_doms h0 (by rw [← hwo, hD.wdot_ofFn hw0]; exact h4))
        (by rw [← hwo]; exact hD.leB_iff.2 ⟨n, h3⟩) with h5 | h5
    · left; rw [← h5, vec_ofFn]
    · right; funext i; exact h5 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  refine ⟨ω,hω,fun μ ν h => ?_⟩
  obtain ⟨ξ,hξ,_,hl'⟩ := h.translate hσ hl
  refine ⟨ξ,hl.sub_mem ξ hξ,?_,hl'⟩
  by_cases hz : F ξ = 0
  · exact Or.inl hz
  exact Or.inr (hL.of_invariant hD hS hdom (fun _ => True)
    (fun _ _ _ _ => trivial) trivial _ ((hmem _).mpr ⟨_,hξ,rfl⟩) hz).1

end AlgebraicGeometry.GroupScheme.LowHeight
