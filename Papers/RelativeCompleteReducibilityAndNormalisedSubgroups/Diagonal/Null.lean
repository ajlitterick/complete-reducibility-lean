import ReductiveReps.InvariantGraphs

/-! # Totally isotropic invariant subspaces in the orthogonal sum -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

variable {D : ClassicalForm k W} {E : ClassicalForm k X}
  {ρ : Representation k Γ W} {σ : Representation k Γ X}

lemma pair_nonzero [Nontrivial W] (hd : D.B.Nondegenerate) :
    ∃ x y, D.B x y ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  exact ⟨x, not_forall.mp (fun h => hx (hd.1 x h))⟩

lemma Null_ne_top {U : Submodule k W} (hu : D.Null U) (hne : U ≠ ⊥) : U ≠ ⊤ :=
  fun h => hu.orthogonal_ne_top hne (top_unique (h ▸ hu.1))

lemma nullTest_of_nonzero (h : ∀ U, D.Null U → Stable ρ U → U ≠ ⊥ →
    ∃ U', D.Null U' ∧ Stable ρ U' ∧ IsCompl U' (D.B.orthogonal U) ∧
      IsCompl U (D.B.orthogonal U')) : NullTest D ρ := by
  intro U hu hs
  by_cases hne : U = ⊥
  · subst U
    refine ⟨⊥, hu, hs, ?_, ?_⟩ <;> simp [isCompl_bot_top]
  · exact h U hu hs hne

lemma NoNull.nullTest (h : NoNull D ρ) : NullTest D ρ :=
  nullTest_of_nonzero fun U hu hs hne => (hne (h U hu hs)).elim

lemma slope_ne_bot [Nontrivial W] (a : k) : slope W a ≠ ⊥ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  intro h
  have hm : (x, a • x) ∈ slope W a := rfl
  rw [h, Submodule.mem_bot] at hm
  exact hx (congrArg Prod.fst hm)

lemma slope_compl {a b : k} (h : a ≠ b) : IsCompl (slope W a) (slope W b) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (top_unique ?_)⟩
  · rintro ⟨x,y⟩ ha hb
    have he : (a - b) • x = 0 := by
      rw [sub_smul, ← (show y = a • x from ha), ← (show y = b • x from hb), sub_self]
    have hx := (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h)
    exact Prod.ext hx (show y = 0 by rw [show y = a • x from ha, hx, smul_zero])
  · rintro ⟨x,y⟩ _
    let z := (a - b)⁻¹ • (y - b • x)
    apply Submodule.mem_sup.mpr
    refine ⟨(z, a • z), rfl, (x - z, b • (x - z)), rfl, Prod.ext ?_ ?_⟩
    · exact add_sub_cancel _ _
    · change a • z + b • (x - z) = y
      rw [smul_sub, ← add_sub_assoc, add_sub_right_comm, ← sub_smul, smul_inv_smul₀ (sub_ne_zero.mpr h),
        sub_add_cancel]

lemma not_null_vertical [Nontrivial X] (hd : D.B.Nondegenerate) (he : E.B.Nondegenerate)
    (h : SameKind D E) : ¬(orthSum hd he h).Null (vertical k W X) := by
  obtain ⟨x,y,hxy⟩ := pair_nonzero he
  intro hu
  apply hxy
  simpa using BilinForm.mem_orthogonal_iff.mp
    (hu.1 (show (0,y) ∈ vertical k W X from rfl)) (0,x) rfl

/-- Example 3.10(3). For nonisomorphic simple summands there is no
nonzero stable totally isotropic subspace. -/
lemma noNull_distinct [Nontrivial W] [Nontrivial X]
    (hd : D.B.Nondegenerate) (he : E.B.Nondegenerate) (h : SameKind D E)
    (hr : NoSub ρ) (hs : NoSub σ)
    (hne : ¬∃ e : W ≃ₗ[k] X, ∀ g x, e (ρ g x) = σ g (e x)) :
    NoNull (orthSum hd he h) (ρ.prod σ) := by
  intro U hu hU
  by_contra hne'
  rcases vertical_or_graph hr hs hU hne' (Null_ne_top hu hne') with rfl|⟨f,rfl,hf⟩
  · exact not_null_vertical hd he h hu
  by_cases hf₀ : f = 0
  · subst f
    obtain ⟨x,y,hxy⟩ := pair_nonzero hd
    apply hxy
    simpa using BilinForm.mem_orthogonal_iff.mp
      (hu.1 (show (y,0) ∈ (0 : W →ₗ[k] X).graph from rfl)) (x,0) rfl
  · exact hne ⟨LinearEquiv.ofBijective f (bijective_of_intertwine hr hs hf hf₀), hf⟩

lemma null_slope [Nontrivial W] (hd : D.B.Nondegenerate) (a : k) :
    (orthSum hd hd (same D)).Null (slope W a) ↔ 1 + a ^ 2 = 0 := by
  constructor
  · intro hu
    obtain ⟨x,y,hxy⟩ := pair_nonzero hd
    have he := BilinForm.mem_orthogonal_iff.mp
      (hu.1 (show (y,a • y) ∈ slope W a from rfl)) (x,a • x) rfl
    apply (mul_eq_zero.mp (show (1 + a ^ 2) * D.B x y = 0 from ?_)).resolve_right hxy
    simpa [add_mul, pow_two, mul_assoc] using he
  · intro ha
    constructor
    · rintro ⟨x,y⟩ (rfl : y = a • x) ⟨z,t⟩ (rfl : t = a • z)
      change D.B z x + D.B (a • z) (a • x) = 0
      simpa [add_mul, pow_two, mul_assoc] using congrArg (· * D.B z x) ha
    · rintro ⟨x,y⟩ (rfl : y = a • x)
      change D.Q x + D.Q (a • x) = 0
      simpa [QuadraticMap.map_smul, add_mul, pow_two, mul_assoc] using
        congrArg (· * D.Q x) ha

lemma orthogonal_slope [Nontrivial W] (hd : D.B.Nondegenerate) {a : k}
    (ha : 1 + a ^ 2 = 0) :
    (orthSum hd hd (same D)).B.orthogonal (slope W a) = slope W a := by
  refine le_antisymm ?_ ((null_slope hd a).mpr ha).1
  rintro ⟨x,y⟩ h
  have hz : x + a • y = 0 := by
    apply hd.2
    intro z
    have he := BilinForm.mem_orthogonal_iff.mp h (z,a • z) rfl
    simpa using he
  have he := congrArg (a • ·) hz
  rw [smul_add, smul_smul, ← pow_two, show a ^ 2 = -1 from eq_neg_of_add_eq_zero_right ha,
    neg_one_smul, smul_zero, ← sub_eq_add_neg, sub_eq_zero] at he
  exact he.symm

lemma null_classification [Nontrivial W] [FiniteDimensional k W] [IsAlgClosed k]
    (hd : D.B.Nondegenerate) (hr : NoSub ρ) {U : Submodule k (W × W)}
    (hu : (orthSum hd hd (same D)).Null U) (hs : Stable (ρ.prod ρ) U)
    (hne : U ≠ ⊥) : ∃ a : k, U = slope W a ∧ 1 + a ^ 2 = 0 := by
  rcases vertical_or_slope hr hs hne (Null_ne_top hu hne) with rfl|⟨a,rfl⟩
  · exact (not_null_vertical hd hd (same D) hu).elim
  · exact ⟨a, rfl, (null_slope hd a).mp hu⟩

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
