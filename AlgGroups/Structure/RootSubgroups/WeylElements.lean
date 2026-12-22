import AlgGroups.Structure.RootSubgroups.Steinberg
import AlgGroups.Structure.RootSubgroups.Weyl

/-!
# The Weyl elements `n_α(t)` and their squares

Setting: `k = k̄`, `G = Spec A` connected reductive, `T = Spec (A ⧸ I)` a maximal torus, `α` a root.
With `c` a Steinberg normalisation (`exists_steinberg_normalised`) the element
`n_α(t) = steinM c t = x_α(t) x_{-α}(-c t⁻¹) x_α(t)` is the image of `[[0, t], [-t⁻¹, 0]]` under
`φ_α : SL₂ → G`.

## Main results

* `steinM_neg_one`: `n_α(-1) = n_α(1)⁻¹`.
* `steinM_one_sq`: `n_α(1)² = α^∨(-1)` (the image of `-I`).
* `steinM_one_sq_of_two_eq_zero`: `n_α(1)² = 1` if `2 = 0` in `k`.
* `exists_steinM_weyl`: the package: there is `c ≠ 0` such that for all `t ∈ kˣ`, `n_α(t)` lies in
  `N_G(T)(k)`, represents `s_α` (acting on `X(T)` by `x ↦ x - ⟨x, α^∨⟩ α`), and
  `n_α(1)² = α^∨(-1)` for every cocharacter `γ` realising `α^∨`.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section WeylElements

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)

/-- `n_α(-1) = n_α(1)⁻¹`. -/
lemma steinM_neg_one (c : k) :
    steinM I hred hT hα c (-1) = (steinM I hred hT hα c 1)⁻¹ := by
  simp only [steinM, mul_inv_rev, ← rootPt_neg, ← steinY_neg]
  norm_num [mul_assoc]

variable (c : k) (hm : steinM I hred hT hα c 1 ∈ normalizerPoints k I)
  (hms : (QuotientGroup.mk (⟨_, hm⟩ : normalizerPoints k I) : WeylGroup k I) =
    (rootDatum I hred hT (hasReflections I hred hT)).s α)
  {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ : CocharFactorsThrough I γ)
  (hγα : cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α)

include hms hγα in
/-- **`n_α(1)² = α^∨(-1)`**, the image of `-I ∈ SL₂`. -/
theorem steinM_one_sq : steinM I hred hT hα c 1 ^ 2 = cocharEval (k := k) γ (-1) := by
  have h := steinM_mul_inv_steinM_one I hred hT hα c hm hms hγ hγα (-1)
  rw [Units.val_neg, Units.val_one, steinM_neg_one, ← mul_inv_rev, ← sq] at h
  rw [← inv_inv (steinM I hred hT hα c 1 ^ 2), h, ← cocharEval_inv]
  simp

include hms hγα in
/-- If `2 = 0` in `k` then `n_α(1)² = 1`. -/
theorem steinM_one_sq_of_two_eq_zero (h2 : (2 : k) = 0) : steinM I hred hT hα c 1 ^ 2 = 1 := by
  rw [steinM_one_sq I hred hT hα c hm hms hγ hγα]
  have : (-1 : kˣ) = 1 := by
    ext; simp only [Units.val_neg, Units.val_one]; linear_combination (-1 : k) * h2
  rw [this, cocharEval_one]

end WeylElements

section Package

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)

/-- **The Weyl elements `n_α(t)`.** There is `c ≠ 0` with `n_α(1) ∈ N_G(T)(k)` representing `s_α`
(acting on `X(T)` by `x ↦ x - ⟨x, α^∨⟩ α`), and, for every `γ` realising `α^∨`:
`n_α(t) ∈ N_G(T)(k)` for `t ∈ kˣ`, `n_α(t) = α^∨(t) n_α(1)`, `n_α(1)² = α^∨(-1)`, and
`n_α(1)² = 1` if `2 = 0` in `k`. -/
theorem exists_steinM_weyl :
    ∃ c : k, c ≠ 0 ∧ ∃ hm : steinM I hred hT hα c 1 ∈ normalizerPoints k I,
      (QuotientGroup.mk (⟨_, hm⟩ : normalizerPoints k I) : WeylGroup k I) =
        (rootDatum I hred hT (hasReflections I hred hT)).s α ∧
      (∀ x : CharLattice k I, (QuotientGroup.mk (⟨_, hm⟩ : normalizerPoints k I) : WeylGroup k I) • x =
        x - (rootDatum I hred hT (hasReflections I hred hT)).coroot α x • α) ∧
      ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hγ : CocharFactorsThrough I γ),
        cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α →
        (∀ t : kˣ, steinM I hred hT hα c t ∈ normalizerPoints k I ∧
          steinM I hred hT hα c t = cocharEval (k := k) γ t * steinM I hred hT hα c 1) ∧
        steinM I hred hT hα c 1 ^ 2 = cocharEval (k := k) γ (-1) ∧
        ((2 : k) = 0 → steinM I hred hT hα c 1 ^ 2 = 1) := by
  obtain ⟨c, hc, hm, -, hms⟩ := exists_steinM_mem_normalizerPoints I hred hT hα
  obtain ⟨n, -, hns, hnx, -⟩ := exists_weyl_rootLevi I hred hT hα
  refine ⟨c, hc, hm, hms, fun x => ?_, fun γ hγ hγα => ⟨fun t => ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · rw [hms, ← hns]; exact hnx x
  · exact steinM_mem_normalizerPoints I hred hT hα c hm hms hγ hγα t
  · exact steinM_eq_coroot_mul I hred hT hα c hm hms hγ hγα t
  · exact steinM_one_sq I hred hT hα c hm hms hγ hγα
  · exact steinM_one_sq_of_two_eq_zero I hred hT hα c hm hms hγ hγα

end Package

end GroupScheme

end AlgebraicGeometry
