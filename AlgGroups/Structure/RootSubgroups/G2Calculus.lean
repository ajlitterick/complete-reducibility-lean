/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootSubgroups.WeylS3
import AlgGroups.Structure.RootDatum.G2RootData

/-!
# Root elements in Levi subgroups, and the `G₂` subgroup `⟨α^∨(ζ), n_α(1)⟩`

* `rootPt_mem_leviSubgroup_of_eq_zero`: `x_α(b) ∈ L_G(λ)` whenever `⟨α, λ⟩ = 0`.
* `steinM_mem_leviSubgroup_of_eq_zero`: `n_α(t) ∈ L_G(λ)` whenever `⟨α, λ⟩ = 0`.
* `cocharEval_commute_rootPt_of_zpow_eq_one`: `γ(ζ)` centralises `x_ρ(b)` if `ζ ^ ⟨ρ, γ⟩ = 1`.
* `exists_cochar_G2_levi`: for a `G₂` base with `α` short and `β` long, the cocharacter
  `λ = α^∨ + 2β^∨` has `⟨α, λ⟩ = 0` and `⟨β, λ⟩ = 1`, so `L_G(λ)` is the standard Levi subgroup
  with simple root `α`; it contains `T(k)` and `n_α(t)`.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section LeviRoot

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

omit [IsDomain (A ⧸ I)] in
/-- `x_α(b) ∈ L_G(λ)` for a cocharacter `λ` through `T` with `⟨α, λ⟩ = 0`. -/
theorem rootPt_mem_leviSubgroup_of_eq_zero {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c)
    (h0 : cocharLatticeOf I c hc α = 0) (b : k) :
    rootPt I hred hT hα b ∈ leviSubgroup k k c := by
  refine (killsIdeal_levi_iff k _).mp ((killsIdeal_dynamicLeviIdeal_iff_commute c _).mpr
    fun lam => ?_)
  have h := torusPt_mul_rootPt_mul_inv I hred hT hα (cocharEval (k := k) c lam)
    (cocharEval_kills I c hc lam) b
  rw [torusPtChar_cocharEval I c hc, h0, zpow_zero, one_mul] at h
  exact mul_inv_eq_iff_eq_mul.mp h

/-- `n_α(t) = x_α(t) x_{-α}(-c t⁻¹) x_α(t) ∈ L_G(λ)` for a cocharacter `λ` through `T` with
`⟨α, λ⟩ = 0`. -/
theorem steinM_mem_leviSubgroup_of_eq_zero {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c)
    (h0 : cocharLatticeOf I c hc α = 0) (d t : k) :
    steinM I hred hT hα d t ∈ leviSubgroup k k c := by
  have h0' : cocharLatticeOf I c hc (-α) = 0 := by rw [map_neg, h0, neg_zero]
  refine mul_mem (mul_mem (rootPt_mem_leviSubgroup_of_eq_zero I hred hT hα hc h0 t) ?_)
    (rootPt_mem_leviSubgroup_of_eq_zero I hred hT hα hc h0 t)
  exact rootPt_mem_leviSubgroup_of_eq_zero I hred hT (neg_mem_rootSet I hred hT hα) hc h0' _

omit [IsDomain (A ⧸ I)] in
/-- `γ(ζ)` centralises `x_ρ(b)` whenever `ζ ^ ⟨ρ, γ⟩ = 1` (`γ` a cocharacter through `T`). -/
theorem cocharEval_commute_rootPt_of_zpow_eq_one {ρ : CharLattice k I}
    (hρ : ρ ∈ rootSet I hT.isTorus) {c : Cocharacter k (Spec[k] A)}
    (hc : CocharFactorsThrough I c) {ζ : kˣ} (h1 : (ζ : k) ^ cocharLatticeOf I c hc ρ = 1)
    (b : k) : Commute (cocharEval (k := k) c ζ) (rootPt I hred hT hρ b) := by
  have h := torusPt_mul_rootPt_mul_inv I hred hT hρ (cocharEval (k := k) c ζ)
    (cocharEval_kills I c hc ζ) b
  rw [torusPtChar_cocharEval I c hc, h1, one_mul] at h
  exact mul_inv_eq_iff_eq_mul.mp h

/-- **The standard Levi subgroup with simple root `α` in type `G₂`.** For a `G₂` base with `α = i`
short and `β = j` long there is a cocharacter `λ` through `T` (realising `α^∨ + 2β^∨`) with
`⟨α, λ⟩ = 0` and `⟨β, λ⟩ = 1`. -/
theorem exists_cochar_G2_levi {B : (reductiveRootDatum I hred hT).Base}
    {i j : rootSet I hT.isTorus} (hB : RootPairing.G2.IsG2Base B i j) :
    ∃ (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c),
      cocharLatticeOf I c hc i.1 = 0 ∧ cocharLatticeOf I c hc j.1 = 1 := by
  set D := weylRootDatum I hred hT
  obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT.isTorus (D.coroot i.1 + 2 • D.coroot j.1)
  have hii : D.coroot i.1 i.1 = 2 := D.coroot_self i.2
  have hjj : D.coroot j.1 j.1 = 2 := D.coroot_self j.2
  have hij : D.coroot j.1 i.1 = -1 := hB.pairing_short_long
  have hji : D.coroot i.1 j.1 = -3 := hB.pairing_long_short
  refine ⟨c, hc, ?_, ?_⟩
  · rw [hcy, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hii, hij]; norm_num
  · rw [hcy, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hji, hjj]; norm_num

end LeviRoot

end GroupScheme

end AlgebraicGeometry
