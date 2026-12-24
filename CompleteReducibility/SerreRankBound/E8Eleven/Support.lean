/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Bracket.Two
import CompleteReducibility.SerreRankBound.Char.Operators

/-!
# The support of the divided powers on the Lie algebra

Let `ψ : SL₂ → L_c ≤ H` map the diagonal torus into the maximal torus `T` by the cocharacter `γ`, and let `Ad ψ(x(t)) = ∑ tᵐ E m` on the Lie algebra of `H`.

* `ops_lie_sum`: `E m [x, v] = ∑ [E a x, E (m - a) v]`.
* `Gen C Γ p m`: the roots `β` of `L_c` with `⟨β, γ⟩ = 2 pᵏ` for some `k` with `pᵏ ≤ m`.
* `ops_support`: **if the component of `E m x` of weight `δ` is not zero, for a vector `x` of weight `β`, then `δ - β` is a sum of elements of `Gen C Γ p m`.** By induction it is sufficient to consider
  `m = pᵏ`. If `μ` is not such a sum, then the part of `E m` of weight `μ` is a derivation which is zero on the Lie algebra of `T`, since `μ` is not a root. Such a derivation is zero, if `μ` does not vanish on
  the Lie algebra of `T`.
* `ad_support`: the same for the entries of `x(1)`.

The chain of `exists_chain_of_link` with this information is `exists_chain_proj` in `E8Eleven.Lie`.
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

open LeviProjection SerreBound LinearlyReductiveExtension LevelCohomology ParabolicLie DiagonalCocharacter
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
open SL2Hom (ptHom)
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

section Projections

/-- A component of the image of a linear map comes from a component. -/
theorem exists_proj_of_apply {T : Module.End k (PointDerivation k A)} {z : PointDerivation k A} {δ : CharLattice k I} (h : torusWeightProj I hT.isTorus δ (T z) ≠ 0) :
    ∃ ε, torusWeightProj I hT.isTorus δ (T (torusWeightProj I hT.isTorus ε z)) ≠ 0 := by
  by_contra! hc
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT.isTorus
  refine h ?_
  rw [← torusWeightProj_sum I hT.isTorus hS z, map_sum, map_sum]
  exact Finset.sum_eq_zero fun χ _ => hc χ

theorem proj_eq_zero_of_not_root {χ : CharLattice k I} (h0 : χ ≠ 0) (h : χ ∉ rootSet I hT.isTorus) (x : PointDerivation k A) : torusWeightProj I hT.isTorus χ x = 0 := by
  have h1 : pdWeightSpace I hT.isTorus χ = ⊥ := by by_contra h2; exact h ⟨h0, h2⟩
  have h2 := torusWeightProj_mem_pdWeightSpace I hT.isTorus χ x
  rwa [h1, Submodule.mem_bot] at h2

/-- The bracket with a vector of weight `μ` shifts the weights by `μ`. -/
theorem proj_lie_right {χ μ : CharLattice k I} (x : PointDerivation k A) {y : PointDerivation k A} (hy : y ∈ pdWeightSpace I hT.isTorus μ) :
    torusWeightProj I hT.isTorus (χ + μ) ⁅x, y⁆ = ⁅torusWeightProj I hT.isTorus χ x, y⁆ := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT.isTorus
  have h1 : ∀ ν, torusWeightProj I hT.isTorus (χ + μ) ⁅torusWeightProj I hT.isTorus ν x, y⁆ = if ν = χ then ⁅torusWeightProj I hT.isTorus ν x, y⁆ else 0 := fun ν => by
    have h2 : ⁅torusWeightProj I hT.isTorus ν x, y⁆ ∈ pdWeightSpace I hT.isTorus (ν + μ) := lie_mem_pdWeightSpace' (hT := hT.isTorus) (torusWeightProj_mem_pdWeightSpace I hT.isTorus ν x) hy
    split_ifs with h
    · subst h; exact (mem_pdWeightSpace_iff I hT.isTorus _ _).1 h2
    · exact torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT.isTorus (fun h3 => h (add_right_cancel h3).symm) h2
  conv_lhs => rw [← torusWeightProj_sum I hT.isTorus hS x]
  rw [_root_.sum_lie, map_sum, Finset.sum_congr rfl fun ν _ => h1 ν, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [hS x χ h, zero_lie]

/-- The components of a bracket. -/
theorem exists_proj_of_lie {u v : PointDerivation k A} {δ : CharLattice k I} (h : torusWeightProj I hT.isTorus δ ⁅u, v⁆ ≠ 0) :
    ∃ ε ε', ε + ε' = δ ∧ torusWeightProj I hT.isTorus ε u ≠ 0 ∧ torusWeightProj I hT.isTorus ε' v ≠ 0 := by
  obtain ⟨ε', h1⟩ := exists_proj_of_apply hT (T := (LieModule.toEnd k (PointDerivation k A) (PointDerivation k A) u)) (z := v) h
  change torusWeightProj I hT.isTorus δ ⁅u, torusWeightProj I hT.isTorus ε' v⁆ ≠ 0 at h1
  have h2 := proj_lie_right hT (χ := δ - ε') u (torusWeightProj_mem_pdWeightSpace I hT.isTorus ε' v)
  rw [sub_add_cancel] at h2
  rw [h2] at h1
  exact ⟨δ - ε', ε', sub_add_cancel _ _, fun h3 => h1 (by rw [h3, zero_lie]), fun h3 => h1 (by rw [h3, lie_zero])⟩

/-- The weights of the components of a weight vector. -/
theorem weight_of_proj {ω : Cocharacter k (Spec[k] A)} (hω : CocharFactorsThrough I ω) {w : ℤ} {y : PointDerivation k A} (hy : Wt ω w y) {δ : CharLattice k I}
    (h : torusWeightProj I hT.isTorus δ y ≠ 0) : cocharLatticeOf I ω hω δ = w := by
  by_contra hne
  obtain ⟨r, hr⟩ := exists_units_zpow_ne (k := k) hne
  have h3 := congrArg (torusWeightProj I hT.isTorus δ) (hy r)
  rw [proj_Ad I hT hω, Ad_cocharEval_of_mem_pdWeightSpace I hT.isTorus hω r (torusWeightProj_mem_pdWeightSpace I hT.isTorus δ y), map_smul, Units.val_zpow_eq_zpow_val] at h3
  exact hr (smul_left_injective k h h3)

theorem root_of_proj {y : PointDerivation k A} {δ : CharLattice k I} (h : torusWeightProj I hT.isTorus δ y ≠ 0) (h0 : δ ≠ 0) : δ ∈ rootSet I hT.isTorus := by
  by_contra h1; exact h (proj_eq_zero_of_not_root hT h0 h1 y)

end Projections

/-! ### Exponents -/

theorem exists_split {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 0 < m) (h : ∀ k, m ≠ p ^ k) : ∃ a b, 0 < a ∧ 0 < b ∧ a + b = m ∧ ¬ p ∣ (a + b).choose b := by
  have hp := (Fact.out : p.Prime).one_lt
  have h1 : p ^ Nat.log p m ≤ m := Nat.pow_log_le_self p hm.ne'
  have h2 : m < p ^ (Nat.log p m + 1) := Nat.lt_pow_succ_log_self hp m
  have h0 : 0 < p ^ Nat.log p m := pow_pos (by omega) _
  refine ⟨m - p ^ Nat.log p m, p ^ Nat.log p m, by have := h (Nat.log p m); omega, h0, by omega, ?_⟩
  rw [Nat.sub_add_cancel h1]
  have h3 := choose_add_pow (p := p) (m / p ^ Nat.log p m) (Nat.log p m) (m % p ^ Nat.log p m) (Nat.mod_lt _ h0)
  rw [mul_comm, Nat.div_add_mod] at h3
  intro h4
  have h5 := (Nat.modEq_zero_iff_dvd.1 (h3.symm.trans (Nat.modEq_zero_iff_dvd.2 h4)))
  have h6 : m / p ^ Nat.log p m < p := Nat.div_lt_of_lt_mul (by rwa [pow_succ] at h2)
  have h7 : 0 < m / p ^ Nat.log p m := Nat.div_pos h1 h0
  exact absurd (Nat.le_of_dvd h7 h5) (by omega)

/-! ### The support -/

/-- The roots of `L_c` with a value `2 pᵏ`, `pᵏ ≤ m`. -/
def Gen (C Γ : CharLattice k I →+ ℤ) (p m : ℕ) : Set (CharLattice k I) := {β | β ∈ rootSet I hT.isTorus ∧ C β = 0 ∧ ∃ j, p ^ j ≤ m ∧ Γ β = 2 * (p ^ j : ℕ)}

theorem Gen_mono {C Γ : CharLattice k I →+ ℤ} {p m m' : ℕ} (h : m ≤ m') : AddSubmonoid.closure (Gen hT C Γ p m) ≤ AddSubmonoid.closure (Gen hT C Γ p m') :=
  AddSubmonoid.closure_mono fun _ ⟨h1, h2, j, h3, h4⟩ => ⟨h1, h2, j, h3.trans h, h4⟩

section Operators
variable {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ)
  {ψ : A →ₐc[k] SLHopf k (Fin 2)} {E : ℕ → Module.End k (PointDerivation k A)} (hE : IsOps (fun t => mat (adAct ψ) (upper t)) E)
include hE

/-- **The operators and the bracket.** -/
theorem ops_lie_sum (x v : PointDerivation k A) (m : ℕ) : E m ⁅x, v⁆ = ∑ a ∈ Finset.range (m + 1), ⁅E a x, E (m - a) v⁆ := by
  have : Infinite k := IsAlgClosed.instInfinite
  refine IsOps.ext_dual (k := k) fun f => ?_
  obtain ⟨N, hN⟩ := hE.exists_sum x
  choose q hq hq' using fun a => hE (f ∘ₗ (LieModule.toEnd k (PointDerivation k A) (PointDerivation k A) (E a x))) v
  have h1 := hE.coeff_eq (f := f) (v := ⁅x, v⁆) (q := ∑ a ∈ Finset.range (max N (m + 1)), Polynomial.X ^ a * q a) (fun t => by
    change f (Ad (ptHom ψ (upper t)) ⁅x, v⁆) = _
    rw [PointDerivation.Ad_lie, show Ad (ptHom ψ (upper t)) x = _ from hN _ (le_max_left N (m + 1)) t, _root_.sum_lie, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_lie, map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hq]
    rfl) m
  refine h1.symm.trans ?_
  rw [Polynomial.finsetSum_coeff, map_sum]
  refine Eq.trans (Finset.sum_subset (Finset.range_mono (le_max_right N (m + 1))) fun b _ hb => ?_).symm (Finset.sum_congr rfl fun b hb => ?_)
  · rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by rw [Finset.mem_range] at hb; omega)]
  · rw [Polynomial.coeff_X_pow_mul', ite_eq_left (by rw [Finset.mem_range] at hb; omega), hq']
    rfl

theorem ops_zero (v : PointDerivation k A) : E 0 v = v := IsOps.ext_dual (k := k) fun f => by
  obtain ⟨q, h1, h3⟩ := hE f v
  rw [← h3, Polynomial.coeff_zero_eq_eval_zero, ← h1]
  change f (mat (adAct ψ) (upper 0) v) = _
  rw [upper_zero, map_one, one_apply_eq_self]

/-- The operators preserve the levels of `c`. -/
theorem ops_wt_c (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) {w : ℤ} {x : PointDerivation k A} (hx : Wt c w x) (m : ℕ) : Wt c w (E m x) := fun r => by
  have h1 := hE.intertwine hE (Ad (cocharEval (k := k) c r)) (v := x) (v' := ((r ^ w : kˣ) : k) • x) (fun t => by
    rw [← hx r]
    change Ad (cocharEval (k := k) c r) (Ad (ptHom ψ (upper t)) x) = Ad (ptHom ψ (upper t)) (Ad (cocharEval (k := k) c r) x)
    rw [← Ad_mul_apply, ← Ad_mul_apply]
    exact congrArg (fun u => Ad u x) ((mem_leviSubgroup_iff_commute c _).1 (hψ ⟨SLHopf.pt (upper t), rfl⟩) r).eq) m
  exact h1.trans (map_smul _ _ _)

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **The support of the operators.** -/
theorem ops_support (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c)
    (hne : ∀ β δ, (β ≠ 0 → β ∈ rootSet I hT.isTorus) → (δ ≠ 0 → δ ∈ rootSet I hT.isTorus) →
      (∀ (ω : Cocharacter k (Spec[k] A)) (hω : CocharFactorsThrough I ω), ((cocharLatticeOf I ω hω δ : ℤ) : k) = ((cocharLatticeOf I ω hω β : ℤ) : k)) →
        cocharLatticeOf I γ hγI δ = cocharLatticeOf I γ hγI β) (m : ℕ) :
    ∀ {β δ : CharLattice k I} {x : PointDerivation k A}, x ∈ pdWeightSpace I hT.isTorus β → torusWeightProj I hT.isTorus δ (E m x) ≠ 0 →
      δ - β ∈ AddSubmonoid.closure (Gen hT (cocharLatticeOf I c hc) (cocharLatticeOf I γ hγI) p m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hval : ∀ {β δ : CharLattice k I} {x : PointDerivation k A}, x ∈ pdWeightSpace I hT.isTorus β → torusWeightProj I hT.isTorus δ (E m x) ≠ 0 →
      cocharLatticeOf I c hc δ = cocharLatticeOf I c hc β ∧ cocharLatticeOf I γ hγI δ = cocharLatticeOf I γ hγI β + 2 * m := fun hx h =>
    ⟨weight_of_proj hT hc (ops_wt_c hE hψ (wt_of_mem hT hc hx) m) h, weight_of_proj hT hγI (ops_wt hE hγ (wt_of_mem hT hγI hx) m) h⟩
  intro β δ x hx h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ops_zero hE] at h
    have h1 : δ = β := by by_contra h1; exact h (torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT.isTorus h1 hx)
    rw [h1, sub_self]; exact zero_mem _
  by_cases hpow : ∀ j, m ≠ p ^ j
  · obtain ⟨a, b, ha, hb, rfl, hab⟩ := exists_split (p := p) hm hpow
    have h1 : E a (E b x) = ((a + b).choose b : k) • E (a + b) x := hE.comp_upper a b x
    have h2 : torusWeightProj I hT.isTorus δ (E a (E b x)) ≠ 0 := by
      rw [h1, map_smul]
      exact smul_ne_zero (fun h0 => hab ((CharP.cast_eq_zero_iff k p _).1 h0)) h
    obtain ⟨ε, h3⟩ := exists_proj_of_apply hT h2
    have h4 := ih a (by omega) (torusWeightProj_mem_pdWeightSpace I hT.isTorus ε _) h3
    have h5 := ih b (by omega) hx (δ := ε) fun h0 => h3 (by rw [h0, map_zero, map_zero])
    rw [← sub_add_sub_cancel δ ε β]
    exact add_mem (Gen_mono hT (by omega) h4) (Gen_mono hT (by omega) h5)
  push Not at hpow
  obtain ⟨j, hj⟩ := hpow
  by_contra hcon
  set μ := δ - β with hμ
  -- the operator is zero on the Lie algebra of the torus
  have hzero : ∀ {z}, z ∈ pdWeightSpace I hT.isTorus (0 : CharLattice k I) → torusWeightProj I hT.isTorus μ (E m z) = 0 := fun {z} hz => by
    by_contra h1
    obtain ⟨h2, h3⟩ := hval hz h1
    rw [map_zero] at h2 h3
    refine hcon (AddSubmonoid.subset_closure ⟨root_of_proj hT h1 fun h0 => ?_, h2, j, hj.ge, by rw [h3, zero_add, hj]⟩)
    rw [h0, map_zero] at h3
    omega
  -- it is a derivation
  have hder : ∀ (ω : Cocharacter k (Spec[k] A)) (hω : CocharFactorsThrough I ω), ((cocharLatticeOf I ω hω δ : ℤ) : k) = ((cocharLatticeOf I ω hω β : ℤ) : k) := fun ω hω => by
    have ht : cocharDer k ω ∈ pdWeightSpace I hT.isTorus 0 := t0_mem hT hω
    have h1 := congrArg (torusWeightProj I hT.isTorus δ) (ops_lie_sum hE (cocharDer k ω) x m)
    rw [lie_cocharDer_of_mem_pdWeightSpace I hT.isTorus hω hx, map_smul, map_smul, map_sum, Finset.sum_eq_single 0 (fun a ha ha0 => ?_) (by simp), ops_zero hE, Nat.sub_zero] at h1
    · have h2 := proj_lie_right hT (χ := δ) (E m x) ht
      rw [add_zero, ← lie_skew, ← lie_skew (torusWeightProj I hT.isTorus δ (E m x)), map_neg, neg_inj,
        lie_cocharDer_of_mem_pdWeightSpace I hT.isTorus hω (torusWeightProj_mem_pdWeightSpace I hT.isTorus δ _)] at h2
      rw [h2] at h1
      exact (smul_left_injective k h h1).symm
    · by_contra h2
      obtain ⟨ε, ε', h3, h4, h5⟩ := exists_proj_of_lie hT h2
      rw [Finset.mem_range] at ha
      rcases (Nat.lt_succ_iff.1 ha).eq_or_lt with rfl | ha'
      · rw [Nat.sub_self, ops_zero hE] at h5
        have h6 : ε' = β := by by_contra h6; exact h5 (torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT.isTorus h6 hx)
        have h7 : ε = μ := by rw [hμ, ← h3, h6, add_sub_cancel_right]
        rw [h7] at h4
        exact h4 (hzero ht)
      · have h6 := ih a ha' ht h4
        have h7 := ih (m - a) (by omega) hx h5
        rw [sub_zero] at h6
        refine hcon ?_
        rw [hμ, ← h3, add_sub_assoc]
        exact add_mem (Gen_mono hT ha'.le h6) (Gen_mono hT (Nat.sub_le _ _) h7)
  have hx0 : x ≠ 0 := fun h0 => h (by rw [h0, map_zero, map_zero])
  have h1 := hne β δ (fun h0 => ⟨h0, (Submodule.ne_bot_iff _).2 ⟨x, hx, hx0⟩⟩) (root_of_proj hT h) hder
  have h2 := (hval hx h).2
  omega

/-- **The support of `x(1)`.** -/
theorem ad_support (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c)
    (hne : ∀ β δ, (β ≠ 0 → β ∈ rootSet I hT.isTorus) → (δ ≠ 0 → δ ∈ rootSet I hT.isTorus) →
      (∀ (ω : Cocharacter k (Spec[k] A)) (hω : CocharFactorsThrough I ω), ((cocharLatticeOf I ω hω δ : ℤ) : k) = ((cocharLatticeOf I ω hω β : ℤ) : k)) →
        cocharLatticeOf I γ hγI δ = cocharLatticeOf I γ hγI β) {m : ℕ} {β δ : CharLattice k I} {x : PointDerivation k A} (hx : x ∈ pdWeightSpace I hT.isTorus β)
    (h : torusWeightProj I hT.isTorus δ (Ad (ptHom ψ (upper 1)) x) ≠ 0) (hm : cocharLatticeOf I γ hγI δ = cocharLatticeOf I γ hγI β + 2 * m) :
    δ - β ∈ AddSubmonoid.closure (Gen hT (cocharLatticeOf I c hc) (cocharLatticeOf I γ hγI) p m) := by
  obtain ⟨N, hN⟩ := hE.exists_sum x
  rw [show Ad (ptHom ψ (upper 1)) x = _ from hN N le_rfl 1, map_sum] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, one_pow, one_smul] at hj
  have h1 := weight_of_proj hT hγI (ops_wt hE hγ (wt_of_mem hT hγI hx) j) hj
  obtain rfl : j = m := by omega
  exact ops_support hT hc hγI hE hγ hψ hne j hx hj

end Operators

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
