/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Bracket.Top

/-!
# The bracket argument for weights of multiplicity two

We use the notation of `Bracket.Top`: `φ : SL₂ → P = P_ω`, `Ad(φ(x(t))) = ∑ tᵐ E m`, `t₀ = dω(1)`, `y = E q t₀` and `e = E ((p - 1) q) t₀`, where `q = pⁱ`.

* `lie_ops`: `⁅E m u, v⁆ = ∑ (-1)ᵇ E (m - b) ⁅u, E b v⁆`.
* `lie_ops_skew`: `⁅E ((p - 2) q) u, v⁆ = - ⁅u, E ((p - 2) q) v⁆` for elements `u`, `v` of `Lie(Q)` of weight `2 q`, if all values of roots of positive level are multiples of `q` and there is no root of level
  `2` with the value `2 (p - 1) q`.
* `false_of_top_two`: **a contradiction, if the weight `2 (p - 1) q` belongs to two roots `a₁`, `a₂` of the first level, and the weight `2 q` belongs to roots `b₁`, `b₂` such that `a_i + b_i` is a root
  and `a_i + b_j` is not, for `i ≠ j`, and to other roots `b` for which `a_i + b` is not a root.** We need one more vector `w` of weight `2 q` which is annihilated by `E ((p - 2) q)` and has a nonzero
  component for `b₁` or `b₂`. Then `⁅y, e⁆ = ⁅w, e⁆ = 0`, so `y` and `w` are proportional modulo the kernel of the pairing, and `e` is in the kernel, too.
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct Classical

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open LeviProjection SerreBound LinearlyReductiveExtension LevelCohomology ParabolicLie
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
open SL2Hom (ptHom)
attribute [local instance 100] LieRing.ofAssociativeRing

section Linear
variable {k : Type*} [Field k] [Infinite k] {V : Type*} [AddCommGroup V] [Module k V] {P : k → Module.End k V} {E : ℕ → Module.End k V}

/-- `P(t) v` is a finite sum. -/
theorem IsOps.exists_sum [FiniteDimensional k V] (h : IsOps P E) (v : V) : ∃ N : ℕ, ∀ M ≥ N, ∀ t, P t v = ∑ m ∈ Finset.range M, t ^ m • E m v := by
  let b := Module.finBasis k V
  choose q hq hq' using fun i => h (b.coord i) v
  refine ⟨∑ i, ((q i).natDegree + 1), fun M hM t => b.ext_elem fun i => ?_⟩
  change b.coord i _ = b.coord i _
  have h1 : (q i).natDegree < M := by
    have := Finset.single_le_sum (f := fun i => (q i).natDegree + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (this.trans hM)
  rw [hq, Polynomial.eval_eq_sum_range' h1, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_smul, hq', smul_eq_mul, mul_comm]

end Linear

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  {ω γ : Cocharacter k (Spec[k] A)} (hω : CocharFactorsThrough I ω) (hγ : CocharFactorsThrough I γ)

/-- The weight of a bracket. -/
theorem Wt.lie {a b : ℤ} {x v : PointDerivation k A} (hx : Wt γ a x) (hv : Wt γ b v) : Wt γ (a + b) ⁅x, v⁆ := fun r => by
  have h1 : Ad (cocharEval (k := k) γ r) ⁅x, v⁆ = ⁅((r ^ a : kˣ) : k) • x, ((r ^ b : kˣ) : k) • v⁆ := by rw [PointDerivation.Ad_lie, hx r, hv r]
  rw [h1, smul_lie, lie_smul, smul_smul, ← Units.val_mul, ← _root_.zpow_add]

section Bracket
variable {φ : A →ₐc[k] SLHopf k (Fin 2)} {E : ℕ → Module.End k (PointDerivation k A)} (hE : IsOps (fun t => mat (adAct φ) (upper t)) E)
include hE

/-- **The operators and the bracket.** -/
theorem lie_ops (x v : PointDerivation k A) (m : ℕ) : ⁅E m x, v⁆ = ∑ b ∈ Finset.range (m + 1), (-1 : k) ^ b • E (m - b) ⁅x, E b v⁆ := by
  have : Infinite k := IsAlgClosed.instInfinite
  refine IsOps.ext_dual (k := k) fun f => ?_
  obtain ⟨N, hN⟩ := hE.exists_sum v
  choose q hq hq' using fun b => hE f ⁅x, E b v⁆
  have h0 : ∀ t : k, ⁅Ad (ptHom φ (upper t)) x, v⁆ = Ad (ptHom φ (upper t)) ⁅x, Ad (ptHom φ (upper (-t))) v⁆ := fun t => by
    rw [PointDerivation.Ad_lie]
    congr 1
    rw [← Ad_mul_apply, ← map_mul, ← upper_add, add_neg_cancel, upper_zero, map_one, Ad_one_apply]
  have h1 := hE.coeff_eq (f := f ∘ₗ LinearMap.flip (LieModule.toEnd k (PointDerivation k A) (PointDerivation k A)).toLinearMap v) (v := x)
    (q := ∑ b ∈ Finset.range (max N (m + 1)), Polynomial.C ((-1 : k) ^ b) * (Polynomial.X ^ b * q b)) (fun t => by
      change f ⁅Ad (ptHom φ (upper t)) x, v⁆ = _
      rw [h0, show Ad (ptHom φ (upper (-t))) v = _ from hN _ (le_max_left N (m + 1)) (-t), lie_sum, map_sum, map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [lie_smul, map_smul, map_smul, show f (Ad (ptHom φ (upper t)) ⁅x, E b v⁆) = _ from hq b t, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        neg_pow, smul_eq_mul, mul_assoc]) m
  rw [LinearMap.comp_apply] at h1
  refine h1.symm.trans ?_
  rw [Polynomial.finsetSum_coeff, map_sum]
  refine Eq.trans (Finset.sum_subset (Finset.range_mono (le_max_right N (m + 1))) fun b _ hb => ?_).symm (Finset.sum_congr rfl fun b hb => ?_)
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_right (by rw [Finset.mem_range] at hb; omega), mul_zero]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left (by rw [Finset.mem_range] at hb; omega), hq', map_smul, smul_eq_mul]

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- `E m x = 0` if `q ∤ m`, for an element `x` of `Lie(Q)` whose weight is a multiple of `q`. -/
theorem ops_eq_zero (hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k ω) (hφγ : ∀ s, ptHom φ (tor s) = cocharEval (k := k) γ s) (hodd : Odd p) {i : ℕ}
    (hval : ∀ β ∈ rootSet I hT.isTorus, 1 ≤ cocharLatticeOf I ω hω β → ((p ^ i : ℕ) : ℤ) ∣ cocharLatticeOf I γ hγ β) {x : PointDerivation k A} (hx : x ∈ Wge hT hω 1) {w : ℤ}
    (hw : Wt γ w x) (hdw : ((p ^ i : ℕ) : ℤ) ∣ w) {m : ℕ} (hm : ¬ p ^ i ∣ m) : E m x = 0 := by
  refine (Submodule.mem_bot k).1 (mem_of_wt hT hω hγ le_rfl (ops_Wge hT hω hE hφ hx m) (ops_wt hE hφγ hw m) fun δ hδ h6 h7 => absurd ?_ hm)
  have h1 := hval δ hδ h6
  rw [h7] at h1
  have h2 : ((p ^ i : ℕ) : ℤ) ∣ ((2 * m : ℕ) : ℤ) := by have := dvd_sub h1 hdw; rwa [add_sub_cancel_left] at this
  exact (Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_two_right.2 hodd).pow_left i) (Int.natCast_dvd_natCast.1 h2))

/-- **The operator `E ((p - 2) q)` is skew for the bracket** of two elements of weight `2 q`. -/
theorem lie_ops_skew (hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k ω) (hφγ : ∀ s, ptHom φ (tor s) = cocharEval (k := k) γ s) (hodd : Odd p) {i : ℕ}
    (hval : ∀ β ∈ rootSet I hT.isTorus, 1 ≤ cocharLatticeOf I ω hω β → ((p ^ i : ℕ) : ℤ) ∣ cocharLatticeOf I γ hγ β)
    (h2 : ∀ β ∈ rootSet I hT.isTorus, 2 ≤ cocharLatticeOf I ω hω β → cocharLatticeOf I γ hγ β ≠ 2 * (p ^ i * (p - 1) : ℕ)) {x v : PointDerivation k A} (hx : x ∈ Wge hT hω 1)
    (hv : v ∈ Wge hT hω 1) (hxw : Wt γ (2 * (p ^ i : ℕ)) x) (hvw : Wt γ (2 * (p ^ i : ℕ)) v) : ⁅E (p ^ i * (p - 2)) x, v⁆ = -⁅x, E (p ^ i * (p - 2)) v⁆ := by
  have hp : 2 < p := by
    rcases (Fact.out : p.Prime).two_le.eq_or_lt with h | h
    · rw [← h] at hodd; exact absurd hodd (by decide)
    · exact h
  have hq : 0 < p ^ i := pow_pos (by omega) i
  have hE0 : E 0 = 1 := LinearMap.ext fun v => IsOps.ext_dual (k := k) fun f => by
    obtain ⟨q, h1, h3⟩ := hE f v
    rw [← h3, Polynomial.coeff_zero_eq_eval_zero, ← h1]
    change f (mat (adAct φ) (upper 0) v) = _
    rw [upper_zero, map_one]
  have h20 : ∀ {z : PointDerivation k A}, z ∈ Wge hT hω 2 → Wt γ (2 * (p ^ i * (p - 1) : ℕ)) z → z = 0 := fun {z} hz hzw =>
    (Submodule.mem_bot k).1 (mem_of_wt hT hω hγ one_le_two hz hzw fun δ hδ h6 h7 => absurd h7 (h2 δ hδ h6))
  rw [lie_ops hE, Finset.sum_range_succ, Finset.sum_eq_zero fun b hb => ?_, zero_add, Nat.sub_self, hE0, one_apply_eq_self, Odd.neg_one_pow ((hodd.pow).mul (by obtain ⟨n, rfl⟩ := hodd; exact ⟨n - 1, by omega⟩)),
    neg_one_smul]
  rw [Finset.mem_range] at hb
  by_cases hbq : p ^ i ∣ b
  · obtain ⟨j, rfl⟩ := hbq
    have hj : j < p - 2 := lt_of_mul_lt_mul_left hb hq.le
    -- the element of level two
    have h3 : ⁅x, E (p ^ i * j) v⁆ ∈ Wge hT hω 2 := by
      have h7 := lie_mem_Wge' (n := 1) (m := 1) hT hω hx (ops_Wge hT hω hE hφ hv (p ^ i * j))
      rwa [one_add_one_eq_two] at h7
    have h4 : Wt γ (2 * (p ^ i : ℕ) + (2 * (p ^ i : ℕ) + 2 * (p ^ i * j : ℕ))) ⁅x, E (p ^ i * j) v⁆ :=
      hxw.lie (ops_wt hE hφγ hvw (p ^ i * j))
    obtain ⟨n, hn⟩ : ∃ n, p - 2 = j + (n + 1) := ⟨p - 2 - j - 1, by omega⟩
    have h5 : E (p ^ i * n) ⁅x, E (p ^ i * j) v⁆ = 0 := h20 (ops_Wge hT hω hE hφ h3 _) (by
      have h8 := ops_wt hE hφγ h4 (p ^ i * n)
      rwa [show (2 * ((p ^ i : ℕ) : ℤ) + (2 * ((p ^ i : ℕ) : ℤ) + 2 * ((p ^ i * j : ℕ) : ℤ))) + 2 * ((p ^ i * n : ℕ) : ℤ) = 2 * ((p ^ i * (p - 1) : ℕ) : ℤ) by
        rw [show p - 1 = j + n + 2 by omega]; push_cast; ring] at h8)
    have h6 := hE.comp_upper (p ^ i * 1) (p ^ i * n) ⁅x, E (p ^ i * j) v⁆
    rw [h5, map_zero, ← mul_add, cast_choose_pow, add_comm 1 n, Nat.choose_succ_self_right] at h6
    have h7 : ((n + 1 : ℕ) : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff k p]
      exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
    rw [show p ^ i * (p - 2) - p ^ i * j = p ^ i * (n + 1) by rw [hn, mul_add, Nat.add_sub_cancel_left], (smul_eq_zero.1 h6.symm).resolve_left h7, smul_zero]
  · rw [ops_eq_zero hT hω hγ hE hφ hφγ hodd hval hv hvw (Dvd.intro_left _ rfl) hbq, lie_zero, map_zero, smul_zero]

include hred in
/-- **The contradiction in the case of weights of multiplicity two.** -/
theorem false_of_top_two (hlev : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I ω hω α ≤ 2) (hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k ω)
    (hφγ : ∀ s, ptHom φ (tor s) = cocharEval (k := k) γ s) (hodd : Odd p) {i i' : ℕ} {a₁ a₂ b₁ b₂ : CharLattice k I} (ha₁ : cocharLatticeOf I ω hω a₁ = 1) (ha₂ : cocharLatticeOf I ω hω a₂ = 1)
    (hval : ∀ β ∈ rootSet I hT.isTorus, 1 ≤ cocharLatticeOf I ω hω β → ((p ^ i : ℕ) : ℤ) ∣ cocharLatticeOf I γ hγ β)
    (h1 : ∀ β ∈ rootSet I hT.isTorus, 1 ≤ cocharLatticeOf I ω hω β → cocharLatticeOf I γ hγ β = 2 * (p ^ i' * (p - 1) : ℕ) → i' = i ∧ (β = a₁ ∨ β = a₂))
    (h3 : ∀ β ∈ rootSet I hT.isTorus, 1 ≤ cocharLatticeOf I ω hω β → ∀ m : ℕ, 0 < m → cocharLatticeOf I γ hγ β = 2 * (p ^ i * (p - 1) : ℕ) + 2 * m → ∃ j, 0 < j ∧ j < p ∧ m = p ^ i * j)
    (hr₁ : b₁ ∈ rootSet I hT.isTorus) (hr₂ : b₂ ∈ rootSet I hT.isTorus) (hb₁ : cocharLatticeOf I ω hω b₁ = 1 ∧ cocharLatticeOf I γ hγ b₁ = 2 * (p ^ i : ℕ)) (hb₂ : cocharLatticeOf I ω hω b₂ = 1 ∧ cocharLatticeOf I γ hγ b₂ = 2 * (p ^ i : ℕ))
    (h4 : ∀ β ∈ rootSet I hT.isTorus, cocharLatticeOf I ω hω β = 1 → cocharLatticeOf I γ hγ β = 2 * (p ^ i : ℕ) →
      β = b₁ ∨ β = b₂ ∨ ∀ d ∈ pdWeightSpace I hT.isTorus β, (∀ e ∈ pdWeightSpace I hT.isTorus a₁, ⁅d, e⁆ = 0) ∧ ∀ e ∈ pdWeightSpace I hT.isTorus a₂, ⁅d, e⁆ = 0)
    (hone₁ : ∃ e₁, pdWeightSpace I hT.isTorus b₁ = Submodule.span k {e₁}) (hone₂ : ∃ e₂, pdWeightSpace I hT.isTorus b₂ = Submodule.span k {e₂})
    (h12 : ∀ d ∈ pdWeightSpace I hT.isTorus b₁, ∀ e ∈ pdWeightSpace I hT.isTorus a₂, ⁅d, e⁆ = 0) (h21 : ∀ d ∈ pdWeightSpace I hT.isTorus b₂, ∀ e ∈ pdWeightSpace I hT.isTorus a₁, ⁅d, e⁆ = 0)
    {θ : CharLattice k I} (hθ₁ : b₁ + a₁ = θ) (hθ₂ : b₂ + a₂ = θ) (honeθ : ∃ e₃, pdWeightSpace I hT.isTorus θ = Submodule.span k {e₃})
    (h11 : ∀ d ∈ pdWeightSpace I hT.isTorus b₁, ∀ e ∈ pdWeightSpace I hT.isTorus a₁, ⁅d, e⁆ = 0 → d = 0 ∨ e = 0)
    (h22 : ∀ d ∈ pdWeightSpace I hT.isTorus b₂, ∀ e ∈ pdWeightSpace I hT.isTorus a₂, ⁅d, e⁆ = 0 → d = 0 ∨ e = 0)
    (hw : ∃ w ∈ Wge hT hω 1, Wt γ (2 * (p ^ i : ℕ)) w ∧ E (p ^ i * (p - 2)) w = 0 ∧ (torusWeightProj I hT.isTorus b₁ w ≠ 0 ∨ torusWeightProj I hT.isTorus b₂ w ≠ 0)) (hne : E (p ^ i' * (p - 1)) (cocharDer k ω) ≠ 0) : False := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hz : Wt γ 0 (cocharDer k ω) := fun r => by
    have := wt_of_mem hT hγ (t0_mem hT hω) r; rwa [map_zero] at this
  have hq0 : 0 < p ^ i' := pow_pos (by omega) i'
  have hq : 0 < p ^ i := pow_pos (by omega) i
  -- the vector `e`
  have he1 := ops_t0 hred hT hω hE hφ (m := p ^ i' * (p - 1)) (Nat.mul_pos hq0 (by omega))
  have hew : Wt γ (2 * (p ^ i' * (p - 1) : ℕ)) (E (p ^ i' * (p - 1)) (cocharDer k ω)) := by have := ops_wt hE hφγ hz (p ^ i' * (p - 1)); rwa [zero_add] at this
  obtain rfl : i' = i := by
    by_contra hii
    exact hne ((Submodule.mem_bot k).1 (mem_of_wt hT hω hγ le_rfl he1 hew fun δ hδ h6 h7 => absurd (h1 δ hδ h6 h7).1 hii))
  -- decompositions
  have htop : ∀ v ∈ Wge hT hω 1, Wt γ (2 * (p ^ i' * (p - 1) : ℕ)) v → ∃ v₁ ∈ pdWeightSpace I hT.isTorus a₁, ∃ v₂ ∈ pdWeightSpace I hT.isTorus a₂, v₁ + v₂ = v := fun v hv hvw =>
    Submodule.mem_sup.1 (mem_of_wt hT hω hγ le_rfl hv hvw fun δ hδ h6 h7 => by
      rcases (h1 δ hδ h6 h7).2 with h | h <;> rw [h]
      · exact le_sup_left
      · exact le_sup_right)
  let K : Submodule k (PointDerivation k A) :=
    { carrier := {w₀ | (∀ v ∈ Wge hT hω 1, Wt γ (2 * (p ^ i' * (p - 1) : ℕ)) v → ⁅w₀, v⁆ = 0) ∧ torusWeightProj I hT.isTorus b₁ w₀ = 0 ∧ torusWeightProj I hT.isTorus b₂ w₀ = 0}
      add_mem' := fun hx hy => ⟨fun v hv hvw => by rw [add_lie, hx.1 v hv hvw, hy.1 v hv hvw, add_zero], by rw [map_add, hx.2.1, hy.2.1, add_zero], by rw [map_add, hx.2.2, hy.2.2, add_zero]⟩
      zero_mem' := ⟨fun v _ _ => zero_lie v, map_zero _, map_zero _⟩
      smul_mem' := fun c x hx => ⟨fun v hv hvw => by rw [smul_lie, hx.1 v hv hvw, smul_zero], by rw [map_smul, hx.2.1, smul_zero], by rw [map_smul, hx.2.2, smul_zero]⟩ }
  have hKm : ∀ d, (∀ v ∈ Wge hT hω 1, Wt γ (2 * (p ^ i' * (p - 1) : ℕ)) v → ⁅d, v⁆ = 0) → torusWeightProj I hT.isTorus b₁ d = 0 → torusWeightProj I hT.isTorus b₂ d = 0 → d ∈ K :=
    fun d h5 h6 h7 => ⟨h5, h6, h7⟩
  have hbot : ∀ v ∈ Wge hT hω 1, Wt γ (2 * (p ^ i' : ℕ)) v → ∃ v₁ ∈ pdWeightSpace I hT.isTorus b₁, ∃ v₂ ∈ pdWeightSpace I hT.isTorus b₂, ∃ v₀ ∈ K, v₁ + v₂ + v₀ = v := fun v hv hvw => by
    have h5 : v ∈ pdWeightSpace I hT.isTorus b₁ ⊔ pdWeightSpace I hT.isTorus b₂ ⊔ K := mem_of_wt hT hω hγ le_rfl hv hvw fun δ hδ h6 h7 => by
      by_cases h8 : cocharLatticeOf I ω hω δ = 1
      · by_cases hd1 : δ = b₁
        · rw [hd1]; exact le_sup_left.trans le_sup_left
        by_cases hd2 : δ = b₂
        · rw [hd2]; exact le_sup_right.trans le_sup_left
        have h := ((h4 δ hδ h8 h7).resolve_left hd1).resolve_left hd2
        refine le_trans (b := K) (fun d hd => hKm d (fun v hv hvw => ?_) (torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT.isTorus (Ne.symm hd1) hd)
          (torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT.isTorus (Ne.symm hd2) hd)) le_sup_right
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := htop v hv hvw
        rw [lie_add, (h d hd).1 v₁ hv₁, (h d hd).2 v₂ hv₂, add_zero]
      · refine le_trans (b := K) (fun d hd => hKm d (fun v hv _ => ?_) (torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT.isTorus (show b₁ ≠ δ from fun h => h8 (by rw [← h]; exact hb₁.1)) hd)
          (torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT.isTorus (show b₂ ≠ δ from fun h => h8 (by rw [← h]; exact hb₂.1)) hd)) le_sup_right
        exact Wge_three hT hlev (lie_mem_Wge' hT hω (n := 2) (m := 1) (mem_Wge hT (by omega) hd) hv)
    obtain ⟨x, hx, v₀, hv₀, h9⟩ := Submodule.mem_sup.1 h5
    obtain ⟨v₁, hv₁, v₂, hv₂, h10⟩ := Submodule.mem_sup.1 hx
    exact ⟨v₁, hv₁, v₂, hv₂, v₀, hv₀, by rw [h10, h9]⟩
  set e := E (p ^ i' * (p - 1)) (cocharDer k ω) with hedef
  obtain ⟨e₁, he₁, e₂, he₂, he⟩ := htop e he1 hew
  have heG : e ∈ Geq hT hω 1 := by
    rw [← he]
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem a₁ (Submodule.mem_iSup_of_mem ha₁ he₁)) (Submodule.mem_iSup_of_mem a₂ (Submodule.mem_iSup_of_mem ha₂ he₂))
  have hbr := bracket_eq_zero hT hω hγ hE hφ hφγ heG h3
  have hskew : ∀ {x v}, x ∈ Wge hT hω 1 → v ∈ Wge hT hω 1 → Wt γ (2 * (p ^ i' : ℕ)) x → Wt γ (2 * (p ^ i' : ℕ)) v → ⁅E (p ^ i' * (p - 2)) x, v⁆ = -⁅x, E (p ^ i' * (p - 2)) v⁆ := fun hx hv hxw hvw =>
    lie_ops_skew hT hω hγ hE hφ hφγ hodd hval (fun β hβ h5 h6 => by
      rcases (h1 β hβ (by omega) h6).2 with h | h <;> rw [h] at h5 <;> omega) hx hv hxw hvw
  have hwt9 : ∀ {x}, Wt γ (2 * (p ^ i' : ℕ)) x → Wt γ (2 * (p ^ i' * (p - 1) : ℕ)) (E (p ^ i' * (p - 2)) x) := fun hx => by
    have := ops_wt hE hφγ hx (p ^ i' * (p - 2))
    rwa [show 2 * ((p ^ i' : ℕ) : ℤ) + 2 * ((p ^ i' * (p - 2) : ℕ) : ℤ) = 2 * ((p ^ i' * (p - 1) : ℕ) : ℤ) by
      rw [show p - 1 = p - 2 + 1 by omega, mul_add, mul_one, Nat.cast_add]; ring] at this
  -- the vectors `y` and `w`
  set y := E (p ^ i') (cocharDer k ω) with hydef
  have hy1 : y ∈ Wge hT hω 1 := ops_t0 hred hT hω hE hφ hq
  have hyw : Wt γ (2 * (p ^ i' : ℕ)) y := by have := ops_wt hE hφγ hz (p ^ i'); rwa [zero_add] at this
  have h8 : ((p - 1 : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hy9 : E (p ^ i' * (p - 2)) y = ((p - 1 : ℕ) : k) • e := ops_y hE
  obtain ⟨w, hw1, hww, hw9, hwK⟩ := hw
  have hbrw : ⁅w, e⁆ = 0 := by
    have h5 := hskew hw1 hy1 hww hyw
    rw [hw9, zero_lie, hy9, lie_smul, eq_comm, neg_eq_zero] at h5
    exact (smul_eq_zero.1 h5).resolve_left h8
  obtain ⟨y₁, hy₁, y₂, hy₂, y₀, hy₀, hy⟩ := hbot y hy1 hyw
  obtain ⟨w₁, hw₁, w₂, hw₂, w₀, hw₀, hw⟩ := hbot w hw1 hww
  -- in coordinates
  have hsplit : ∀ d₁ ∈ pdWeightSpace I hT.isTorus b₁, ∀ d₂ ∈ pdWeightSpace I hT.isTorus b₂, ∀ d₀ ∈ K, ⁅d₁ + d₂ + d₀, e⁆ = ⁅d₁, e₁⁆ + ⁅d₂, e₂⁆ := fun d₁ hd₁ d₂ hd₂ d₀ hd₀ => by
    rw [add_lie, hd₀.1 e he1 hew, add_zero, add_lie, ← he, lie_add, lie_add, h12 d₁ hd₁ e₂ he₂, h21 d₂ hd₂ e₁ he₁, add_zero, zero_add]
  rw [← hy, hsplit y₁ hy₁ y₂ hy₂ y₀ hy₀] at hbr
  rw [← hw, hsplit w₁ hw₁ w₂ hw₂ w₀ hw₀] at hbrw
  obtain ⟨g₁, hg₁⟩ := hone₁
  obtain ⟨g₂, hg₂⟩ := hone₂
  obtain ⟨g₃, hg₃⟩ := honeθ
  have hg₁' : g₁ ∈ pdWeightSpace I hT.isTorus b₁ := hg₁ ▸ Submodule.mem_span_singleton_self g₁
  have hg₂' : g₂ ∈ pdWeightSpace I hT.isTorus b₂ := hg₂ ▸ Submodule.mem_span_singleton_self g₂
  have hg0 : g₁ ≠ 0 := fun h => hr₁.2 (by rw [hg₁, h, Submodule.span_zero_singleton])
  have hg0' : g₂ ≠ 0 := fun h => hr₂.2 (by rw [hg₂, h, Submodule.span_zero_singleton])
  obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.1 (hg₁ ▸ hy₁)
  obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.1 (hg₂ ▸ hy₂)
  obtain ⟨s₁, hs₁⟩ := Submodule.mem_span_singleton.1 (hg₁ ▸ hw₁)
  obtain ⟨s₂, hs₂⟩ := Submodule.mem_span_singleton.1 (hg₂ ▸ hw₂)
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.1 (hg₃ ▸ hθ₁ ▸ lie_mem_pdWeightSpace' (hT := hT.isTorus) hg₁' he₁)
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.1 (hg₃ ▸ hθ₂ ▸ lie_mem_pdWeightSpace' (hT := hT.isTorus) hg₂' he₂)
  -- the vectors `y` and `w` are proportional modulo `K`
  have hdep : ∃ r : k, y - r • w ∈ K := by
    have hs : ¬ (s₁ = 0 ∧ s₂ = 0) := fun ⟨h5, h6⟩ => by
      have h7 : w = w₀ := by rw [← hw, ← hs₁, ← hs₂, h5, h6, zero_smul, zero_smul, zero_add, zero_add]
      rw [h7] at hwK
      exact hwK.elim (fun h => h hw₀.2.1) fun h => h hw₀.2.2
    have hred2 : ∀ r : k, r₁ • g₁ = (r * s₁) • g₁ → r₂ • g₂ = (r * s₂) • g₂ → y - r • w ∈ K := fun r h5 h6 => by
      have h7 : y - r • w = y₀ - r • w₀ := by
        rw [← hy, ← hw, ← hr₁, ← hr₂, ← hs₁, ← hs₂, h5, h6, smul_add, smul_add, smul_smul, smul_smul]; abel
      rw [h7]; exact K.sub_mem hy₀ (K.smul_mem r hw₀)
    rw [← hr₁, ← hr₂, smul_lie, smul_lie, ← hc₁, ← hc₂, smul_smul, smul_smul, ← add_smul] at hbr
    rw [← hs₁, ← hs₂, smul_lie, smul_lie, ← hc₁, ← hc₂, smul_smul, smul_smul, ← add_smul] at hbrw
    have h0₁ : c₁ • g₃ = 0 → e₁ = 0 := fun h5 => (h11 g₁ hg₁' e₁ he₁ (hc₁ ▸ h5)).resolve_left hg0
    have h0₂ : c₂ • g₃ = 0 → e₂ = 0 := fun h5 => (h22 g₂ hg₂' e₂ he₂ (hc₂ ▸ h5)).resolve_left hg0'
    have hor : c₁ • g₃ ≠ 0 ∨ c₂ • g₃ ≠ 0 := by
      by_contra! h5
      exact hne (by rw [← he, h0₁ h5.1, h0₂ h5.2, add_zero])
    have hg3 : g₃ ≠ 0 := by rcases hor with h5 | h5 <;> exact fun h => h5 (by rw [h, smul_zero])
    have h5 := (smul_eq_zero.1 hbr).resolve_right hg3
    have h6 := (smul_eq_zero.1 hbrw).resolve_right hg3
    have h7 : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
      rcases hor with h | h
      · exact .inl fun h9 => h (by rw [h9, zero_smul])
      · exact .inr fun h9 => h (by rw [h9, zero_smul])
    -- `r₁ s₂ = r₂ s₁`
    have h9 : r₁ * s₂ = r₂ * s₁ := by
      rcases h7 with h | h
      · refine mul_left_cancel₀ h ?_; linear_combination s₂ * h5 - r₂ * h6
      · refine mul_left_cancel₀ h ?_; linear_combination r₁ * h6 - s₁ * h5
    by_cases hs1 : s₁ = 0
    · have hs2 : s₂ ≠ 0 := fun h => hs ⟨hs1, h⟩
      refine ⟨r₂ / s₂, hred2 _ ?_ (by rw [div_mul_cancel₀ _ hs2])⟩
      rw [hs1, mul_zero] at h9 ⊢
      rw [(mul_eq_zero.1 h9).resolve_right hs2]
    · refine ⟨r₁ / s₁, hred2 _ (by rw [div_mul_cancel₀ _ hs1]) ?_⟩
      congr 1; field_simp; linear_combination -h9
  -- so `e` is in the kernel of the pairing
  obtain ⟨r, hr⟩ := hdep
  set v := y - r • w with hvdef
  have hv1 : v ∈ Wge hT hω 1 := Submodule.sub_mem _ hy1 (Submodule.smul_mem _ r hw1)
  have hvw : Wt γ (2 * (p ^ i' : ℕ)) v := fun s => by rw [hvdef, map_sub, map_smul, hyw s, hww s, smul_sub, smul_comm r]
  have hv9 : E (p ^ i' * (p - 2)) v = ((p - 1 : ℕ) : k) • e := by rw [hvdef, map_sub, map_smul, hw9, smul_zero, sub_zero, hy9]
  have hker : ∀ d ∈ Wge hT hω 1, Wt γ (2 * (p ^ i' : ℕ)) d → ⁅d, e⁆ = 0 := fun d hd hdw => by
    have h5 := hskew hv1 hd hvw hdw
    rw [hr.1 _ (ops_Wge hT hω hE hφ hd _) (hwt9 hdw), neg_zero, hv9, smul_lie] at h5
    rw [← lie_skew, (smul_eq_zero.1 h5).resolve_left h8, neg_zero]
  have hk₁ := hker g₁ (mem_Wge hT hb₁.1.ge hg₁') (by have := wt_of_mem hT hγ hg₁'; rwa [hb₁.2] at this)
  have hk₂ := hker g₂ (mem_Wge hT hb₂.1.ge hg₂') (by have := wt_of_mem hT hγ hg₂'; rwa [hb₂.2] at this)
  rw [← he, lie_add, h12 g₁ hg₁' e₂ he₂, add_zero] at hk₁
  rw [← he, lie_add, h21 g₂ hg₂' e₁ he₁, zero_add] at hk₂
  exact hne (by rw [← he, (h11 g₁ hg₁' e₁ he₁ hk₁).resolve_left hg0, (h22 g₂ hg₂' e₂ he₂ hk₂).resolve_left hg0', add_zero])

end Bracket

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
