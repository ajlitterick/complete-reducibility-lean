/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Bracket.Conj
import CompleteReducibility.SerreRankBound.Bracket.Ops

/-!
# The bracket argument

Let `P = L Q = P_ω` be a parabolic subgroup of the connected reductive group `H` with `⟨α, ω⟩ ≤ 2` for all roots `α`, let `t₀ = dω(1)`, and let `φ : SL₂ → P` map the diagonal torus into
the maximal torus `T` by the cocharacter `γ`. Then `Ad(φ(x(t))) = ∑ tᵐ E m` for operators `E m` on the Lie algebra. Let `q = pⁱ` and suppose that `e = E ((p - 1) q) t₀` is not zero.

* `bracket_eq_zero`: **the vector `y = E q t₀` satisfies `⁅y, e⁆ = 0`**, if `e` has level `1` and no root of positive level has the value `2 (p - 1) q + 2 m` at `γ` except for multiples `m = j q`,
  `0 < j < p`. For then `E m e = 0` for all `m > 0`, since `E (j q) E ((p - 1) q)` is the multiple `binom(p - 1 + j, j) = 0` of `E ((p - 1 + j) q)`. So `e` is fixed by all `φ(x(t))`, and
  the image of `⁅t₀, e⁆ = e` under `Ad(φ(x(t)))` is `⁅Ad(φ(x(t))) t₀, e⁆`.
* `false_of_top`: **a contradiction, if the weights `2 q` and `2 (p - 1) q` of `γ` on the first level belong to one root each, and the sum of these two roots is a root.**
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

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  {ω γ : Cocharacter k (Spec[k] A)} (hω : CocharFactorsThrough I ω) (hγ : CocharFactorsThrough I γ)

/-- The weight space of weight `w` for the cocharacter `γ`. -/
def Wt (γ : Cocharacter k (Spec[k] A)) (w : ℤ) (x : PointDerivation k A) : Prop := ∀ r : kˣ, Ad (cocharEval (k := k) γ r) x = ((r ^ w : kˣ) : k) • x

/-- An element of `Wge n` of weight `w` is contained in every submodule which contains the root spaces of level at least `n` and weight `w`. -/
theorem mem_of_wt {n w : ℤ} (hn : 1 ≤ n) {x : PointDerivation k A} (hx : x ∈ Wge hT hω n) (hw : Wt γ w x) {K : Submodule k (PointDerivation k A)}
    (hK : ∀ δ ∈ rootSet I hT.isTorus, n ≤ cocharLatticeOf I ω hω δ → cocharLatticeOf I γ hγ δ = w → pdWeightSpace I hT.isTorus δ ≤ K) : x ∈ K := by
  have h1 : x ∈ ⨆ δ, ⨆ (_ : n ≤ cocharLatticeOf I ω hω δ ∧ cocharLatticeOf I γ hγ δ = w), pdWeightSpace I hT.isTorus δ := by
    rw [mem_iSup_pdWeightSpace_iff]
    intro α hα
    by_contra hne
    refine hα ⟨?_, ?_⟩
    · rw [Wge, mem_iSup_pdWeightSpace_iff] at hx
      by_contra h; exact hne (hx α h)
    · by_contra h
      obtain ⟨r, hr⟩ := exists_units_zpow_ne (k := k) h
      have h3 := congrArg (torusWeightProj I hT.isTorus α) (hw r)
      rw [proj_Ad I hT hγ, Ad_cocharEval_of_mem_pdWeightSpace I hT.isTorus hγ r (torusWeightProj_mem_pdWeightSpace I hT.isTorus α x), map_smul, Units.val_zpow_eq_zpow_val] at h3
      exact hr (smul_left_injective k hne h3)
  refine (iSup₂_le fun δ hδ y hy => ?_ : _ ≤ K) h1
  by_cases h0 : y = 0
  · rw [h0]; exact K.zero_mem
  exact hK δ ⟨by rintro rfl; rw [map_zero] at hδ; omega, (Submodule.ne_bot_iff _).2 ⟨y, hy, h0⟩⟩ hδ.1 hδ.2 hy

theorem wt_of_mem {δ : CharLattice k I} {x : PointDerivation k A} (hx : x ∈ pdWeightSpace I hT.isTorus δ) : Wt γ (cocharLatticeOf I γ hγ δ) x := fun r => by
  rw [Ad_cocharEval_of_mem_pdWeightSpace I hT.isTorus hγ r hx, Units.val_zpow_eq_zpow_val]

/-- The bracket raises the level. -/
theorem lie_mem_Wge {n : ℤ} {δ : CharLattice k I} {x e : PointDerivation k A} (hx : x ∈ Wge hT hω n) (he : e ∈ pdWeightSpace I hT.isTorus δ) :
    ⁅x, e⁆ ∈ Wge hT hω (n + cocharLatticeOf I ω hω δ) := by
  have h1 : Wge hT hω n ≤ (Wge hT hω (n + cocharLatticeOf I ω hω δ)).comap (LinearMap.flip (LieModule.toEnd k (PointDerivation k A) (PointDerivation k A)).toLinearMap e) :=
    iSup₂_le fun μ hμ y hy => mem_Wge hT (by rw [map_add]; omega) (lie_mem_pdWeightSpace' (hT := hT.isTorus) hy he)
  exact h1 hx

theorem lie_mem_Wge' {n m : ℤ} {x e : PointDerivation k A} (hx : x ∈ Wge hT hω n) (he : e ∈ Wge hT hω m) : ⁅x, e⁆ ∈ Wge hT hω (n + m) := by
  have h1 : Wge hT hω m ≤ (Wge hT hω (n + m)).comap (LieModule.toEnd k (PointDerivation k A) (PointDerivation k A) x) :=
    iSup₂_le fun μ hμ y hy => Wge_mono hT (by omega) (lie_mem_Wge hT hω hx hy)
  exact h1 he

theorem lie_t0 {n : ℤ} {e : PointDerivation k A} (he : e ∈ Geq hT hω n) : ⁅cocharDer k ω, e⁆ = ((n : ℤ) : k) • e := by
  have h1 : Geq hT hω n ≤ LinearMap.ker (LieModule.toEnd k (PointDerivation k A) (PointDerivation k A) (cocharDer k ω) - ((n : ℤ) : k) • LinearMap.id) :=
    iSup₂_le fun μ hμ y hy => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      change ⁅cocharDer k ω, y⁆ = ((n : ℤ) : k) • y
      rw [lie_cocharDer_of_mem_pdWeightSpace I hT.isTorus hω hy, hμ]
  have h2 := h1 he
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h2
  exact h2

variable {p : ℕ} [Fact p.Prime] [CharP k p]

section Operators
variable {φ : A →ₐc[k] SLHopf k (Fin 2)} {E : ℕ → Module.End k (PointDerivation k A)} (hE : IsOps (fun t => mat (adAct φ) (upper t)) E)

include hE

theorem ops_Wge (hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k ω) {n : ℤ} {x : PointDerivation k A} (hx : x ∈ Wge hT hω n) (m : ℕ) : E m x ∈ Wge hT hω n :=
  hE.mem (fun _ => Ad_mem_Wge hT hω (hφ _) hx) m

include hred in
theorem ops_t0 (hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k ω) {m : ℕ} (hm : 0 < m) : E m (cocharDer k ω) ∈ Wge hT hω 1 :=
  hE.mem_of_sub (fun _ => Ad_t0_sub_mem hred hT hω (hφ _)) hm

theorem ops_wt (hφγ : ∀ s, ptHom φ (tor s) = cocharEval (k := k) γ s) {w : ℤ} {x : PointDerivation k A} (hx : Wt γ w x) (m : ℕ) : Wt γ (w + 2 * m) (E m x) := fun r => by
  have h1 := hE.weight (v := x) (w := w) (fun r => (congrArg (fun u => Ad u x) (hφγ r)).trans (hx r)) m r
  exact (congrArg (fun u => Ad u (E m x)) (hφγ r)).symm.trans h1

theorem ops_lie {e : PointDerivation k A} (he : ∀ m, 0 < m → E m e = 0) (x : PointDerivation k A) (m : ℕ) : E m ⁅x, e⁆ = ⁅E m x, e⁆ := by
  have h1 := hE.intertwine hE (LinearMap.flip (LieModule.toEnd k (PointDerivation k A) (PointDerivation k A)).toLinearMap e) (v := x) (v' := ⁅x, e⁆) (fun t => by
    change ⁅Ad (ptHom φ (upper t)) x, e⁆ = Ad (ptHom φ (upper t)) ⁅x, e⁆
    rw [PointDerivation.Ad_lie, show Ad (ptHom φ (upper t)) e = e from hE.fixed_upper he t]) m
  exact h1.symm

/-- **The bracket of `E q t₀` and `E ((p - 1) q) t₀` is zero.** -/
theorem bracket_eq_zero (hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k ω) (hφγ : ∀ s, ptHom φ (tor s) = cocharEval (k := k) γ s) {i : ℕ}
    (he : E (p ^ i * (p - 1)) (cocharDer k ω) ∈ Geq hT hω 1)
    (h3 : ∀ β ∈ rootSet I hT.isTorus, 1 ≤ cocharLatticeOf I ω hω β → ∀ m : ℕ, 0 < m → cocharLatticeOf I γ hγ β = 2 * (p ^ i * (p - 1) : ℕ) + 2 * m → ∃ j, 0 < j ∧ j < p ∧ m = p ^ i * j) :
    ⁅E (p ^ i) (cocharDer k ω), E (p ^ i * (p - 1)) (cocharDer k ω)⁆ = 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hq : 0 < p ^ i := pow_pos (by omega) i
  set e := E (p ^ i * (p - 1)) (cocharDer k ω) with hedef
  have hz : Wt γ 0 (cocharDer k ω) := fun r => by
    have := wt_of_mem hT hγ (t0_mem hT hω) r; rwa [map_zero] at this
  have hew : Wt γ (2 * (p ^ i * (p - 1) : ℕ)) e := by have := ops_wt hE hφγ hz (p ^ i * (p - 1)); rwa [zero_add] at this
  have hfix : ∀ m, 0 < m → E m e = 0 := fun m hm => by
    by_cases h : ∃ j, 0 < j ∧ j < p ∧ m = p ^ i * j
    · obtain ⟨j, hj0, hj, rfl⟩ := h
      rw [hedef, hE.comp_upper, ← mul_add, cast_choose_pow]
      have h4 : (j + (p - 1)).choose (p - 1) ≡ 0 [MOD p] := by
        have h5 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := j + (p - 1)) (k := p - 1) (p := p)
        have h6 : (j + (p - 1)) % p = j - 1 := by rw [show j + (p - 1) = (j - 1) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h6, Nat.mod_eq_of_lt (show p - 1 < p by omega), Nat.choose_eq_zero_of_lt (show j - 1 < p - 1 by omega), zero_mul] at h5
        exact h5
      rw [(CharP.natCast_eq_natCast k p).2 h4, Nat.cast_zero, zero_smul]
    · have h4 := ops_wt hE hφγ hew m
      have h5 := ops_Wge hT hω hE hφ (Geq_le hT 1 he) m
      refine (Submodule.mem_bot k).1 (mem_of_wt hT hω hγ le_rfl h5 h4 fun δ hδ h6 h7 => ?_)
      exact absurd (h3 δ hδ h6 m hm h7) h
  have h4 := ops_lie hE hfix (cocharDer k ω) (p ^ i)
  rw [lie_t0 hT hω he, map_smul, hfix _ hq, smul_zero] at h4
  exact h4.symm

/-- `e` is a multiple of `E ((p - 2) q) y`. -/
theorem ops_y {i : ℕ} : E (p ^ i * (p - 2)) (E (p ^ i) (cocharDer k ω)) = ((p - 1 : ℕ) : k) • E (p ^ i * (p - 1)) (cocharDer k ω) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 := hE.comp_upper (p ^ i * (p - 2)) (p ^ i * 1) (cocharDer k ω)
  rw [← mul_add, cast_choose_pow, show p - 2 + 1 = p - 1 by omega, Nat.choose_one_right, mul_one] at h1
  exact h1

include hred in
/-- **The contradiction in the case of simple weights.** -/
theorem false_of_top (hlev : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I ω hω α ≤ 2) (hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k ω)
    (hφγ : ∀ s, ptHom φ (tor s) = cocharEval (k := k) γ s) {i i' : ℕ} {βt β₁ : CharLattice k I} (hCt : cocharLatticeOf I ω hω βt = 1)
    (h1 : ∀ β ∈ rootSet I hT.isTorus, 1 ≤ cocharLatticeOf I ω hω β → cocharLatticeOf I γ hγ β = 2 * (p ^ i' * (p - 1) : ℕ) → i' = i ∧ β = βt)
    (h3 : ∀ β ∈ rootSet I hT.isTorus, 1 ≤ cocharLatticeOf I ω hω β → ∀ m : ℕ, 0 < m → cocharLatticeOf I γ hγ β = 2 * (p ^ i * (p - 1) : ℕ) + 2 * m → ∃ j, 0 < j ∧ j < p ∧ m = p ^ i * j)
    (h4 : ∀ β ∈ rootSet I hT.isTorus, cocharLatticeOf I ω hω β = 1 → cocharLatticeOf I γ hγ β = 2 * (p ^ i : ℕ) → β = β₁)
    (h5 : ∀ d ∈ pdWeightSpace I hT.isTorus β₁, ∀ e ∈ pdWeightSpace I hT.isTorus βt, e ≠ 0 → ⁅d, e⁆ = 0 → d = 0) (hne : E (p ^ i' * (p - 1)) (cocharDer k ω) ≠ 0) : False := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hz : Wt γ 0 (cocharDer k ω) := fun r => by
    have := wt_of_mem hT hγ (t0_mem hT hω) r; rwa [map_zero] at this
  have hq : 0 < p ^ i' := pow_pos (by omega) i'
  -- the vector `e`
  have he1 := ops_t0 hred hT hω hE hφ (m := p ^ i' * (p - 1)) (Nat.mul_pos hq (by omega))
  have hew : Wt γ (2 * (p ^ i' * (p - 1) : ℕ)) (E (p ^ i' * (p - 1)) (cocharDer k ω)) := by have := ops_wt hE hφγ hz (p ^ i' * (p - 1)); rwa [zero_add] at this
  obtain rfl : i' = i := by
    by_contra hii
    exact hne ((Submodule.mem_bot k).1 (mem_of_wt hT hω hγ le_rfl he1 hew fun δ hδ h6 h7 => absurd (h1 δ hδ h6 h7).1 hii))
  set e := E (p ^ i' * (p - 1)) (cocharDer k ω) with hedef
  have he : e ∈ pdWeightSpace I hT.isTorus βt := mem_of_wt hT hω hγ le_rfl he1 hew fun δ hδ h6 h7 => by rw [(h1 δ hδ h6 h7).2]
  have heG : e ∈ Geq hT hω 1 := Submodule.mem_iSup_of_mem βt (Submodule.mem_iSup_of_mem hCt he)
  have hbr := bracket_eq_zero hT hω hγ hE hφ hφγ heG h3
  -- the vector `y`
  set y := E (p ^ i') (cocharDer k ω) with hydef
  have hy1 : y ∈ Wge hT hω 1 := ops_t0 hred hT hω hE hφ hq
  have hyw : Wt γ (2 * (p ^ i' : ℕ)) y := by have := ops_wt hE hφγ hz (p ^ i'); rwa [zero_add] at this
  have hy2 : y ∈ pdWeightSpace I hT.isTorus β₁ ⊔ Wge hT hω 2 := mem_of_wt hT hω hγ le_rfl hy1 hyw fun δ hδ h6 h7 => by
    by_cases h8 : cocharLatticeOf I ω hω δ = 1
    · rw [h4 δ hδ h8 h7]; exact le_sup_left
    · exact fun x hx => Submodule.mem_sup_right (mem_Wge hT (by omega) hx)
  obtain ⟨d, hd, y₂, hy₂, hyd⟩ := Submodule.mem_sup.1 hy2
  have h6 : ⁅y₂, e⁆ = 0 := Wge_three hT hlev (Wge_mono hT (by rw [hCt]; norm_num) (lie_mem_Wge hT hω hy₂ he))
  rw [← hyd, add_lie, h6, add_zero] at hbr
  have hd0 := h5 d hd e he hne hbr
  rw [hd0, zero_add] at hyd
  -- so `e` has level `2`
  have h7 := ops_Wge hT hω hE hφ hy₂ (p ^ i' * (p - 2))
  rw [hyd, hydef, ops_y hE] at h7
  have h8 : ((p - 1 : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  exact hne (eq_zero_of_mem hT heG ((Submodule.smul_mem_iff _ h8).1 h7))

end Operators

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
