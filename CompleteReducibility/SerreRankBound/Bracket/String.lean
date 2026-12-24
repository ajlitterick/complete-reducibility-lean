/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Char.Strings
import CompleteReducibility.SerreRankBound.Char.Total

/-!
# Strings of root vectors

* `exists_total_basis`: the action of `SL₂` on the Lie algebra, in a basis of weight vectors (`exists_total` with the basis).
* `exists_string_component`: **let `U` be a set of roots, closed under all steps of value `2 q` of `ψ(x(1))`, with values `a(β) q`. If `β₀ ∈ U` has the value `m q`, no element of `U` has the value `(m - 2) q`,
  and `3 + (m mod p) ≤ p`, then the part of weight `6 q` of `ψ(x(t))` is not zero on the root vector for `β₀`.**
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct Classical

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector Dat IsLabelled LeviProjection SerreBound LinearlyReductiveExtension LevelCohomology LevelModule DiagonalCocharacter
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
open SL2Hom (ptHom)

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

/-- **The action of `SL₂` on the Lie algebra in a basis of weight vectors**, as in `exists_total`, together with the basis. -/
theorem exists_total_basis (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ)
    {ψ : A →ₐc[k] SLHopf k (Fin 2)} (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) :
    ∃ (ι : Type u) (_ : Fintype ι) (χ : ι → CharLattice k I) (b : Module.Basis ι k (PointDerivation k A)) (σ : Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)) (E : ℕ),
      (∀ x, b x ∈ pdWeightSpace I hT.isTorus (χ x)) ∧ (∀ g x, Ad (ptHom ψ g) (b x) = ∑ z, σ g (Pi.single x 1) z • b z) ∧
      Diag σ (fun x => cocharLatticeOf I γ hγI (χ x)) ∧ PolyLE E (fun t => σ (upper t)) ∧ PolyLE E (fun t => σ (lower t)) ∧
      (∀ x, χ x ≠ 0 → χ x ∈ rootSet I hT.isTorus) ∧ (∀ x y, χ x ≠ 0 → χ x = χ y → x = y) ∧ (∀ β ∈ rootSet I hT.isTorus, ∃ x, χ x = β) ∧
      (∀ g x y, σ g (Pi.single x 1) y ≠ 0 → cocharLatticeOf I c hc (χ y) = cocharLatticeOf I c hc (χ x)) ∧
      ∀ (g) (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), ptHom ψ g ∈ parSubgroup k k θ →
        ∀ x y, σ g (Pi.single x 1) y ≠ 0 → cocharLatticeOf I θ hθ (χ x) ≤ cocharLatticeOf I θ hθ (χ y) := by
  obtain ⟨ι, hι, χ, b, hb, h1, h2, h3⟩ := exists_weightBasis hred hT
  let e := b.equivFun
  let σ : Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k) :=
    { toFun := fun g => e.toLinearMap ∘ₗ mat (adAct ψ) g ∘ₗ e.symm.toLinearMap
      map_one' := LinearMap.ext fun z => by rw [map_one]; exact e.apply_symm_apply z
      map_mul' := fun g h => LinearMap.ext fun z => by
        rw [map_mul]
        exact congrArg (fun v => e (mat (adAct ψ) g v)) (e.symm_apply_apply _).symm }
  have hσ : ∀ g z, σ g z = e (mat (adAct ψ) g (e.symm z)) := fun _ _ => rfl
  have hrat : IsRational (adAct ψ) := fun f v => by
    obtain ⟨F, hF⟩ := isRational_AdRep (k := k) (A := A) f v
    exact ⟨ψ F, fun g => hF _⟩
  obtain ⟨E, hx, hy⟩ := exists_polyLE_mat hrat
  have hsingle : ∀ x, e.symm (Pi.single x 1) = b x := fun x => by
    rw [LinearEquiv.symm_apply_eq]; exact funext fun y => by rw [show e (b x) y = _ from b.equivFun_self x y, Pi.single_apply]; simp only [eq_comm]
  have hAd : ∀ g x, Ad (ptHom ψ g) (b x) = ∑ z, σ g (Pi.single x 1) z • b z := fun g x => by
    have h6 := b.sum_equivFun (Ad (ptHom ψ g) (b x))
    rw [← h6, hσ, hsingle]; rfl
  have hproj : ∀ g x y, σ g (Pi.single x 1) y ≠ 0 → torusWeightProj I hT.isTorus (χ y) (Ad (ptHom ψ g) (b x)) ≠ 0 := fun g x y hne h0 => by
    have h5 := hAd g x
    rw [h5, map_sum] at h0
    have h7 : ∑ z, (if χ z = χ y then σ g (Pi.single x 1) z else 0) • b z = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul]
      split_ifs with h8
      · rw [(mem_pdWeightSpace_iff I hT.isTorus _ _).1 (h8 ▸ hb z)]
      · rw [torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT.isTorus (fun h => h8 h.symm) (hb z), smul_zero, zero_smul]
    have h8 := Fintype.linearIndependent_iff.1 b.linearIndependent _ h7 y
    rw [ite_eq_left rfl] at h8
    exact hne h8
  refine ⟨ι, hι, χ, b, σ, E, hb, hAd, fun t z x => ?_, fun f v => ?_, fun f v => ?_, h1, h2, h3, fun g x y hne => ?_, fun g θ hθ hg x y hne => le_of_proj_ne_zero (hT := hT) hθ hg (hb x) (hproj g x y hne)⟩
  · have h5 : e.symm z = ∑ x, z x • b x := b.equivFun_symm_apply z
    have h6 : mat (adAct ψ) (tor t) (e.symm z) = ∑ x, (((t ^ cocharLatticeOf I γ hγI (χ x) : kˣ) : k) * z x) • b x := by
      change Ad (ptHom ψ (tor t)) _ = _
      rw [h5, hγ, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, Ad_cocharEval_of_mem_pdWeightSpace I hT.isTorus hγI t (hb x), smul_smul, Units.val_zpow_eq_zpow_val, mul_comm]
    rw [hσ, h6, ← b.equivFun_symm_apply fun x => ((t ^ cocharLatticeOf I γ hγI (χ x) : kˣ) : k) * z x]
    exact congrFun (e.apply_symm_apply _) x
  · exact hx (f ∘ₗ e.toLinearMap) (e.symm v)
  · exact hy (f ∘ₗ e.toLinearMap) (e.symm v)
  · by_contra hC
    obtain ⟨t, ht⟩ := exists_units_zpow_ne (k := k) hC
    have h5 : Ad (ptHom ψ g) (Ad (cocharEval (k := k) c t) (b x)) = Ad (cocharEval (k := k) c t) (Ad (ptHom ψ g) (b x)) := by
      have h6 := (mem_leviSubgroup_iff_commute c _).1 (hψ ⟨SLHopf.pt g, rfl⟩) t
      have hA : ∀ x y : WithConv (A →ₐ[k] k), ∀ w, Ad (x * y) w = Ad x (Ad y w) := fun x y w => LinearMap.congr_fun (map_mul (AdRep k A) x y) w
      rw [← hA, ← hA]
      exact congrArg (fun u => Ad u (b x)) (show ptHom ψ g * cocharEval (k := k) c t = cocharEval (k := k) c t * ptHom ψ g from h6.symm.eq)
    have h6 := congrArg (torusWeightProj I hT.isTorus (χ y)) h5
    rw [Ad_cocharEval_of_mem_pdWeightSpace I hT.isTorus hc t (hb x), map_smul, map_smul, proj_Ad I hT hc,
      Ad_cocharEval_of_mem_pdWeightSpace I hT.isTorus hc t (torusWeightProj_mem_pdWeightSpace I hT.isTorus _ _)] at h6
    exact ht (smul_left_injective k (hproj g x y hne) h6.symm)

section Relations
variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- The entries of `E³` for three equal steps are multiples of the entries of `x(1)`. -/
theorem matE_cube {ι : Type*} [Fintype ι] {σ : Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)} {w : ι → ℤ} {D : ℕ} (hd : Diag σ w) (hx : PolyLE D fun t => σ (upper t)) {i : ℕ}
    {S : Finset ι} {a : ι → ℤ} (ha : ∀ x ∈ S, w x = a x * (p ^ i : ℕ)) (h2 : ∀ x ∈ S, ∀ y, ent σ x y ≠ 0 → w x = w y + 2 * (p ^ i : ℕ) → y ∈ S) {y z : S} (hyz : a y = a z + 6)
    (h0 : ent σ y z = 0) : (matE σ S a ^ 3) y z = 0 := by
  have hq : ((p ^ i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos (Fact.out : p.Prime).pos i).ne'
  have hst : ∀ x ∈ S, ∀ y ∈ S, (a x = a y + 2 ↔ w x = w y + 2 * (p ^ i : ℕ)) := fun x hx y hy => by
    rw [ha x hx, ha y hy, ← add_mul]; exact ⟨fun h => by rw [h], fun h => mul_right_cancel₀ hq h⟩
  have hE : ∀ x y : S, matE σ S a x y = if w x = w y + 2 * (p ^ i : ℕ) then ent σ x y else 0 := fun x y => if_congr (hst x x.2 y y.2) rfl rfl
  have hsq : ∀ x : S, a x = a z + 4 → (matE σ S a * matE σ S a) x z = ((p ^ i + p ^ i).choose (p ^ i) : k) * ent σ x z := fun x hx4 => by
    rw [← sum_ent_ent hd hx (p ^ i) (p ^ i) x.1 z.1 (by rw [ha x x.2, ha z z.2, hx4]; push_cast; ring), Matrix.mul_apply]
    refine Eq.trans (Finset.sum_congr rfl fun δ _ => by rw [hE, hE]) ((Finset.sum_coe_sort S fun δ => (if w x = w δ + 2 * (p ^ i : ℕ) then ent σ x δ else 0) * (if w δ = w z + 2 * (p ^ i : ℕ) then ent σ δ z else 0)).trans
      (Finset.sum_subset (Finset.subset_univ S) fun δ _ hδ => ?_))
    split_ifs with h3
    · rw [show ent σ x δ = 0 from by by_contra h4; exact hδ (h2 x x.2 δ h4 h3), zero_mul]
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [mul_zero]
  have h3 := sum_ent_ent hd hx (p ^ i) (2 * p ^ i) y.1 z.1 (by rw [ha y y.2, ha z z.2, hyz]; push_cast; ring)
  rw [h0, mul_zero] at h3
  rw [show 3 = 2 + 1 from rfl, pow_succ', pow_two, Matrix.mul_apply, ← mul_zero ((p ^ i + p ^ i).choose (p ^ i) : k), ← h3, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun δ _ => ?_) ((Finset.sum_coe_sort S fun δ => ((p ^ i + p ^ i).choose (p ^ i) : k) * ((if w y = w δ + 2 * (p ^ i : ℕ) then ent σ y δ else 0) *
    (if w δ = w z + 2 * (2 * p ^ i : ℕ) then ent σ δ z else 0))).trans (Finset.sum_subset (Finset.subset_univ S) fun δ _ hδ => ?_))
  · rw [hE]
    split_ifs with h4 h5 h5
    · rw [hsq δ (mul_right_cancel₀ hq (by rw [← ha δ δ.2, h5, ha z z.2]; push_cast; ring))]; ring
    · exact absurd (by have h6 := (hst y y.2 δ δ.2).2 h4; rw [ha δ δ.2, ha z z.2, show a δ = a z + 4 by omega]; push_cast; ring) h5
    · rw [zero_mul, zero_mul, mul_zero]
    · rw [zero_mul, zero_mul, mul_zero]
  · split_ifs with h4
    · rw [show ent σ y δ = 0 from by by_contra h5; exact hδ (h2 y y.2 δ h5 h4), zero_mul, mul_zero]
    · rw [mul_zero, mul_zero]
    · rw [zero_mul, mul_zero]
    · rw [mul_zero, mul_zero]

/-- **The string of a root vector.** -/
theorem exists_string_component (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ)
    {ψ : A →ₐc[k] SLHopf k (Fin 2)} (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) {i : ℕ}
    {U : CharLattice k I → Prop} {a : CharLattice k I → ℤ} (hU : ∀ β, U β → β ∈ rootSet I hT.isTorus) (ha : ∀ β, U β → cocharLatticeOf I γ hγI β = a β * (p ^ i : ℕ))
    (h1 : ∀ β δ, U β → cocharLatticeOf I c hc δ = cocharLatticeOf I c hc β → (δ ≠ 0 → δ ∈ rootSet I hT.isTorus) → cocharLatticeOf I γ hγI δ = cocharLatticeOf I γ hγI β + 2 * (p ^ i : ℕ) →
      (∀ (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), ptHom ψ (upper 1) ∈ parSubgroup k k θ → cocharLatticeOf I θ hθ β ≤ cocharLatticeOf I θ hθ δ) → U δ)
    (h2 : ∀ β δ, U β → cocharLatticeOf I c hc δ = cocharLatticeOf I c hc β → (δ ≠ 0 → δ ∈ rootSet I hT.isTorus) → cocharLatticeOf I γ hγI β = cocharLatticeOf I γ hγI δ + 2 * (p ^ i : ℕ) →
      (∀ (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), ptHom ψ (upper 1) ∈ parSubgroup k k θ → cocharLatticeOf I θ hθ δ ≤ cocharLatticeOf I θ hθ β) → U δ)
    {β₀ : CharLattice k I} (hβ₀ : U β₀) (hlow : ∀ β, U β → a β ≠ a β₀ - 2) (hm : ¬ (p : ℤ) ∣ a β₀) (hm3 : 3 + a β₀ % p ≤ p) :
    ∃ x₀ ∈ pdWeightSpace I hT.isTorus β₀, ∃ δ, U δ ∧ a δ = a β₀ + 6 ∧ ∃ z ≠ 0, ∀ t, torusWeightProj I hT.isTorus δ (Ad (ptHom ψ (upper t)) x₀) = t ^ (3 * p ^ i) • z := by
  classical
  obtain ⟨ι, _, χ, b, σ, D, hb, hAd, hd, hx, hy, hroot, hinj, hsur, hlev, hpar⟩ := exists_total_basis hred hT hc hγI hγ hψ
  let S : Finset ι := Finset.univ.filter fun x => U (χ x)
  have hS : ∀ x, x ∈ S ↔ U (χ x) := fun x => by simp [S]
  have ha' : ∀ x ∈ S, cocharLatticeOf I γ hγI (χ x) = a (χ x) * (p ^ i : ℕ) := fun x hx => ha _ ((hS x).1 hx)
  have h1' : ∀ x ∈ S, ∀ y, ent σ y x ≠ 0 → cocharLatticeOf I γ hγI (χ y) = cocharLatticeOf I γ hγI (χ x) + 2 * (p ^ i : ℕ) → y ∈ S := fun x hx y h3 h4 =>
    (hS y).2 (h1 _ _ ((hS x).1 hx) (hlev _ _ _ h3) (hroot y) h4 fun θ hθ h5 => hpar _ θ hθ h5 _ _ h3)
  have h2' : ∀ x ∈ S, ∀ y, ent σ x y ≠ 0 → cocharLatticeOf I γ hγI (χ x) = cocharLatticeOf I γ hγI (χ y) + 2 * (p ^ i : ℕ) → y ∈ S := fun x hx y h3 h4 =>
    (hS y).2 (h2 _ _ ((hS x).1 hx) (hlev _ _ _ h3).symm (hroot y) h4 fun θ hθ h5 => hpar _ θ hθ h5 _ _ h3)
  obtain ⟨x₀, rfl⟩ := hsur β₀ (hU _ hβ₀)
  let s₀ : S := ⟨x₀, (hS x₀).2 hβ₀⟩
  have hF : Matrix.mulVec (matF σ S fun x => a (χ x)) (Pi.single s₀ 1) = 0 := funext fun y => by
    rw [Matrix.mulVec_single_one]
    by_contra h3
    exact hlow _ ((hS y).1 y.2) (by have := matF_ne (show matF σ S (fun x => a (χ x)) y s₀ ≠ 0 from h3); change a (χ x₀) = _ at this; omega)
  obtain ⟨h3, h4⟩ := string_ne_zero (p := p) (E := matE σ S fun x => a (χ x)) (F := matF σ S fun x => a (χ x)) (a := fun x : S => a (χ x)) (fun x y h => matE_ne h)
    (fun x y => by rw [mat_comm hd hx hy ha' h1' h2' x y]) (m := a (χ x₀)) (v := Pi.single s₀ 1) (fun h => one_ne_zero (α := k) (by have := congrFun h s₀; rwa [Pi.single_eq_same] at this))
    (fun x hx => by
      by_cases h : x = s₀
      · rw [h]
      · exact absurd (Pi.single_eq_of_ne h _) hx) hF hm 3 (by exact_mod_cast hm3)
  obtain ⟨y, hy0⟩ := Function.ne_iff.1 h3
  have hy6 : a (χ y) = a (χ x₀) + 6 := by have := h4 y hy0; push_cast at this; omega
  rw [Matrix.mulVec_single_one] at hy0
  have hent : ent σ y.1 x₀ ≠ 0 := fun h0 => hy0 (matE_cube (p := p) hd hx ha' h2' (y := y) (z := s₀) hy6 h0)
  have hyU := (hS y).1 y.2
  have hy1 : χ y ≠ 0 := (hU _ hyU).1
  refine ⟨b x₀, hb x₀, χ y, hyU, hy6, ent σ y.1 x₀ • b y, smul_ne_zero hent (b.ne_zero _), fun t => ?_⟩
  rw [hAd, map_sum, Finset.sum_eq_single y.1 (fun z _ hz => ?_) (by simp), map_smul, (mem_pdWeightSpace_iff I hT.isTorus _ _).1 (hb y),
    (upper_entry hd hx y.1 x₀).1 (3 * p ^ i) (by rw [ha _ hyU, ha _ hβ₀, hy6]; push_cast; ring) t, smul_smul, mul_comm]
  rw [map_smul, torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT.isTorus (fun h => hz (hinj _ _ hy1 h).symm) (hb z), smul_zero]

end Relations

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
