/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Rational Representations, Weight Spaces, and Jordan–Chevalley Decomposition

This file contains:

1. **Right comodules (`Comodule R A V`)** as rational representations of `Spec A`:
   * The induced action of the `R`-points `G(R)` on `V` (`Comodule.toEndHom`, `Comodule.toAutHom`).
   * Subcomodules (`Subcomodule`) and the notion of complete reducibility of a comodule
     (`Comodule.IsCompletelyReducible`).
   * For diagonalisable groups `D_R(M) = Spec R[M]` over any commutative ring `R`: the weight-space
     decomposition of a comodule (`weightSpace_isInternal`).
   * For `D_K(M)` over any field `K`: every comodule is completely reducible
     (`diag_isCompletelyReducible`), deduced from the weight-space decomposition.
2. **Multiplicative Jordan–Chevalley decomposition** (`exists_mul_jordan_chevalley`,
   `mul_jordan_chevalley_unique`) for automorphisms of a finite-dimensional vector space over a
   perfect field `K`, derived from Mathlib's additive decomposition
   `Module.End.exists_isNilpotent_isSemisimple`. This is the statement for `GL(V)`; no Jordan
   decomposition in a general algebraic group is proved.
3. **Complete reducibility of an abstract group acting linearly** (`IsLinearlyCompletelyReducible`,
   `GL.IsLinearlyCompletelyReducible`): every invariant subspace has an invariant complement. This is
   a definition, used in `GCR.lean` to compare with Serre's `G`-complete reducibility for `G = GL_n`.
-/

open scoped TensorProduct DirectSum

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Right Comodules (Rational Representations of Affine Group Schemes) -/

section Comodules

/-- A rational representation of the affine group scheme `Spec A` over `Spec R` is a right
`A`-comodule structure on an `R`-module `V`, consisting of an `R`-linear coaction
`coact : V →ₗ[R] V ⊗[R] A` satisfying coassociativity and the counit axiom. -/
structure Comodule (R A V : Type*) [CommRing R] [CommRing A] [HopfAlgebra R A]
    [AddCommGroup V] [Module R V] where
  /-- The coaction map `ρ : V →ₗ[R] V ⊗[R] A`. -/
  coact : V →ₗ[R] V ⊗[R] A
  /-- Coassociativity: `(ρ ⊗ id) ∘ ρ = (id ⊗ Δ) ∘ ρ` up to the tensor associator. -/
  coassoc :
    (TensorProduct.assoc R V A A).toLinearMap ∘ₗ coact.rTensor A ∘ₗ coact =
      (Coalgebra.comul (R := R) (A := A)).lTensor V ∘ₗ coact
  /-- Counit axiom: `(id ⊗ ε) ∘ ρ = id` up to `V ⊗ R ≃ V`. -/
  counit :
    (TensorProduct.rid R V).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := A)).lTensor V ∘ₗ coact =
      LinearMap.id

namespace Comodule

variable {R A V : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
  [AddCommGroup V] [Module R V]

/-- Given an `R`-point `g : A →ₐ[R] R` of `Spec A`, the induced `R`-linear endomorphism of `V`
obtained by evaluating the coaction at `g`. -/
noncomputable def evalEnd (ρ : Comodule R A V) (g : A →ₐ[R] R) : Module.End R V :=
  (TensorProduct.rid R V).toLinearMap ∘ₗ g.toLinearMap.lTensor V ∘ₗ ρ.coact

lemma evalEnd_one (ρ : Comodule R A V) :
    ρ.evalEnd (Bialgebra.counitAlgHom R A) = 1 := by
  ext v
  change ((TensorProduct.rid R V).toLinearMap ∘ₗ
    (Coalgebra.counit (R := R) (A := A)).lTensor V ∘ₗ ρ.coact) v = v
  rw [ρ.counit]
  rfl

private lemma evalEnd_mul_aux (ρ : Comodule R A V) (g₁ g₂ : A →ₐ[R] R) :
    ρ.evalEnd (WithConv.ofConv (WithConv.toConv g₁ * WithConv.toConv g₂)) =
      ρ.evalEnd g₁ ∘ₗ ρ.evalEnd g₂ := by
  ext v
  have hco := LinearMap.congr_fun ρ.coassoc v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hco
  -- Apply `rid ∘ₗ (rid ∘ₗ g₁) ⊗ g₂` (evaluated via `lmul' ∘ (g₁ ⊗ g₂)`) to both sides of `hco`
  let F : V ⊗[R] (A ⊗[R] A) →ₗ[R] V :=
    (TensorProduct.rid R V).toLinearMap ∘ₗ
      ((Algebra.TensorProduct.lmul' R).toLinearMap ∘ₗ
        TensorProduct.map g₁.toLinearMap g₂.toLinearMap).lTensor V
  have hF := congrArg F hco
  have hR : F ((Coalgebra.comul (R := R) (A := A)).lTensor V (ρ.coact v)) =
      ρ.evalEnd (WithConv.ofConv (WithConv.toConv g₁ * WithConv.toConv g₂)) v := by
    dsimp [F, evalEnd]
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    rfl
  have hL : F ((TensorProduct.assoc R V A A) ((ρ.coact.rTensor A) (ρ.coact v))) =
      (ρ.evalEnd g₁ ∘ₗ ρ.evalEnd g₂) v := by
    have hcomp2 : F ∘ₗ (TensorProduct.assoc R V A A).toLinearMap ∘ₗ ρ.coact.rTensor A =
        ρ.evalEnd g₁ ∘ₗ (TensorProduct.rid R V).toLinearMap ∘ₗ g₂.toLinearMap.lTensor V := by
      apply TensorProduct.ext'
      intro w a₂
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, evalEnd]
      generalize ρ.coact w = z
      induction z using TensorProduct.inductionOn with
      | tmul u a₁ =>
        simp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
          LinearMap.lTensor_tmul, TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
          TensorProduct.rid_tmul, AlgHom.toLinearMap_apply, mul_smul]
        exact smul_comm _ _ _
      | add x y hx hy =>
        rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, smul_add, hx, hy]
    exact LinearMap.congr_fun hcomp2 (ρ.coact v)
  exact hR.symm.trans (hF.symm.trans hL)

/-- The monoid homomorphism `G(R) →* End_R(V)` induced by a right `A`-comodule structure on `V`. -/
noncomputable def toEndHom (ρ : Comodule R A V) :
    WithConv (A →ₐ[R] R) →* Module.End R V where
  toFun g := ρ.evalEnd g.ofConv
  map_one' := ρ.evalEnd_one
  map_mul' g₁ g₂ := by
    simpa [Module.End.mul_eq_comp] using ρ.evalEnd_mul_aux g₁.ofConv g₂.ofConv

/-- The group homomorphism `G(R) →* Aut_R(V)` induced by a right `A`-comodule structure on `V`. -/
noncomputable def toAutHom (ρ : Comodule R A V) :
    WithConv (A →ₐ[R] R) →* (V ≃ₗ[R] V) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv R V).toMonoidHom.comp
    (MonoidHom.toHomUnits ρ.toEndHom)

/-- A subcomodule of a right `A`-comodule `(V, ρ)` is an `R`-submodule `W ≤ V` stabilised by the
coaction: `ρ(W) ⊆ im(W ⊗ A → V ⊗ A)`. -/
structure Subcomodule (ρ : Comodule R A V) where
  /-- The underlying `R`-submodule of `V`. -/
  toSubmodule : Submodule R V
  /-- Coaction stability: `ρ(w)` lies in the image of `W ⊗[R] A` inside `V ⊗[R] A`. -/
  coact_mem : ∀ w ∈ toSubmodule, ρ.coact w ∈ LinearMap.range (toSubmodule.subtype.rTensor A)

/-- A rational representation `(V, ρ)` is completely reducible if every subcomodule has a
complementary subcomodule. -/
def IsCompletelyReducible (ρ : Comodule R A V) : Prop :=
  ∀ W : Subcomodule ρ, ∃ W' : Subcomodule ρ, IsCompl W.toSubmodule W'.toSubmodule

end Comodule

end Comodules

/-! ### Weight-Space Decomposition and Complete Reducibility for Diagonalisable Groups -/

section DiagComodules

variable {R M V : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup V] [Module R V]

/-- The `m`-th coefficient linear functional `R[M] →ₗ[R] R`. -/
noncomputable def coeffLM (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] (m : M) :
    AddMonoidAlgebra R M →ₗ[R] R where
  toFun f := f.coeff m
  map_add' f g := DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f g) m
  map_smul' r f := DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul r f) m

lemma coeffLM_single [DecidableEq M] (m m' : M) (r : R) :
    coeffLM R m (AddMonoidAlgebra.single m' r) = if m' = m then r else 0 := by
  change (AddMonoidAlgebra.single m' r).coeff m = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

lemma coeffLM_single_same (m : M) (r : R) :
    coeffLM R m (AddMonoidAlgebra.single m r) = r := by
  classical
  simp [coeffLM_single]

lemma coeffLM_single_of_ne {m m' : M} (hne : m' ≠ m) (r : R) :
    coeffLM R m (AddMonoidAlgebra.single m' r) = 0 := by
  classical
  simp [coeffLM_single, hne]

/-- For a right `R[M]`-comodule `ρ : V →ₗ[R] V ⊗[R] R[M]`, the `m`-th weight projection
`π_m : V →ₗ[R] V` extracts the `m`-th coefficient from the coaction. -/
noncomputable def weightProj (ρ : Comodule R (AddMonoidAlgebra R M) V) (m : M) : V →ₗ[R] V :=
  (TensorProduct.rid R V).toLinearMap ∘ₗ (coeffLM R m).lTensor V ∘ₗ ρ.coact

/-- The `m`-th weight space of a right `R[M]`-comodule `(V, ρ)`:
`V_m = {v ∈ V | ρ(v) = v ⊗ [m]}`. -/
def weightSpace (ρ : Comodule R (AddMonoidAlgebra R M) V) (m : M) : Submodule R V where
  carrier := {v : V | ρ.coact v = v ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    show ρ.coact (x + y) = (x + y) ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R)
    rw [map_add, hx, hy, TensorProduct.add_tmul]
  smul_mem' r x hx := by
    show ρ.coact (r • x) = (r • x) ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R)
    rw [map_smul, hx, TensorProduct.smul_tmul']

lemma mem_weightSpace_iff (ρ : Comodule R (AddMonoidAlgebra R M) V) (m : M) (v : V) :
    v ∈ weightSpace ρ m ↔ ρ.coact v = v ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R) :=
  Iff.rfl

/-- Every element of `V ⊗[R] R[M]` is a finite sum of `v_m ⊗ [m]` with `v_m = (id ⊗ coeff_m)(z)`. -/
private lemma tensor_eq_finsupp_sum (z : V ⊗[R] AddMonoidAlgebra R M) :
    ∃ s : Finset M,
      z = ∑ m ∈ s, ((TensorProduct.rid R V).toLinearMap ((coeffLM R m).lTensor V z)) ⊗ₜ[R]
        AddMonoidAlgebra.single m (1 : R) := by
  classical
  have hadd : ∀ {x y : V ⊗[R] AddMonoidAlgebra R M},
      (∃ sx : Finset M, x = ∑ m ∈ sx,
        ((TensorProduct.rid R V).toLinearMap ((coeffLM R m).lTensor V x)) ⊗ₜ[R]
          AddMonoidAlgebra.single m (1 : R)) →
      (∃ sy : Finset M, y = ∑ m ∈ sy,
        ((TensorProduct.rid R V).toLinearMap ((coeffLM R m).lTensor V y)) ⊗ₜ[R]
          AddMonoidAlgebra.single m (1 : R)) →
      ∃ s : Finset M, x + y = ∑ m ∈ s,
        ((TensorProduct.rid R V).toLinearMap ((coeffLM R m).lTensor V (x + y))) ⊗ₜ[R]
          AddMonoidAlgebra.single m (1 : R) := by
    intro x y ⟨sx, hxs⟩ ⟨sy, hys⟩
    refine ⟨sx ∪ sy, ?_⟩
    have hx' : x = ∑ m ∈ sx ∪ sy,
        ((TensorProduct.rid R V).toLinearMap ((coeffLM R m).lTensor V x)) ⊗ₜ[R]
          AddMonoidAlgebra.single m (1 : R) := by
      conv_lhs => rw [hxs]
      refine Finset.sum_subset Finset.subset_union_left fun m _ hmx => ?_
      have hzero : ((TensorProduct.rid R V).toLinearMap ((coeffLM R m).lTensor V x)) = 0 := by
        rw [hxs, map_sum, map_sum]
        refine Finset.sum_eq_zero fun m' hm' => ?_
        have hne : m' ≠ m := fun h => hmx (h ▸ hm')
        simp [coeffLM_single_of_ne hne]
      rw [hzero, TensorProduct.zero_tmul]
    have hy' : y = ∑ m ∈ sx ∪ sy,
        ((TensorProduct.rid R V).toLinearMap ((coeffLM R m).lTensor V y)) ⊗ₜ[R]
          AddMonoidAlgebra.single m (1 : R) := by
      conv_lhs => rw [hys]
      refine Finset.sum_subset Finset.subset_union_right fun m _ hmy => ?_
      have hzero : ((TensorProduct.rid R V).toLinearMap ((coeffLM R m).lTensor V y)) = 0 := by
        rw [hys, map_sum, map_sum]
        refine Finset.sum_eq_zero fun m' hm' => ?_
        have hne : m' ≠ m := fun h => hmy (h ▸ hm')
        simp [coeffLM_single_of_ne hne]
      rw [hzero, TensorProduct.zero_tmul]
    conv_lhs => rw [hx', hy']
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_add, map_add, TensorProduct.add_tmul]
  induction z using TensorProduct.inductionOn with
  | tmul v f =>
    induction f using AddMonoidAlgebra.induction_linear with
    | zero =>
      refine ⟨∅, ?_⟩
      simp
    | add f₁ f₂ h₁ h₂ =>
      rw [TensorProduct.tmul_add]
      exact hadd h₁ h₂
    | single m r =>
      refine ⟨{m}, ?_⟩
      simp only [Finset.sum_singleton, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
        coeffLM_single_same, TensorProduct.rid_tmul]
      rw [TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  | add x y hx hy =>
    exact hadd hx hy

/-- For every `v : V`, there is a finite set `s : Finset M` such that
`ρ(v) = ∑ m ∈ s, weightProj ρ m v ⊗ₜ [m]`. -/
lemma coact_eq_sum_weightProj (ρ : Comodule R (AddMonoidAlgebra R M) V) (v : V) :
    ∃ s : Finset M,
      ρ.coact v = ∑ m ∈ s, weightProj ρ m v ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R) :=
  tensor_eq_finsupp_sum (ρ.coact v)

/-- For every `v : V`, `weightProj ρ m v = 0` for all but finitely many `m : M`. -/
lemma weightProj_finite_support (ρ : Comodule R (AddMonoidAlgebra R M) V) (v : V) :
    {m : M | weightProj ρ m v ≠ 0}.Finite := by
  classical
  obtain ⟨s, hs⟩ := coact_eq_sum_weightProj ρ v
  refine s.finite_toSet.subset fun m hm => ?_
  by_contra hms
  apply hm
  change (TensorProduct.rid R V).toLinearMap ((coeffLM R m).lTensor V (ρ.coact v)) = 0
  rw [hs, map_sum, map_sum]
  refine Finset.sum_eq_zero fun m' hm' => ?_
  have hne : m' ≠ m := fun h => hms (h ▸ hm')
  simp [coeffLM_single_of_ne hne]

/-- The image of `weightProj ρ m` lies in the `m`-th weight space `weightSpace ρ m`:
`ρ (weightProj ρ m v) = weightProj ρ m v ⊗ₜ [m]`. -/
lemma coact_weightProj (ρ : Comodule R (AddMonoidAlgebra R M) V) (m : M) (v : V) :
    ρ.coact (weightProj ρ m v) = weightProj ρ m v ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R) := by
  classical
  have hco := LinearMap.congr_fun ρ.coassoc v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hco
  -- Apply `id_V ⊗ id_{R[M]} ⊗ coeff_m` to both sides of `hco`
  let G : V ⊗[R] (AddMonoidAlgebra R M ⊗[R] AddMonoidAlgebra R M) →ₗ[R]
      V ⊗[R] AddMonoidAlgebra R M :=
    ((TensorProduct.rid R (AddMonoidAlgebra R M)).toLinearMap ∘ₗ
      (coeffLM R m).lTensor (AddMonoidAlgebra R M)).lTensor V
  have hG := congrArg G hco
  -- Compute LHS: `G (assoc ((ρ ⊗ id) (ρ v))) = ρ (weightProj ρ m v)`
  have hL : G ((TensorProduct.assoc R V _ _) ((ρ.coact.rTensor _) (ρ.coact v))) =
      ρ.coact (weightProj ρ m v) := by
    have hcomp : G ∘ₗ (TensorProduct.assoc R V _ _).toLinearMap ∘ₗ ρ.coact.rTensor _ =
        ρ.coact ∘ₗ (TensorProduct.rid R V).toLinearMap ∘ₗ (coeffLM R m).lTensor V := by
      apply TensorProduct.ext'
      intro w f
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
      generalize ρ.coact w = z
      induction z using TensorProduct.inductionOn with
      | tmul u g =>
        simp [G, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      | add x y hx hy =>
        rw [TensorProduct.add_tmul, map_add, map_add, smul_add, hx, hy]
    exact LinearMap.congr_fun hcomp (ρ.coact v)
  -- Compute RHS using `ρ v = ∑ m' ∈ s, weightProj ρ m' v ⊗ [m']`
  obtain ⟨s, hs⟩ := coact_eq_sum_weightProj ρ v
  have hR : G ((Coalgebra.comul (R := R) (A := AddMonoidAlgebra R M)).lTensor V (ρ.coact v)) =
      weightProj ρ m v ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R) := by
    rw [hs, map_sum, map_sum]
    by_cases hm : m ∈ s
    · rw [Finset.sum_eq_single m]
      · simp only [LinearMap.lTensor_tmul]
        rw [AddMonoidAlgebra.comul_single]
        change G (weightProj ρ m v ⊗ₜ[R]
          (AddMonoidAlgebra.single m (1 : R) ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R))) = _
        simp [G, coeffLM_single_same]
      · intro m' _ hne
        simp only [LinearMap.lTensor_tmul]
        rw [AddMonoidAlgebra.comul_single]
        change G (weightProj ρ m' v ⊗ₜ[R]
          (AddMonoidAlgebra.single m' (1 : R) ⊗ₜ[R] AddMonoidAlgebra.single m' (1 : R))) = 0
        simp [G, coeffLM_single_of_ne hne]
      · intro h; exact absurd hm h
    · have hzero : weightProj ρ m v = 0 := by
        change (TensorProduct.rid R V).toLinearMap ((coeffLM R m).lTensor V (ρ.coact v)) = 0
        rw [hs, map_sum, map_sum]
        refine Finset.sum_eq_zero fun m' hm' => ?_
        have hne : m' ≠ m := fun h => hm (h ▸ hm')
        simp [coeffLM_single_of_ne hne]
      rw [hzero, TensorProduct.zero_tmul]
      refine Finset.sum_eq_zero fun m' hm' => ?_
      have hne : m' ≠ m := fun h => hm (h ▸ hm')
      simp only [LinearMap.lTensor_tmul]
      rw [AddMonoidAlgebra.comul_single]
      change G (weightProj ρ m' v ⊗ₜ[R]
        (AddMonoidAlgebra.single m' (1 : R) ⊗ₜ[R] AddMonoidAlgebra.single m' (1 : R))) = 0
      simp [G, coeffLM_single_of_ne hne]
  exact hL.symm.trans (hG.trans hR)

lemma weightProj_mem_weightSpace (ρ : Comodule R (AddMonoidAlgebra R M) V) (m : M) (v : V) :
    weightProj ρ m v ∈ weightSpace ρ m :=
  coact_weightProj ρ m v

lemma weightProj_eq_self_of_mem (ρ : Comodule R (AddMonoidAlgebra R M) V) {m : M} {v : V}
    (hv : v ∈ weightSpace ρ m) : weightProj ρ m v = v := by
  dsimp [weightProj]
  rw [hv]
  simp [coeffLM_single_same]

lemma weightProj_eq_zero_of_mem_ne (ρ : Comodule R (AddMonoidAlgebra R M) V) {m₁ m₂ : M}
    (hne : m₁ ≠ m₂) {v : V} (hv : v ∈ weightSpace ρ m₁) : weightProj ρ m₂ v = 0 := by
  dsimp [weightProj]
  rw [hv]
  simp [coeffLM_single_of_ne hne]

/-- Every element `v : V` is the finite sum of its weight components `weightProj ρ m v`. -/
lemma sum_weightProj_eq (ρ : Comodule R (AddMonoidAlgebra R M) V) (v : V) :
    ∃ s : Finset M, ∑ m ∈ s, weightProj ρ m v = v := by
  obtain ⟨s, hs⟩ := coact_eq_sum_weightProj ρ v
  refine ⟨s, ?_⟩
  have hc := LinearMap.congr_fun ρ.counit v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply] at hc
  rw [hs, map_sum, map_sum] at hc
  conv_rhs => rw [← hc]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp

/-- Weight-space decomposition: for any commutative ring `R`, any abelian group `M`, and any right
`R[M]`-comodule `(V, ρ)`, the module `V` is the internal direct sum of its weight spaces
`weightSpace ρ m`, `m : M`. -/
theorem weightSpace_isInternal [DecidableEq M] (ρ : Comodule R (AddMonoidAlgebra R M) V) :
    DirectSum.IsInternal (weightSpace ρ) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro m
    rw [Submodule.disjoint_def]
    intro v hv₁ hv₂
    have hself : weightProj ρ m v = v := weightProj_eq_self_of_mem ρ hv₁
    have hle : (⨆ m' ≠ m, weightSpace ρ m') ≤ LinearMap.ker (weightProj ρ m) := by
      refine iSup_le fun m' => iSup_le fun hne => ?_
      intro u hu
      exact weightProj_eq_zero_of_mem_ne ρ hne hu
    have hzero : weightProj ρ m v = 0 := hle hv₂
    exact hself.symm.trans hzero
  · rw [eq_top_iff]
    intro v _
    obtain ⟨s, hs⟩ := sum_weightProj_eq ρ v
    rw [← hs]
    exact Submodule.sum_mem _ fun m _ =>
      Submodule.mem_iSup_of_mem m (weightProj_mem_weightSpace ρ m v)

/-- Every subcomodule `W` of a diagonalisable-group comodule `V` is preserved by every weight
projection `weightProj ρ m`. -/
lemma weightProj_mem_of_subcomodule (ρ : Comodule R (AddMonoidAlgebra R M) V)
    (W : Comodule.Subcomodule ρ) (m : M) {w : V} (hw : w ∈ W.toSubmodule) :
    weightProj ρ m w ∈ W.toSubmodule := by
  obtain ⟨z, hz⟩ := W.coact_mem w hw
  have hcomm :
      (TensorProduct.rid R V).toLinearMap ∘ₗ (coeffLM R m).lTensor V ∘ₗ
        W.toSubmodule.subtype.rTensor (AddMonoidAlgebra R M) =
      W.toSubmodule.subtype ∘ₗ (TensorProduct.rid R W.toSubmodule).toLinearMap ∘ₗ
        (coeffLM R m).lTensor W.toSubmodule := by
    apply TensorProduct.ext'
    intro u f
    simp
  have hval : weightProj ρ m w =
      W.toSubmodule.subtype
        ((TensorProduct.rid R W.toSubmodule).toLinearMap ((coeffLM R m).lTensor W.toSubmodule z)) := by
    change ((TensorProduct.rid R V).toLinearMap ∘ₗ (coeffLM R m).lTensor V) (ρ.coact w) = _
    rw [← hz]
    exact LinearMap.congr_fun hcomm z
  rw [hval]
  exact Submodule.coe_mem _

/-- For any field `K` and any abelian group `M`, every rational representation (`K[M]`-comodule) of
the diagonalisable group `D_K(M) = Spec K[M]` is completely reducible: every subcomodule has a
complementary subcomodule. (No hypothesis on the characteristic of `K`.) -/
theorem diag_isCompletelyReducible {K : Type*} [Field K] {M V : Type*} [AddCommGroup M]
    [AddCommGroup V] [Module K V] (ρ : Comodule K (AddMonoidAlgebra K M) V) :
    ρ.IsCompletelyReducible := by
  classical
  intro W
  -- For each weight `m`, choose a `K`-linear complement `U_m` of `W ∩ V_m` inside `V_m`.
  have hcompl : ∀ m : M, ∃ U : Submodule K V,
      U ≤ weightSpace ρ m ∧
      Disjoint (W.toSubmodule ⊓ weightSpace ρ m) U ∧
      (W.toSubmodule ⊓ weightSpace ρ m) ⊔ U = weightSpace ρ m := by
    intro m
    let Wm : Submodule K (weightSpace ρ m) :=
      (W.toSubmodule ⊓ weightSpace ρ m).comap (weightSpace ρ m).subtype
    obtain ⟨Um, hUm⟩ := Submodule.exists_isCompl Wm
    refine ⟨Um.map (weightSpace ρ m).subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro v hv₁ hv₂
      obtain ⟨⟨u, hu_mem⟩, huU, rfl⟩ := Submodule.mem_map.mp hv₂
      have huW : (⟨u, hu_mem⟩ : weightSpace ρ m) ∈ Wm := hv₁
      have : (⟨u, hu_mem⟩ : weightSpace ρ m) ∈ Wm ⊓ Um := ⟨huW, huU⟩
      rw [hUm.inf_eq_bot] at this
      exact congrArg Subtype.val ((Submodule.mem_bot K).mp this)
    · apply le_antisymm
      · exact sup_le inf_le_right (Submodule.map_subtype_le _ _)
      · intro v hv
        have htop : (⟨v, hv⟩ : weightSpace ρ m) ∈ Wm ⊔ Um := by
          rw [hUm.sup_eq_top]; trivial
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htop
        have hval : (a : V) + (b : V) = v := congrArg Subtype.val hab
        rw [← hval]
        exact Submodule.add_mem_sup ha (Submodule.mem_map_of_mem hb)
  choose U hU_le hU_disj hU_sup using hcompl
  let Uall : Submodule K V := ⨆ m : M, U m
  have hcoact_Uall : ∀ u ∈ Uall,
      ρ.coact u ∈ LinearMap.range (Uall.subtype.rTensor (AddMonoidAlgebra K M)) := by
    have hle : Uall ≤
        (LinearMap.range (Uall.subtype.rTensor (AddMonoidAlgebra K M))).comap ρ.coact := by
      refine iSup_le fun m u hu => ?_
      have hvm : u ∈ weightSpace ρ m := hU_le m hu
      change ρ.coact u ∈ LinearMap.range (Uall.subtype.rTensor (AddMonoidAlgebra K M))
      rw [(mem_weightSpace_iff ρ m u).mp hvm]
      refine ⟨(⟨u, Submodule.mem_iSup_of_mem m hu⟩ : Uall) ⊗ₜ[K]
        AddMonoidAlgebra.single m (1 : K), ?_⟩
      simp
    exact fun u hu => hle hu
  refine ⟨⟨Uall, hcoact_Uall⟩, ?_⟩
  refine ⟨?_, ?_⟩
  · -- Disjointness: `W ⊓ Uall = ⊥`
    rw [Submodule.disjoint_def]
    intro v hvW hvU
    have hproj_zero : ∀ m : M, weightProj ρ m v = 0 := by
      intro m
      have hpW : weightProj ρ m v ∈ W.toSubmodule ⊓ weightSpace ρ m :=
        ⟨weightProj_mem_of_subcomodule ρ W m hvW, weightProj_mem_weightSpace ρ m v⟩
      have hpU : weightProj ρ m v ∈ U m := by
        have hle : Uall ≤ (U m).comap (weightProj ρ m) := by
          refine iSup_le fun m' u hu => ?_
          change weightProj ρ m u ∈ U m
          by_cases heq : m' = m
          · subst heq
            rw [weightProj_eq_self_of_mem ρ (hU_le m' hu)]
            exact hu
          · rw [weightProj_eq_zero_of_mem_ne ρ heq (hU_le m' hu)]
            exact Submodule.zero_mem _
        exact hle hvU
      exact Submodule.disjoint_def.mp (hU_disj m) _ hpW hpU
    obtain ⟨s, hs⟩ := sum_weightProj_eq ρ v
    rw [← hs]
    exact Finset.sum_eq_zero fun m _ => hproj_zero m
  · -- Codisjointness: `W ⊔ Uall = ⊤`
    rw [codisjoint_iff, eq_top_iff]
    intro v _
    obtain ⟨s, hs⟩ := sum_weightProj_eq ρ v
    rw [← hs]
    refine Submodule.sum_mem _ fun m _ => ?_
    have hmem : weightProj ρ m v ∈ (W.toSubmodule ⊓ weightSpace ρ m) ⊔ U m := by
      rw [hU_sup m]
      exact weightProj_mem_weightSpace ρ m v
    exact sup_le_sup inf_le_left (le_iSup U m) hmem

end DiagComodules

/-! ### Multiplicative Jordan–Chevalley Decomposition -/

section JordanChevalley

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A linear automorphism `g : V ≃ₗ[K] V` is *semisimple* if its underlying endomorphism is
semisimple. -/
def IsSemisimpleElem (g : V ≃ₗ[K] V) : Prop :=
  Module.End.IsSemisimple g.toLinearMap

/-- A linear automorphism `g : V ≃ₗ[K] V` is *unipotent* if `g - 1` is nilpotent. -/
def IsUnipotentElem (g : V ≃ₗ[K] V) : Prop :=
  IsNilpotent (g.toLinearMap - 1)

lemma isSemisimpleElem_one : IsSemisimpleElem (LinearEquiv.refl K V) :=
  Module.End.isSemisimple_id

lemma isUnipotentElem_one : IsUnipotentElem (LinearEquiv.refl K V) := by
  change IsNilpotent ((1 : Module.End K V) - 1)
  rw [sub_self]
  exact IsNilpotent.zero

/-- Multiplicative Jordan–Chevalley decomposition: over a perfect field `K`, every automorphism `g`
of a finite-dimensional `K`-vector space `V` factors as `g = g_s * g_u` where `g_s` is semisimple,
`g_u` is unipotent, `g_s` and `g_u` commute, and both lie in `K[g]`. -/
theorem exists_mul_jordan_chevalley [PerfectField K] [FiniteDimensional K V]
    (g : V ≃ₗ[K] V) :
    ∃ (gs gu : V ≃ₗ[K] V),
      IsSemisimpleElem gs ∧ IsUnipotentElem gu ∧ Commute gs gu ∧ g = gs * gu ∧
      gs.toLinearMap ∈ Algebra.adjoin K {g.toLinearMap} ∧
      gu.toLinearMap ∈ Algebra.adjoin K {g.toLinearMap} := by
  obtain ⟨n, hn_mem, s, hs_mem, hn_nil, hs_ss, hg_eq⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := g.toLinearMap)
  have hg_inv_comm_g : Commute g.symm.toLinearMap g.toLinearMap := by
    change g.symm.toLinearMap ∘ₗ g.toLinearMap = g.toLinearMap ∘ₗ g.symm.toLinearMap
    ext v; simp
  have hcomm_ginv_n : Commute g.symm.toLinearMap n :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hn_mem hg_inv_comm_g
  have hcomm_n_s : Commute n s := by
    have hcomm_n_g : Commute n g.toLinearMap :=
      (Algebra.commute_of_mem_adjoin_singleton_of_commute hn_mem (Commute.refl _)).symm
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute hs_mem hcomm_n_g
  -- `s = g * (1 - g⁻¹ n)` is a unit in `End K V` since `g⁻¹ n` is nilpotent
  have hginv_n_nil : IsNilpotent (g.symm.toLinearMap * n) :=
    hcomm_ginv_n.isNilpotent_mul_left hn_nil
  have hunit_sub : IsUnit (1 - g.symm.toLinearMap * n) :=
    hginv_n_nil.isUnit_one_sub
  have hs_eq : s = g.toLinearMap * (1 - g.symm.toLinearMap * n) := by
    have hg_mul_inv : g.toLinearMap * g.symm.toLinearMap = 1 := by
      ext v; simp
    calc s = g.toLinearMap - n := by rw [hg_eq, add_sub_cancel_left]
      _ = g.toLinearMap * 1 - (g.toLinearMap * g.symm.toLinearMap) * n := by
          rw [mul_one, hg_mul_inv, one_mul]
      _ = g.toLinearMap * (1 - g.symm.toLinearMap * n) := by
          rw [mul_sub, mul_assoc]
  have hs_unit : IsUnit s := by
    rw [hs_eq]
    exact (LinearMap.GeneralLinearGroup.generalLinearEquiv K V |>.symm g |>.isUnit).mul hunit_sub
  -- Build `gs : V ≃ₗ[K] V` with `gs.toLinearMap = s`
  let gs : V ≃ₗ[K] V := LinearMap.GeneralLinearGroup.generalLinearEquiv K V hs_unit.unit
  have hgs_eq : gs.toLinearMap = s := rfl
  let gu : V ≃ₗ[K] V := gs⁻¹ * g
  -- Show `gs` and `gu` commute
  have hcomm_s_g : Commute s g.toLinearMap := by
    rw [hg_eq]
    exact hcomm_n_s.symm.add_right (Commute.refl s)
  have hcomm_gs_g : Commute gs g := by
    ext v
    exact LinearMap.congr_fun hcomm_s_g v
  have hcomm_gs_gu : Commute gs gu := by
    dsimp [gu]
    exact (Commute.refl gs).inv_right.mul_right hcomm_gs_g
  -- Show `gu - 1 = gs⁻¹ * n` is nilpotent
  have hgs_inv_s : gs.symm.toLinearMap * s = 1 := by
    ext v; exact gs.symm_apply_apply v
  have hgu_sub : gu.toLinearMap - 1 = gs.symm.toLinearMap * n := by
    calc gu.toLinearMap - 1
        = gs.symm.toLinearMap * g.toLinearMap - gs.symm.toLinearMap * s := by
          rw [hgs_inv_s]; rfl
      _ = gs.symm.toLinearMap * (g.toLinearMap - s) := by rw [mul_sub]
      _ = gs.symm.toLinearMap * n := by rw [hg_eq, add_sub_cancel_right]
  have hcomm_gsinv_n : Commute gs.symm.toLinearMap n := by
    have hgs_inv_comm_g : Commute gs.symm.toLinearMap g.toLinearMap := by
      have : Commute gs⁻¹ g := hcomm_gs_g.inv_left
      ext v
      exact LinearEquiv.congr_fun this v
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute hn_mem hgs_inv_comm_g
  have hgu_unip : IsUnipotentElem gu := by
    change IsNilpotent (gu.toLinearMap - 1)
    rw [hgu_sub]
    exact hcomm_gsinv_n.isNilpotent_mul_left hn_nil
  -- Show `gu.toLinearMap ∈ adjoin K {g.toLinearMap}` using `gs⁻¹ ∈ adjoin K {g}` (via finite-dim)
  have hgs_inv_mem : gs.symm.toLinearMap ∈ Algebra.adjoin K {g.toLinearMap} := by
    have hfin : FiniteDimensional K (Algebra.adjoin K {g.toLinearMap}) := inferInstance
    let sSub : Algebra.adjoin K {g.toLinearMap} := ⟨s, hs_mem⟩
    have hinj : Function.Injective (LinearMap.mulLeft K sSub) := by
      intro x y hxy
      apply Subtype.ext
      have h' : s * x.val = s * y.val := congrArg Subtype.val hxy
      have := congrArg (gs.symm.toLinearMap * ·) h'
      simpa only [← mul_assoc, hgs_inv_s, one_mul] using this
    have hsurj : Function.Surjective (LinearMap.mulLeft K sSub) :=
      LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨⟨t, ht_mem⟩, ht⟩ := hsurj 1
    have hst : s * t = 1 := congrArg Subtype.val ht
    have hteq : t = gs.symm.toLinearMap := by
      calc t = 1 * t := (one_mul t).symm
        _ = (gs.symm.toLinearMap * s) * t := by rw [hgs_inv_s]
        _ = gs.symm.toLinearMap * (s * t) := mul_assoc _ _ _
        _ = gs.symm.toLinearMap := by rw [hst, mul_one]
    exact hteq ▸ ht_mem
  refine ⟨gs, gu, hs_ss, hgu_unip, hcomm_gs_gu, by simp [gu], hs_mem, ?_⟩
  change gs.symm.toLinearMap * g.toLinearMap ∈ Algebra.adjoin K {g.toLinearMap}
  exact Subalgebra.mul_mem _ hgs_inv_mem (Algebra.self_mem_adjoin_singleton K g.toLinearMap)

/-- Uniqueness of the multiplicative Jordan–Chevalley decomposition: if `gs₁ * gu₁ = gs₂ * gu₂`
with `gsᵢ` semisimple, `guᵢ` unipotent, and `Commute gsᵢ guᵢ`, then `gs₁ = gs₂` and `gu₁ = gu₂`. -/
theorem mul_jordan_chevalley_unique [PerfectField K] [FiniteDimensional K V]
    {gs₁ gu₁ gs₂ gu₂ : V ≃ₗ[K] V}
    (hs₁ : IsSemisimpleElem gs₁) (hu₁ : IsUnipotentElem gu₁) (hc₁ : Commute gs₁ gu₁)
    (hs₂ : IsSemisimpleElem gs₂) (hu₂ : IsUnipotentElem gu₂) (hc₂ : Commute gs₂ gu₂)
    (heq : gs₁ * gu₁ = gs₂ * gu₂) :
    gs₁ = gs₂ ∧ gu₁ = gu₂ := by
  have hcomm₁ : Commute gs₁.toLinearMap (gu₁.toLinearMap - 1) :=
    (show Commute gs₁.toLinearMap gu₁.toLinearMap from by
      ext v; exact LinearEquiv.congr_fun hc₁ v).sub_right (Commute.one_right _)
  have hcomm₂ : Commute gs₂.toLinearMap (gu₂.toLinearMap - 1) :=
    (show Commute gs₂.toLinearMap gu₂.toLinearMap from by
      ext v; exact LinearEquiv.congr_fun hc₂ v).sub_right (Commute.one_right _)
  have hnil₁ : IsNilpotent (gs₁.toLinearMap * (gu₁.toLinearMap - 1)) :=
    hcomm₁.isNilpotent_mul_left hu₁
  have hnil₂ : IsNilpotent (gs₂.toLinearMap * (gu₂.toLinearMap - 1)) :=
    hcomm₂.isNilpotent_mul_left hu₂
  have hadd : gs₁.toLinearMap * (gu₁.toLinearMap - 1) + gs₁.toLinearMap =
      gs₂.toLinearMap * (gu₂.toLinearMap - 1) + gs₂.toLinearMap := by
    have h1 : gs₁.toLinearMap * (gu₁.toLinearMap - 1) + gs₁.toLinearMap =
        (gs₁ * gu₁).toLinearMap := by
      rw [mul_sub, mul_one, sub_add_cancel]; rfl
    have h2 : gs₂.toLinearMap * (gu₂.toLinearMap - 1) + gs₂.toLinearMap =
        (gs₂ * gu₂).toLinearMap := by
      rw [mul_sub, mul_one, sub_add_cancel]; rfl
    rw [h1, h2, heq]
  have huniq := Module.End.isNilpotent_isSemisimple_unique
    hnil₁ hs₁ hnil₂ hs₂
    ((Commute.refl gs₁.toLinearMap).mul_left hcomm₁.symm)
    ((Commute.refl gs₂.toLinearMap).mul_left hcomm₂.symm)
    hadd
  have hgs : gs₁ = gs₂ := LinearEquiv.toLinearMap_injective huniq.2
  refine ⟨hgs, ?_⟩
  subst hgs
  exact mul_left_cancel heq

end JordanChevalley

/-! ### Complete Reducibility of Linear Representations -/

section LinearCompleteReducibility

/-- A linear representation `ρ : H →* (V ≃ₗ[K] V)` (e.g. a subgroup `H ≤ GL(V)` acting on `V`)
is *completely reducible* if every `H`-invariant subspace of `V` has an `H`-invariant complement. -/
def IsLinearlyCompletelyReducible {K H V : Type*} [Field K] [Group H]
    [AddCommGroup V] [Module K V] (ρ : H →* (V ≃ₗ[K] V)) : Prop :=
  ∀ W : Submodule K V, (∀ h : H, ∀ w ∈ W, ρ h w ∈ W) →
    ∃ W' : Submodule K V, (∀ h : H, ∀ w ∈ W', ρ h w ∈ W') ∧ IsCompl W W'

/-- The canonical faithful linear action `GL(n, K) →* ((n → K) ≃ₗ[K] (n → K))`. -/
def GL.toLinearEquivHom (K : Type*) [Field K] (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.GeneralLinearGroup n K →* ((n → K) ≃ₗ[K] (n → K)) where
  toFun g := LinearEquiv.ofLinearMap (Matrix.toLin' g.1) (Matrix.toLin' g⁻¹.1)
    (by change Matrix.mulVecLin g.1 ∘ₗ Matrix.mulVecLin g⁻¹.1 = _
        rw [← Matrix.mulVecLin_mul, Units.mul_inv]; exact Matrix.mulVecLin_one)
    (by change Matrix.mulVecLin g⁻¹.1 ∘ₗ Matrix.mulVecLin g.1 = _
        rw [← Matrix.mulVecLin_mul, Units.inv_mul]; exact Matrix.mulVecLin_one)
  map_one' := by ext v i; simp
  map_mul' g₁ g₂ := by ext v i; simp [Matrix.mulVecLin_mul]

/-- A subgroup `H ≤ GL(n, K)` acts completely reducibly on `K^n` if every `H`-invariant subspace
of `n → K` has an `H`-invariant complement. -/
def GL.IsLinearlyCompletelyReducible {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (H : Subgroup (Matrix.GeneralLinearGroup n K)) : Prop :=
  GroupScheme.IsLinearlyCompletelyReducible ((GL.toLinearEquivHom K n).comp H.subtype)

end LinearCompleteReducibility

end GroupScheme

end AlgebraicGeometry

