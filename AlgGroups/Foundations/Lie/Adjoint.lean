/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.IdentityComponent

/-!
# The linear adjoint action on point derivations

For a commutative Hopf algebra `A` over a field `k` (an affine group scheme `G = Spec A`), the
`k`-points `G(k) = WithConv (A →ₐ[k] k)` act `k`-linearly on the tangent space at the identity,
modelled as `PointDerivation k A`, by precomposition with conjugation.

## Convention

`conjAlgEquiv g : A ≃ₐ[k] A` satisfies `h ∘ conjAlgEquiv g = g * h * g⁻¹` on `k`-points
(`comp_conjAlgEquiv`). We set `Ad g D := D ∘ conjAlgEquiv g`. Since
`conjAlgEquiv (g * h) = conjAlgEquiv h ∘ conjAlgEquiv g` (`conjAlgEquiv_mul_eq_trans`), this is a
homomorphism (not an anti-homomorphism) `G(k) →* (PointDerivation k A ≃ₗ[k] PointDerivation k A)`.
On a derivation `D` viewed as the tangent vector `1 + εD ∈ G(k[ε])`, `Ad g` is `x ↦ g x g⁻¹`.

## Main definitions and results

* `PointDerivation.comp`, `PointDerivation.compₗ`: precomposition of a point derivation with a
  counit-preserving algebra homomorphism (`k`-linear in `D`).
* `leftTransAlgHom_comp_rightTransAlgHom`: left and right translations commute.
* `conjAlgEquiv_mul_eq_trans`, `conjAlgEquiv_one'`.
* `Ad`: the adjoint representation `G(k) →* (PointDerivation k A ≃ₗ[k] PointDerivation k A)`,
  with `Ad_apply`.
* `conjAlgEquiv_mem`, `Ad_apply_eq_zero_of_mem`: for a Hopf ideal `I` (a closed subgroup `H`)
  and `g ∈ H(k)` (i.e. `g` kills `I`), conjugation by `g` preserves `I`, hence `Ad g` preserves
  the derivations vanishing on `I` (the subspace `Lie(H)`; this is the predicate behind
  `pointDerivationKill I`, which lives in the `Structure` layer and is not imported here).
* `PointDerivation.map`: the differential `PointDerivation k A →ₗ[k] PointDerivation k B` of a
  bialgebra homomorphism `f : B →ₐc[k] A` (i.e. of the group-scheme map `Spec A → Spec B`), and its
  `Ad`-equivariance `PointDerivation.map_Ad`.

* `affineTangentGroupEquiv_Ad`: `Ad` agrees with `TangentGroup.adjoint` under
  `affineTangentGroupEquiv` and `Spec.mapMulEquiv : G(k) ≃* Points G (Spec k)`; hence
  `TangentGroup.adjoint` is `k`-linear on point derivations (`TangentGroup.adjoint_affine_smul`).
-/

universe u

namespace AlgebraicGeometry

namespace GroupScheme

open WithConv TensorProduct

namespace PointDerivation

variable {R : Type u} [CommRing R] {A B : Type u} [CommRing A] [HopfAlgebra R A]
  [CommRing B] [HopfAlgebra R B]

/-- Precomposition of a point derivation `D` of `A` with a counit-preserving algebra map
`f : B →ₐ[R] A`, giving a point derivation of `B`. -/
def comp (D : PointDerivation R A) (f : B →ₐ[R] A)
    (hf : ∀ b, Coalgebra.counit (R := R) (f b) = Coalgebra.counit (R := R) b) :
    PointDerivation R B where
  toLinearMap := D.toLinearMap ∘ₗ f.toLinearMap
  leibniz a b := by
    have h := D.leibniz (f a) (f b)
    rw [hf, hf, ← map_mul] at h
    exact h

@[simp]
lemma comp_apply (D : PointDerivation R A) (f : B →ₐ[R] A)
    (hf : ∀ b, Coalgebra.counit (R := R) (f b) = Coalgebra.counit (R := R) b) (b : B) :
    D.comp f hf b = D (f b) := rfl

/-- `PointDerivation.comp` as an `R`-linear map in `D`. -/
def compₗ (f : B →ₐ[R] A)
    (hf : ∀ b, Coalgebra.counit (R := R) (f b) = Coalgebra.counit (R := R) b) :
    PointDerivation R A →ₗ[R] PointDerivation R B where
  toFun D := D.comp f hf
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma compₗ_apply (f : B →ₐ[R] A)
    (hf : ∀ b, Coalgebra.counit (R := R) (f b) = Coalgebra.counit (R := R) b)
    (D : PointDerivation R A) (b : B) : compₗ f hf D b = D (f b) := rfl

lemma comp_id (D : PointDerivation R A) : D.comp (AlgHom.id R A) (fun _ => rfl) = D := rfl

end PointDerivation

section Adjoint

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Right translation as a convolution of linear maps: `R_g = id * (ι ∘ g)`. -/
lemma rightTransAlgHom_toLinearMap_eq_conv (g : WithConv (A →ₐ[k] k)) :
    (rightTransAlgHom g).toLinearMap =
      (toConv (LinearMap.id : A →ₗ[k] A) *
        toConv ((Algebra.ofId k A).toLinearMap ∘ₗ g.ofConv.toLinearMap)).ofConv := by
  rw [rightTransAlgHom_toLinearMap, LinearMap.convMul_def, ofConv_toConv,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  congr 1
  apply TensorProduct.ext'
  intro x y
  simp [Algebra.smul_def, mul_comm]

/-- Left translation as a convolution of linear maps: `L_g = (ι ∘ g) * id`. -/
lemma leftTransAlgHom_toLinearMap_eq_conv (g : WithConv (A →ₐ[k] k)) :
    (leftTransAlgHom g).toLinearMap =
      (toConv ((Algebra.ofId k A).toLinearMap ∘ₗ g.ofConv.toLinearMap) *
        toConv (LinearMap.id : A →ₗ[k] A)).ofConv := by
  rw [leftTransAlgHom_toLinearMap, LinearMap.convMul_def, ofConv_toConv,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  congr 1
  apply TensorProduct.ext'
  intro x y
  simp [Algebra.smul_def]

private lemma algHom_comp_ofId_comp (φ : A →ₐ[k] A) (g : WithConv (A →ₐ[k] k)) :
    φ.toLinearMap ∘ₗ ((Algebra.ofId k A).toLinearMap ∘ₗ g.ofConv.toLinearMap) =
      (Algebra.ofId k A).toLinearMap ∘ₗ g.ofConv.toLinearMap := by
  ext a
  simp

/-- Left and right translations commute (coassociativity). -/
lemma leftTransAlgHom_comp_rightTransAlgHom (g h : WithConv (A →ₐ[k] k)) :
    (leftTransAlgHom g).comp (rightTransAlgHom h) =
      (rightTransAlgHom h).comp (leftTransAlgHom g) := by
  apply AlgHom.toLinearMap_injective
  rw [AlgHom.comp_toLinearMap, AlgHom.comp_toLinearMap]
  set ιg := (Algebra.ofId k A).toLinearMap ∘ₗ g.ofConv.toLinearMap
  set ιh := (Algebra.ofId k A).toLinearMap ∘ₗ h.ofConv.toLinearMap
  have hL : (leftTransAlgHom g).toLinearMap ∘ₗ (rightTransAlgHom h).toLinearMap =
      ((toConv ιg * toConv LinearMap.id) * toConv ιh).ofConv := by
    conv_lhs => rw [rightTransAlgHom_toLinearMap_eq_conv h]
    rw [LinearMap.algHom_comp_convMul_distrib, ofConv_toConv, LinearMap.comp_id,
      algHom_comp_ofId_comp, leftTransAlgHom_toLinearMap_eq_conv g]
  have hR : (rightTransAlgHom h).toLinearMap ∘ₗ (leftTransAlgHom g).toLinearMap =
      (toConv ιg * (toConv LinearMap.id * toConv ιh)).ofConv := by
    conv_lhs => rw [leftTransAlgHom_toLinearMap_eq_conv g]
    rw [LinearMap.algHom_comp_convMul_distrib, ofConv_toConv, LinearMap.comp_id,
      algHom_comp_ofId_comp, rightTransAlgHom_toLinearMap_eq_conv h]
  rw [hL, hR, mul_assoc]

lemma conjAlgEquiv_apply (g : WithConv (A →ₐ[k] k)) (a : A) :
    conjAlgEquiv g a = leftTransAlgHom g (rightTransAlgHom g⁻¹ a) := rfl

lemma conjAlgEquiv_one' (a : A) : conjAlgEquiv (1 : WithConv (A →ₐ[k] k)) a = a := by
  rw [conjAlgEquiv_apply, inv_one, rightTransAlgHom_one, leftTransAlgHom_one]
  rfl

/-- `conj_{g h} = conj_h ∘ conj_g` (as maps of `A`), matching `h' ∘ conj_g = g h' g⁻¹`. -/
lemma conjAlgEquiv_mul_eq_trans (g h : WithConv (A →ₐ[k] k)) :
    conjAlgEquiv (g * h) = (conjAlgEquiv g).trans (conjAlgEquiv h) := by
  ext a
  rw [AlgEquiv.trans_apply, conjAlgEquiv_apply, conjAlgEquiv_apply, conjAlgEquiv_apply, mul_inv_rev,
    leftTransAlgHom_mul, rightTransAlgHom_mul]
  simp only [AlgHom.comp_apply]
  congr 1
  exact AlgHom.congr_fun (leftTransAlgHom_comp_rightTransAlgHom g h⁻¹) _

lemma counit_conjAlgEquiv (g : WithConv (A →ₐ[k] k)) (a : A) :
    Coalgebra.counit (R := k) (conjAlgEquiv g a) = Coalgebra.counit (R := k) a :=
  AlgHom.congr_fun (counit_comp_conjAlgEquiv g) a

/-- The adjoint representation of `G(k)` on the tangent space `PointDerivation k A`:
`Ad g D = D ∘ conjAlgEquiv g`. On tangent vectors `1 + εD ∈ G(k[ε])` this is `x ↦ g x g⁻¹`. -/
noncomputable def Ad :
    WithConv (A →ₐ[k] k) →* (PointDerivation k A ≃ₗ[k] PointDerivation k A) where
  toFun g := LinearEquiv.ofLinearMap
    (PointDerivation.compₗ (conjAlgEquiv g).toAlgHom (counit_conjAlgEquiv g))
    (PointDerivation.compₗ (conjAlgEquiv g⁻¹).toAlgHom (counit_conjAlgEquiv g⁻¹))
    (by
      ext D a
      change D (conjAlgEquiv g⁻¹ (conjAlgEquiv g a)) = D a
      rw [← AlgEquiv.trans_apply, ← conjAlgEquiv_mul_eq_trans, mul_inv_cancel, conjAlgEquiv_one'])
    (by
      ext D a
      change D (conjAlgEquiv g (conjAlgEquiv g⁻¹ a)) = D a
      rw [← AlgEquiv.trans_apply, ← conjAlgEquiv_mul_eq_trans, inv_mul_cancel, conjAlgEquiv_one'])
  map_one' := by
    ext D a
    change D (conjAlgEquiv 1 a) = D a
    rw [conjAlgEquiv_one']
  map_mul' g h := by
    ext D a
    change D (conjAlgEquiv (g * h) a) = D (conjAlgEquiv h (conjAlgEquiv g a))
    rw [conjAlgEquiv_mul_eq_trans, AlgEquiv.trans_apply]

@[simp]
lemma Ad_apply (g : WithConv (A →ₐ[k] k)) (D : PointDerivation k A) (a : A) :
    Ad g D a = D (conjAlgEquiv g a) := rfl

section HopfIdeal

variable (I : Ideal A) [I.IsHopfIdeal k]

lemma rightTransAlgHom_mem {h : WithConv (A →ₐ[k] k)} (hh : ∀ a ∈ I, h.ofConv a = 0)
    {a : A} (ha : a ∈ I) : rightTransAlgHom h a ∈ I := by
  set J := I.restrictScalars k
  have hcoi : TensorProduct.map J.mkQ J.mkQ (Coalgebra.comul (R := k) a) = 0 :=
    Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J) ha
  let hbar : (A ⧸ J) →ₗ[k] k := J.liftQ h.ofConv.toLinearMap (fun x hx => hh x hx)
  have key : J.mkQ ∘ₗ (rightTransAlgHom h).toLinearMap =
      (TensorProduct.rid k (A ⧸ J)).toLinearMap ∘ₗ hbar.lTensor (A ⧸ J) ∘ₗ
        TensorProduct.map J.mkQ J.mkQ ∘ₗ Coalgebra.comul (R := k) (A := A) := by
    rw [rightTransAlgHom_toLinearMap]
    simp only [← LinearMap.comp_assoc]
    congr 1
    apply TensorProduct.ext'
    intro x y
    simp [hbar]
    rfl
  have h1 := LinearMap.congr_fun key a
  simp only [LinearMap.comp_apply, hcoi, map_zero, Submodule.mkQ_apply,
    AlgHom.toLinearMap_apply] at h1
  exact (Submodule.Quotient.mk_eq_zero J).mp h1

lemma leftTransAlgHom_mem {h : WithConv (A →ₐ[k] k)} (hh : ∀ a ∈ I, h.ofConv a = 0)
    {a : A} (ha : a ∈ I) : leftTransAlgHom h a ∈ I := by
  set J := I.restrictScalars k
  have hcoi : TensorProduct.map J.mkQ J.mkQ (Coalgebra.comul (R := k) a) = 0 :=
    Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J) ha
  let hbar : (A ⧸ J) →ₗ[k] k := J.liftQ h.ofConv.toLinearMap (fun x hx => hh x hx)
  have key : J.mkQ ∘ₗ (leftTransAlgHom h).toLinearMap =
      (TensorProduct.lid k (A ⧸ J)).toLinearMap ∘ₗ hbar.rTensor (A ⧸ J) ∘ₗ
        TensorProduct.map J.mkQ J.mkQ ∘ₗ Coalgebra.comul (R := k) (A := A) := by
    rw [leftTransAlgHom_toLinearMap]
    simp only [← LinearMap.comp_assoc]
    congr 1
    apply TensorProduct.ext'
    intro x y
    simp [hbar]
    rfl
  have h1 := LinearMap.congr_fun key a
  simp only [LinearMap.comp_apply, hcoi, map_zero, Submodule.mkQ_apply,
    AlgHom.toLinearMap_apply] at h1
  exact (Submodule.Quotient.mk_eq_zero J).mp h1

lemma inv_ofConv_eq_zero {g : WithConv (A →ₐ[k] k)} (hg : ∀ a ∈ I, g.ofConv a = 0)
    {a : A} (ha : a ∈ I) : (g⁻¹).ofConv a = 0 :=
  hg _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)

/-- For `g ∈ H(k)` (`H` the closed subgroup cut out by the Hopf ideal `I`, i.e. `g` kills `I`),
conjugation by `g` maps `I` into itself. -/
lemma conjAlgEquiv_mem {g : WithConv (A →ₐ[k] k)} (hg : ∀ a ∈ I, g.ofConv a = 0)
    {a : A} (ha : a ∈ I) : conjAlgEquiv g a ∈ I :=
  leftTransAlgHom_mem I hg (rightTransAlgHom_mem I (fun _ hx => inv_ofConv_eq_zero I hg hx) ha)

/-- `Ad g` preserves `Lie(H) = {D | D|_I = 0}` for `g ∈ H(k)`. (This is the predicate defining
`pointDerivationKill I` in `AlgGroups.Structure.Dynamic.DynamicCell`.) -/
theorem Ad_apply_eq_zero_of_mem {g : WithConv (A →ₐ[k] k)} (hg : ∀ a ∈ I, g.ofConv a = 0)
    {D : PointDerivation k A} (hD : ∀ a ∈ I, D a = 0) : ∀ a ∈ I, Ad g D a = 0 :=
  fun _ ha => hD _ (conjAlgEquiv_mem I hg ha)

end HopfIdeal

section Differential

variable {B : Type u} [CommRing B] [HopfAlgebra k B]

/-- The differential of the group-scheme map `Spec A → Spec B` given by a bialgebra map
`f : B →ₐc[k] A`: precomposition `D ↦ D ∘ f`, a `k`-linear map on point derivations. -/
noncomputable def PointDerivation.map (f : B →ₐc[k] A) :
    PointDerivation k A →ₗ[k] PointDerivation k B :=
  PointDerivation.compₗ (f : B →ₐ[k] A) (fun b => CoalgHomClass.counit_comp_apply f b)

@[simp]
lemma PointDerivation.map_apply (f : B →ₐc[k] A) (D : PointDerivation k A) (b : B) :
    PointDerivation.map f D b = D (f b) := rfl

/-- The map on `k`-points `G(k) → H(k)`, `g ↦ g ∘ f`, induced by `f : B →ₐc[k] A`. -/
def pointsComap (f : B →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) : WithConv (B →ₐ[k] k) :=
  toConv (g.ofConv.comp (f : B →ₐ[k] A))

lemma pointsComap_inv (f : B →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) :
    pointsComap f g⁻¹ = (pointsComap f g)⁻¹ := by
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro b
  change g.ofConv (HopfAlgebra.antipode k (f b)) = g.ofConv (f (HopfAlgebra.antipode k b))
  exact congrArg g.ofConv (bialgHom_map_antipode f b).symm

lemma bialgHom_rightTransAlgHom (f : B →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) (b : B) :
    f (rightTransAlgHom (pointsComap f g) b) = rightTransAlgHom g (f b) := by
  have hF : (f : B →ₐ[k] A).toLinearMap = f.toCoalgHom.toLinearMap := rfl
  have key : (f : B →ₐ[k] A).toLinearMap ∘ₗ (rightTransAlgHom (pointsComap f g)).toLinearMap =
      (rightTransAlgHom g).toLinearMap ∘ₗ (f : B →ₐ[k] A).toLinearMap := by
    rw [rightTransAlgHom_toLinearMap_eq_conv, rightTransAlgHom_toLinearMap_eq_conv,
      LinearMap.algHom_comp_convMul_distrib, hF, LinearMap.convMul_comp_coalgHom_distrib,
      ofConv_toConv, ofConv_toConv]
    congr 2
    ext b
    simp [pointsComap]
    exact AlgHomClass.commutes f _
  exact LinearMap.congr_fun key b

lemma bialgHom_leftTransAlgHom (f : B →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) (b : B) :
    f (leftTransAlgHom (pointsComap f g) b) = leftTransAlgHom g (f b) := by
  have hF : (f : B →ₐ[k] A).toLinearMap = f.toCoalgHom.toLinearMap := rfl
  have key : (f : B →ₐ[k] A).toLinearMap ∘ₗ (leftTransAlgHom (pointsComap f g)).toLinearMap =
      (leftTransAlgHom g).toLinearMap ∘ₗ (f : B →ₐ[k] A).toLinearMap := by
    rw [leftTransAlgHom_toLinearMap_eq_conv, leftTransAlgHom_toLinearMap_eq_conv,
      LinearMap.algHom_comp_convMul_distrib, hF, LinearMap.convMul_comp_coalgHom_distrib,
      ofConv_toConv, ofConv_toConv]
    congr 2
    ext b
    simp [pointsComap]
    exact AlgHomClass.commutes f _
  exact LinearMap.congr_fun key b

lemma bialgHom_conjAlgEquiv (f : B →ₐc[k] A) (g : WithConv (A →ₐ[k] k)) (b : B) :
    f (conjAlgEquiv (pointsComap f g) b) = conjAlgEquiv g (f b) := by
  rw [conjAlgEquiv_apply, conjAlgEquiv_apply, bialgHom_leftTransAlgHom, ← pointsComap_inv,
    bialgHom_rightTransAlgHom]

/-- `Ad`-equivariance of the differential: `df ∘ Ad(g) = Ad(g ∘ f) ∘ df`. -/
theorem PointDerivation.map_Ad (f : B →ₐc[k] A) (g : WithConv (A →ₐ[k] k))
    (D : PointDerivation k A) :
    PointDerivation.map f (Ad g D) = Ad (pointsComap f g) (PointDerivation.map f D) := by
  ext b
  simp only [PointDerivation.map_apply, Ad_apply]
  rw [bialgHom_conjAlgEquiv]

end Differential

end Adjoint

end GroupScheme

end AlgebraicGeometry

namespace AlgebraicGeometry

namespace GroupScheme

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

section AdAgreement

/-! ### Agreement of `Ad` with `TangentGroup.adjoint`

Under `affineTangentGroupEquiv` and the identification `Spec.mapMulEquiv : G(k) ≃* Points G (Spec k)`,
the linear adjoint action `Ad` is the conjugation action `TangentGroup.adjoint` inside `G(k[ε])`
(same orientation: `Ad g` corresponds to `x ↦ g x g⁻¹`). Consequently `TangentGroup.adjoint` is
`k`-linear on point derivations. -/

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The `k[ε]`-point `Spec k[ε] → Spec k → G` attached to a `k`-point `g`, as an algebra map. -/
private noncomputable abbrev dualPt (g : WithConv (A →ₐ[k] k)) :
    WithConv (A →ₐ[k] DualNumber k) :=
  toConv ((Algebra.ofId k (DualNumber k)).comp g.ofConv)

private lemma conjAlgEquiv_toLinearMap_eq_conv (g : WithConv (A →ₐ[k] k)) :
    (conjAlgEquiv g).toAlgHom.toLinearMap =
      ((toConv ((Algebra.ofId k A).toLinearMap ∘ₗ g.ofConv.toLinearMap) *
        toConv (LinearMap.id : A →ₗ[k] A)) *
          toConv ((Algebra.ofId k A).toLinearMap ∘ₗ (g⁻¹).ofConv.toLinearMap)).ofConv := by
  have h : (conjAlgEquiv g).toAlgHom.toLinearMap =
      (leftTransAlgHom g).toLinearMap ∘ₗ (rightTransAlgHom g⁻¹).toLinearMap := by
    ext a; exact conjAlgEquiv_apply g a
  rw [h, rightTransAlgHom_toLinearMap_eq_conv g⁻¹, LinearMap.algHom_comp_convMul_distrib,
    ofConv_toConv, LinearMap.comp_id, algHom_comp_ofId_comp, leftTransAlgHom_toLinearMap_eq_conv g]

private lemma dualPt_mul (g h : WithConv (A →ₐ[k] k)) : dualPt (g * h) = dualPt g * dualPt h := by
  apply WithConv.ofConv_injective
  apply AlgHom.toLinearMap_injective
  change (Algebra.ofId k (DualNumber k)).toLinearMap ∘ₗ
      (toConv g.ofConv.toLinearMap * toConv h.ofConv.toLinearMap).ofConv = _
  rw [LinearMap.algHom_comp_convMul_distrib]
  rfl

private lemma dualPt_one : dualPt (1 : WithConv (A →ₐ[k] k)) = 1 := by
  apply WithConv.ofConv_injective
  refine AlgHom.ext fun a => ?_
  change algebraMap k (DualNumber k) (algebraMap k k (Coalgebra.counit (R := k) a)) =
    algebraMap k (DualNumber k) (Coalgebra.counit (R := k) a)
  rfl

/-- On dual-number lifts, `Ad g` is conjugation by the constant point `g` in
`WithConv (A →ₐ[k] k[ε])` (where `ι ∘ g⁻¹` is the convolution inverse of `ι ∘ g`). -/
lemma toDualAlgHom_Ad (g : WithConv (A →ₐ[k] k)) (D : PointDerivation k A) :
    toConv (Ad g D).toDualAlgHom =
      toConv ((Algebra.ofId k (DualNumber k)).comp g.ofConv) * toConv D.toDualAlgHom *
        toConv ((Algebra.ofId k (DualNumber k)).comp (g⁻¹).ofConv) := by
  apply WithConv.ofConv_injective
  apply AlgHom.toLinearMap_injective
  have hL : (Ad g D).toDualAlgHom.toLinearMap =
      D.toDualAlgHom.toLinearMap ∘ₗ (conjAlgEquiv g).toAlgHom.toLinearMap := by
    ext a
    · change TrivSqZeroExt.fst ((Ad g D).toDualAlgHom a) =
        TrivSqZeroExt.fst (D.toDualAlgHom (conjAlgEquiv g a))
      rw [PointDerivation.toDualAlgHom_fst, PointDerivation.toDualAlgHom_fst, counit_conjAlgEquiv]
    · change TrivSqZeroExt.snd ((Ad g D).toDualAlgHom a) =
        TrivSqZeroExt.snd (D.toDualAlgHom (conjAlgEquiv g a))
      rw [PointDerivation.toDualAlgHom_snd, PointDerivation.toDualAlgHom_snd, Ad_apply]
  have hι : ∀ h : WithConv (A →ₐ[k] k),
      D.toDualAlgHom.toLinearMap ∘ₗ ((Algebra.ofId k A).toLinearMap ∘ₗ h.ofConv.toLinearMap) =
        ((Algebra.ofId k (DualNumber k)).comp h.ofConv).toLinearMap := by
    intro h
    refine LinearMap.ext fun a => ?_
    change D.toDualAlgHom (algebraMap k A (h.ofConv a)) =
      algebraMap k (DualNumber k) (h.ofConv a)
    exact D.toDualAlgHom.commutes _
  rw [hL, conjAlgEquiv_toLinearMap_eq_conv, LinearMap.algHom_comp_convMul_distrib, ofConv_toConv,
    LinearMap.algHom_comp_convMul_distrib, ofConv_toConv, ofConv_toConv, LinearMap.comp_id, hι, hι]
  rfl

/-- The constant `k[ε]`-point: `dualInclude` of `Spec.mapMulEquiv g` is `Spec` of `ι ∘ g`. -/
lemma dualInclude_mapMulEquiv (g : WithConv (A →ₐ[k] k)) :
    dualInclude k (Spec.mapMulEquiv (R := k) (S := A) (T := k) g) =
      Spec.mapMulEquiv (toConv ((Algebra.ofId k (DualNumber k)).comp g.ofConv)) := by
  ext1
  change Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫
      Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) =
    Spec.map (CommRingCat.ofHom ((Algebra.ofId k (DualNumber k)).comp g.ofConv).toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- **`Ad` agrees with `TangentGroup.adjoint`**: under `affineTangentGroupEquiv` and
`Spec.mapMulEquiv : G(k) ≃* Points G (Spec k)`, `Ad g` is conjugation by `g` inside `G(k[ε])`. -/
theorem affineTangentGroupEquiv_Ad (g : WithConv (A →ₐ[k] k)) (D : PointDerivation k A) :
    affineTangentGroupEquiv k A (Multiplicative.ofAdd (Ad g D)) =
      TangentGroup.adjoint k _ (Spec.mapMulEquiv (R := k) (S := A) (T := k) g)
        (affineTangentGroupEquiv k A (Multiplicative.ofAdd D)) := by
  ext1
  rw [TangentGroup.adjoint_apply_coe, dualInclude_mapMulEquiv]
  change Spec.mapMulEquiv (toConv (Ad g D).toDualAlgHom) =
    Spec.mapMulEquiv (dualPt g) * Spec.mapMulEquiv (toConv D.toDualAlgHom) *
      (Spec.mapMulEquiv (R := k) (S := A) (T := DualNumber k) (dualPt g))⁻¹
  have hinv : (Spec.mapMulEquiv (R := k) (S := A) (T := DualNumber k) (dualPt g))⁻¹ =
      Spec.mapMulEquiv (dualPt g⁻¹) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ← dualPt_mul, mul_inv_cancel, dualPt_one, map_one]
  rw [hinv, ← map_mul, ← map_mul, toDualAlgHom_Ad]

/-- Transported to point derivations, `TangentGroup.adjoint` is `Ad`. -/
theorem toAdd_symm_affineTangentGroupEquiv_adjoint (g : WithConv (A →ₐ[k] k))
    (D : PointDerivation k A) :
    Multiplicative.toAdd ((affineTangentGroupEquiv k A).symm
      (TangentGroup.adjoint k _ (Spec.mapMulEquiv (R := k) (S := A) (T := k) g)
        (affineTangentGroupEquiv k A (Multiplicative.ofAdd D)))) = Ad g D := by
  rw [← affineTangentGroupEquiv_Ad, MulEquiv.symm_apply_apply, toAdd_ofAdd]

/-- Corollary: `TangentGroup.adjoint` is `k`-linear on point derivations. -/
theorem TangentGroup.adjoint_affine_smul (g : WithConv (A →ₐ[k] k)) (c : k)
    (D : PointDerivation k A) :
    TangentGroup.adjoint k _ (Spec.mapMulEquiv (R := k) (S := A) (T := k) g)
        (affineTangentGroupEquiv k A (Multiplicative.ofAdd (c • D))) =
      affineTangentGroupEquiv k A (Multiplicative.ofAdd (c • Multiplicative.toAdd
        ((affineTangentGroupEquiv k A).symm
          (TangentGroup.adjoint k _ (Spec.mapMulEquiv (R := k) (S := A) (T := k) g)
            (affineTangentGroupEquiv k A (Multiplicative.ofAdd D)))))) := by
  rw [toAdd_symm_affineTangentGroupEquiv_adjoint, ← map_smul, affineTangentGroupEquiv_Ad]

end AdAgreement

end GroupScheme

end AlgebraicGeometry
