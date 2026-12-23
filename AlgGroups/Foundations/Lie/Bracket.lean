/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Lie.Adjoint
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# The Lie bracket and the `p`-map on `Lie G`

For a commutative Hopf algebra `A` over `R` (an affine group scheme `G = Spec A`), the tangent
space at the identity is modelled by `PointDerivation R A`. A point derivation is a linear
functional `D : A →ₗ[R] R` with `D (a * b) = ε a * D b + D a * ε b`; equivalently, it is a
*primitive* element of the convolution algebra `A* = WithConv (A →ₗ[R] R)`.

We encode primitivity inside the convolution algebra of `A ⊗ A`: write
`mulDual X = X ∘ mul'` (an algebra map `A* → (A ⊗ A)*`, since multiplication is a coalgebra map)
and `tensorDual X Y : a ⊗ b ↦ X a * Y b`, which is multiplicative (`tensorDual_mul`). Then `X`
is primitive iff `mulDual X = X ⊠ 1 + 1 ⊠ X`. From this:

* the commutator `D ⋆ E - E ⋆ D` of point derivations is a point derivation, giving
  `LieRing` and `LieAlgebra R` instances on `PointDerivation R A` with
  `⁅D, E⁆ = D ⋆ E - E ⋆ D` (`toConvDual_lie`, `lie_apply`);
* in characteristic `p`, the `p`-th convolution power is a point derivation (`pPow`), since
  `X ⊠ 1` and `1 ⊠ X` commute; `pPow_smul`, `lie_pPow_self`;
* the adjoint action is conjugation by `g` in the convolution algebra (`toConvDual_Ad`), hence
  preserves the bracket and the `p`-map (`Ad_lie`, `Ad_pPow`); likewise the differential
  `PointDerivation.map f` of a bialgebra map (`map_lie`, `map_pPow`, `mapLieHom`).
-/

universe u

namespace AlgebraicGeometry

namespace GroupScheme

open WithConv TensorProduct Coalgebra

namespace PointDerivation

section Primitive

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- `X ↦ X ∘ mul'`, from `A*` to the convolution algebra of `A ⊗ A`. -/
noncomputable def mulDual : WithConv (A →ₗ[R] R) →ₐ[R] WithConv (A ⊗[R] A →ₗ[R] R) :=
  CoalgHom.convPrecomp (Bialgebra.mulCoalgHom R A)

/-- `X ⊠ Y : a ⊗ b ↦ X a * Y b` in the convolution algebra of `A ⊗ A`. -/
noncomputable def tensorDual (X Y : WithConv (A →ₗ[R] R)) : WithConv (A ⊗[R] A →ₗ[R] R) :=
  toConv (LinearMap.mul' R R ∘ₗ TensorProduct.map X.ofConv Y.ofConv)

@[simp]
lemma mulDual_tmul (X : WithConv (A →ₗ[R] R)) (a b : A) :
    (mulDual X).ofConv (a ⊗ₜ b) = X.ofConv (a * b) := by
  simp [mulDual]

@[simp]
lemma tensorDual_tmul (X Y : WithConv (A →ₗ[R] R)) (a b : A) :
    (tensorDual X Y).ofConv (a ⊗ₜ b) = X.ofConv a * Y.ofConv b := by
  simp [tensorDual]

lemma tensorDual_mul (X Y X' Y' : WithConv (A →ₗ[R] R)) :
    tensorDual X Y * tensorDual X' Y' = tensorDual (X * X') (Y * Y') := by
  apply WithConv.ext
  apply TensorProduct.ext'
  intro a b
  rw [tensorDual_tmul, LinearMap.convMul_def, LinearMap.convMul_def, LinearMap.convMul_def]
  simp only [LinearMap.comp_apply]
  rw [TensorProduct.comul_tmul, ← (ℛ R a).eq, ← (ℛ R b).eq]
  simp [TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.sum_mul_sum, tensorDual]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma tensorDual_one : tensorDual (1 : WithConv (A →ₗ[R] R)) 1 = 1 := by
  apply WithConv.ext
  apply TensorProduct.ext'
  intro a b
  rw [tensorDual_tmul]
  simp [LinearMap.convOne_def, mul_comm]

lemma tensorDual_sub_left (X X' Y : WithConv (A →ₗ[R] R)) :
    tensorDual (X - X') Y = tensorDual X Y - tensorDual X' Y := by
  apply WithConv.ext
  apply TensorProduct.ext'
  intro a b
  simp [tensorDual, TensorProduct.sub_tmul]

lemma tensorDual_sub_right (X Y Y' : WithConv (A →ₗ[R] R)) :
    tensorDual X (Y - Y') = tensorDual X Y - tensorDual X Y' := by
  apply WithConv.ext
  apply TensorProduct.ext'
  intro a b
  simp [tensorDual, TensorProduct.tmul_sub]

lemma tensorDual_pow_left (X : WithConv (A →ₗ[R] R)) (n : ℕ) :
    tensorDual X 1 ^ n = tensorDual (X ^ n) 1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, tensorDual_one]
  | succ n ih => rw [pow_succ, ih, tensorDual_mul, mul_one, pow_succ]

lemma tensorDual_pow_right (X : WithConv (A →ₗ[R] R)) (n : ℕ) :
    tensorDual 1 X ^ n = tensorDual 1 (X ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, tensorDual_one]
  | succ n ih => rw [pow_succ, ih, tensorDual_mul, mul_one, pow_succ]

/-- `X ∈ A*` is primitive: `X ∘ mul' = X ⊠ 1 + 1 ⊠ X`. -/
def IsPrimDual (X : WithConv (A →ₗ[R] R)) : Prop :=
  mulDual X = tensorDual X 1 + tensorDual 1 X

lemma isPrimDual_iff (X : WithConv (A →ₗ[R] R)) :
    IsPrimDual X ↔ ∀ a b : A, X.ofConv (a * b) =
      Coalgebra.counit (R := R) a * X.ofConv b + X.ofConv a * Coalgebra.counit (R := R) b := by
  constructor
  · intro h a b
    have h' := congrArg (fun Z => Z.ofConv (a ⊗ₜ b)) h
    simp only [mulDual_tmul, ofConv_add, LinearMap.add_apply, tensorDual_tmul] at h'
    rw [h']
    simp [LinearMap.convOne_def, mul_comm]
    ring
  · intro h
    apply WithConv.ext
    apply TensorProduct.ext'
    intro a b
    simp only [mulDual_tmul, ofConv_add, LinearMap.add_apply, tensorDual_tmul, h]
    simp [LinearMap.convOne_def, mul_comm]
    ring

lemma IsPrimDual.commutator {X Y : WithConv (A →ₗ[R] R)} (hX : IsPrimDual X)
    (hY : IsPrimDual Y) : IsPrimDual (X * Y - Y * X) := by
  unfold IsPrimDual at *
  rw [map_sub, map_mul, map_mul, hX, hY]
  simp only [add_mul, mul_add, tensorDual_mul, one_mul, mul_one, tensorDual_sub_left,
    tensorDual_sub_right]
  abel

lemma IsPrimDual.pow (p : ℕ) [hp : Fact p.Prime] [CharP R p] {X : WithConv (A →ₗ[R] R)}
    (hX : IsPrimDual X) : IsPrimDual (X ^ p) := by
  unfold IsPrimDual at *
  rw [map_pow, hX]
  have hc : Commute (tensorDual X 1) (tensorDual 1 X) := by
    change tensorDual X 1 * tensorDual 1 X = tensorDual 1 X * tensorDual X 1
    rw [tensorDual_mul, tensorDual_mul, one_mul, mul_one]
  obtain ⟨r, hr⟩ := hc.exists_add_pow_prime_eq hp.out
  have hp0 : ((p : ℕ) : WithConv (A ⊗[R] A →ₗ[R] R)) = 0 := by
    rw [← map_natCast (algebraMap R (WithConv (A ⊗[R] A →ₗ[R] R))) p,
      CharP.cast_eq_zero, map_zero]
  rw [hr, hp0, zero_mul, zero_mul, zero_mul, add_zero, tensorDual_pow_left, tensorDual_pow_right]

/-- A point derivation as an element of the convolution algebra `A* = WithConv (A →ₗ[R] R)`. -/
def toConvDual : PointDerivation R A →ₗ[R] WithConv (A →ₗ[R] R) where
  toFun D := toConv D.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma toConvDual_ofConv_apply (D : PointDerivation R A) (a : A) :
    (toConvDual D).ofConv a = D a := rfl

lemma toConvDual_injective : Function.Injective (toConvDual (R := R) (A := A)) := by
  intro D E h
  ext a
  rw [← toConvDual_ofConv_apply, h, toConvDual_ofConv_apply]

lemma isPrimDual_toConvDual (D : PointDerivation R A) : IsPrimDual (toConvDual D) :=
  (isPrimDual_iff _).2 D.leibniz

/-- The point derivation defined by a primitive element of `A*`. -/
def ofIsPrimDual (X : WithConv (A →ₗ[R] R)) (hX : IsPrimDual X) : PointDerivation R A where
  toLinearMap := X.ofConv
  leibniz := (isPrimDual_iff X).1 hX

@[simp]
lemma toConvDual_ofIsPrimDual (X : WithConv (A →ₗ[R] R)) (hX : IsPrimDual X) :
    toConvDual (ofIsPrimDual X hX) = X := rfl

/-- The Lie bracket of point derivations: `⁅D, E⁆ = D ⋆ E - E ⋆ D` (convolution commutator). -/
noncomputable instance : Bracket (PointDerivation R A) (PointDerivation R A) where
  bracket D E := ofIsPrimDual (toConvDual D * toConvDual E - toConvDual E * toConvDual D)
    ((isPrimDual_toConvDual D).commutator (isPrimDual_toConvDual E))

lemma toConvDual_lie (D E : PointDerivation R A) :
    toConvDual ⁅D, E⁆ = toConvDual D * toConvDual E - toConvDual E * toConvDual D := rfl

@[simp]
lemma lie_apply (D E : PointDerivation R A) (a : A) :
    ⁅D, E⁆ a = (toConv D.toLinearMap * toConv E.toLinearMap).ofConv a -
      (toConv E.toLinearMap * toConv D.toLinearMap).ofConv a := rfl

/-- `⁅D, E⁆ a = Σ D(a₁) E(a₂) - E(a₁) D(a₂)` in terms of the comultiplication. -/
lemma lie_apply_comul (D E : PointDerivation R A) (a : A) :
    ⁅D, E⁆ a = LinearMap.mul' R R (TensorProduct.map D.toLinearMap E.toLinearMap
        (Coalgebra.comul (R := R) a)) -
      LinearMap.mul' R R (TensorProduct.map E.toLinearMap D.toLinearMap
        (Coalgebra.comul (R := R) a)) := rfl

noncomputable instance : LieRing (PointDerivation R A) where
  add_lie D E F := toConvDual_injective (by
    simp only [map_add, toConvDual_lie, add_mul, mul_add]; abel)
  lie_add D E F := toConvDual_injective (by
    simp only [map_add, toConvDual_lie, add_mul, mul_add]; abel)
  lie_self D := toConvDual_injective (by simp only [toConvDual_lie, sub_self, map_zero])
  leibniz_lie D E F := toConvDual_injective (by
    simp only [map_add, toConvDual_lie, mul_sub, sub_mul, mul_assoc]; abel)

noncomputable instance : LieAlgebra R (PointDerivation R A) where
  lie_smul t D E := toConvDual_injective (by
    simp only [map_smul, toConvDual_lie, mul_smul_comm, smul_mul_assoc, smul_sub])

section CharP

variable (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The `p`-map on `Lie G` in characteristic `p`: the `p`-fold convolution power `D^{⋆p}`. -/
noncomputable def pPow (D : PointDerivation R A) : PointDerivation R A :=
  ofIsPrimDual (toConvDual D ^ p) ((isPrimDual_toConvDual D).pow p)

@[simp]
lemma toConvDual_pPow (D : PointDerivation R A) : toConvDual (pPow p D) = toConvDual D ^ p := rfl

lemma pPow_apply (D : PointDerivation R A) (a : A) :
    pPow p D a = (toConv D.toLinearMap ^ p).ofConv a := rfl

lemma pPow_smul (t : R) (D : PointDerivation R A) : pPow p (t • D) = t ^ p • pPow p D :=
  toConvDual_injective (by simp only [toConvDual_pPow, map_smul, smul_pow])

lemma lie_pPow_self (D : PointDerivation R A) : ⁅D, pPow p D⁆ = 0 :=
  toConvDual_injective (by
    rw [toConvDual_lie, toConvDual_pPow, (Commute.self_pow _ p).eq, sub_self,
      map_zero])

end CharP

end Primitive

section Adjoint

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- A `k`-point `g`, as an element of the convolution algebra `A*`. -/
private noncomputable abbrev ptDual (g : WithConv (A →ₐ[k] k)) : WithConv (A →ₗ[k] k) :=
  toConv g.ofConv.toLinearMap

private lemma ptDual_mul (g h : WithConv (A →ₐ[k] k)) : ptDual (g * h) = ptDual g * ptDual h :=
  AlgHom.toLinearMap_convMul g h

private lemma ptDual_inv_mul (g : WithConv (A →ₐ[k] k)) : ptDual g⁻¹ * ptDual g = 1 := by
  rw [← ptDual_mul, inv_mul_cancel]; rfl

private lemma ptDual_mul_inv (g : WithConv (A →ₐ[k] k)) : ptDual g * ptDual g⁻¹ = 1 := by
  rw [← ptDual_mul, mul_inv_cancel]; rfl

private lemma comp_rightTransAlgHom (X : A →ₗ[k] k) (h : WithConv (A →ₐ[k] k)) :
    X ∘ₗ (rightTransAlgHom h).toLinearMap = (toConv X * ptDual h).ofConv := by
  have key : (X ∘ₗ LinearMap.mul' k A) ∘ₗ TensorProduct.map LinearMap.id
      ((Algebra.ofId k A).toLinearMap ∘ₗ h.ofConv.toLinearMap) =
      LinearMap.mul' k k ∘ₗ TensorProduct.map X h.ofConv.toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.id_apply, AlgHom.toLinearMap_apply, Algebra.ofId_apply]
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [rightTransAlgHom_toLinearMap_eq_conv, LinearMap.convMul_def, LinearMap.convMul_def]
  simp only [← LinearMap.comp_assoc]
  exact congrArg (· ∘ₗ Coalgebra.comul) key

private lemma comp_leftTransAlgHom (X : A →ₗ[k] k) (g : WithConv (A →ₐ[k] k)) :
    X ∘ₗ (leftTransAlgHom g).toLinearMap = (ptDual g * toConv X).ofConv := by
  have key : (X ∘ₗ LinearMap.mul' k A) ∘ₗ TensorProduct.map
      ((Algebra.ofId k A).toLinearMap ∘ₗ g.ofConv.toLinearMap) LinearMap.id =
      LinearMap.mul' k k ∘ₗ TensorProduct.map g.ofConv.toLinearMap X := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.id_apply, AlgHom.toLinearMap_apply, Algebra.ofId_apply]
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [leftTransAlgHom_toLinearMap_eq_conv, LinearMap.convMul_def, LinearMap.convMul_def]
  simp only [← LinearMap.comp_assoc]
  exact congrArg (· ∘ₗ Coalgebra.comul) key

/-- `Ad g` is conjugation by `g` in the convolution algebra `A*`: `Ad g D = g ⋆ D ⋆ g⁻¹`. -/
lemma toConvDual_Ad (g : WithConv (A →ₐ[k] k)) (D : PointDerivation k A) :
    toConvDual (Ad g D) =
      toConv g.ofConv.toLinearMap * toConvDual D * toConv g⁻¹.ofConv.toLinearMap := by
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  have h1 := LinearMap.congr_fun (comp_leftTransAlgHom D.toLinearMap g) (rightTransAlgHom g⁻¹ a)
  have h2 := LinearMap.congr_fun
    (comp_rightTransAlgHom (ptDual g * toConv D.toLinearMap).ofConv g⁻¹) a
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, toConv_ofConv] at h1 h2
  change D (conjAlgEquiv g a) = _
  rw [conjAlgEquiv_apply]
  exact h1.trans h2

private lemma conj_mul_conj {M : Type*} [Ring M] (u v X Y : M) (h : v * u = 1) :
    u * X * v * (u * Y * v) = u * (X * Y) * v := by
  simp only [mul_assoc]
  rw [← mul_assoc v u, h, one_mul]

private lemma conj_pow {M : Type*} [Ring M] (u v X : M) (h : v * u = 1) (h' : u * v = 1) (n : ℕ) :
    (u * X * v) ^ n = u * X ^ n * v := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, h']
  | succ n ih => rw [pow_succ, ih, conj_mul_conj u v _ _ h, pow_succ]

/-- `Ad g` preserves the Lie bracket. -/
theorem Ad_lie (g : WithConv (A →ₐ[k] k)) (D E : PointDerivation k A) :
    Ad g ⁅D, E⁆ = ⁅Ad g D, Ad g E⁆ :=
  toConvDual_injective (by
    rw [toConvDual_lie, toConvDual_Ad, toConvDual_Ad, toConvDual_Ad, toConvDual_lie,
      conj_mul_conj _ _ _ _ (ptDual_inv_mul g),
      conj_mul_conj _ _ _ _ (ptDual_inv_mul g), mul_sub, sub_mul])

/-- `Ad g` commutes with the `p`-map. -/
theorem Ad_pPow (p : ℕ) [Fact p.Prime] [CharP k p] (g : WithConv (A →ₐ[k] k))
    (D : PointDerivation k A) : Ad g (pPow p D) = pPow p (Ad g D) :=
  toConvDual_injective (by
    rw [toConvDual_pPow, toConvDual_Ad, toConvDual_Ad, toConvDual_pPow,
      conj_pow _ _ _ (ptDual_inv_mul g) (ptDual_mul_inv g)])

section Differential

variable {B : Type u} [CommRing B] [HopfAlgebra k B]

lemma toConvDual_map (f : B →ₐc[k] A) (D : PointDerivation k A) :
    toConvDual (PointDerivation.map f D) =
      CoalgHom.convPrecomp f.toCoalgHom (toConvDual D) := rfl

/-- The differential of a bialgebra map preserves the Lie bracket. -/
theorem map_lie (f : B →ₐc[k] A) (D E : PointDerivation k A) :
    PointDerivation.map f ⁅D, E⁆ = ⁅PointDerivation.map f D, PointDerivation.map f E⁆ :=
  toConvDual_injective (by
    rw [toConvDual_lie, toConvDual_map, toConvDual_map, toConvDual_map, toConvDual_lie,
      map_sub, map_mul, map_mul])

/-- The differential of a bialgebra map commutes with the `p`-map. -/
theorem map_pPow (p : ℕ) [Fact p.Prime] [CharP k p] (f : B →ₐc[k] A) (D : PointDerivation k A) :
    PointDerivation.map f (pPow p D) = pPow p (PointDerivation.map f D) :=
  toConvDual_injective (by
    rw [toConvDual_pPow, toConvDual_map, toConvDual_map, toConvDual_pPow, map_pow])

/-- The differential of a bialgebra map, as a morphism of Lie algebras. -/
noncomputable def mapLieHom (f : B →ₐc[k] A) :
    PointDerivation k A →ₗ⁅k⁆ PointDerivation k B :=
  { PointDerivation.map f with map_lie' := fun {D E} => map_lie f D E }

@[simp]
lemma mapLieHom_apply (f : B →ₐc[k] A) (D : PointDerivation k A) (b : B) :
    mapLieHom f D b = D (f b) := rfl

end Differential

end Adjoint

end PointDerivation

end GroupScheme

end AlgebraicGeometry
