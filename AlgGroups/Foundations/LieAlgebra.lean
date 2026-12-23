import AlgGroups.Foundations.Linear
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Tangent groups of group schemes via dual numbers

For a group scheme `G` over `Spec R` (any commutative ring `R`), this file defines
`TangentGroup R G := ker (G(R[ε]) →* G(R))`, the group of `R[ε]`-points of `G` reducing to the
identity. This is the functor-of-points description of the tangent space of `G` at the identity,
carrying the *group* structure inherited from `G(R[ε])`.

**Lie algebra structure.** This file gives the group `TangentGroup R G` and the `R`-module
`PointDerivation R A`; for affine `G = Spec A` the group `TangentGroup R G` is isomorphic to
`Multiplicative (PointDerivation R A)`. The Lie algebra structure lives on `PointDerivation R A`
and is built in `AlgGroups.Foundations.Lie.*`: the linear adjoint action (`Lie.Adjoint`), the
bracket and the `p`-power map (`Lie.Bracket`), finite-dimensionality (`Lie.Finite`) and
`Lie GL_n ≅ gl_n` (`Lie.GL`). The statements about `GL_n` and `SL_n` in this file are
isomorphisms of groups with the additive groups of `n × n` matrices, resp. trace-zero matrices.

## Main definitions and results

* `DualNumbers R := TrivSqZeroExt R R`: the ring of dual numbers `R[ε]` (`ε² = 0`).
* `TangentGroup R G`: the subgroup `ker (G(R[ε]) →* G(R))` of `G(R[ε])`.
* `TangentGroup.diff φ`: the induced group homomorphism `TangentGroup R G →* TangentGroup R H` of a
  group-scheme homomorphism `φ`, with functoriality (`diff_id`, `diff_comp`).
* `TangentGroup.adjoint`: the conjugation action `G(R) →* MulAut (TangentGroup R G)` inside
  `G(R[ε])`. (Automorphisms of the group only; `R`-linearity is not stated.)
* `TangentGroup.mem_centralizerPt_iff`: an element of `TangentGroup R G` lies in the `R[ε]`-points
  of the centralizer `C_G(x)` iff it is fixed by the conjugation action of `x`.
* `PointDerivation R A`: `R`-linear maps `D : A →ₗ[R] R` satisfying the Leibniz rule at the counit
  `ε : A → R`, with an `R`-module structure.
* `affineTangentGroupEquiv`: for a commutative Hopf algebra `A` over `R`, a group isomorphism
  `Multiplicative (PointDerivation R A) ≃* TangentGroup R (Spec A)`. (So the group law of
  `TangentGroup` is addition of point derivations.)
* Explicit identifications, for any commutative ring `R`:
  * `PointDerivation.gaEquiv`: `PointDerivation R (GaHopf R) ≃ₗ[R] R`
  * `PointDerivation.gmEquiv`: `PointDerivation R (GmHopf R) ≃ₗ[R] R`
  * `TangentGroup.glEquiv`: `Multiplicative (Matrix n n R) ≃* TangentGroup R (GLScheme R n)`
  * `TangentGroup.slEquiv`: `Multiplicative (slMatrix R n) ≃* TangentGroup R (SLScheme R n)`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Dual Numbers and the Functor-of-Points Tangent Group -/

section DualNumbersDef

variable (R : Type u) [CommRing R]

/-- The ring of dual numbers `R[ε] = R ⊕ Rε` with `ε² = 0`. -/
abbrev DualNumbers (R : Type u) [CommRing R] : Type u :=
  TrivSqZeroExt R R

/-- The base affine scheme `(Spec R).asOver (Spec R)`, canonically isomorphic to the terminal
object `𝟙_ (Over (Spec R))`. -/
noncomputable abbrev baseSpec (R : Type u) [CommRing R] : Over (Spec ↧R) :=
  (Spec ↧R).asOver (Spec ↧R)

/-- The canonical isomorphism `baseSpec R ≅ 𝟙_ (Over (Spec R))`. -/
noncomputable def baseSpecIsoUnit (R : Type u) [CommRing R] :
    baseSpec R ≅ 𝟙_ (Over (Spec ↧R)) :=
  Over.isoMk (Iso.refl (Spec ↧R)) (by
    change 𝟙 (Spec ↧R) ≫ 𝟙 (Spec ↧R) = Spec.map (CommRingCat.ofHom (algebraMap R R))
    rw [Category.comp_id]
    exact (Spec.map_id ↧R).symm)

/-- The `Spec R`-scheme `Spec (R[ε])`. -/
noncomputable abbrev dualSpec (R : Type u) [CommRing R] : Over (Spec ↧R) :=
  (Spec ↧(DualNumbers R)).asOver (Spec ↧R)

/-- The canonical morphism `Spec R ⟶ Spec (R[ε])` over `Spec R`, induced by `fst : R[ε] →ₐ[R] R`. -/
noncomputable def dualSpecZero (R : Type u) [CommRing R] :
    baseSpec R ⟶ dualSpec R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)) (by
    change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (DualNumbers R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R R))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1)

/-- The canonical retraction `Spec (R[ε]) ⟶ Spec R` over `Spec R`. -/
noncomputable def dualSpecProj (R : Type u) [CommRing R] :
    dualSpec R ⟶ baseSpec R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R (DualNumbers R)))) (by
    change Spec.map (CommRingCat.ofHom (algebraMap R (DualNumbers R))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (DualNumbers R)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp])

lemma dualSpecZero_comp_dualSpecProj :
    dualSpecZero R ≫ dualSpecProj R = 𝟙 (baseSpec R) := by
  ext1
  change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (DualNumbers R))) = 𝟙 (Spec ↧R)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hcomp : (TrivSqZeroExt.fstHom R R R).toRingHom.comp (algebraMap R (DualNumbers R)) =
      RingHom.id R := by
    ext r; simp
  rw [hcomp]
  exact Spec.map_id _

/-- The reduction homomorphism `G(R[ε]) →* G(R)` induced by `ε ↦ 0`. -/
noncomputable def dualEvalZero {G : Over (Spec ↧R)} [GrpObj G] :
    Points G (dualSpec R) →* Points G (baseSpec R) :=
  mapPoints G (dualSpecZero R)

/-- The canonical section `G(R) →* G(R[ε])` induced by `R → R[ε]`. -/
noncomputable def dualInclude {G : Over (Spec ↧R)} [GrpObj G] :
    Points G (baseSpec R) →* Points G (dualSpec R) :=
  mapPoints G (dualSpecProj R)

lemma dualEvalZero_dualInclude {G : Over (Spec ↧R)} [GrpObj G] (g : Points G (baseSpec R)) :
    dualEvalZero R (dualInclude R g) = g := by
  change dualSpecZero R ≫ dualSpecProj R ≫ g = g
  rw [← Category.assoc, dualSpecZero_comp_dualSpecProj, Category.id_comp]

/-- The tangent group of a group scheme `G` over `Spec R` at the identity: the kernel of
`G(R[ε]) →* G(R)`, a subgroup of `G(R[ε])`. (This is the underlying group of the Lie algebra, but no
bracket or `R`-module structure is defined on it here.) For an affine group scheme `Spec A`,
`affineTangentGroupEquiv` identifies it with the additive group of point derivations `A → R`. -/
noncomputable def TangentGroup (G : Over (Spec ↧R)) [GrpObj G] :
    Subgroup (Points G (dualSpec R)) :=
  (dualEvalZero R (G := G)).ker

lemma mem_tangentGroup_iff {G : Over (Spec ↧R)} [GrpObj G] (x : Points G (dualSpec R)) :
    x ∈ TangentGroup R G ↔ dualEvalZero R x = 1 :=
  MonoidHom.mem_ker

/-- The differential `dφ : TangentGroup R G →* TangentGroup R H` of a group-scheme homomorphism
`φ : G ⟶ H` (a homomorphism of groups only). -/
noncomputable def TangentGroup.diff {G H : Over (Spec ↧R)} [GrpObj G] [GrpObj H]
    (φ : G ⟶ H) [IsMonHom φ] : TangentGroup R G →* TangentGroup R H where
  toFun x := ⟨homPoints φ (dualSpec R) x.1, by
    rw [mem_tangentGroup_iff]
    have hx : dualEvalZero R x.1 = 1 := (mem_tangentGroup_iff R x.1).mp x.2
    have hcomm : dualEvalZero R (homPoints φ (dualSpec R) x.1) =
        homPoints φ (baseSpec R) (dualEvalZero R x.1) := by
      change dualSpecZero R ≫ x.1 ≫ φ = (dualSpecZero R ≫ x.1) ≫ φ
      rw [Category.assoc]
    rw [hcomm, hx, map_one]⟩
  map_one' := by
    ext1; exact map_one (homPoints φ (dualSpec R))
  map_mul' x y := by
    ext1; exact map_mul (homPoints φ (dualSpec R)) x.1 y.1

@[simp]
lemma TangentGroup.diff_coe {G H : Over (Spec ↧R)} [GrpObj G] [GrpObj H]
    (φ : G ⟶ H) [IsMonHom φ] (x : TangentGroup R G) :
    (TangentGroup.diff R φ x).1 = homPoints φ (dualSpec R) x.1 :=
  rfl

lemma TangentGroup.diff_id (G : Over (Spec ↧R)) [GrpObj G] :
    TangentGroup.diff R (𝟙 G) = MonoidHom.id (TangentGroup R G) := by
  ext x; simp [homPoints]

lemma TangentGroup.diff_comp {G H K : Over (Spec ↧R)} [GrpObj G] [GrpObj H] [GrpObj K]
    (φ : G ⟶ H) [IsMonHom φ] (ψ : H ⟶ K) [IsMonHom ψ] :
    TangentGroup.diff R (φ ≫ ψ) = (TangentGroup.diff R ψ).comp (TangentGroup.diff R φ) := by
  ext x; simp [homPoints]

/-- The conjugation action `G(R) →* MulAut (TangentGroup R G)` inside `G(R[ε])` (via `G(R) → G(R[ε])`).
This is the adjoint action as an action by group automorphisms; for `G` affine over a field it
is linear (`TangentGroup.adjoint_affine_smul`). -/
noncomputable def TangentGroup.adjoint (G : Over (Spec ↧R)) [GrpObj G] :
    Points G (baseSpec R) →* MulAut (TangentGroup R G) where
  toFun g :=
    { toFun := fun x => ⟨dualInclude R g * x.1 * (dualInclude R g)⁻¹, by
        rw [mem_tangentGroup_iff, map_mul, map_mul, map_inv, dualEvalZero_dualInclude,
          (mem_tangentGroup_iff R x.1).mp x.2, mul_one, mul_inv_cancel]⟩
      invFun := fun x => ⟨(dualInclude R g)⁻¹ * x.1 * dualInclude R g, by
        rw [mem_tangentGroup_iff, map_mul, map_mul, map_inv, dualEvalZero_dualInclude,
          (mem_tangentGroup_iff R x.1).mp x.2, mul_one, inv_mul_cancel]⟩
      left_inv := fun x => by ext1; simp [mul_assoc]
      right_inv := fun x => by ext1; simp [mul_assoc]
      map_mul' := fun x y => by ext1; simp [mul_assoc] }
  map_one' := by
    ext x; simp [map_one]
  map_mul' g₁ g₂ := by
    ext x; simp [map_mul, mul_assoc]

@[simp]
lemma TangentGroup.adjoint_apply_coe {G : Over (Spec ↧R)} [GrpObj G]
    (g : Points G (baseSpec R)) (x : TangentGroup R G) :
    (TangentGroup.adjoint R G g x).1 = dualInclude R g * x.1 * (dualInclude R g)⁻¹ :=
  rfl

/-- An element `x ∈ TangentGroup R G` lies in the `R[ε]`-points of the point centralizer `C_G(g)`
(for a separated group scheme `G`) if and only if `x` is fixed by the conjugation action of `g`. -/
lemma TangentGroup.mem_centralizerPt_iff {G : Over (Spec ↧R)} [GrpObj G] [IsSeparated G.hom]
    (g : kPoints G) (x : TangentGroup R G) :
    x.1 ∈ (ClosedSubgroupScheme.centralizerPt g).pointsSubgroup (dualSpec R) ↔
      TangentGroup.adjoint R G (mapPoints G (baseSpecIsoUnit R).hom g) x = x := by
  rw [ClosedSubgroupScheme.mem_centralizerPt_pointsSubgroup_iff]
  have hmap : CartesianMonoidalCategory.toUnit (dualSpec R) ≫ g =
      dualInclude R (mapPoints G (baseSpecIsoUnit R).hom g) := by
    ext1
    change (dualSpec R).hom ≫ g.left =
      Spec.map (CommRingCat.ofHom (algebraMap R (DualNumbers R))) ≫ (𝟙 (Spec ↧R) ≫ g.left)
    rw [Category.id_comp]
    rfl
  rw [hmap]
  constructor
  · intro h
    ext1
    rw [TangentGroup.adjoint_apply_coe, h, mul_inv_cancel_right]
  · intro h
    have hval : dualInclude R (mapPoints G (baseSpecIsoUnit R).hom g) * x.1 *
        (dualInclude R (mapPoints G (baseSpecIsoUnit R).hom g))⁻¹ = x.1 :=
      congrArg Subtype.val h
    have hmul := congrArg (· * dualInclude R (mapPoints G (baseSpecIsoUnit R).hom g)) hval
    simpa [mul_assoc] using hmul

end DualNumbersDef

/-! ### Point Derivations and the Affine Identification of `TangentGroup R (Spec A)` -/

section PointDerivations

variable (R : Type u) [CommRing R]

/-- A point derivation at the identity `ε : A → R` of a commutative Hopf algebra `A` over `R`:
an `R`-linear map `D : A →ₗ[R] R` satisfying the Leibniz rule
`D(a * b) = ε(a) * D(b) + D(a) * ε(b)`. -/
structure PointDerivation (A : Type u) [CommRing A] [HopfAlgebra R A] where
  /-- The underlying `R`-linear functional `A →ₗ[R] R`. -/
  toLinearMap : A →ₗ[R] R
  /-- Leibniz rule at the counit `ε = Coalgebra.counit`. -/
  leibniz : ∀ a b : A,
    toLinearMap (a * b) =
      Coalgebra.counit (R := R) a * toLinearMap b +
        toLinearMap a * Coalgebra.counit (R := R) b

namespace PointDerivation

variable {R} {A : Type u} [CommRing A] [HopfAlgebra R A]

instance : FunLike (PointDerivation R A) A R where
  coe D := D.toLinearMap
  coe_injective D₁ D₂ h := by
    cases D₁; cases D₂; congr; exact LinearMap.ext (congrFun h)

instance : LinearMapClass (PointDerivation R A) R A R where
  map_add D := D.toLinearMap.map_add
  map_smulₛₗ D := D.toLinearMap.map_smul

@[ext]
lemma ext {D₁ D₂ : PointDerivation R A} (h : ∀ a, D₁ a = D₂ a) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

lemma apply_mul (D : PointDerivation R A) (a b : A) :
    D (a * b) = Coalgebra.counit (R := R) a * D b + D a * Coalgebra.counit (R := R) b :=
  D.leibniz a b

@[simp]
lemma apply_one (D : PointDerivation R A) : D 1 = 0 := by
  have h := D.leibniz 1 1
  simp only [mul_one, Bialgebra.counit_one, one_mul] at h
  have h0 : D 1 - D 1 = D 1 + D 1 - D 1 := congrArg (· - D 1) h
  simpa using h0.symm

@[simp]
lemma apply_algebraMap (D : PointDerivation R A) (r : R) : D (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, D.apply_one, mul_zero]

lemma apply_pow (D : PointDerivation R A) (a : A) (k : ℕ) :
    D (a ^ k) = (k : R) * (Coalgebra.counit (R := R) a) ^ (k - 1) * D a := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, D.apply_mul, ih]
    have hc : Coalgebra.counit (R := R) (a ^ n) = (Coalgebra.counit (R := R) a) ^ n :=
      map_pow (Bialgebra.counitAlgHom R A) a n
    rw [hc]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      ring

instance : Zero (PointDerivation R A) where
  zero := ⟨0, fun _ _ => by simp⟩

instance : Add (PointDerivation R A) where
  add D₁ D₂ := ⟨D₁.toLinearMap + D₂.toLinearMap, fun a b => by
    simp only [LinearMap.add_apply, D₁.leibniz, D₂.leibniz]; ring⟩

instance : Neg (PointDerivation R A) where
  neg D := ⟨-D.toLinearMap, fun a b => by
    simp only [LinearMap.neg_apply, D.leibniz]; ring⟩

instance : SMul R (PointDerivation R A) where
  smul r D := ⟨r • D.toLinearMap, fun a b => by
    simp only [LinearMap.smul_apply, smul_eq_mul, D.leibniz]; ring⟩

instance : AddCommGroup (PointDerivation R A) where
  add_assoc _ _ _ := by ext a; exact add_assoc _ _ _
  zero_add _ := by ext a; exact zero_add _
  add_zero _ := by ext a; exact add_zero _
  add_comm _ _ := by ext a; exact add_comm _ _
  neg_add_cancel _ := by ext a; exact neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module R (PointDerivation R A) where
  one_smul _ := by ext a; exact one_mul _
  mul_smul _ _ _ := by ext a; exact mul_assoc _ _ _
  smul_zero _ := by ext a; exact mul_zero _
  smul_add _ _ _ := by ext a; exact mul_add _ _ _
  add_smul _ _ _ := by ext a; exact add_mul _ _ _
  zero_smul _ := by ext a; exact zero_mul _

@[simp] lemma zero_apply (a : A) : (0 : PointDerivation R A) a = 0 := rfl
@[simp] lemma add_apply (D₁ D₂ : PointDerivation R A) (a : A) : (D₁ + D₂) a = D₁ a + D₂ a := rfl
@[simp] lemma neg_apply (D : PointDerivation R A) (a : A) : (-D) a = -(D a) := rfl
@[simp] lemma smul_apply (r : R) (D : PointDerivation R A) (a : A) : (r • D) a = r * D a := rfl

/-- The `R`-algebra homomorphism `A →ₐ[R] R[ε]` associated to a point derivation `D`,
sending `a ↦ ε(a) + ε · D(a)`. -/
def toDualAlgHom (D : PointDerivation R A) : A →ₐ[R] DualNumbers R where
  toFun a := TrivSqZeroExt.inl (Coalgebra.counit (R := R) a) + TrivSqZeroExt.inr (D a)
  map_one' := by
    simp [Bialgebra.counit_one, D.apply_one]
  map_mul' a b := by
    have hc : Coalgebra.counit (R := R) (a * b) =
        Coalgebra.counit (R := R) a * Coalgebra.counit (R := R) b :=
      map_mul (Bialgebra.counitAlgHom R A) a b
    rw [hc, D.apply_mul]
    ext
    · simp
    · simp [mul_comm]
  map_zero' := by simp
  map_add' a b := by
    have hc : Coalgebra.counit (R := R) (a + b) =
        Coalgebra.counit (R := R) a + Coalgebra.counit (R := R) b :=
      map_add (Coalgebra.counit (R := R) (A := A)) a b
    rw [hc, map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
    abel
  commutes' r := by
    have hc : Coalgebra.counit (R := R) (algebraMap R A r) = r :=
      AlgHom.commutes (Bialgebra.counitAlgHom R A) r
    rw [hc, D.apply_algebraMap]
    simp [TrivSqZeroExt.algebraMap_eq_inl]

@[simp]
lemma toDualAlgHom_fst (D : PointDerivation R A) (a : A) :
    TrivSqZeroExt.fst (D.toDualAlgHom a) = Coalgebra.counit (R := R) a := by
  simp [toDualAlgHom]

@[simp]
lemma toDualAlgHom_snd (D : PointDerivation R A) (a : A) :
    TrivSqZeroExt.snd (D.toDualAlgHom a) = D a := by
  simp [toDualAlgHom]

/-- Recover a point derivation from an `R`-algebra homomorphism `f : A →ₐ[R] R[ε]` whose first
component is the counit `ε`. -/
def ofDualAlgHom (f : A →ₐ[R] DualNumbers R)
    (hf : (TrivSqZeroExt.fstHom R R R).comp f = Bialgebra.counitAlgHom R A) :
    PointDerivation R A where
  toLinearMap := (TrivSqZeroExt.sndHom R R).comp f.toLinearMap
  leibniz a b := by
    have hfa : TrivSqZeroExt.fst (f a) = Coalgebra.counit (R := R) a :=
      AlgHom.congr_fun hf a
    have hfb : TrivSqZeroExt.fst (f b) = Coalgebra.counit (R := R) b :=
      AlgHom.congr_fun hf b
    change TrivSqZeroExt.snd (f (a * b)) =
      Coalgebra.counit (R := R) a * TrivSqZeroExt.snd (f b) +
        TrivSqZeroExt.snd (f a) * Coalgebra.counit (R := R) b
    rw [map_mul, TrivSqZeroExt.snd_mul, hfa, hfb]
    simp [mul_comm]

/-- Convolution multiplication of two dual-number lifts equals addition of point derivations. -/
lemma toDualAlgHom_add (D₁ D₂ : PointDerivation R A) :
    WithConv.toConv (D₁ + D₂).toDualAlgHom =
      WithConv.toConv D₁.toDualAlgHom * WithConv.toConv D₂.toDualAlgHom := by
  apply WithConv.ofConv_injective
  ext a
  · -- First coordinate (`fst`): `(ε * ε)(a) = ε(a)`
    change TrivSqZeroExt.fst ((D₁ + D₂).toDualAlgHom a) =
      TrivSqZeroExt.fst ((WithConv.ofConv
        (WithConv.toConv D₁.toDualAlgHom * WithConv.toConv D₂.toDualAlgHom)) a)
    rw [toDualAlgHom_fst]
    have hfst : ∀ z : A ⊗[R] A,
        TrivSqZeroExt.fst ((Algebra.TensorProduct.lmul' R)
          (Algebra.TensorProduct.map D₁.toDualAlgHom D₂.toDualAlgHom z)) =
        (Algebra.TensorProduct.lmul' R)
          (TensorProduct.map (Coalgebra.counit (R := R) (A := A))
            (Coalgebra.counit (R := R) (A := A)) z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul x y =>
        simp [toDualAlgHom]
      | add u v hu hv =>
        rw [map_add, map_add, map_add, map_add, TrivSqZeroExt.fst_add, hu, hv]
    change Coalgebra.counit (R := R) a =
      TrivSqZeroExt.fst ((Algebra.TensorProduct.lmul' R)
        (Algebra.TensorProduct.map D₁.toDualAlgHom D₂.toDualAlgHom
          (Coalgebra.comul (R := R) a)))
    rw [hfst]
    have hl : (Algebra.TensorProduct.lmul' R).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.counit (R := R) (A := A))
          (Coalgebra.counit (R := R) (A := A)) =
        (TensorProduct.lid R R).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R) (A := A)).lTensor R ∘ₗ
            (Coalgebra.counit (R := R) (A := A)).rTensor A := by
      apply TensorProduct.ext'
      intro x y
      simp
    have hval := LinearMap.congr_fun hl (Coalgebra.comul (R := R) a)
    change Coalgebra.counit (R := R) a =
      ((Algebra.TensorProduct.lmul' R).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.counit (R := R) (A := A))
          (Coalgebra.counit (R := R) (A := A))) (Coalgebra.comul (R := R) a)
    rw [hval]
    simp only [LinearMap.comp_apply, Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul,
      LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, one_smul]
  · -- Second coordinate (`snd`): `D₁(a) + D₂(a)`
    change TrivSqZeroExt.snd ((D₁ + D₂).toDualAlgHom a) =
      TrivSqZeroExt.snd ((WithConv.ofConv
        (WithConv.toConv D₁.toDualAlgHom * WithConv.toConv D₂.toDualAlgHom)) a)
    rw [toDualAlgHom_snd, add_apply]
    have hsnd : ∀ z : A ⊗[R] A,
        TrivSqZeroExt.snd ((Algebra.TensorProduct.lmul' R)
          (Algebra.TensorProduct.map D₁.toDualAlgHom D₂.toDualAlgHom z)) =
        ((TensorProduct.rid R R).toLinearMap ∘ₗ
            (Coalgebra.counit (R := R) (A := A)).lTensor R ∘ₗ D₁.toLinearMap.rTensor A +
          (TensorProduct.lid R R).toLinearMap ∘ₗ
            D₂.toLinearMap.lTensor R ∘ₗ (Coalgebra.counit (R := R) (A := A)).rTensor A) z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul x y =>
        simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
          TrivSqZeroExt.snd_mul, toDualAlgHom_fst, toDualAlgHom_snd, LinearMap.add_apply,
          LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, TensorProduct.lid_tmul, smul_eq_mul,
          op_smul_eq_smul]
        change Coalgebra.counit (R := R) x * D₂ y + Coalgebra.counit (R := R) y * D₁ x =
          Coalgebra.counit (R := R) y * D₁ x + Coalgebra.counit (R := R) x * D₂ y
        exact add_comm _ _
      | add u v hu hv =>
        rw [map_add, map_add, map_add, TrivSqZeroExt.snd_add, hu, hv]
    change D₁ a + D₂ a =
      TrivSqZeroExt.snd ((Algebra.TensorProduct.lmul' R)
        (Algebra.TensorProduct.map D₁.toDualAlgHom D₂.toDualAlgHom
          (Coalgebra.comul (R := R) a)))
    rw [hsnd]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have h1 : (TensorProduct.rid R R)
        ((Coalgebra.counit (R := R) (A := A)).lTensor R (D₁.toLinearMap.rTensor A
          (Coalgebra.comul (R := R) a))) = D₁ a := by
      have hcomm : (TensorProduct.rid R R).toLinearMap ∘ₗ
            (Coalgebra.counit (R := R) (A := A)).lTensor R ∘ₗ D₁.toLinearMap.rTensor A =
          D₁.toLinearMap ∘ₗ (TensorProduct.rid R A).toLinearMap ∘ₗ
            (Coalgebra.counit (R := R) (A := A)).lTensor A := by
        apply TensorProduct.ext'
        intro x y
        simp
      have hval := LinearMap.congr_fun hcomm (Coalgebra.comul (R := R) a)
      exact hval.trans (by
        simp [Coalgebra.lTensor_counit_comul]; rfl)
    have h2 : (TensorProduct.lid R R)
        (D₂.toLinearMap.lTensor R ((Coalgebra.counit (R := R) (A := A)).rTensor A
          (Coalgebra.comul (R := R) a))) = D₂ a := by
      rw [Coalgebra.rTensor_counit_comul]
      simp; rfl
    rw [h1, h2]

end PointDerivation

private lemma dualAlgHom_fst_eq_counit {A : Type u} [CommRing A] [HopfAlgebra R A]
    (x : TangentGroup R ((Spec ↧A).asOver (Spec ↧R))) :
    (TrivSqZeroExt.fstHom R R R).comp
        ((Spec.mapMulEquiv (R := R) (S := A) (T := DualNumbers R)).symm x.1).ofConv =
      Bialgebra.counitAlgHom R A := by
  let f : A →ₐ[R] DualNumbers R :=
    ((Spec.mapMulEquiv (R := R) (S := A) (T := DualNumbers R)).symm x.1).ofConv
  have hx : dualEvalZero R x.1 = 1 := (mem_tangentGroup_iff R x.1).mp x.2
  have hfx : Spec.mapMulEquiv (WithConv.toConv f) = x.1 :=
    (Spec.mapMulEquiv (R := R) (S := A) (T := DualNumbers R)).apply_symm_apply x.1
  have hcomp : Spec.mapMulEquiv (WithConv.toConv ((TrivSqZeroExt.fstHom R R R).comp f)) =
      (1 : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)) := by
    rw [← hx, ← hfx]
    ext1
    change Spec.map (CommRingCat.ofHom ((TrivSqZeroExt.fstHom R R R).comp f).toRingHom) =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have h1 : WithConv.toConv ((TrivSqZeroExt.fstHom R R R).comp f) =
      (1 : WithConv (A →ₐ[R] R)) := by
    apply (Spec.mapMulEquiv (R := R) (S := A) (T := R)).injective
    rw [map_one]
    exact hcomp
  exact congrArg WithConv.ofConv h1

/-- For any commutative Hopf algebra `A` over `R`, the tangent group
`TangentGroup R (Spec A) = ker(G(R[ε]) → G(R))` is canonically isomorphic as a group to
`Multiplicative (PointDerivation R A)`. -/
noncomputable def affineTangentGroupEquiv (A : Type u) [CommRing A] [HopfAlgebra R A] :
    Multiplicative (PointDerivation R A) ≃* TangentGroup R ((Spec ↧A).asOver (Spec ↧R)) where
  toFun D :=
    ⟨Spec.mapMulEquiv (WithConv.toConv (Multiplicative.toAdd D).toDualAlgHom), by
      rw [mem_tangentGroup_iff]
      apply (Spec.mapMulEquiv (R := R) (S := A) (T := R)).symm.injective
      rw [map_one]
      apply WithConv.ofConv_injective
      have hcompat : (Spec.mapMulEquiv (R := R) (S := A) (T := R)).symm
          (dualEvalZero R (Spec.mapMulEquiv (WithConv.toConv
            (Multiplicative.toAdd D).toDualAlgHom))) =
          WithConv.toConv ((TrivSqZeroExt.fstHom R R R).comp
            (Multiplicative.toAdd D).toDualAlgHom) := by
        apply (Spec.mapMulEquiv (R := R) (S := A) (T := R)).injective
        rw [MulEquiv.apply_symm_apply]
        ext1
        change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (Multiplicative.toAdd D).toDualAlgHom.toRingHom) =
          Spec.map (CommRingCat.ofHom
            ((TrivSqZeroExt.fstHom R R R).comp (Multiplicative.toAdd D).toDualAlgHom).toRingHom)
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rfl
      rw [hcompat]
      ext a
      exact (Multiplicative.toAdd D).toDualAlgHom_fst a⟩
  invFun x :=
    Multiplicative.ofAdd (PointDerivation.ofDualAlgHom
      ((Spec.mapMulEquiv (R := R) (S := A) (T := DualNumbers R)).symm x.1).ofConv
      (dualAlgHom_fst_eq_counit R x))
  left_inv D := by
    apply Multiplicative.toAdd.injective
    ext a
    simp only [toAdd_ofAdd]
    change TrivSqZeroExt.snd
      (((Spec.mapMulEquiv (R := R) (S := A) (T := DualNumbers R)).symm
        (Spec.mapMulEquiv (WithConv.toConv (Multiplicative.toAdd D).toDualAlgHom))).ofConv a) = _
    rw [MulEquiv.symm_apply_apply]
    exact (Multiplicative.toAdd D).toDualAlgHom_snd a
  right_inv x := by
    ext1
    change Spec.mapMulEquiv (WithConv.toConv
      (PointDerivation.ofDualAlgHom
        ((Spec.mapMulEquiv (R := R) (S := A) (T := DualNumbers R)).symm x.1).ofConv
        (dualAlgHom_fst_eq_counit R x)).toDualAlgHom) = x.1
    conv_rhs =>
      rw [← (Spec.mapMulEquiv (R := R) (S := A) (T := DualNumbers R)).apply_symm_apply x.1]
    congr 1
    apply WithConv.ofConv_injective
    ext a
    · simp only [PointDerivation.toDualAlgHom_fst]
      exact (AlgHom.congr_fun (dualAlgHom_fst_eq_counit R x) a).symm
    · simp only [PointDerivation.toDualAlgHom_snd]; rfl
  map_mul' D₁ D₂ := by
    ext1
    change Spec.mapMulEquiv (WithConv.toConv
      (Multiplicative.toAdd D₁ + Multiplicative.toAdd D₂).toDualAlgHom) =
      Spec.mapMulEquiv (WithConv.toConv (Multiplicative.toAdd D₁).toDualAlgHom) *
        Spec.mapMulEquiv (WithConv.toConv (Multiplicative.toAdd D₂).toDualAlgHom)
    rw [PointDerivation.toDualAlgHom_add, map_mul]

end PointDerivations

/-! ### Explicit tangent groups of `𝔾ₐ`, `𝔾ₘ`, `GL_n`, `SL_n` -/

section ExplicitTangentGroupebras

variable (R : Type u) [CommRing R]

/-- Point derivations of `GaHopf R` form a module isomorphic to `R`: a point derivation of `GaHopf R` is uniquely determined by its value on `X`. -/
noncomputable def PointDerivation.gaEquiv : PointDerivation R (GaHopf R) ≃ₗ[R] R where
  toFun D := D (GaHopf.X R)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r :=
    { toLinearMap :=
        { toFun := fun p => r * ((GaHopf.equivPoly R).symm p).coeff 1
          map_add' := fun p q => by
            rw [map_add, Polynomial.coeff_add, mul_add]
          map_smul' := fun c p => by
            rw [map_smul, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, RingHom.id_apply,
              smul_eq_mul]
            ring }
      leibniz := fun p q => by
        change r * ((GaHopf.equivPoly R).symm (p * q)).coeff 1 =
          ((GaHopf.equivPoly R).symm p).eval 0 * (r * ((GaHopf.equivPoly R).symm q).coeff 1) +
            (r * ((GaHopf.equivPoly R).symm p).coeff 1) * ((GaHopf.equivPoly R).symm q).eval 0
        rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ← Polynomial.coeff_zero_eq_eval_zero,
          ← Polynomial.coeff_zero_eq_eval_zero]
        dsimp only
        ring }
  left_inv D := by
    ext p
    let q : Polynomial R := (GaHopf.equivPoly R).symm p
    have hp : p = (GaHopf.equivPoly R) q := ((GaHopf.equivPoly R).apply_symm_apply p).symm
    rw [hp]
    induction q using Polynomial.induction_on' with
    | add f g hf hg =>
      change D (GaHopf.X R) * ((GaHopf.equivPoly R).symm ((GaHopf.equivPoly R) (f + g))).coeff 1 =
        D ((GaHopf.equivPoly R) (f + g))
      rw [AlgEquiv.symm_apply_apply, map_add, map_add, Polynomial.coeff_add, mul_add]
      have hf' : D (GaHopf.X R) * f.coeff 1 = D ((GaHopf.equivPoly R) f) := by
        change D (GaHopf.X R) *
          ((GaHopf.equivPoly R).symm ((GaHopf.equivPoly R) f)).coeff 1 = _ at hf
        rwa [AlgEquiv.symm_apply_apply] at hf
      have hg' : D (GaHopf.X R) * g.coeff 1 = D ((GaHopf.equivPoly R) g) := by
        change D (GaHopf.X R) *
          ((GaHopf.equivPoly R).symm ((GaHopf.equivPoly R) g)).coeff 1 = _ at hg
        rwa [AlgEquiv.symm_apply_apply] at hg
      rw [hf', hg']
    | monomial k a =>
      change D (GaHopf.X R) *
          ((GaHopf.equivPoly R).symm ((GaHopf.equivPoly R) (Polynomial.monomial k a))).coeff 1 =
        D ((GaHopf.equivPoly R) (Polynomial.monomial k a))
      rw [AlgEquiv.symm_apply_apply, Polynomial.coeff_monomial]
      have hmon : (GaHopf.equivPoly R) (Polynomial.monomial k a) = a • (GaHopf.X R) ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_pow]
        rfl
      rw [hmon, map_smul, smul_eq_mul, D.apply_pow]
      have hcx : Coalgebra.counit (R := R) (GaHopf.X R) = 0 := by
        change (Polynomial.X : Polynomial R).eval 0 = 0; simp
      rw [hcx]
      cases k with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp [mul_comm]
        | succ m' => simp
  right_inv r := by
    change r * ((GaHopf.equivPoly R).symm ((GaHopf.equivPoly R) Polynomial.X)).coeff 1 = r
    rw [AlgEquiv.symm_apply_apply]
    simp

/-- Point derivations of `GmHopf R` form a module isomorphic to `R`: a point derivation of `GmHopf R = R[T, T⁻¹]` is uniquely determined by
its value on `T 1`. -/
noncomputable def PointDerivation.gmEquiv : PointDerivation R (GmHopf R) ≃ₗ[R] R where
  toFun D := D (LaurentPolynomial.T 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r :=
    let L : GmHopf R →ₗ[R] R :=
      { toFun := fun a => a.coeff.sum (fun n c => c * ((n : R) * r))
        map_add' := fun a b => by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> intros <;> ring
        map_smul' := fun s a => by
          rw [RingHom.id_apply, smul_eq_mul, AddMonoidAlgebra.coeff_smul,
            Finsupp.sum_smul_index']
          · rw [Finsupp.mul_sum]
            refine Finsupp.sum_congr fun n _ => ?_
            ring
          · intros; ring }
    have hL : ∀ (k : ℤ) (x : R),
        L (AddMonoidAlgebra.single k x) = x * ((k : R) * r) := fun k x => by
      dsimp [L]
      rw [Finsupp.sum_single_index (by ring)]
    { toLinearMap := L
      leibniz := fun a b => by
        induction a using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a₁ a₂ h₁ h₂ =>
          rw [add_mul, map_add, map_add, map_add, h₁, h₂]; ring
        | single n c =>
          induction b using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add b₁ b₂ h₁ h₂ =>
            rw [mul_add, map_add, map_add, map_add, h₁, h₂]; ring
          | single m d =>
            rw [AddMonoidAlgebra.single_mul_single, hL, hL, hL,
              AddMonoidAlgebra.counit_single, AddMonoidAlgebra.counit_single]
            change c * d * (((n + m : ℤ) : R) * r) =
              c * (d * ((m : R) * r)) + c * ((n : R) * r) * d
            push_cast
            ring }
  left_inv D := by
    ext a
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂]
    | single n c =>
      have hsingle : AddMonoidAlgebra.single n c = c • LaurentPolynomial.T n := by
        change AddMonoidAlgebra.single n c = c • AddMonoidAlgebra.single n (1 : R)
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have hpos : ∀ k : ℕ, D (LaurentPolynomial.T (k : ℤ)) =
          (k : R) * D (LaurentPolynomial.T 1) := fun k => by
        induction k with
        | zero =>
          simp only [Nat.cast_zero, LaurentPolynomial.T_zero, D.apply_one, zero_mul]
        | succ m ih =>
          have hT : (LaurentPolynomial.T ((m + 1 : ℕ) : ℤ) : GmHopf R) =
              LaurentPolynomial.T (m : ℤ) * LaurentPolynomial.T (1 : ℤ) := by
            rw [Nat.cast_succ, ← LaurentPolynomial.T_add]
          rw [hT, D.apply_mul, ih]
          have hc1 : Coalgebra.counit (R := R) (LaurentPolynomial.T (m : ℤ) : GmHopf R) = 1 := by
            change Coalgebra.counit (R := R) (AddMonoidAlgebra.single _ (1 : R)) = 1; simp
          have hc2 : Coalgebra.counit (R := R) (LaurentPolynomial.T (1 : ℤ) : GmHopf R) = 1 := by
            change Coalgebra.counit (R := R) (AddMonoidAlgebra.single _ (1 : R)) = 1; simp
          rw [hc1, hc2, one_mul, mul_one, Nat.cast_succ]; ring
      have hTn : D (LaurentPolynomial.T n) = (n : R) * D (LaurentPolynomial.T 1) := by
        cases n with
        | ofNat k =>
          change D (LaurentPolynomial.T (k : ℤ)) = ((k : ℤ) : R) * D (LaurentPolynomial.T 1)
          rw [Int.cast_natCast]
          exact hpos k
        | negSucc k =>
          have hmul : (LaurentPolynomial.T (Int.negSucc k) : GmHopf R) *
              LaurentPolynomial.T ((k + 1 : ℕ) : ℤ) = 1 := by
            rw [← LaurentPolynomial.T_add]
            have : Int.negSucc k + ((k + 1 : ℕ) : ℤ) = 0 := by omega
            rw [this, LaurentPolynomial.T_zero]
          have hd := congrArg D hmul
          rw [D.apply_one, D.apply_mul] at hd
          have hc1 : Coalgebra.counit (R := R) (LaurentPolynomial.T (Int.negSucc k) : GmHopf R) = 1 := by
            change Coalgebra.counit (R := R) (AddMonoidAlgebra.single _ (1 : R)) = 1; simp
          have hc2 : Coalgebra.counit (R := R) (LaurentPolynomial.T ((k + 1 : ℕ) : ℤ) : GmHopf R) = 1 := by
            change Coalgebra.counit (R := R) (AddMonoidAlgebra.single _ (1 : R)) = 1; simp
          rw [hc1, hc2, one_mul, mul_one, hpos (k + 1)] at hd
          have hcast : ((Int.negSucc k : ℤ) : R) = -(((k + 1 : ℕ) : R)) := by
            rw [Int.negSucc_eq]; push_cast; ring
          rw [hcast]
          have hval : D (LaurentPolynomial.T (Int.negSucc k)) =
              -(((k + 1 : ℕ) : R) * D (LaurentPolynomial.T 1)) :=
            eq_neg_of_add_eq_zero_right hd
          rw [hval, neg_mul]
      change (AddMonoidAlgebra.single n c).coeff.sum
          (fun k x => x * ((k : R) * D (LaurentPolynomial.T 1))) =
        D (AddMonoidAlgebra.single n c)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by ring),
        hsingle, map_smul, smul_eq_mul, hTn]
  right_inv r := by
    change (AddMonoidAlgebra.single (1 : ℤ) (1 : R)).coeff.sum
        (fun n c => c * ((n : R) * r)) = r
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by ring)]
    simp

/-- Product of two `inr`-valued matrices over `DualNumbers R` is zero. -/
private lemma inr_matrix_mul_inr_matrix {n : Type} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n R) :
    X.map (TrivSqZeroExt.inr (R := R) (M := R)) *
      Y.map (TrivSqZeroExt.inr (R := R) (M := R)) = 0 := by
  apply Matrix.ext; intro i j
  simp [Matrix.mul_apply, TrivSqZeroExt.inr_mul_inr]

/-- First-order expansion of the determinant over dual numbers:
`det(I + ε X) = 1 + ε · trace(X)` in `DualNumbers R = R[ε]`. -/
lemma det_one_add_inr_matrix {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n R) :
    (1 + X.map (TrivSqZeroExt.inr (R := R) (M := R))).det =
      TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr X.trace := by
  rw [Matrix.det_apply]
  have hprod : ∀ σ : Equiv.Perm n,
      (∏ i : n, (1 + X.map (TrivSqZeroExt.inr (R := R) (M := R))) (σ i) i) =
        if σ = 1 then TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr X.trace else 0 := by
    intro σ
    by_cases hσ : σ = 1
    · subst hσ
      simp only [↓reduceIte]
      have hdiag : ∀ s : Finset n,
          (∏ i ∈ s, (TrivSqZeroExt.inl (1 : R) + TrivSqZeroExt.inr (X i i))) =
            TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (∑ i ∈ s, X i i) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ih]
          ext
          · simp
          · simp [add_comm]
      have h1 : ∀ i : n, (1 + X.map (TrivSqZeroExt.inr (R := R) (M := R))) i i =
          TrivSqZeroExt.inl (1 : R) + TrivSqZeroExt.inr (X i i) := fun i => by
        simp
      simpa only [Equiv.Perm.one_apply, h1, Matrix.trace, Matrix.diag] using hdiag Finset.univ
    · simp only [hσ, ↓reduceIte]
      have hex : ∃ i₁ : n, σ i₁ ≠ i₁ := by
        by_contra hall
        push Not at hall
        exact hσ (Equiv.ext hall)
      obtain ⟨i₁, hi₁⟩ := hex
      let i₂ : n := σ i₁
      have hi₁₂ : i₂ ≠ i₁ := hi₁
      have hi₂ : σ i₂ ≠ i₂ := fun h => hi₁ (σ.injective h)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₁) _
        (Finset.mem_erase.mpr ⟨hi₁₂, Finset.mem_univ i₂⟩)]
      rw [← mul_assoc]
      have hf₁ : (1 + X.map (TrivSqZeroExt.inr (R := R) (M := R))) (σ i₁) i₁ =
          TrivSqZeroExt.inr (X (σ i₁) i₁) := by
        simp [hi₁]
      have hf₂ : (1 + X.map (TrivSqZeroExt.inr (R := R) (M := R))) (σ i₂) i₂ =
          TrivSqZeroExt.inr (X (σ i₂) i₂) := by
        simp [hi₂]
      rw [hf₁, hf₂, TrivSqZeroExt.inr_mul_inr, zero_mul]
  rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
  · rw [Equiv.Perm.sign_one, Units.smul_def, Units.val_one, one_zsmul, hprod 1]
    simp
  · intro σ _ hσ
    rw [hprod σ]
    simp [hσ]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every matrix `I + ε X` over `DualNumbers R` is invertible, with inverse `I - ε X`. -/
def dualOneAddMatrix {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n R) :
    Matrix.GeneralLinearGroup n (DualNumbers R) where
  val := 1 + X.map (TrivSqZeroExt.inr (R := R) (M := R))
  inv := 1 + (-X).map (TrivSqZeroExt.inr (R := R) (M := R))
  val_inv := by
    simp only [mul_add, add_mul, one_mul, mul_one, inr_matrix_mul_inr_matrix, add_zero]
    have hneg : (-X).map (TrivSqZeroExt.inr (R := R) (M := R)) =
        -(X.map (TrivSqZeroExt.inr (R := R) (M := R))) := by
      apply Matrix.ext; intro i j; simp
    rw [hneg]; abel
  inv_val := by
    simp only [mul_add, add_mul, one_mul, mul_one, inr_matrix_mul_inr_matrix, add_zero]
    have hneg : (-X).map (TrivSqZeroExt.inr (R := R) (M := R)) =
        -(X.map (TrivSqZeroExt.inr (R := R) (M := R))) := by
      apply Matrix.ext; intro i j; simp
    rw [hneg]; abel

lemma dualOneAddMatrix_mul {n : Type} [Fintype n] [DecidableEq n] (X Y : Matrix n n R) :
    dualOneAddMatrix R X * dualOneAddMatrix R Y = dualOneAddMatrix R (X + Y) := by
  apply Units.ext
  change (1 + X.map (TrivSqZeroExt.inr (R := R) (M := R))) *
      (1 + Y.map (TrivSqZeroExt.inr (R := R) (M := R))) =
    1 + (X + Y).map (TrivSqZeroExt.inr (R := R) (M := R))
  simp only [mul_add, add_mul, one_mul, mul_one, inr_matrix_mul_inr_matrix, add_zero]
  have hadd : (X + Y).map (TrivSqZeroExt.inr (R := R) (M := R)) =
      X.map (TrivSqZeroExt.inr (R := R) (M := R)) +
        Y.map (TrivSqZeroExt.inr (R := R) (M := R)) := by
    apply Matrix.ext; intro i j; simp
  rw [hadd]; abel

/-- Helper: functoriality of `GLHopf.pointsEquiv` along `fst : R[ε] →ₐ[R] R`. -/
private lemma glPointsEquiv_dualEvalZero {n : Type} [Fintype n] [DecidableEq n]
    (g : Points (GLScheme R n) (dualSpec R)) :
    ((GLHopf.pointsEquiv R R n)
      ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := R)).symm (dualEvalZero R g))).val =
    (((GLHopf.pointsEquiv R (DualNumbers R) n)
      ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := DualNumbers R)).symm g)).val).map
      (TrivSqZeroExt.fst (R := R) (M := R)) := by
  let f := ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := DualNumbers R)).symm g).ofConv
  have hf : Spec.mapMulEquiv (WithConv.toConv f) = g :=
    (Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := DualNumbers R)).apply_symm_apply g
  have hcomp : (Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := R)).symm (dualEvalZero R g) =
      WithConv.toConv ((TrivSqZeroExt.fstHom R R R).comp f) := by
    apply (Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := R)).injective
    rw [MulEquiv.apply_symm_apply, ← hf]
    ext1
    change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom ((TrivSqZeroExt.fstHom R R R).comp f).toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  rw [hcomp]
  apply Matrix.ext; intro i j
  rfl

/-- Over any commutative ring `R`, the tangent group of `GL_n` is isomorphic, as a group, to the
additive group of `Matrix n n R` via `X ↦ I + ε X`. (No Lie bracket, i.e. no identification with
`gl_n` as a Lie algebra, is proved.) -/
noncomputable def TangentGroup.glEquiv {n : Type} [Fintype n] [DecidableEq n] :
    Multiplicative (Matrix n n R) ≃* TangentGroup R (GLScheme R n) where
  toFun X :=
    let g := Spec.mapMulEquiv
      ((GLHopf.pointsEquiv R (DualNumbers R) n).symm
        (dualOneAddMatrix R (Multiplicative.toAdd X)))
    ⟨g, by
      rw [mem_tangentGroup_iff]
      apply (Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := R)).symm.injective
      rw [map_one]
      apply (GLHopf.pointsEquiv R R n).injective
      rw [map_one]
      apply Units.ext; apply Matrix.ext; intro i j
      have h := congrFun (congrFun (glPointsEquiv_dualEvalZero R g) i) j
      rw [h]
      dsimp [g]
      rw [MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply]
      change TrivSqZeroExt.fst
          (((1 : Matrix n n (DualNumbers R)) +
            (Multiplicative.toAdd X).map (TrivSqZeroExt.inr (R := R) (M := R))) i j) =
        (1 : Matrix n n R) i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩
  invFun g :=
    let M := GLHopf.pointsEquiv R (DualNumbers R) n
      ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := DualNumbers R)).symm g.1)
    Multiplicative.ofAdd (M.val.map (TrivSqZeroExt.snd (R := R) (M := R)))
  left_inv X := by
    apply Multiplicative.toAdd.injective
    apply Matrix.ext; intro i j
    simp only [toAdd_ofAdd, MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply]
    change TrivSqZeroExt.snd
        (((1 : Matrix n n (DualNumbers R)) +
          (Multiplicative.toAdd X).map (TrivSqZeroExt.inr (R := R) (M := R))) i j) =
      Multiplicative.toAdd X i j
    by_cases hij : i = j <;> simp [hij]
  right_inv g := by
    ext1
    apply (Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := DualNumbers R)).symm.injective
    rw [MulEquiv.symm_apply_apply]
    apply (GLHopf.pointsEquiv R (DualNumbers R) n).injective
    rw [MulEquiv.apply_symm_apply]
    apply Units.ext; apply Matrix.ext; intro i j
    have hfst : ((GLHopf.pointsEquiv R (DualNumbers R) n)
        ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := DualNumbers R)).symm g.1)).val.map
        (TrivSqZeroExt.fst (R := R) (M := R)) = 1 := by
      rw [← glPointsEquiv_dualEvalZero R g.1, (mem_tangentGroup_iff R g.1).mp g.2, map_one, map_one]
      rfl
    have hfst_ij := congrFun (congrFun hfst i) j
    change ((1 : Matrix n n (DualNumbers R)) +
      (((GLHopf.pointsEquiv R (DualNumbers R) n)
        ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := DualNumbers R)).symm g.1)).val.map
        (TrivSqZeroExt.snd (R := R) (M := R))).map
        (TrivSqZeroExt.inr (R := R) (M := R))) i j = _
    ext
    · by_cases hij : i = j
      · subst hij
        simpa [Matrix.one_apply] using hfst_ij.symm
      · simpa [Matrix.one_apply, hij] using hfst_ij.symm
    · by_cases hij : i = j <;> simp [hij]
  map_mul' X Y := by
    ext1
    change Spec.mapMulEquiv ((GLHopf.pointsEquiv R (DualNumbers R) n).symm
        (dualOneAddMatrix R (Multiplicative.toAdd X + Multiplicative.toAdd Y))) =
      Spec.mapMulEquiv ((GLHopf.pointsEquiv R (DualNumbers R) n).symm
        (dualOneAddMatrix R (Multiplicative.toAdd X))) *
      Spec.mapMulEquiv ((GLHopf.pointsEquiv R (DualNumbers R) n).symm
        (dualOneAddMatrix R (Multiplicative.toAdd Y)))
    rw [← dualOneAddMatrix_mul, map_mul, map_mul]

/-- The `R`-submodule `sl_n(R) = {X : Matrix n n R | X.trace = 0}` of trace-zero matrices. -/
def slMatrix (R : Type u) [CommRing R] (n : Type) [Fintype n] [DecidableEq n] :
    Submodule R (Matrix n n R) :=
  LinearMap.ker (Matrix.traceLinearMap n R R)

/-- Helper: functoriality of `SLHopf.pointsEquiv` along `fst : R[ε] →ₐ[R] R`. -/
private lemma slPointsEquiv_dualEvalZero {n : Type} [Fintype n] [DecidableEq n]
    (g : Points ((Spec ↧(SLHopf R n)).asOver (Spec ↧R)) (dualSpec R)) :
    ((SLHopf.pointsEquiv R R n)
      ((Spec.mapMulEquiv (R := R) (S := SLHopf R n) (T := R)).symm (dualEvalZero R g))).1 =
    (((SLHopf.pointsEquiv R (DualNumbers R) n)
      ((Spec.mapMulEquiv (R := R) (S := SLHopf R n) (T := DualNumbers R)).symm g)).1).map
      (TrivSqZeroExt.fst (R := R) (M := R)) := by
  let f := ((Spec.mapMulEquiv (R := R) (S := SLHopf R n) (T := DualNumbers R)).symm g).ofConv
  have hf : Spec.mapMulEquiv (WithConv.toConv f) = g :=
    (Spec.mapMulEquiv (R := R) (S := SLHopf R n) (T := DualNumbers R)).apply_symm_apply g
  have hcomp : (Spec.mapMulEquiv (R := R) (S := SLHopf R n) (T := R)).symm (dualEvalZero R g) =
      WithConv.toConv ((TrivSqZeroExt.fstHom R R R).comp f) := by
    apply (Spec.mapMulEquiv (R := R) (S := SLHopf R n) (T := R)).injective
    rw [MulEquiv.apply_symm_apply, ← hf]
    ext1
    change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom ((TrivSqZeroExt.fstHom R R R).comp f).toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  rw [hcomp]
  apply Matrix.ext; intro i j
  rfl

/-- Every trace-zero matrix `X ∈ sl_n(R)` defines an element `I + ε X ∈ SL_n(R[ε])`. -/
def dualOneAddSLMatrix {n : Type} [Fintype n] [DecidableEq n] (X : slMatrix R n) :
    Matrix.SpecialLinearGroup n (DualNumbers R) :=
  ⟨1 + X.1.map (TrivSqZeroExt.inr (R := R) (M := R)), by
    rw [det_one_add_inr_matrix]
    have htr : X.1.trace = 0 := LinearMap.mem_ker.mp X.2
    rw [htr, TrivSqZeroExt.inr_zero, add_zero]
    rfl⟩

/-- Over any commutative ring `R`, the tangent group of `SL_n` is isomorphic, as a group, to the
additive group of trace-zero matrices via `X ↦ I + ε X`. (No Lie bracket is involved.) -/
noncomputable def TangentGroup.slEquiv {n : Type} [Fintype n] [DecidableEq n] :
    Multiplicative (slMatrix R n) ≃* TangentGroup R ((Spec ↧(SLHopf R n)).asOver (Spec ↧R)) where
  toFun X :=
    let g := Spec.mapMulEquiv
      ((SLHopf.pointsEquiv R (DualNumbers R) n).symm
        (dualOneAddSLMatrix R (Multiplicative.toAdd X)))
    ⟨g, by
      rw [mem_tangentGroup_iff]
      apply (Spec.mapMulEquiv (R := R) (S := SLHopf R n) (T := R)).symm.injective
      rw [map_one]
      apply (SLHopf.pointsEquiv R R n).injective
      rw [map_one]
      apply Subtype.ext; apply Matrix.ext; intro i j
      have h := congrFun (congrFun (slPointsEquiv_dualEvalZero R g) i) j
      rw [h]
      dsimp [g]
      rw [MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply]
      change TrivSqZeroExt.fst
          (((1 : Matrix n n (DualNumbers R)) +
            (Multiplicative.toAdd X).1.map (TrivSqZeroExt.inr (R := R) (M := R))) i j) =
        (1 : Matrix n n R) i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩
  invFun g :=
    let M := SLHopf.pointsEquiv R (DualNumbers R) n
      ((Spec.mapMulEquiv (R := R) (S := SLHopf R n) (T := DualNumbers R)).symm g.1)
    let X : Matrix n n R := M.1.map (TrivSqZeroExt.snd (R := R) (M := R))
    have hfst : M.1.map (TrivSqZeroExt.fst (R := R) (M := R)) = 1 := by
      rw [← slPointsEquiv_dualEvalZero R g.1, (mem_tangentGroup_iff R g.1).mp g.2, map_one, map_one]
      rfl
    have hMeq : M.1 = 1 + X.map (TrivSqZeroExt.inr (R := R) (M := R)) := by
      apply Matrix.ext; intro i j
      have hfst_ij := congrFun (congrFun hfst i) j
      ext
      · by_cases hij : i = j
        · subst hij; simpa [Matrix.one_apply, X] using hfst_ij
        · simpa [Matrix.one_apply, hij, X] using hfst_ij
      · by_cases hij : i = j <;> simp [hij, X]
    have htr : X ∈ slMatrix R n := by
      rw [slMatrix, LinearMap.mem_ker]
      have hdet : M.1.det = 1 := M.2
      rw [hMeq, det_one_add_inr_matrix] at hdet
      have hsnd := congrArg (TrivSqZeroExt.snd (R := R) (M := R)) hdet
      simpa using hsnd
    Multiplicative.ofAdd ⟨X, htr⟩
  left_inv X := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext; apply Matrix.ext; intro i j
    simp only [toAdd_ofAdd, MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply]
    change TrivSqZeroExt.snd
        (((1 : Matrix n n (DualNumbers R)) +
          (Multiplicative.toAdd X).1.map (TrivSqZeroExt.inr (R := R) (M := R))) i j) =
      (Multiplicative.toAdd X).1 i j
    by_cases hij : i = j <;> simp [hij]
  right_inv g := by
    ext1
    apply (Spec.mapMulEquiv (R := R) (S := SLHopf R n) (T := DualNumbers R)).symm.injective
    rw [MulEquiv.symm_apply_apply]
    apply (SLHopf.pointsEquiv R (DualNumbers R) n).injective
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext; apply Matrix.ext; intro i j
    have hfst : ((SLHopf.pointsEquiv R (DualNumbers R) n)
        ((Spec.mapMulEquiv (R := R) (S := SLHopf R n) (T := DualNumbers R)).symm g.1)).1.map
        (TrivSqZeroExt.fst (R := R) (M := R)) = 1 := by
      rw [← slPointsEquiv_dualEvalZero R g.1, (mem_tangentGroup_iff R g.1).mp g.2, map_one, map_one]
      rfl
    have hfst_ij := congrFun (congrFun hfst i) j
    change ((1 : Matrix n n (DualNumbers R)) +
      (((SLHopf.pointsEquiv R (DualNumbers R) n)
        ((Spec.mapMulEquiv (R := R) (S := SLHopf R n) (T := DualNumbers R)).symm g.1)).1.map
        (TrivSqZeroExt.snd (R := R) (M := R))).map
        (TrivSqZeroExt.inr (R := R) (M := R))) i j = _
    ext
    · by_cases hij : i = j
      · subst hij; simpa [Matrix.one_apply] using hfst_ij.symm
      · simpa [Matrix.one_apply, hij] using hfst_ij.symm
    · by_cases hij : i = j <;> simp [hij]
  map_mul' X Y := by
    ext1
    change Spec.mapMulEquiv ((SLHopf.pointsEquiv R (DualNumbers R) n).symm
        (dualOneAddSLMatrix R (Multiplicative.toAdd X + Multiplicative.toAdd Y))) =
      Spec.mapMulEquiv ((SLHopf.pointsEquiv R (DualNumbers R) n).symm
        (dualOneAddSLMatrix R (Multiplicative.toAdd X))) *
      Spec.mapMulEquiv ((SLHopf.pointsEquiv R (DualNumbers R) n).symm
        (dualOneAddSLMatrix R (Multiplicative.toAdd Y)))
    rw [← map_mul, ← map_mul]
    congr 2
    apply Subtype.ext
    change (1 + ((Multiplicative.toAdd X).1 + (Multiplicative.toAdd Y).1).map TrivSqZeroExt.inr) =
      (1 + (Multiplicative.toAdd X).1.map TrivSqZeroExt.inr) *
        (1 + (Multiplicative.toAdd Y).1.map TrivSqZeroExt.inr)
    exact (congrArg Units.val (dualOneAddMatrix_mul R
      (Multiplicative.toAdd X).1 (Multiplicative.toAdd Y).1)).symm

end ExplicitTangentGroupebras

end GroupScheme

end AlgebraicGeometry
