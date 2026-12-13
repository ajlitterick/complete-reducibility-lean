/-
Copyright (c) 2026 Alastair Litterick, Antigravity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Workbench.CompleteReducibility.Linear
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Characters, cocharacters, diagonalisable group schemes, and tori

This file develops the theory of characters `X*(G)`, cocharacters `Y(G)`, diagonalisable group
schemes `D_R(M) = Spec R[M]`, and split tori (over a commutative ring) and tori (over a field, as
group schemes that become split after base change to `AlgebraicClosure K`):

* `Character R G`: the additive commutative group `X*(G) = Hom_{Grp/R}(G, 𝔾ₘ)`.
* `Cocharacter R G`: the type `Y(G) = Hom_{Grp/R}(𝔾ₘ, G)` of cocharacters of `G`, carrying an
  `AddCommGroup` structure when `G` is commutative, a conjugation action of `G(R)`, and evaluation
  on `T`-points.
* `Character.equivGroupLike`: canonical bijection `X*(Spec A) ≃ GroupLike R A`.
* `groupLikeAddMonoidAlgebraEquiv`: over any integral domain `R` (e.g. `ℤ`, a DVR, or any field),
  the group-like elements of `R[M]` are precisely `{single m 1 | m : M}`.
* `Character.gmEquivInt`: over any integral domain `R`, `End_{Grp/R}(𝔾ₘ) ≃+ ℤ`.
* `charCocharPairing`: the canonical pairing `⟨χ, c⟩ : X*(G) × Y(G) → ℤ` over any integral domain.
* `DiagScheme R M`: the diagonalisable group scheme `D_R(M) = Spec R[M]` for an abelian group `M`,
  with `X*(D_R(M)) ≃ M` over any integral domain `R`.
* `SplitTorus R r`, `IsSplitTorus`, `IsTorus`: split tori, and the definition of a torus over a
  field `K` as a group scheme whose base change to `AlgebraicClosure K` is split. (Nothing is proved
  about tori beyond `isSplitTorus_splitTorus` and `isSplitTorus_gm`.)
* `GL.cocharOfWeights`: explicit cocharacter `t ↦ diag(t^{w_1}, ..., t^{w_n})` into `GL_n`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct

namespace AlgebraicGeometry

namespace GroupScheme

universe u

/-! ### Helper `IsMonHom` instances for morphisms into commutative group schemes -/

section CommMonHom

variable {S : Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H]

/-- The trivial (constant identity) morphism `1 : G ⟶ H` is a monoid homomorphism. -/
instance instIsMonHomOne : IsMonHom (1 : G ⟶ H) where
  one_hom := by
    change MonObj.one (X := G) ≫ toUnit G ≫ MonObj.one (X := H) = MonObj.one (X := H)
    rw [← Category.assoc, toUnit_unique (MonObj.one (X := G) ≫ toUnit G) (𝟙 _), Category.id_comp]
  mul_hom := by
    change MonObj.mul (X := G) ≫ toUnit G ≫ MonObj.one (X := H) =
      ((toUnit G ≫ MonObj.one (X := H)) ⊗ₘ (toUnit G ≫ MonObj.one (X := H))) ≫ MonObj.mul (X := H)
    rw [← Category.assoc, toUnit_unique (MonObj.mul (X := G) ≫ toUnit G) (toUnit (G ⊗ G))]
    have h1 : (toUnit G ⊗ₘ toUnit G) ≫ (MonObj.one (X := H) ⊗ₘ MonObj.one (X := H)) =
        (toUnit (G ⊗ G) ≫ (λ_ (𝟙_ (Over S))).inv) ≫ (MonObj.one (X := H) ⊗ₘ MonObj.one (X := H)) := by
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> exact toUnit_unique _ _
    rw [← MonoidalCategory.tensorHom_comp_tensorHom, h1, Category.assoc, Category.assoc]
    congr 1
    have h2 : (MonObj.one (X := H) ⊗ₘ MonObj.one (X := H)) ≫ MonObj.mul (X := H) =
        (λ_ (𝟙_ (Over S))).hom ≫ MonObj.one (X := H) := by
      have : MonObj.one (X := H) ⊗ₘ MonObj.one (X := H) =
          (MonObj.one (X := H) ▷ 𝟙_ (Over S)) ≫ (H ◁ MonObj.one (X := H)) := by
        rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
          MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
      rw [this, Category.assoc, MonObj.mul_one, MonoidalCategory.rightUnitor_naturality,
        MonoidalCategory.unitors_equal]
    rw [h2, Iso.inv_hom_id_assoc]

/-- The pointwise product of two group scheme homomorphisms into a commutative group scheme
is again a group scheme homomorphism. -/
instance instIsMonHomMul [IsCommMonObj H] (f g : G ⟶ H) [IsMonHom f] [IsMonHom g] :
    IsMonHom (f * g) where
  one_hom := by
    rw [MonObj.comp_mul, IsMonHom.one_hom, IsMonHom.one_hom]
    change (1 : Points H (𝟙_ (Over S))) * 1 = 1
    simp
  mul_hom := by
    have hL : MonObj.mul (X := G) ≫ (f * g) = (fst G G ≫ f) * (snd G G ≫ f) *
        ((fst G G ≫ g) * (snd G G ≫ g)) := by
      rw [MonObj.comp_mul, IsMonHom.mul_hom (f := f), IsMonHom.mul_hom (f := g)]
      have hf : (f ⊗ₘ f) ≫ MonObj.mul (X := H) = (fst G G ≫ f) * (snd G G ≫ f) := by
        change (f ⊗ₘ f) ≫ MonObj.mul = lift (fst G G ≫ f) (snd G G ≫ f) ≫ MonObj.mul
        congr 1
      have hg : (g ⊗ₘ g) ≫ MonObj.mul (X := H) = (fst G G ≫ g) * (snd G G ≫ g) := by
        change (g ⊗ₘ g) ≫ MonObj.mul = lift (fst G G ≫ g) (snd G G ≫ g) ≫ MonObj.mul
        congr 1
      rw [hf, hg]
    have hR : ((f * g) ⊗ₘ (f * g)) ≫ MonObj.mul (X := H) =
        ((fst G G ≫ f) * (fst G G ≫ g)) * ((snd G G ≫ f) * (snd G G ≫ g)) := by
      have h1 : ((f * g) ⊗ₘ (f * g)) ≫ MonObj.mul (X := H) =
          (fst G G ≫ (f * g)) * (snd G G ≫ (f * g)) := by
        change ((f * g) ⊗ₘ (f * g)) ≫ MonObj.mul =
          lift (fst G G ≫ (f * g)) (snd G G ≫ (f * g)) ≫ MonObj.mul
        congr 1
      rw [h1, MonObj.comp_mul, MonObj.comp_mul]
    rw [hL, hR]
    let _ : CommGroup (Points H (G ⊗ G)) := inferInstance
    ac_rfl

end CommMonHom

/-! ### Characters `X*(G)` and Cocharacters `Y(G)` -/

section CharactersCocharacters

variable (R : Type u) [CommRing R]

/-- A character of a group scheme `G` over `Spec R` is a group scheme homomorphism `G ⟶ 𝔾ₘ`. -/
structure Character (G : Over (Spec ↧R)) [GrpObj G] where
  hom : G ⟶ Gm R
  [isMonHom : IsMonHom hom]

attribute [instance] Character.isMonHom

/-- A cocharacter (one-parameter subgroup) of a group scheme `G` over `Spec R` is a group scheme
homomorphism `𝔾ₘ ⟶ G`. -/
structure Cocharacter (G : Over (Spec ↧R)) [GrpObj G] where
  hom : Gm R ⟶ G
  [isMonHom : IsMonHom hom]

attribute [instance] Cocharacter.isMonHom

@[ext]
lemma Character.ext {G : Over (Spec ↧R)} [GrpObj G] {χ₁ χ₂ : Character R G}
    (h : χ₁.hom = χ₂.hom) : χ₁ = χ₂ := by
  cases χ₁; cases χ₂; congr

@[ext]
lemma Cocharacter.ext {G : Over (Spec ↧R)} [GrpObj G] {c₁ c₂ : Cocharacter R G}
    (h : c₁.hom = c₂.hom) : c₁ = c₂ := by
  cases c₁; cases c₂; congr

/-- `Gm R` is a commutative group scheme (since `R[T, T⁻¹]` is cocommutative). -/
instance instIsCocommGmHopf : Coalgebra.IsCocomm R (GmHopf R) :=
  inferInstanceAs (Coalgebra.IsCocomm R (AddMonoidAlgebra R ℤ))

instance instIsCommMonObjGm : IsCommMonObj (Gm R) :=
  inferInstance

noncomputable instance instZeroCharacter (G : Over (Spec ↧R)) [GrpObj G] :
    Zero (Character R G) := ⟨⟨1⟩⟩

noncomputable instance instAddCharacter (G : Over (Spec ↧R)) [GrpObj G] :
    Add (Character R G) := ⟨fun χ₁ χ₂ => ⟨χ₁.hom * χ₂.hom⟩⟩

noncomputable instance instNegCharacter (G : Over (Spec ↧R)) [GrpObj G] :
    Neg (Character R G) := ⟨fun χ => ⟨χ.hom⁻¹⟩⟩

/-- Since `𝔾ₘ` is commutative, characters `X*(G)` form an additive commutative group under
pointwise multiplication of morphisms `G ⟶ 𝔾ₘ`. -/
noncomputable instance instAddCommGroupCharacter (G : Over (Spec ↧R)) [GrpObj G] :
    AddCommGroup (Character R G) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := Character.ext R (mul_assoc a.hom b.hom c.hom)
  zero_add a := Character.ext R (one_mul a.hom)
  add_zero a := Character.ext R (mul_one a.hom)
  neg_add_cancel a := Character.ext R (inv_mul_cancel a.hom)
  add_comm a b := Character.ext R (mul_comm a.hom b.hom)

@[simp]
lemma Character.zero_hom {G : Over (Spec ↧R)} [GrpObj G] :
    (0 : Character R G).hom = 1 := rfl

@[simp]
lemma Character.add_hom {G : Over (Spec ↧R)} [GrpObj G] (χ₁ χ₂ : Character R G) :
    (χ₁ + χ₂).hom = χ₁.hom * χ₂.hom := rfl

@[simp]
lemma Character.neg_hom {G : Over (Spec ↧R)} [GrpObj G] (χ : Character R G) :
    (-χ).hom = χ.hom⁻¹ := rfl

noncomputable instance instZeroCocharacter (T : Over (Spec ↧R)) [GrpObj T] [IsCommMonObj T] :
    Zero (Cocharacter R T) := ⟨⟨1⟩⟩

noncomputable instance instAddCocharacter (T : Over (Spec ↧R)) [GrpObj T] [IsCommMonObj T] :
    Add (Cocharacter R T) := ⟨fun c₁ c₂ => ⟨c₁.hom * c₂.hom⟩⟩

noncomputable instance instNegCocharacter (T : Over (Spec ↧R)) [GrpObj T] [IsCommMonObj T] :
    Neg (Cocharacter R T) := ⟨fun c => ⟨c.hom⁻¹⟩⟩

/-- When `T` is a commutative group scheme, cocharacters `Y(T)` form an additive commutative group
under pointwise multiplication of morphisms `𝔾ₘ ⟶ T`. -/
noncomputable instance instAddCommGroupCocharacter (T : Over (Spec ↧R)) [GrpObj T] [IsCommMonObj T] :
    AddCommGroup (Cocharacter R T) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := Cocharacter.ext R (mul_assoc a.hom b.hom c.hom)
  zero_add a := Cocharacter.ext R (one_mul a.hom)
  add_zero a := Cocharacter.ext R (mul_one a.hom)
  neg_add_cancel a := Cocharacter.ext R (inv_mul_cancel a.hom)
  add_comm a b := Cocharacter.ext R (mul_comm a.hom b.hom)

/-- Pushforward of a cocharacter along a group scheme homomorphism `φ : G ⟶ H`. -/
noncomputable def Cocharacter.map {G H : Over (Spec ↧R)} [GrpObj G] [GrpObj H]
    (φ : G ⟶ H) [IsMonHom φ] (c : Cocharacter R G) : Cocharacter R H :=
  ⟨c.hom ≫ φ⟩

/-- Pullback of a character along a group scheme homomorphism `φ : G ⟶ H`. -/
noncomputable def Character.comap {G H : Over (Spec ↧R)} [GrpObj G] [GrpObj H]
    (φ : G ⟶ H) [IsMonHom φ] : Character R H →+ Character R G where
  toFun χ := ⟨φ ≫ χ.hom⟩
  map_zero' := by ext; simp [MonObj.comp_one]
  map_add' χ₁ χ₂ := by ext; simp [MonObj.comp_mul]

/-- The inverse (opposite) cocharacter `-c : t ↦ c(t)⁻¹` (defined even for non-commutative `G`). -/
noncomputable def Cocharacter.neg {G : Over (Spec ↧R)} [GrpObj G] (c : Cocharacter R G) :
    Cocharacter R G :=
  ⟨Gm.powHom R (-1) ≫ c.hom⟩

/-- Conjugation of a cocharacter `c : 𝔾ₘ ⟶ G` by a rational point `g : kPoints G`:
`(g • c)(t) = g * c(t) * g⁻¹`. -/
noncomputable def Cocharacter.conj {G : Over (Spec ↧R)} [GrpObj G]
    (g : kPoints G) (c : Cocharacter R G) : Cocharacter R G :=
  ⟨c.hom ≫ conjBy g⟩

/-- Evaluation of a cocharacter `c : 𝔾ₘ ⟶ G` on `T`-points: `Tˣ →* G(T)`. -/
noncomputable def Cocharacter.evalPoints {G : Over (Spec ↧R)} [GrpObj G]
    (c : Cocharacter R G) (T : Type u) [CommRing T] [Algebra R T] :
    Tˣ →* Points G ((Spec ↧T).asOver (Spec ↧R)) :=
  (homPoints c.hom ((Spec ↧T).asOver (Spec ↧R))).comp
    ((affinePointsEquiv (R := R) (A := GmHopf R) (T := T)).toMonoidHom.comp
      (Gm.pointsEquiv R T).symm.toMonoidHom)

end CharactersCocharacters

/-! ### Group-like elements of `R[M]` over an integral domain and `X*(Spec A) ≃ GroupLike R A` -/

section GroupLikeAndPairing

variable (R : Type u) [CommRing R]

/-- Every group-like element `a ∈ GroupLike R A` induces a bialgebra homomorphism
`GmHopf R →ₐc[R] A` sending `T 1 ↦ a`. -/
noncomputable def bialgHomOfGroupLike {A : Type u} [CommRing A] [HopfAlgebra R A]
    (a : GroupLike R A) : GmHopf R →ₐc[R] A :=
  let φ : GmHopf R →ₐ[R] A := GmHopf.evalUnit R (GroupLike.toUnits R a)
  have hφ1 : φ (LaurentPolynomial.T 1) = (a : A) := by
    simp [φ]
  { __ := φ
    map_smul' := fun r x => map_smul φ r x
    counit_comp := by
      have h : (Bialgebra.counitAlgHom R A).comp φ = Bialgebra.counitAlgHom R (GmHopf R) := by
        apply GmHopf.algHom_ext R
        simp only [AlgHom.comp_apply, hφ1, Bialgebra.counitAlgHom_apply]
        rw [a.isGroupLikeElem_val.counit_eq_one]
        change (1 : R) = Coalgebra.counit (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R))
        simp
      exact congrArg AlgHom.toLinearMap h
    map_comp_comul := by
      have h : (Bialgebra.comulAlgHom R A).comp φ =
          (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom R (GmHopf R)) := by
        apply GmHopf.algHom_ext R
        simp only [AlgHom.comp_apply, hφ1, Bialgebra.comulAlgHom_apply]
        rw [a.isGroupLikeElem_val.comul_eq_tmul_self]
        change (a : A) ⊗ₜ[R] (a : A) = Algebra.TensorProduct.map φ φ
          (Coalgebra.comul (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R)))
        rw [AddMonoidAlgebra.comul_single]
        change (a : A) ⊗ₜ[R] (a : A) = Algebra.TensorProduct.map φ φ
          (LaurentPolynomial.T 1 ⊗ₜ[R] LaurentPolynomial.T 1)
        rw [Algebra.TensorProduct.map_tmul, hφ1]
      apply LinearMap.ext; intro x
      exact (AlgHom.congr_fun h x).symm }

/-- The group scheme homomorphism `Spec A ⟶ Spec B` over `Spec R` induced by a Hopf algebra
morphism `ψ : B ⟶ A`. -/
noncomputable def hopfSpecHom {A B : Type u} [CommRing A] [CommRing B]
    [HopfAlgebra R A] [HopfAlgebra R B]
    (ψ : CommHopfAlgCat.of R B ⟶ CommHopfAlgCat.of R A) :
    (Spec ↧A).asOver (Spec ↧R) ⟶ (Spec ↧B).asOver (Spec ↧R) :=
  ((hopfSpec ↧R).map ψ.op).hom.hom

instance instIsMonHomHopfSpecHom {A B : Type u} [CommRing A] [CommRing B]
    [HopfAlgebra R A] [HopfAlgebra R B]
    (ψ : CommHopfAlgCat.of R B ⟶ CommHopfAlgCat.of R A) :
    IsMonHom (hopfSpecHom R ψ) :=
  ((hopfSpec ↧R).map ψ.op).hom.isMonHom_hom

/-- Helper: lift a group scheme homomorphism `Spec A ⟶ Spec B` (with `[HopfAlgebra R A]` and
`[HopfAlgebra R B]`) to a morphism in `CommHopfAlgCat R`. -/
noncomputable def hopfSpecPreimage {A B : Type u} [CommRing A] [CommRing B]
    [HopfAlgebra R A] [HopfAlgebra R B]
    (f : (Spec ↧A).asOver (Spec ↧R) ⟶ (Spec ↧B).asOver (Spec ↧R)) [IsMonHom f] :
    CommHopfAlgCat.of R B ⟶ CommHopfAlgCat.of R A :=
  let g : (hopfSpec ↧R).obj (.op (CommHopfAlgCat.of R A)) ⟶
      (hopfSpec ↧R).obj (.op (CommHopfAlgCat.of R B)) :=
    InducedCategory.homMk { hom := f, isMonHom_hom := ‹IsMonHom f› }
  ((hopfSpec.fullyFaithful (R := ↧R)).preimage g).unop

@[simp]
lemma hopfSpec_map_preimage {A B : Type u} [CommRing A] [CommRing B]
    [HopfAlgebra R A] [HopfAlgebra R B]
    (f : (Spec ↧A).asOver (Spec ↧R) ⟶ (Spec ↧B).asOver (Spec ↧R)) [IsMonHom f] :
    hopfSpecHom R (hopfSpecPreimage R f) = f := by
  let g : (hopfSpec ↧R).obj (.op (CommHopfAlgCat.of R A)) ⟶
      (hopfSpec ↧R).obj (.op (CommHopfAlgCat.of R B)) :=
    InducedCategory.homMk { hom := f, isMonHom_hom := ‹IsMonHom f› }
  exact congrArg (fun m : (hopfSpec ↧R).obj (.op (CommHopfAlgCat.of R A)) ⟶
      (hopfSpec ↧R).obj (.op (CommHopfAlgCat.of R B)) => m.hom.hom)
    ((hopfSpec.fullyFaithful (R := ↧R)).map_preimage g)

@[simp]
lemma hopfSpecPreimage_map {A B : Type u} [CommRing A] [CommRing B]
    [HopfAlgebra R A] [HopfAlgebra R B]
    (ψ : CommHopfAlgCat.of R B ⟶ CommHopfAlgCat.of R A) :
    hopfSpecPreimage R (hopfSpecHom R ψ) = ψ :=
  congrArg Quiver.Hom.unop ((hopfSpec.fullyFaithful (R := ↧R)).preimage_map ψ.op)

/-- Canonical equivalence between characters of an affine group scheme `Spec A` over `Spec R`
and group-like elements `GroupLike R A`. -/
noncomputable def Character.equivGroupLike (A : Type u) [CommRing A] [HopfAlgebra R A] :
    Character R ((Spec ↧A).asOver (Spec ↧R)) ≃ GroupLike R A where
  toFun χ :=
    ⟨(hopfSpecPreimage R χ.hom).hom (LaurentPolynomial.T 1), by
      have hT : IsGroupLikeElem R (LaurentPolynomial.T 1 : GmHopf R) := by
        refine ⟨?_, ?_⟩
        · change Coalgebra.counit (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R)) = 1
          simp
        · change Coalgebra.comul (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R)) = _
          rw [AddMonoidAlgebra.comul_single]; rfl
      exact hT.map (hopfSpecPreimage R χ.hom).hom⟩
  invFun a :=
    let ψ : CommHopfAlgCat.of R (GmHopf R) ⟶ CommHopfAlgCat.of R A :=
      CommHopfAlgCat.ofHom (bialgHomOfGroupLike R a)
    ⟨hopfSpecHom R ψ⟩
  left_inv χ := by
    apply Character.ext
    dsimp only
    let ψ := hopfSpecPreimage R χ.hom
    have hT : IsGroupLikeElem R (LaurentPolynomial.T 1 : GmHopf R) :=
      ⟨by change Coalgebra.counit (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R)) = 1; simp,
       by change Coalgebra.comul (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R)) = _
          rw [AddMonoidAlgebra.comul_single]; rfl⟩
    have hψ : CommHopfAlgCat.ofHom (bialgHomOfGroupLike R
        ⟨ψ.hom (LaurentPolynomial.T 1), hT.map ψ.hom⟩) = ψ := by
      ext1
      apply BialgHom.coe_toAlgHom_injective
      apply GmHopf.algHom_ext R
      change (GmHopf.evalUnit R (GroupLike.toUnits R _)) (LaurentPolynomial.T 1) =
        ψ.hom (LaurentPolynomial.T 1)
      simp
    change hopfSpecHom R (CommHopfAlgCat.ofHom (bialgHomOfGroupLike R
        ⟨ψ.hom (LaurentPolynomial.T 1), hT.map ψ.hom⟩)) = χ.hom
    rw [hψ]
    exact hopfSpec_map_preimage R χ.hom
  right_inv a := by
    ext : 1
    let ψ : CommHopfAlgCat.of R (GmHopf R) ⟶ CommHopfAlgCat.of R A :=
      CommHopfAlgCat.ofHom (bialgHomOfGroupLike R a)
    change (hopfSpecPreimage R (hopfSpecHom R ψ)).hom (LaurentPolynomial.T 1) = (a : A)
    rw [hopfSpecPreimage_map]
    simp [ψ, bialgHomOfGroupLike]

/-- Over an integral domain `R`, every group-like element of the group algebra `AddMonoidAlgebra R M`
is a basis element `AddMonoidAlgebra.single m 1` for a unique `m : M`. -/
lemma eq_single_one_of_isGroupLikeElem [IsDomain R] {M : Type*} [AddGroup M]
    (f : AddMonoidAlgebra R M) (hf : IsGroupLikeElem R f) :
    ∃ m : M, f = AddMonoidAlgebra.single m 1 := by
  classical
  have hcoeff : ∀ m₁ m₂ : M, (if m₁ = m₂ then f.coeff m₁ else 0) = f.coeff m₁ * f.coeff m₂ := by
    intro m₁ m₂
    let ev₁ : AddMonoidAlgebra R M →ₗ[R] R :=
      { toFun := fun g => g.coeff m₁
        map_add' := fun x y => by simp
        map_smul' := fun r x => by simp }
    let ev₂ : AddMonoidAlgebra R M →ₗ[R] R :=
      { toFun := fun g => g.coeff m₂
        map_add' := fun x y => by simp
        map_smul' := fun r x => by simp }
    let ev : AddMonoidAlgebra R M ⊗[R] AddMonoidAlgebra R M →ₗ[R] R :=
      (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map ev₁ ev₂
    have heq := congrArg ev hf.comul_eq_tmul_self
    have hR : ev (f ⊗ₜ[R] f) = f.coeff m₁ * f.coeff m₂ := rfl
    have hL : ∀ g : AddMonoidAlgebra R M,
        ev (Coalgebra.comul (R := R) g) = if m₁ = m₂ then g.coeff m₁ else 0 := by
      intro g
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy, AddMonoidAlgebra.coeff_add]
        split_ifs <;> simp
      | single m r =>
        rw [AddMonoidAlgebra.comul_single]
        have hcr : Coalgebra.comul (R := R) r = (1 : R) ⊗ₜ[R] r := rfl
        rw [hcr]
        change (AddMonoidAlgebra.single m (1 : R)).coeff m₁ *
          (AddMonoidAlgebra.single m r).coeff m₂ =
          if m₁ = m₂ then (AddMonoidAlgebra.single m r).coeff m₁ else 0
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs <;> simp_all
    rw [hL f, hR] at heq
    exact heq
  have hne : f ≠ 0 := by
    intro h0
    have hc := hf.counit_eq_one
    rw [h0, map_zero] at hc
    exact zero_ne_one hc
  obtain ⟨m, hm⟩ : ∃ m : M, f.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by ext m; exact h m)
  have hother : ∀ m' : M, m' ≠ m → f.coeff m' = 0 := by
    intro m' hne'
    have h0 := hcoeff m m'
    simp only [hne'.symm, ↓reduceIte] at h0
    rcases mul_eq_zero.mp h0.symm with hm0 | hm'0
    · exact absurd hm0 hm
    · exact hm'0
  have hfm : f.coeff m = 1 := by
    have h1 := hcoeff m m
    simp only [↓reduceIte] at h1
    have hmul : f.coeff m * (f.coeff m - 1) = 0 := by
      rw [mul_sub, mul_one, ← h1, sub_self]
    rcases mul_eq_zero.mp hmul with hm0 | hm1
    · exact absurd hm0 hm
    · exact sub_eq_zero.mp hm1
  refine ⟨m, ?_⟩
  ext m'
  by_cases heq : m' = m
  · subst heq; simp [hfm]
  · simp [hother m' heq, Ne.symm heq]

/-- Over an integral domain `R`, the group-like elements of `AddMonoidAlgebra R M` are
canonically isomorphic to `Multiplicative M`. -/
noncomputable def groupLikeAddMonoidAlgebraEquiv [IsDomain R] (M : Type*) [AddCommGroup M] :
    GroupLike R (AddMonoidAlgebra R M) ≃* Multiplicative M :=
  have hgl : ∀ m : M, IsGroupLikeElem R (AddMonoidAlgebra.single m (1 : R)) := fun m =>
    ⟨by simp, by rw [AddMonoidAlgebra.comul_single]; simp⟩
  MulEquiv.symm
    { toFun := fun m => ⟨AddMonoidAlgebra.single (Multiplicative.toAdd m) 1, hgl _⟩
      invFun := fun a => Multiplicative.ofAdd
        (eq_single_one_of_isGroupLikeElem R a.val a.isGroupLikeElem_val).choose
      left_inv := fun m => by
        dsimp only
        have hspec := (eq_single_one_of_isGroupLikeElem R
          (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1) (hgl _)).choose_spec
        have h := congrArg (fun f : AddMonoidAlgebra R M => f.coeff (Multiplicative.toAdd m)) hspec
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h
        have heq : (eq_single_one_of_isGroupLikeElem R
            (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1) (hgl _)).choose =
            Multiplicative.toAdd m := by
          by_contra hne
          rw [Finsupp.single_eq_of_ne (Ne.symm hne)] at h
          exact one_ne_zero h
        rw [heq, ofAdd_toAdd]
      right_inv := fun a => by
        ext : 1
        exact (eq_single_one_of_isGroupLikeElem R a.val a.isGroupLikeElem_val).choose_spec.symm
      map_mul' := fun m₁ m₂ => by
        ext : 1
        change AddMonoidAlgebra.single (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) (1 : R) =
          AddMonoidAlgebra.single (Multiplicative.toAdd m₁) (1 : R) *
            AddMonoidAlgebra.single (Multiplicative.toAdd m₂) (1 : R)
        simp [AddMonoidAlgebra.single_mul_single] }

private lemma equivGroupLike_powHom (m : ℤ) :
    (Character.equivGroupLike R (GmHopf R) ⟨Gm.powHom R m⟩).val = LaurentPolynomial.T m := by
  let ψ : CommHopfAlgCat.of R (GmHopf R) ⟶ CommHopfAlgCat.of R (GmHopf R) :=
    CommHopfAlgCat.ofHom (GmHopf.powBialgHom R m)
  change (hopfSpecPreimage R (hopfSpecHom R ψ)).hom (LaurentPolynomial.T 1) = LaurentPolynomial.T m
  rw [hopfSpecPreimage_map]
  exact GmHopf.powAlgHom_T_one R m

private lemma powHom_add (m₁ m₂ : ℤ) :
    (⟨Gm.powHom R m₁⟩ : Character R (Gm R)) + ⟨Gm.powHom R m₂⟩ = ⟨Gm.powHom R (m₁ + m₂)⟩ := by
  apply Character.ext
  change Gm.powHom R m₁ * Gm.powHom R m₂ = Gm.powHom R (m₁ + m₂)
  apply (Spec.mapMulEquiv (R := R) (S := GmHopf R) (T := GmHopf R)).symm.injective
  rw [map_mul]
  have hpow : ∀ m : ℤ,
      (Spec.mapMulEquiv (R := R) (S := GmHopf R) (T := GmHopf R)).symm (Gm.powHom R m) =
        WithConv.toConv (GmHopf.powAlgHom R m) := fun m => by
    apply (Spec.mapMulEquiv (R := R) (S := GmHopf R) (T := GmHopf R)).injective
    rw [MulEquiv.apply_symm_apply]
    ext1; rfl
  rw [hpow m₁, hpow m₂, hpow (m₁ + m₂)]
  apply WithConv.ofConv_injective
  apply GmHopf.algHom_ext R
  rw [AlgHom.convMul_def, GmHopf.powAlgHom_T_one]
  change (Algebra.TensorProduct.lmul' R)
    ((Algebra.TensorProduct.map (GmHopf.powAlgHom R m₁) (GmHopf.powAlgHom R m₂))
      (Coalgebra.comul (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R)))) = _
  rw [AddMonoidAlgebra.comul_single]
  change (Algebra.TensorProduct.lmul' R)
    ((Algebra.TensorProduct.map (GmHopf.powAlgHom R m₁) (GmHopf.powAlgHom R m₂))
      (LaurentPolynomial.T 1 ⊗ₜ[R] LaurentPolynomial.T 1)) = _
  rw [Algebra.TensorProduct.map_tmul, GmHopf.powAlgHom_T_one, GmHopf.powAlgHom_T_one,
    Algebra.TensorProduct.lmul'_apply_tmul, ← LaurentPolynomial.T_add]

/-- Over an integral domain `R`, the character group `End_{Grp/R}(𝔾ₘ) = X*(𝔾ₘ)` is canonically
isomorphic to `ℤ`. -/
noncomputable def Character.gmEquivInt [IsDomain R] :
    Character R (Gm R) ≃+ ℤ :=
  AddEquiv.symm
    { toFun := fun m => ⟨Gm.powHom R m⟩
      invFun := fun χ =>
        Multiplicative.toAdd
          (groupLikeAddMonoidAlgebraEquiv R ℤ (Character.equivGroupLike R (GmHopf R) χ))
      left_inv := fun m => by
        dsimp only
        have hsymm : Character.equivGroupLike R (GmHopf R) ⟨Gm.powHom R m⟩ =
            (groupLikeAddMonoidAlgebraEquiv R ℤ).symm (Multiplicative.ofAdd m) := by
          ext : 1
          exact equivGroupLike_powHom R m
        rw [hsymm, MulEquiv.apply_symm_apply, toAdd_ofAdd]
      right_inv := fun χ => by
        apply (Character.equivGroupLike R (GmHopf R)).injective
        ext : 1
        change (Character.equivGroupLike R (GmHopf R)
          ⟨Gm.powHom R (Multiplicative.toAdd
            (groupLikeAddMonoidAlgebraEquiv R ℤ (Character.equivGroupLike R (GmHopf R) χ)))⟩).val =
          (Character.equivGroupLike R (GmHopf R) χ).val
        rw [equivGroupLike_powHom]
        have hspec := (groupLikeAddMonoidAlgebraEquiv R ℤ).symm_apply_apply
          (Character.equivGroupLike R (GmHopf R) χ)
        exact congrArg GroupLike.val hspec
      map_add' := fun m₁ m₂ => (powHom_add R m₁ m₂).symm }

/-- The canonical character–cocharacter pairing `⟨χ, c⟩ ∈ ℤ` over an integral domain `R`,
defined via the composition `χ ∘ c ∈ End(𝔾ₘ) ≃+ ℤ`. -/
noncomputable def charCocharPairing [IsDomain R] {G : Over (Spec ↧R)} [GrpObj G]
    (χ : Character R G) (c : Cocharacter R G) : ℤ :=
  Character.gmEquivInt R ⟨c.hom ≫ χ.hom⟩

lemma charCocharPairing_add_left [IsDomain R] {G : Over (Spec ↧R)} [GrpObj G]
    (χ₁ χ₂ : Character R G) (c : Cocharacter R G) :
    charCocharPairing R (χ₁ + χ₂) c = charCocharPairing R χ₁ c + charCocharPairing R χ₂ c := by
  dsimp [charCocharPairing]
  rw [← map_add]
  congr 1
  ext
  simp [MonObj.comp_mul]

end GroupLikeAndPairing

/-! ### Diagonalisable Group Schemes `D_R(M) = Spec R[M]` and Tori -/

section DiagonalizableAndTori

variable (R : Type u) [CommRing R]

/-- The coordinate Hopf algebra `R[M]` of the diagonalisable group scheme `D_R(M)`. -/
abbrev DiagHopf (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] :=
  AddMonoidAlgebra R M

/-- The diagonalisable group scheme `D_R(M) = Spec R[M]` over `Spec R`. -/
noncomputable abbrev DiagScheme (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] :
    Over (Spec ↧R) :=
  (Spec ↧(DiagHopf R M)).asOver (Spec ↧R)

instance instIsCommMonObjDiagScheme (M : Type u) [AddCommGroup M] :
    IsCommMonObj (DiagScheme R M) :=
  inferInstance

/-- Over an integral domain `R`, the character group of `D_R(M)` is in bijection with `M`. -/
noncomputable def DiagScheme.characterEquiv [IsDomain R] (M : Type u) [AddCommGroup M] :
    Character R (DiagScheme R M) ≃ M :=
  (Character.equivGroupLike R (DiagHopf R M)).trans
    ((groupLikeAddMonoidAlgebraEquiv R M).toEquiv.trans Multiplicative.toAdd)

/-- The split torus of rank `r` over `Spec R`: `SplitTorus R r = D_R(Fin r → ℤ)`. -/
noncomputable abbrev SplitTorus (R : Type u) [CommRing R] (r : ℕ) : Over (Spec ↧R) :=
  DiagScheme R (ULift.{u} (Fin r → ℤ))

/-- A group scheme `G` over `Spec R` is a split torus if it is isomorphic as a group scheme to
`SplitTorus R r` for some `r : ℕ`. -/
def IsSplitTorus (G : Over (Spec ↧R)) [GrpObj G] : Prop :=
  ∃ (r : ℕ) (e : G ≅ SplitTorus R r), IsMonHom e.hom

/-- A group scheme `G` over a field `K` is a torus if its base change to `AlgebraicClosure K`
is a split torus. -/
def IsTorus (K : Type u) [Field K] (G : Over (Spec ↧K)) [GrpObj G] : Prop :=
  IsSplitTorus (AlgebraicClosure K) (geom K G)

lemma isSplitTorus_splitTorus (r : ℕ) : IsSplitTorus R (SplitTorus R r) :=
  ⟨r, Iso.refl _, inferInstanceAs (IsMonHom (𝟙 (SplitTorus R r)))⟩

lemma isSplitTorus_gm : IsSplitTorus R (Gm R) := by
  let M := ULift.{u} (Fin 1 → ℤ)
  let eM : ℤ ≃+ M :=
    { toFun := fun n => ⟨fun _ => n⟩
      invFun := fun f => f.down 0
      left_inv := fun _ => rfl
      right_inv := fun f => by ext i; fin_cases i; rfl
      map_add' := fun _ _ => rfl }
  let φ : GmHopf R →ₐ[R] DiagHopf R M :=
    AddMonoidAlgebra.lift R _ ℤ
      { toFun := fun m => AddMonoidAlgebra.single (eM (Multiplicative.toAdd m)) (1 : R)
        map_one' := by
          change AddMonoidAlgebra.single (eM 0) (1 : R) = 1
          rw [map_zero, AddMonoidAlgebra.one_def]
        map_mul' := fun a b => by simp [AddMonoidAlgebra.single_mul_single] }
  let ψ : DiagHopf R M →ₐ[R] GmHopf R :=
    AddMonoidAlgebra.lift R _ M
      { toFun := fun m => AddMonoidAlgebra.single (eM.symm (Multiplicative.toAdd m)) (1 : R)
        map_one' := by
          change AddMonoidAlgebra.single (eM.symm 0) (1 : R) = 1
          rw [map_zero, AddMonoidAlgebra.one_def]
        map_mul' := fun a b => by
          simp only [toAdd_mul, map_add, AddMonoidAlgebra.single_mul_single, one_mul] }
  have hφ_single : ∀ n : ℤ, φ (AddMonoidAlgebra.single n (1 : R)) =
      AddMonoidAlgebra.single (eM n) (1 : R) := fun n => by
    dsimp [φ]; rw [AddMonoidAlgebra.lift_single]; simp
  have hψ_single : ∀ m : M, ψ (AddMonoidAlgebra.single m (1 : R)) =
      AddMonoidAlgebra.single (eM.symm m) (1 : R) := fun m => by
    dsimp [ψ]; rw [AddMonoidAlgebra.lift_single]; simp
  let φB : GmHopf R →ₐc[R] DiagHopf R M :=
    { __ := φ
      map_smul' := fun r x => map_smul φ r x
      counit_comp := by
        have h : (Bialgebra.counitAlgHom R _).comp φ = Bialgebra.counitAlgHom R (GmHopf R) := by
          apply GmHopf.algHom_ext R
          change Coalgebra.counit (R := R) (φ (AddMonoidAlgebra.single (1 : ℤ) (1 : R))) =
            Coalgebra.counit (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R))
          rw [hφ_single]; simp
        exact congrArg AlgHom.toLinearMap h
      map_comp_comul := by
        have h : (Bialgebra.comulAlgHom R _).comp φ =
            (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom R (GmHopf R)) := by
          apply GmHopf.algHom_ext R
          change Coalgebra.comul (R := R) (φ (AddMonoidAlgebra.single (1 : ℤ) (1 : R))) =
            Algebra.TensorProduct.map φ φ
              (Coalgebra.comul (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R)))
          rw [AddMonoidAlgebra.comul_single, hφ_single 1, AddMonoidAlgebra.comul_single]
          change AddMonoidAlgebra.single (eM 1) (1 : R) ⊗ₜ[R]
              AddMonoidAlgebra.single (eM 1) (1 : R) =
            Algebra.TensorProduct.map φ φ
              (AddMonoidAlgebra.single (1 : ℤ) (1 : R) ⊗ₜ[R]
                AddMonoidAlgebra.single (1 : ℤ) (1 : R))
          rw [Algebra.TensorProduct.map_tmul, hφ_single 1]
        apply LinearMap.ext; intro x
        exact (AlgHom.congr_fun h x).symm }
  let ψB : DiagHopf R M →ₐc[R] GmHopf R :=
    { __ := ψ
      map_smul' := fun r x => map_smul ψ r x
      counit_comp := by
        apply LinearMap.ext; intro x
        induction x using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          change Coalgebra.counit (R := R) (ψ (a + b)) = Coalgebra.counit (R := R) (a + b)
          rw [map_add, map_add, map_add]
          exact congrArg₂ (· + ·) ha hb
        | single m r =>
          change Coalgebra.counit (R := R) (ψ (AddMonoidAlgebra.single m r)) =
            Coalgebra.counit (R := R) (AddMonoidAlgebra.single m r)
          simp [ψ]
      map_comp_comul := by
        apply LinearMap.ext; intro x
        induction x using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb =>
          change (TensorProduct.map ψ.toLinearMap ψ.toLinearMap) (Coalgebra.comul (R := R) (a + b)) =
            Coalgebra.comul (R := R) (ψ (a + b))
          rw [map_add, map_add, map_add, map_add]
          exact congrArg₂ (· + ·) ha hb
        | single m r =>
          change (TensorProduct.map ψ.toLinearMap ψ.toLinearMap)
            (Coalgebra.comul (R := R) (AddMonoidAlgebra.single m r)) =
            Coalgebra.comul (R := R) (ψ (AddMonoidAlgebra.single m r))
          rw [AddMonoidAlgebra.comul_single]
          simp [ψ] }
  have hφψ : CommHopfAlgCat.ofHom ψB ≫ CommHopfAlgCat.ofHom φB = 𝟙 _ := by
    ext1
    apply BialgHom.coe_toAlgHom_injective
    apply AddMonoidAlgebra.algHom_ext'
    · apply MonoidHom.ext; intro m
      change φ (ψ (AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : R))) =
        AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : R)
      rw [hψ_single, hφ_single, eM.apply_symm_apply]
    · apply AlgHom.ext; intro r
      change φ (ψ (algebraMap R (DiagHopf R M) r)) = algebraMap R (DiagHopf R M) r
      rw [AlgHom.commutes, AlgHom.commutes]
  have hψφ : CommHopfAlgCat.ofHom φB ≫ CommHopfAlgCat.ofHom ψB = 𝟙 _ := by
    ext1
    apply BialgHom.coe_toAlgHom_injective
    apply GmHopf.algHom_ext R
    change ψ (φ (AddMonoidAlgebra.single (1 : ℤ) (1 : R))) =
      AddMonoidAlgebra.single (1 : ℤ) (1 : R)
    rw [hφ_single, hψ_single, eM.symm_apply_apply]
  let eHopf : CommHopfAlgCat.of R (DiagHopf R M) ≅ CommHopfAlgCat.of R (GmHopf R) :=
    { hom := CommHopfAlgCat.ofHom ψB
      inv := CommHopfAlgCat.ofHom φB
      hom_inv_id := hφψ
      inv_hom_id := hψφ }
  let eGrp := (hopfSpec ↧R).mapIso eHopf.op
  refine ⟨1, (Grp.forget (Over (Spec ↧R))).mapIso eGrp, ?_⟩
  exact eGrp.hom.hom.isMonHom_hom

end DiagonalizableAndTori

/-! ### Explicit Cocharacters of `GL_n` from Integer Weights -/

section GLCocharacters

variable (R : Type u) [CommRing R]

/-- Helper: the determinant of the diagonal Laurent matrix `diag(t^{w_i})` is a unit in `GmHopf R`. -/
lemma GLHopf.cocharDet_isUnit {n : Type} [Fintype n] [DecidableEq n] (w : n → ℤ) :
    IsUnit ((MvPolynomial.aeval fun p : n × n =>
      if p.1 = p.2 then (LaurentPolynomial.T (w p.1) : GmHopf R) else 0) (detPoly R n)) := by
  let ψ : MatBialg R n →ₐ[R] GmHopf R :=
    MvPolynomial.aeval fun p : n × n => if p.1 = p.2 then LaurentPolynomial.T (w p.1) else 0
  have hdet : ψ (detPoly R n) = LaurentPolynomial.T (∑ i : n, w i) := by
    calc ψ (detPoly R n)
        = (ψ.toRingHom.mapMatrix (genericMatrix R n)).det := RingHom.map_det ψ.toRingHom _
      _ = (Matrix.diagonal (fun i : n => LaurentPolynomial.T (w i))).det := by
          congr 1; ext i j; simp [genericMatrix, Matrix.diagonal_apply, ψ]
      _ = ∏ i : n, LaurentPolynomial.T (w i) := Matrix.det_diagonal
      _ = LaurentPolynomial.T (∑ i : n, w i) := by
          induction (Finset.univ : Finset n) using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← LaurentPolynomial.T_add]
  change IsUnit (ψ (detPoly R n))
  rw [hdet]
  exact IsUnit.of_mul_eq_one (LaurentPolynomial.T (-(∑ i : n, w i)))
    (by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero])

/-- The bialgebra homomorphism `GLHopf R n →ₐc[R] GmHopf R` corresponding to the diagonal
cocharacter `t ↦ diag(t^{w_1}, ..., t^{w_n}) : 𝔾ₘ ⟶ GL_n` for a tuple of integer weights `w : n → ℤ`. -/
noncomputable def GLHopf.cocharBialgHom {n : Type} [Fintype n] [DecidableEq n] (w : n → ℤ) :
    GLHopf R n →ₐc[R] GmHopf R :=
  let ψ : MatBialg R n →ₐ[R] GmHopf R :=
    MvPolynomial.aeval fun p : n × n => if p.1 = p.2 then LaurentPolynomial.T (w p.1) else 0
  let φ : GLHopf R n →ₐ[R] GmHopf R := glLift R n ψ (GLHopf.cocharDet_isUnit R w)
  have hφX : ∀ i j : n, φ (glX R n i j) = if i = j then LaurentPolynomial.T (w i) else 0 := by
    intro i j
    simp [φ, glX, ψ]
  { __ := φ
    map_smul' := fun r x => map_smul φ r x
    counit_comp := by
      have h : (Bialgebra.counitAlgHom R (GmHopf R)).comp φ =
          Bialgebra.counitAlgHom R (GLHopf R n) := by
        apply glHopf_algHom_ext R n
        intro i j
        simp only [AlgHom.comp_apply, hφX, Bialgebra.counitAlgHom_apply]
        change Coalgebra.counit (R := R) (if i = j then LaurentPolynomial.T (w i) else 0) =
          glCounit R n (glX R n i j)
        rw [glCounit_glX]
        split_ifs with hij
        · change Coalgebra.counit (R := R) (AddMonoidAlgebra.single (w i) (1 : R)) = 1
          simp
        · simp
      exact congrArg AlgHom.toLinearMap h
    map_comp_comul := by
      have h : (Bialgebra.comulAlgHom R (GmHopf R)).comp φ =
          (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom R (GLHopf R n)) := by
        apply glHopf_algHom_ext R n
        intro i j
        simp only [AlgHom.comp_apply, hφX, Bialgebra.comulAlgHom_apply]
        change Coalgebra.comul (R := R) (if i = j then LaurentPolynomial.T (w i) else 0) =
          Algebra.TensorProduct.map φ φ (glComul R n (glX R n i j))
        rw [glComul_glX, map_sum]
        split_ifs with hij
        · subst hij
          rw [Finset.sum_eq_single i]
          · rw [Algebra.TensorProduct.map_tmul, hφX]
            simp only [↓reduceIte]
            change Coalgebra.comul (R := R) (AddMonoidAlgebra.single (w i) (1 : R)) = _
            rw [AddMonoidAlgebra.comul_single]; rfl
          · intro k _ hki
            rw [Algebra.TensorProduct.map_tmul, hφX]
            simp only [Ne.symm hki, ↓reduceIte, TensorProduct.zero_tmul]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [map_zero]
          symm
          apply Finset.sum_eq_zero
          intro k _
          rw [Algebra.TensorProduct.map_tmul, hφX, hφX]
          by_cases hik : i = k
          · subst hik
            simp only [hij, ↓reduceIte, TensorProduct.tmul_zero]
          · simp only [hik, ↓reduceIte, TensorProduct.zero_tmul]
      apply LinearMap.ext; intro x
      exact (AlgHom.congr_fun h x).symm }

/-- The diagonal cocharacter `t ↦ diag(t^{w_1}, ..., t^{w_n}) : 𝔾ₘ ⟶ GL_n` over `Spec R`. -/
noncomputable def GL.cocharOfWeights {n : Type} [Fintype n] [DecidableEq n] (w : n → ℤ) :
    Cocharacter R (GLScheme R n) :=
  let ψ : CommHopfAlgCat.of R (GLHopf R n) ⟶ CommHopfAlgCat.of R (GmHopf R) :=
    CommHopfAlgCat.ofHom (GLHopf.cocharBialgHom R w)
  ⟨hopfSpecHom R ψ⟩

@[simp]
lemma GLHopf.cocharBialgHom_glX {n : Type} [Fintype n] [DecidableEq n] (w : n → ℤ) (i j : n) :
    GLHopf.cocharBialgHom R w (glX R n i j) = if i = j then LaurentPolynomial.T (w i) else 0 := by
  change glLift R n (MvPolynomial.aeval fun p : n × n =>
      if p.1 = p.2 then LaurentPolynomial.T (w p.1) else 0)
    (GLHopf.cocharDet_isUnit R w) (glX R n i j) = _
  simp [glX]

end GLCocharacters

/-! ### Base Change of `𝔾ₘ`, Characters, and Cocharacters -/

section BaseChangeCharacters

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The canonical `S`-bialgebra homomorphism `S ⊗[R] GmHopf R →ₐc[S] GmHopf S`. -/
noncomputable def GmHopf.baseChangeToBialgHom :
    S ⊗[R] GmHopf R →ₐc[S] GmHopf S :=
  let incl : GmHopf R →ₐ[R] GmHopf S :=
    AddMonoidAlgebra.lift R (GmHopf S) ℤ
      { toFun := fun m => AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : S)
        map_one' := by
          change AddMonoidAlgebra.single (0 : ℤ) (1 : S) = 1
          rw [AddMonoidAlgebra.one_def]
        map_mul' := fun a b => by
          change AddMonoidAlgebra.single (Multiplicative.toAdd a + Multiplicative.toAdd b) (1 : S) =
            AddMonoidAlgebra.single (Multiplicative.toAdd a) (1 : S) *
              AddMonoidAlgebra.single (Multiplicative.toAdd b) (1 : S)
          rw [AddMonoidAlgebra.single_mul_single, one_mul] }
  let φ : S ⊗[R] GmHopf R →ₐ[S] GmHopf S :=
    Algebra.TensorProduct.lift (Algebra.ofId S (GmHopf S)) incl (fun _ _ => Commute.all _ _)
  have hφ_single : ∀ (s : S) (n : ℤ) (r : R),
      φ (s ⊗ₜ[R] AddMonoidAlgebra.single n r) =
        AddMonoidAlgebra.single n (s * algebraMap R S r) := fun s n r => by
    change (Algebra.TensorProduct.lift (Algebra.ofId S (GmHopf S)) incl
      (fun _ _ => Commute.all _ _)) (s ⊗ₜ[R] AddMonoidAlgebra.single n r) = _
    rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
    dsimp only [incl]
    rw [AddMonoidAlgebra.lift_single]
    change (algebraMap S (GmHopf S) s) * (r • AddMonoidAlgebra.single n (1 : S)) = _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single,
      AddMonoidAlgebra.smul_single, smul_eq_mul, Algebra.smul_def, mul_one]
  { __ := φ
    map_smul' := fun s x => map_smul φ s x
    counit_comp := by
      apply LinearMap.ext; intro x
      induction x using TensorProduct.inductionOn with
      | add a b ha hb =>
        change Coalgebra.counit (R := S) (φ (a + b)) = Coalgebra.counit (R := S) (a + b)
        rw [map_add, map_add, map_add]
        exact congrArg₂ (· + ·) ha hb
      | tmul s a =>
        induction a using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a₁ a₂ h₁ h₂ =>
          rw [TensorProduct.tmul_add]
          change Coalgebra.counit (R := S) (φ (s ⊗ₜ[R] a₁ + s ⊗ₜ[R] a₂)) =
            Coalgebra.counit (R := S) (s ⊗ₜ[R] a₁ + s ⊗ₜ[R] a₂)
          rw [map_add, map_add, map_add]
          exact congrArg₂ (· + ·) h₁ h₂
        | single n r =>
          change Coalgebra.counit (R := S) (φ (s ⊗ₜ[R] AddMonoidAlgebra.single n r)) =
            Coalgebra.counit (R := S) (s ⊗ₜ[R] AddMonoidAlgebra.single n r)
          rw [hφ_single, AddMonoidAlgebra.counit_single, TensorProduct.counit_tmul,
            AddMonoidAlgebra.counit_single]
          change s * algebraMap R S r = r • s
          rw [Algebra.smul_def, mul_comm]
    map_comp_comul := by
      apply LinearMap.ext; intro x
      induction x using TensorProduct.inductionOn with
      | add a b ha hb =>
        change (TensorProduct.map φ.toLinearMap φ.toLinearMap)
          (Coalgebra.comul (R := S) (a + b)) = Coalgebra.comul (R := S) (φ (a + b))
        rw [map_add, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) ha hb
      | tmul s a =>
        induction a using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a₁ a₂ h₁ h₂ =>
          rw [TensorProduct.tmul_add]
          change (TensorProduct.map φ.toLinearMap φ.toLinearMap)
            (Coalgebra.comul (R := S) (s ⊗ₜ[R] a₁ + s ⊗ₜ[R] a₂)) =
            Coalgebra.comul (R := S) (φ (s ⊗ₜ[R] a₁ + s ⊗ₜ[R] a₂))
          rw [map_add, map_add, map_add, map_add]
          exact congrArg₂ (· + ·) h₁ h₂
        | single n r =>
          have hcomul_lhs : Coalgebra.comul (R := S) (s ⊗ₜ[R] AddMonoidAlgebra.single n r) =
              ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single n (1 : R)) ⊗ₜ[S]
                (s ⊗ₜ[R] AddMonoidAlgebra.single n r) := by
            rw [TensorProduct.comul_tmul, AddMonoidAlgebra.comul_single]
            rfl
          have hcomul_rhs : Coalgebra.comul (R := S)
              (AddMonoidAlgebra.single n (s * algebraMap R S r)) =
              AddMonoidAlgebra.single n (1 : S) ⊗ₜ[S]
                AddMonoidAlgebra.single n (s * algebraMap R S r) := by
            rw [AddMonoidAlgebra.comul_single]
            rfl
          change (TensorProduct.map φ.toLinearMap φ.toLinearMap)
            (Coalgebra.comul (R := S) (s ⊗ₜ[R] AddMonoidAlgebra.single n r)) =
            Coalgebra.comul (R := S) (φ (s ⊗ₜ[R] AddMonoidAlgebra.single n r))
          rw [hcomul_lhs, TensorProduct.map_tmul]
          change φ ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single n (1 : R)) ⊗ₜ[S]
              φ (s ⊗ₜ[R] AddMonoidAlgebra.single n r) =
            Coalgebra.comul (R := S) (φ (s ⊗ₜ[R] AddMonoidAlgebra.single n r))
          rw [hφ_single, hφ_single, map_one, one_mul, hcomul_rhs] }

/-- The inverse `S`-bialgebra homomorphism `GmHopf S →ₐc[S] S ⊗[R] GmHopf R`. -/
noncomputable def GmHopf.baseChangeFromBialgHom :
    GmHopf S →ₐc[S] S ⊗[R] GmHopf R :=
  let ψ : GmHopf S →ₐ[S] S ⊗[R] GmHopf R :=
    AddMonoidAlgebra.lift S (S ⊗[R] GmHopf R) ℤ
      { toFun := fun m => (1 : S) ⊗ₜ[R] AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : R)
        map_one' := by
          change (1 : S) ⊗ₜ[R] AddMonoidAlgebra.single (0 : ℤ) (1 : R) = 1
          rw [← AddMonoidAlgebra.one_def]; rfl
        map_mul' := fun a b => by
          change (1 : S) ⊗ₜ[R]
              AddMonoidAlgebra.single (Multiplicative.toAdd a + Multiplicative.toAdd b) (1 : R) =
            ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single (Multiplicative.toAdd a) (1 : R)) *
              ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single (Multiplicative.toAdd b) (1 : R))
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            AddMonoidAlgebra.single_mul_single, one_mul] }
  have hψ_single : ∀ (n : ℤ) (s : S), ψ (AddMonoidAlgebra.single n s) =
      s ⊗ₜ[R] AddMonoidAlgebra.single n (1 : R) := fun n s => by
    dsimp [ψ]
    rw [AddMonoidAlgebra.lift_single]
    change s • ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single n (1 : R)) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  { __ := ψ
    map_smul' := fun s x => map_smul ψ s x
    counit_comp := by
      apply LinearMap.ext; intro x
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        change Coalgebra.counit (R := S) (ψ (a + b)) = Coalgebra.counit (R := S) (a + b)
        rw [map_add, map_add, map_add]
        exact congrArg₂ (· + ·) ha hb
      | single n s =>
        change Coalgebra.counit (R := S) (ψ (AddMonoidAlgebra.single n s)) =
          Coalgebra.counit (R := S) (AddMonoidAlgebra.single n s)
        rw [hψ_single]
        simp
    map_comp_comul := by
      apply LinearMap.ext; intro x
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        change (TensorProduct.map ψ.toLinearMap ψ.toLinearMap)
          (Coalgebra.comul (R := S) (a + b)) = Coalgebra.comul (R := S) (ψ (a + b))
        rw [map_add, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) ha hb
      | single n s =>
        have hcomul_lhs : Coalgebra.comul (R := S) (AddMonoidAlgebra.single n s) =
            AddMonoidAlgebra.single n (1 : S) ⊗ₜ[S] AddMonoidAlgebra.single n s := by
          rw [AddMonoidAlgebra.comul_single]
          rfl
        have hcomul_rhs : Coalgebra.comul (R := S) (s ⊗ₜ[R] AddMonoidAlgebra.single n (1 : R)) =
            ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single n (1 : R)) ⊗ₜ[S]
              (s ⊗ₜ[R] AddMonoidAlgebra.single n (1 : R)) := by
          rw [TensorProduct.comul_tmul, AddMonoidAlgebra.comul_single]
          rfl
        change (TensorProduct.map ψ.toLinearMap ψ.toLinearMap)
          (Coalgebra.comul (R := S) (AddMonoidAlgebra.single n s)) =
          Coalgebra.comul (R := S) (ψ (AddMonoidAlgebra.single n s))
        rw [hcomul_lhs, TensorProduct.map_tmul]
        change ψ (AddMonoidAlgebra.single n (1 : S)) ⊗ₜ[S] ψ (AddMonoidAlgebra.single n s) =
          Coalgebra.comul (R := S) (ψ (AddMonoidAlgebra.single n s))
        rw [hψ_single, hψ_single, hcomul_rhs] }

private lemma baseChangeToBialgHom_single (s : S) (n : ℤ) (r : R) :
    GmHopf.baseChangeToBialgHom R S (s ⊗ₜ[R] AddMonoidAlgebra.single n r) =
      AddMonoidAlgebra.single n (s * algebraMap R S r) := by
  change (Algebra.TensorProduct.lift (Algebra.ofId S (GmHopf S)) _ (fun _ _ => Commute.all _ _))
    (s ⊗ₜ[R] AddMonoidAlgebra.single n r) = _
  rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, AddMonoidAlgebra.lift_single]
  change (algebraMap S (GmHopf S) s) * (r • AddMonoidAlgebra.single n (1 : S)) = _
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single,
    AddMonoidAlgebra.smul_single, smul_eq_mul, Algebra.smul_def, mul_one]

private lemma baseChangeFromBialgHom_single (n : ℤ) (s : S) :
    GmHopf.baseChangeFromBialgHom R S (AddMonoidAlgebra.single n s) =
      s ⊗ₜ[R] AddMonoidAlgebra.single n (1 : R) := by
  change (AddMonoidAlgebra.lift S (S ⊗[R] GmHopf R) ℤ _) (AddMonoidAlgebra.single n s) = _
  rw [AddMonoidAlgebra.lift_single]
  change s • ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single n (1 : R)) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Canonical group-scheme isomorphism `extendScalars R S (Gm R) ≅ Gm S` in `CommHopfAlgCat S`. -/
noncomputable def gmBaseChangeHopfIso :
    CommHopfAlgCat.of S (S ⊗[R] GmHopf R) ≅ CommHopfAlgCat.of S (GmHopf S) where
  hom := CommHopfAlgCat.ofHom (GmHopf.baseChangeToBialgHom R S)
  inv := CommHopfAlgCat.ofHom (GmHopf.baseChangeFromBialgHom R S)
  hom_inv_id := by
    ext1
    apply BialgHom.coe_toAlgHom_injective
    apply Algebra.TensorProduct.ext'
    intro s a
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ =>
      rw [TensorProduct.tmul_add]
      change (GmHopf.baseChangeFromBialgHom R S) ((GmHopf.baseChangeToBialgHom R S)
        (s ⊗ₜ[R] a₁ + s ⊗ₜ[R] a₂)) = s ⊗ₜ[R] a₁ + s ⊗ₜ[R] a₂
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | single n r =>
      change (GmHopf.baseChangeFromBialgHom R S)
        ((GmHopf.baseChangeToBialgHom R S) (s ⊗ₜ[R] AddMonoidAlgebra.single n r)) =
        s ⊗ₜ[R] AddMonoidAlgebra.single n r
      rw [baseChangeToBialgHom_single, baseChangeFromBialgHom_single]
      rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul,
        AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  inv_hom_id := by
    ext1
    apply BialgHom.coe_toAlgHom_injective
    apply GmHopf.algHom_ext S
    change (GmHopf.baseChangeToBialgHom R S)
      ((GmHopf.baseChangeFromBialgHom R S) (AddMonoidAlgebra.single (1 : ℤ) (1 : S))) =
      AddMonoidAlgebra.single (1 : ℤ) (1 : S)
    rw [baseChangeFromBialgHom_single, baseChangeToBialgHom_single, map_one, one_mul]

/-- Canonical group-scheme isomorphism `extendScalars R S (Gm R) ≅ Gm S`. -/
noncomputable def gmBaseChangeIso : extendScalars R S (Gm R) ≅ Gm S :=
  affineBaseChangeIso R S (GmHopf R) ≪≫
    { hom := hopfSpecHom S (gmBaseChangeHopfIso R S).inv
      inv := hopfSpecHom S (gmBaseChangeHopfIso R S).hom
      hom_inv_id := by
        change ((hopfSpec ↧S).map (gmBaseChangeHopfIso R S).inv.op ≫
          (hopfSpec ↧S).map (gmBaseChangeHopfIso R S).hom.op).hom.hom = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id,
          CategoryTheory.Functor.map_id]; rfl
      inv_hom_id := by
        change ((hopfSpec ↧S).map (gmBaseChangeHopfIso R S).hom.op ≫
          (hopfSpec ↧S).map (gmBaseChangeHopfIso R S).inv.op).hom.hom = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id,
          CategoryTheory.Functor.map_id]; rfl }

instance instIsMonHomGmBaseChangeIsoHom : IsMonHom (gmBaseChangeIso R S).hom := by
  dsimp [gmBaseChangeIso]
  infer_instance

/-- Base change of a cocharacter `c : 𝔾ₘ,R ⟶ G` along `R →+* S` to a cocharacter of `G_S`. -/
noncomputable def Cocharacter.extendScalars {G : Over (Spec ↧R)} [GrpObj G]
    (c : Cocharacter R G) : Cocharacter S (GroupScheme.extendScalars R S G) where
  hom := (gmBaseChangeIso R S).inv ≫
    baseChangeHom (Spec.map (CommRingCat.ofHom (algebraMap R S))) c.hom
  isMonHom := by
    have := c.isMonHom
    infer_instance

/-- Base change of a character `χ : G ⟶ 𝔾ₘ,R` along `R →+* S` to a character of `G_S`. -/
noncomputable def Character.extendScalars {G : Over (Spec ↧R)} [GrpObj G]
    (χ : Character R G) : Character S (GroupScheme.extendScalars R S G) where
  hom := baseChangeHom (Spec.map (CommRingCat.ofHom (algebraMap R S))) χ.hom ≫
    (gmBaseChangeIso R S).hom
  isMonHom := by
    have := χ.isMonHom
    infer_instance

/-- Base change of a `K`-cocharacter of `G` to `G_{K̄}`. -/
noncomputable abbrev Cocharacter.geom (K : Type u) [Field K] {G : Over (Spec ↧K)} [GrpObj G]
    (c : Cocharacter K G) : Cocharacter (AlgebraicClosure K) (GroupScheme.geom K G) :=
  c.extendScalars K (AlgebraicClosure K)

/-- Base change of a `K`-character of `G` to `G_{K̄}`. -/
noncomputable abbrev Character.geom (K : Type u) [Field K] {G : Over (Spec ↧K)} [GrpObj G]
    (χ : Character K G) : Character (AlgebraicClosure K) (GroupScheme.geom K G) :=
  χ.extendScalars K (AlgebraicClosure K)

end BaseChangeCharacters

end GroupScheme

end AlgebraicGeometry
