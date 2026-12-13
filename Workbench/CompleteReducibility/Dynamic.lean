import Workbench.CompleteReducibility.Diagonalizable
import Workbench.CompleteReducibility.LieAlgebra
import Workbench.CompleteReducibility.Representations

/-!
# The dynamic definition of `P_G(c)`, `L_G(c)`, `U_G(c)`

For an affine group scheme `G = Spec A` over a commutative ring `R` and a cocharacter
`c : 𝔾ₘ → G`, this file defines the subgroups `P_G(c)`, `L_G(c)`, `U_G(c)` of the *abstract group*
of `R`-points `G(R)` by the dynamic method (as in Conrad–Gabber–Prasad and Bate–Martin–Röhrle),
and proves the basic properties of the limit map `p ↦ lim_{t → 0} c(t) p c(t)⁻¹`. These are
subgroups of `G(R)`, not subgroup schemes of `G`, and nothing is proved here about smoothness,
parabolicity, or the structure of `P_G(c)` as an algebraic group.

## Main definitions and results

* **Limits as `t → 0` on affine schemes**:
  * `A1Scheme R`: the affine line `𝔸¹_R = Spec R[T]`.
  * `polyToLaurent R : R[T] →ₐ[R] R[T, T⁻¹]`: injective over every commutative ring `R`
    (`polyToLaurent_injective`), with the range characterised by `exists_polyToLaurent_iff`.
  * `gmToA1PointsHom R A`: the injective group homomorphism `G(R[T]) →* G(R[T, T⁻¹])`, whose
    range is the subgroup of morphisms `𝔾ₘ → G` admitting a limit as `t → 0`.
* **Dynamic subgroups for a cocharacter `c : Cocharacter R G` of `G = Spec A`**:
  * `dynamicParabolic R A c` (`P_G(c)`): elements `g ∈ G(R)` such that `lim_{t → 0} c(t) g c(t)⁻¹`
    exists.
  * `dynamicLevi R A c` (`L_G(c)`): the centralizer `{g ∈ G(R) | c(t) g c(t)⁻¹ = g}` of `c`.
  * `limitMap`, `limitRetract R A c : P_G(c) →* L_G(c)`: the limit map `g ↦ lim_{t → 0} c(t) g c(t)⁻¹`,
    shown to be a group homomorphism landing in `L_G(c)` (`limitMap_mem_dynamicLevi`).
  * `dynamicUnipotent R A c` (`U_G(c)`): the kernel of `limitRetract R A c`, i.e. elements
    `g ∈ P_G(c)` with `lim_{t → 0} c(t) g c(t)⁻¹ = 1`.
* **Basic properties**:
  * `dynamicLevi_le_dynamicParabolic`, `dynamicUnipotent_le_dynamicParabolic`
  * `limitRetract_of_mem_levi`: `limitRetract` restricts to the identity on `L_G(c)`
  * `dynamicLevi_inf_dynamicUnipotent`: `L_G(c) ⊓ U_G(c) = ⊥`
  * `dynamicUnipotent_normal_in_parabolic`: `P_G(c)` normalises `U_G(c)`
  * `dynamicParabolic_decomp`: every `p ∈ P_G(c)` factors uniquely as `l * u` with `l ∈ L_G(c)`,
    `u ∈ U_G(c)` (so `P_G(c) = L_G(c) ⋉ U_G(c)` as abstract groups)
  * `dynamicParabolic_inter_neg`: `P_G(c) ⊓ P_G(-c) = L_G(c)`
  * `mem_dynamicParabolic_conj_iff`, `mem_dynamicLevi_conj_iff`: conjugation equivariance
    `P_G(g · c) = g P_G(c) g⁻¹` and `L_G(g · c) = g L_G(c) g⁻¹`
* **Explicit description in `GL_n`** (for the diagonal cocharacter with weights `w`):
  * `GL.mem_dynamicParabolic_cocharOfWeights_iff`: `M ∈ P_{GL_n}(w) ↔ ∀ i j, w i < w j → M i j = 0`
  * `GL.mem_dynamicLevi_cocharOfWeights_iff`: `M ∈ L_{GL_n}(w) ↔ ∀ i j, w i ≠ w j → M i j = 0`
  (No corresponding description of `U_{GL_n}(w)` is proved.)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### The Affine Line `𝔸¹_R` and Limits as `t → 0` -/

section AffineLineLimits

variable (R : Type u) [CommRing R]

/-- The affine line `𝔸¹_R = Spec R[T]` over `Spec R`. -/
noncomputable abbrev A1Scheme (R : Type u) [CommRing R] : Over (Spec ↧R) :=
  (Spec ↧(Polynomial R)).asOver (Spec ↧R)

/-- The canonical inclusion `R[T] →ₐ[R] R[T, T⁻¹] = GmHopf R` sending `X ↦ T 1`. -/
noncomputable def polyToLaurent (R : Type u) [CommRing R] : Polynomial R →ₐ[R] GmHopf R :=
  Polynomial.aeval (LaurentPolynomial.T (1 : ℤ))

lemma polyToLaurent_monomial (k : ℕ) (r : R) :
    polyToLaurent R (Polynomial.monomial k r) = AddMonoidAlgebra.single (k : ℤ) r := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, polyToLaurent, map_mul, Polynomial.aeval_C,
    map_pow, Polynomial.aeval_X]
  have hpow : (LaurentPolynomial.T (1 : ℤ) : GmHopf R) ^ k = LaurentPolynomial.T (k : ℤ) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, Nat.cast_succ, ← LaurentPolynomial.T_add]
  rw [hpow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  change r • AddMonoidAlgebra.single (k : ℤ) (1 : R) = AddMonoidAlgebra.single (k : ℤ) r
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

lemma polyToLaurent_coeff_ofNat (p : Polynomial R) (k : ℕ) :
    (polyToLaurent R p).coeff (k : ℤ) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hf, hg]
  | monomial n r =>
    rw [polyToLaurent_monomial, AddMonoidAlgebra.coeff_single, Polynomial.coeff_monomial]
    by_cases h : n = k
    · subst h; simp
    · have h' : (k : ℤ) ≠ (n : ℤ) := by omega
      rw [Finsupp.single_eq_of_ne h', Finsupp.single_eq_of_ne (Ne.symm h)]

lemma polyToLaurent_coeff_negSucc (p : Polynomial R) (k : ℕ) :
    (polyToLaurent R p).coeff (Int.negSucc k) = 0 := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, add_zero]
  | monomial n r =>
    rw [polyToLaurent_monomial, AddMonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne (by omega)

/-- Over *every* commutative ring `R`, `R[T] →ₐ[R] R[T, T⁻¹]` is injective. -/
lemma polyToLaurent_injective : Function.Injective (polyToLaurent R) := by
  intro p q h
  ext k
  rw [← polyToLaurent_coeff_ofNat R p k, ← polyToLaurent_coeff_ofNat R q k, h]

lemma evalZero_eq_polyToLaurent_coeff_zero (p : Polynomial R) :
    Polynomial.aeval (0 : R) p = (polyToLaurent R p).coeff 0 := by
  have h := polyToLaurent_coeff_ofNat R p 0
  rw [Nat.cast_zero] at h
  rw [h]
  change Polynomial.eval₂ (RingHom.id R) 0 p = p.coeff 0
  rw [Polynomial.eval₂_id, ← Polynomial.coeff_zero_eq_eval_zero]

/-- An element `f ∈ R[T, T⁻¹]` lies in the image of `R[T]` if and only if all its negative-degree
coefficients vanish. -/
lemma exists_polyToLaurent_iff (f : GmHopf R) :
    (∃ p : Polynomial R, polyToLaurent R p = f) ↔
      ∀ k : ℕ, f.coeff (Int.negSucc k) = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ k
    exact polyToLaurent_coeff_negSucc R p k
  · intro hneg
    let p : Polynomial R :=
      f.coeff.sum fun n r => match n with
        | Int.ofNat k => Polynomial.monomial k r
        | Int.negSucc _ => 0
    refine ⟨p, ?_⟩
    have hcoeff : ∀ k : ℕ, p.coeff k = f.coeff (k : ℤ) := by
      intro k
      dsimp [p]
      rw [Finsupp.sum, ← Polynomial.lcoeff_apply, map_sum]
      by_cases hk : (k : ℤ) ∈ f.coeff.support
      · rw [Finset.sum_eq_single (k : ℤ)]
        · simp [Polynomial.coeff_monomial]
        · intro n _ hnk
          cases n with
          | ofNat m =>
            have hmk : m ≠ k := fun h => hnk (congrArg Int.ofNat h)
            simp [Polynomial.coeff_monomial, hmk]
          | negSucc m => simp
        · intro h; exact absurd hk h
      · have hzero : f.coeff (k : ℤ) = 0 := Finsupp.notMem_support_iff.mp hk
        rw [hzero]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnk : n ≠ (k : ℤ) := fun h => hk (h ▸ hn)
        cases n with
        | ofNat m =>
          have hmk : m ≠ k := fun h => hnk (congrArg Int.ofNat h)
          simp [Polynomial.coeff_monomial, hmk]
        | negSucc m => simp
    ext n
    cases n with
    | ofNat k =>
      change (polyToLaurent R p).coeff (k : ℤ) = f.coeff (k : ℤ)
      rw [polyToLaurent_coeff_ofNat, hcoeff]
    | negSucc k =>
      rw [polyToLaurent_coeff_negSucc, hneg]

/-- Helper: `GmHopf.powAlgHom R (-1)` sends `single m r ↦ single (-m) r`. -/
lemma powAlgHom_neg_one_single (m : ℤ) (r : R) :
    GmHopf.powAlgHom R (-1) (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single (-m) r := by
  have hsingle : AddMonoidAlgebra.single m r = r • LaurentPolynomial.T m := by
    change AddMonoidAlgebra.single m r = r • AddMonoidAlgebra.single m (1 : R)
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul]
  have hT : GmHopf.powAlgHom R (-1) (LaurentPolynomial.T m) = LaurentPolynomial.T (-m) := by
    rw [GmHopf.powAlgHom, GmHopf.evalUnit_T]
    have hpow : (((GmHopf.TUnit R ^ (-1 : ℤ)) ^ m : (GmHopf.TUnit R |> fun _ => (GmHopf R)ˣ)) :
        GmHopf R) = LaurentPolynomial.T (-m) := by
      rw [← zpow_mul, neg_one_mul]
      induction (-m) using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [zpow_add, zpow_one, Units.val_mul, ih]
        change LaurentPolynomial.T (k : ℤ) * LaurentPolynomial.T (1 : ℤ) =
          LaurentPolynomial.T ((k : ℤ) + 1)
        rw [← LaurentPolynomial.T_add]
      | pred k ih =>
        rw [zpow_sub, zpow_one, Units.val_mul, ih]
        change LaurentPolynomial.T (-(k : ℤ)) * LaurentPolynomial.T (-1 : ℤ) =
          LaurentPolynomial.T (-(k : ℤ) - 1)
        rw [sub_eq_add_neg, ← LaurentPolynomial.T_add]
    exact hpow
  rw [hT]
  change r • AddMonoidAlgebra.single (-m) (1 : R) = AddMonoidAlgebra.single (-m) r
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The open immersion `𝔾ₘ ⟶ 𝔸¹` over `Spec R`. -/
noncomputable def gmToA1 (R : Type u) [CommRing R] : Gm R ⟶ A1Scheme R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (polyToLaurent R).toRingHom)) (by
    change Spec.map (CommRingCat.ofHom (polyToLaurent R).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (GmHopf R)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    exact AlgHom.commutes (polyToLaurent R) r)

/-- The zero section `0 : Spec R ⟶ 𝔸¹` over `Spec R`. -/
noncomputable def a1Zero (R : Type u) [CommRing R] : baseSpec R ⟶ A1Scheme R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : R)).toRingHom)) (by
    change Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : R)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R R))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    exact AlgHom.commutes (Polynomial.aeval (0 : R)) r)

/-- The structure morphism `𝔾ₘ ⟶ baseSpec R`. -/
noncomputable def gmProj (R : Type u) [CommRing R] : Gm R ⟶ baseSpec R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R (GmHopf R)))) (by
    change Spec.map (CommRingCat.ofHom (algebraMap R (GmHopf R))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (GmHopf R)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp])

/-- The structure morphism `𝔸¹ ⟶ baseSpec R`. -/
noncomputable def a1Proj (R : Type u) [CommRing R] : A1Scheme R ⟶ baseSpec R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))) (by
    change Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp])

lemma gmToA1_comp_a1Proj : gmToA1 R ≫ a1Proj R = gmProj R := by
  ext1
  change Spec.map (CommRingCat.ofHom (polyToLaurent R).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) =
    Spec.map (CommRingCat.ofHom (algebraMap R (GmHopf R)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
  exact AlgHom.commutes (polyToLaurent R) r

lemma a1Zero_comp_a1Proj : a1Zero R ≫ a1Proj R = 𝟙 (baseSpec R) := by
  ext1
  change Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : R)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) = 𝟙 (Spec ↧R)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (Polynomial.aeval (0 : R)).toRingHom.comp (algebraMap R (Polynomial R)) =
      RingHom.id R := by
    apply RingHom.ext; intro r; exact AlgHom.commutes (Polynomial.aeval (0 : R)) r
  rw [h]; exact Spec.map_id ↧R

/-- Inversion automorphism `t ↦ t⁻¹` on `𝔾ₘ`. -/
noncomputable def gmInv (R : Type u) [CommRing R] : Gm R ⟶ Gm R :=
  Gm.powHom R (-1)

lemma gmInv_comp_gmProj : gmInv R ≫ gmProj R = gmProj R := by
  ext1
  exact (Gm.powHom R (-1)).w

end AffineLineLimits

/-! ### Functor-of-Points Limit Maps for Affine Group Schemes -/

section AffineGroupLimits

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- Restriction homomorphism `G(𝔸¹) →* G(𝔾ₘ)`. -/
noncomputable abbrev gmToA1PointsHom :
    Points ((Spec ↧A).asOver (Spec ↧R)) (A1Scheme R) →*
      Points ((Spec ↧A).asOver (Spec ↧R)) (Gm R) :=
  mapPoints ((Spec ↧A).asOver (Spec ↧R)) (gmToA1 R)

/-- Evaluation-at-zero homomorphism `G(𝔸¹) →* G(R)`. -/
noncomputable abbrev a1ZeroPointsHom :
    Points ((Spec ↧A).asOver (Spec ↧R)) (A1Scheme R) →*
      Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R) :=
  mapPoints ((Spec ↧A).asOver (Spec ↧R)) (a1Zero R)

/-- Constant-section homomorphism `G(R) →* G(𝔾ₘ)`. -/
noncomputable abbrev gmProjPointsHom :
    Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R) →*
      Points ((Spec ↧A).asOver (Spec ↧R)) (Gm R) :=
  mapPoints ((Spec ↧A).asOver (Spec ↧R)) (gmProj R)

/-- Constant-section homomorphism `G(R) →* G(𝔸¹)`. -/
noncomputable abbrev a1ProjPointsHom :
    Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R) →*
      Points ((Spec ↧A).asOver (Spec ↧R)) (A1Scheme R) :=
  mapPoints ((Spec ↧A).asOver (Spec ↧R)) (a1Proj R)

/-- Post-composition with an `R`-algebra homomorphism `ψ : T₁ →ₐ[R] T₂` induces a group
homomorphism on `WithConv (A →ₐ[R] -)`. -/
noncomputable def convPost {T₁ T₂ : Type u} [CommRing T₁] [CommRing T₂]
    [Algebra R T₁] [Algebra R T₂] (ψ : T₁ →ₐ[R] T₂) :
    WithConv (A →ₐ[R] T₁) →* WithConv (A →ₐ[R] T₂) :=
  (Spec.mapMulEquiv (R := R) (S := A) (T := T₂)).symm.toMonoidHom.comp
    ((mapPoints ((Spec ↧A).asOver (Spec ↧R))
      (Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom)) (by
        change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R T₁)) =
          Spec.map (CommRingCat.ofHom (algebraMap R T₂))
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r; exact ψ.commutes r))).comp
      (Spec.mapMulEquiv (R := R) (S := A) (T := T₁)).toMonoidHom)

/-- Functoriality of `Spec.mapMulEquiv` with respect to any `R`-algebra homomorphism `ψ : T₁ →ₐ[R] T₂`. -/
lemma specMapMulEquiv_mapPoints {T₁ T₂ : Type u} [CommRing T₁] [CommRing T₂]
    [Algebra R T₁] [Algebra R T₂] (ψ : T₁ →ₐ[R] T₂) (f : A →ₐ[R] T₁) :
    mapPoints ((Spec ↧A).asOver (Spec ↧R))
      (Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom)) (by
        change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R T₁)) =
          Spec.map (CommRingCat.ofHom (algebraMap R T₂))
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r; exact ψ.commutes r))
      (Spec.mapMulEquiv (WithConv.toConv f)) =
    Spec.mapMulEquiv (WithConv.toConv (ψ.comp f)) := by
  ext1
  change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) =
    Spec.map (CommRingCat.ofHom (ψ.comp f).toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

@[simp]
lemma convPost_apply {T₁ T₂ : Type u} [CommRing T₁] [CommRing T₂]
    [Algebra R T₁] [Algebra R T₂] (ψ : T₁ →ₐ[R] T₂) (f : A →ₐ[R] T₁) :
    convPost R A ψ (WithConv.toConv f) = WithConv.toConv (ψ.comp f) := by
  change (Spec.mapMulEquiv (R := R) (S := A) (T := T₂)).symm
    (mapPoints ((Spec ↧A).asOver (Spec ↧R))
      (Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom)) _)
      (Spec.mapMulEquiv (WithConv.toConv f))) = WithConv.toConv (ψ.comp f)
  rw [specMapMulEquiv_mapPoints, MulEquiv.symm_apply_apply]

lemma convPost_comp {T₁ T₂ T₃ : Type u} [CommRing T₁] [CommRing T₂] [CommRing T₃]
    [Algebra R T₁] [Algebra R T₂] [Algebra R T₃]
    (ψ₂ : T₂ →ₐ[R] T₃) (ψ₁ : T₁ →ₐ[R] T₂) (u : WithConv (A →ₐ[R] T₁)) :
    convPost R A ψ₂ (convPost R A ψ₁ u) = convPost R A (ψ₂.comp ψ₁) u := by
  rcases u with ⟨h⟩
  rw [convPost_apply, convPost_apply, convPost_apply, AlgHom.comp_assoc]

lemma gmToA1PointsHom_specMap (f : A →ₐ[R] Polynomial R) :
    gmToA1PointsHom R A (Spec.mapMulEquiv (WithConv.toConv f)) =
      Spec.mapMulEquiv (WithConv.toConv ((polyToLaurent R).comp f)) :=
  specMapMulEquiv_mapPoints R A (polyToLaurent R) f

lemma a1ZeroPointsHom_specMap (f : A →ₐ[R] Polynomial R) :
    a1ZeroPointsHom R A (Spec.mapMulEquiv (WithConv.toConv f)) =
      Spec.mapMulEquiv (WithConv.toConv ((Polynomial.aeval (0 : R)).comp f)) :=
  specMapMulEquiv_mapPoints R A (Polynomial.aeval (0 : R)) f

lemma gmProjPointsHom_specMap (f : A →ₐ[R] R) :
    gmProjPointsHom R A (Spec.mapMulEquiv (WithConv.toConv f)) =
      Spec.mapMulEquiv (WithConv.toConv ((Algebra.ofId R (GmHopf R)).comp f)) :=
  specMapMulEquiv_mapPoints R A (Algebra.ofId R (GmHopf R)) f

/-- Uniqueness of limits as `t → 0`: for any affine group scheme `Spec A` over any commutative
ring `R`, `G(𝔸¹) →* G(𝔾ₘ)` is injective. -/
lemma gmToA1PointsHom_injective : Function.Injective (gmToA1PointsHom R A) := by
  intro x₁ x₂ h
  let f₁ := ((Spec.mapMulEquiv (R := R) (S := A) (T := Polynomial R)).symm x₁).ofConv
  let f₂ := ((Spec.mapMulEquiv (R := R) (S := A) (T := Polynomial R)).symm x₂).ofConv
  have hx₁ : Spec.mapMulEquiv (WithConv.toConv f₁) = x₁ :=
    (Spec.mapMulEquiv (R := R) (S := A) (T := Polynomial R)).apply_symm_apply x₁
  have hx₂ : Spec.mapMulEquiv (WithConv.toConv f₂) = x₂ :=
    (Spec.mapMulEquiv (R := R) (S := A) (T := Polynomial R)).apply_symm_apply x₂
  rw [← hx₁, ← hx₂, gmToA1PointsHom_specMap, gmToA1PointsHom_specMap] at h
  have hcomp := congrArg WithConv.ofConv
    ((Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).injective h)
  have hf : f₁ = f₂ := by
    apply AlgHom.ext; intro a
    exact polyToLaurent_injective R (AlgHom.congr_fun hcomp a)
  rw [← hx₁, ← hx₂, hf]

/-- Algebraic criterion for existence of a limit at `t = 0`: an element `x ∈ G(𝔾ₘ)` extends to
`G(𝔸¹)` if and only if for every `a ∈ A`, the corresponding Laurent polynomial has no negative
powers of `T`. -/
lemma mem_range_gmToA1PointsHom_iff (x : Points ((Spec ↧A).asOver (Spec ↧R)) (Gm R)) :
    x ∈ (gmToA1PointsHom R A).range ↔
      ∀ (a : A) (k : ℕ),
        (((Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).symm x).ofConv a).coeff
          (Int.negSucc k) = 0 := by
  let φ := ((Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).symm x).ofConv
  have hφ : Spec.mapMulEquiv (WithConv.toConv φ) = x :=
    (Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).apply_symm_apply x
  constructor
  · rintro ⟨y, hy⟩ a k
    let ψ := ((Spec.mapMulEquiv (R := R) (S := A) (T := Polynomial R)).symm y).ofConv
    have hψ : Spec.mapMulEquiv (WithConv.toConv ψ) = y :=
      (Spec.mapMulEquiv (R := R) (S := A) (T := Polynomial R)).apply_symm_apply y
    rw [← hψ, gmToA1PointsHom_specMap, ← hφ] at hy
    have heq := congrArg WithConv.ofConv
      ((Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).injective hy)
    have ha : polyToLaurent R (ψ a) = φ a := AlgHom.congr_fun heq a
    rw [← ha]
    exact polyToLaurent_coeff_negSucc R (ψ a) k
  · intro hneg
    have hex : ∀ a : A, ∃ p : Polynomial R, polyToLaurent R p = φ a := fun a =>
      (exists_polyToLaurent_iff R (φ a)).mpr (hneg a)
    choose ψfun hψfun using hex
    let ψ : A →ₐ[R] Polynomial R :=
      { toFun := ψfun
        map_one' := polyToLaurent_injective R (by rw [hψfun, map_one, map_one])
        map_mul' := fun a b => polyToLaurent_injective R (by
          rw [map_mul, hψfun, hψfun, hψfun, map_mul])
        map_zero' := polyToLaurent_injective R (by rw [hψfun, map_zero, map_zero])
        map_add' := fun a b => polyToLaurent_injective R (by
          rw [map_add, hψfun, hψfun, hψfun, map_add])
        commutes' := fun r => polyToLaurent_injective R (by
          rw [hψfun, AlgHom.commutes, AlgHom.commutes]) }
    refine ⟨Spec.mapMulEquiv (WithConv.toConv ψ), ?_⟩
    rw [gmToA1PointsHom_specMap, ← hφ]
    congr 1; apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; exact hψfun a

/-- If a morphism `x : 𝔾ₘ ⟶ Spec A` extends both
to `t = 0` and to `t = ∞` (via `t ↦ t⁻¹`), then `x` is constant. -/
lemma eq_const_of_mem_range_and_inv (x : Points ((Spec ↧A).asOver (Spec ↧R)) (Gm R))
    (h0 : x ∈ (gmToA1PointsHom R A).range)
    (hinf : mapPoints ((Spec ↧A).asOver (Spec ↧R)) (gmInv R) x ∈ (gmToA1PointsHom R A).range) :
    ∃ g : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R), x = gmProjPointsHom R A g := by
  let φ := ((Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).symm x).ofConv
  have hφ : Spec.mapMulEquiv (WithConv.toConv φ) = x :=
    (Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).apply_symm_apply x
  have hneg : ∀ (a : A) (k : ℕ), (φ a).coeff (Int.negSucc k) = 0 :=
    (mem_range_gmToA1PointsHom_iff R A x).mp h0
  have hinv_alg : ((Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).symm
      (mapPoints ((Spec ↧A).asOver (Spec ↧R)) (gmInv R) x)).ofConv =
      (GmHopf.powAlgHom R (-1)).comp φ := by
    have h1 : mapPoints ((Spec ↧A).asOver (Spec ↧R)) (gmInv R) x =
        Spec.mapMulEquiv (WithConv.toConv ((GmHopf.powAlgHom R (-1)).comp φ)) := by
      rw [← hφ]
      ext1
      change Spec.map (CommRingCat.ofHom (GmHopf.powAlgHom R (-1)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom φ.toRingHom) =
        Spec.map (CommRingCat.ofHom ((GmHopf.powAlgHom R (-1)).comp φ).toRingHom)
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
    rw [h1, MulEquiv.symm_apply_apply]
  have hpos : ∀ (a : A) (k : ℕ), (φ a).coeff ((k + 1 : ℕ) : ℤ) = 0 := by
    intro a k
    have hinv := (mem_range_gmToA1PointsHom_iff R A _).mp hinf a k
    rw [hinv_alg, AlgHom.comp_apply] at hinv
    have hcoeff_pow : ∀ (f : GmHopf R) (n : ℤ),
        (GmHopf.powAlgHom R (-1) f).coeff n = f.coeff (-n) := by
      intro f n
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f₁ f₂ hf₁ hf₂ =>
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf₁, hf₂]
      | single m r =>
        rw [powAlgHom_neg_one_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
        by_cases hmn : -m = n
        · have hm : m = -n := by omega
          rw [hmn, hm, Finsupp.single_eq_same, Finsupp.single_eq_same]
        · have h1 : n ≠ -m := Ne.symm hmn
          have h2 : -n ≠ m := by omega
          rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
    rw [hcoeff_pow] at hinv
    have heq : -(Int.negSucc k) = ((k + 1 : ℕ) : ℤ) := by omega
    rwa [heq] at hinv
  have hconst : ∀ a : A, φ a = algebraMap R (GmHopf R) ((φ a).coeff 0) := by
    intro a
    ext n
    change (φ a).coeff n = (AddMonoidAlgebra.single (0 : ℤ) ((φ a).coeff 0)).coeff n
    rw [AddMonoidAlgebra.coeff_single]
    cases n with
    | ofNat m =>
      cases m with
      | zero => simp
      | succ k =>
        have hne : Int.ofNat (k + 1) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [Finsupp.single_eq_of_ne hne]
        exact hpos a k
    | negSucc k =>
      have hne : Int.negSucc k ≠ 0 := by omega
      rw [Finsupp.single_eq_of_ne hne]
      exact hneg a k
  obtain ⟨y, hy⟩ := h0
  let ψ := ((Spec.mapMulEquiv (R := R) (S := A) (T := Polynomial R)).symm y).ofConv
  have hψ : Spec.mapMulEquiv (WithConv.toConv ψ) = y :=
    (Spec.mapMulEquiv (R := R) (S := A) (T := Polynomial R)).apply_symm_apply y
  have hcomp : (polyToLaurent R).comp ψ = φ := by
    rw [← hψ, gmToA1PointsHom_specMap, ← hφ] at hy
    exact congrArg WithConv.ofConv
      ((Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).injective hy)
  let gAlg : A →ₐ[R] R := (Polynomial.aeval (0 : R)).comp ψ
  refine ⟨Spec.mapMulEquiv (WithConv.toConv gAlg), ?_⟩
  rw [gmProjPointsHom_specMap, ← hφ]
  congr 1; apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  change φ a = algebraMap R (GmHopf R) (Polynomial.aeval (0 : R) (ψ a))
  rw [evalZero_eq_polyToLaurent_coeff_zero, ← AlgHom.comp_apply (polyToLaurent R) ψ a, hcomp]
  exact hconst a

end AffineGroupLimits

/-! ### Dynamic Subgroups `P_G(c)`, `L_G(c)`, `U_G(c)` and the Limit Retraction -/

section DynamicSubgroups

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- The conjugation orbit homomorphism `G(R) →* G(𝔾ₘ)` attached to a cocharacter `c : 𝔾ₘ ⟶ G`,
sending `g ↦ c(t) · g · c(t)⁻¹`. -/
noncomputable def conjOrbitHom (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R) →*
      Points ((Spec ↧A).asOver (Spec ↧R)) (Gm R) where
  toFun g := c.hom * gmProjPointsHom R A g * c.hom⁻¹
  map_one' := by simp
  map_mul' g₁ g₂ := by simp [map_mul, mul_assoc]

/-- The dynamic parabolic subgroup `P_G(c) ≤ G(R)` associated to a cocharacter `c : 𝔾ₘ ⟶ G`:
the subgroup of elements `g ∈ G(R)` such that `lim_{t → 0} c(t) g c(t)⁻¹` exists. -/
noncomputable def dynamicParabolic (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)) :=
  (gmToA1PointsHom R A).range.comap (conjOrbitHom R A c)

/-- The dynamic Levi subgroup `L_G(c) ≤ G(R)` associated to a cocharacter `c : 𝔾ₘ ⟶ G`:
the centralizer of `c` in `G(R)`, i.e., `{g ∈ G(R) | c(t) g c(t)⁻¹ = g}`. -/
noncomputable def dynamicLevi (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)) where
  carrier := {g | conjOrbitHom R A c g = gmProjPointsHom R A g}
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change conjOrbitHom R A c (g₁ * g₂) = gmProjPointsHom R A (g₁ * g₂)
    rw [map_mul, map_mul, h₁, h₂]
  inv_mem' {g} hg := by
    change conjOrbitHom R A c g⁻¹ = gmProjPointsHom R A g⁻¹
    rw [map_inv, map_inv, hg]

lemma mem_dynamicParabolic_iff (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    (g : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)) :
    g ∈ dynamicParabolic R A c ↔ conjOrbitHom R A c g ∈ (gmToA1PointsHom R A).range :=
  Iff.rfl

lemma mem_dynamicLevi_iff (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    (g : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)) :
    g ∈ dynamicLevi R A c ↔ conjOrbitHom R A c g = gmProjPointsHom R A g :=
  Iff.rfl

/-- `L_G(c) ≤ P_G(c)`: every element commuting with `c` has a constant conjugation orbit, hence
trivially admits a limit as `t → 0`. -/
lemma dynamicLevi_le_dynamicParabolic (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    dynamicLevi R A c ≤ dynamicParabolic R A c := by
  intro g hg
  rw [mem_dynamicParabolic_iff, hg]
  refine ⟨a1ProjPointsHom R A g, ?_⟩
  change gmToA1 R ≫ a1Proj R ≫ g = gmProj R ≫ g
  rw [← Category.assoc, gmToA1_comp_a1Proj]

/-- Helper: injectivity of `id ⊗ polyToLaurent : R[s, s⁻¹] ⊗ R[t] → R[s, s⁻¹] ⊗ R[t, t⁻¹]`
over any commutative ring `R`. -/
private lemma id_tensor_polyToLaurent_injective :
    Function.Injective
      (Algebra.TensorProduct.map (AlgHom.id R (GmHopf R)) (polyToLaurent R)) := by
  have hzero : ∀ z : GmHopf R ⊗[R] Polynomial R,
      Algebra.TensorProduct.map (AlgHom.id R (GmHopf R)) (polyToLaurent R) z = 0 → z = 0 := by
    intro z hz
    have hex : ∀ w : GmHopf R ⊗[R] Polynomial R, ∃ s : Finset ℤ,
        w = ∑ m ∈ s, AddMonoidAlgebra.single m (1 : R) ⊗ₜ[R]
          ((TensorProduct.lid R (Polynomial R)).toLinearMap
            ((coeffLM R m).rTensor (Polynomial R) w)) := by
      intro w
      classical
      have hadd : ∀ {x y : GmHopf R ⊗[R] Polynomial R},
          (∃ sx : Finset ℤ, x = ∑ m ∈ sx, AddMonoidAlgebra.single m (1 : R) ⊗ₜ[R]
            ((TensorProduct.lid R (Polynomial R)).toLinearMap
              ((coeffLM R m).rTensor (Polynomial R) x))) →
          (∃ sy : Finset ℤ, y = ∑ m ∈ sy, AddMonoidAlgebra.single m (1 : R) ⊗ₜ[R]
            ((TensorProduct.lid R (Polynomial R)).toLinearMap
              ((coeffLM R m).rTensor (Polynomial R) y))) →
          ∃ s : Finset ℤ, x + y = ∑ m ∈ s, AddMonoidAlgebra.single m (1 : R) ⊗ₜ[R]
            ((TensorProduct.lid R (Polynomial R)).toLinearMap
              ((coeffLM R m).rTensor (Polynomial R) (x + y))) := by
        intro x y ⟨sx, hxs⟩ ⟨sy, hys⟩
        refine ⟨sx ∪ sy, ?_⟩
        have hx' : x = ∑ m ∈ sx ∪ sy, AddMonoidAlgebra.single m (1 : R) ⊗ₜ[R]
            ((TensorProduct.lid R (Polynomial R)).toLinearMap
              ((coeffLM R m).rTensor (Polynomial R) x)) := by
          conv_lhs => rw [hxs]
          refine Finset.sum_subset Finset.subset_union_left fun m _ hmx => ?_
          have h0 : ((TensorProduct.lid R (Polynomial R)).toLinearMap
              ((coeffLM R m).rTensor (Polynomial R) x)) = 0 := by
            rw [hxs, map_sum, map_sum]
            refine Finset.sum_eq_zero fun m' hm' => ?_
            have hne : m' ≠ m := fun h => hmx (h ▸ hm')
            simp only [LinearEquiv.coe_coe, LinearMap.rTensor_tmul, coeffLM_single_of_ne hne,
              TensorProduct.lid_tmul, zero_smul]
          rw [h0, TensorProduct.tmul_zero]
        have hy' : y = ∑ m ∈ sx ∪ sy, AddMonoidAlgebra.single m (1 : R) ⊗ₜ[R]
            ((TensorProduct.lid R (Polynomial R)).toLinearMap
              ((coeffLM R m).rTensor (Polynomial R) y)) := by
          conv_lhs => rw [hys]
          refine Finset.sum_subset Finset.subset_union_right fun m _ hmy => ?_
          have h0 : ((TensorProduct.lid R (Polynomial R)).toLinearMap
              ((coeffLM R m).rTensor (Polynomial R) y)) = 0 := by
            rw [hys, map_sum, map_sum]
            refine Finset.sum_eq_zero fun m' hm' => ?_
            have hne : m' ≠ m := fun h => hmy (h ▸ hm')
            simp only [LinearEquiv.coe_coe, LinearMap.rTensor_tmul, coeffLM_single_of_ne hne,
              TensorProduct.lid_tmul, zero_smul]
          rw [h0, TensorProduct.tmul_zero]
        conv_lhs => rw [hx', hy']
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_add, map_add, TensorProduct.tmul_add]
      induction w using TensorProduct.inductionOn with
      | tmul f p =>
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => refine ⟨∅, by simp⟩
        | add f₁ f₂ h₁ h₂ =>
          rw [TensorProduct.add_tmul]
          exact hadd h₁ h₂
        | single m r =>
          refine ⟨{m}, ?_⟩
          simp only [Finset.sum_singleton, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
            coeffLM_single_same, TensorProduct.lid_tmul]
          rw [← TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      | add x y hx hy => exact hadd hx hy
    obtain ⟨s, hs⟩ := hex z
    rw [hs]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hpm : polyToLaurent R ((TensorProduct.lid R (Polynomial R)).toLinearMap
        ((coeffLM R m).rTensor (Polynomial R) z)) = 0 := by
      have hcomm : (TensorProduct.lid R (GmHopf R)).toLinearMap ∘ₗ
            (coeffLM R m).rTensor (GmHopf R) ∘ₗ
              (Algebra.TensorProduct.map (AlgHom.id R (GmHopf R)) (polyToLaurent R)).toLinearMap =
          (polyToLaurent R).toLinearMap ∘ₗ
            (TensorProduct.lid R (Polynomial R)).toLinearMap ∘ₗ
              (coeffLM R m).rTensor (Polynomial R) := by
        apply TensorProduct.ext'
        intro f p
        simp
      have hval := LinearMap.congr_fun hcomm z
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hval
      rw [hz, map_zero, map_zero] at hval
      exact hval.symm
    have hp0 := polyToLaurent_injective R (hpm.trans (map_zero (polyToLaurent R)).symm)
    rw [hp0, TensorProduct.tmul_zero]
  intro z₁ z₂ h
  rw [← sub_eq_zero]
  exact hzero (z₁ - z₂) (by rw [map_sub, h, sub_self])

/-- The limit map `g ↦ lim_{t → 0} c(t) g c(t)⁻¹` as a group homomorphism `P_G(c) →* G(R)`. -/
noncomputable def limitMap (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    dynamicParabolic R A c →* Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R) where
  toFun p := a1ZeroPointsHom R A p.2.choose
  map_one' := by
    have h1 : (1 : dynamicParabolic R A c).2.choose = 1 := by
      apply gmToA1PointsHom_injective R A
      rw [(1 : dynamicParabolic R A c).2.choose_spec, map_one]
      exact map_one (conjOrbitHom R A c)
    rw [h1, map_one]
  map_mul' p₁ p₂ := by
    have hmul : (p₁ * p₂).2.choose = p₁.2.choose * p₂.2.choose := by
      apply gmToA1PointsHom_injective R A
      rw [(p₁ * p₂).2.choose_spec, map_mul, p₁.2.choose_spec, p₂.2.choose_spec]
      exact map_mul (conjOrbitHom R A c) p₁.1 p₂.1
    rw [hmul, map_mul]

/-- Characterization of `limitMap`: if `f̃ ∈ G(𝔸¹)` extends `conjOrbit c p`, then
`limitMap c p = f̃(0)`. -/
lemma limitMap_eq_of_lift (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    (p : dynamicParabolic R A c) (f : Points ((Spec ↧A).asOver (Spec ↧R)) (A1Scheme R))
    (hf : gmToA1PointsHom R A f = conjOrbitHom R A c p.1) :
    limitMap R A c p = a1ZeroPointsHom R A f := by
  have heq : p.2.choose = f :=
    gmToA1PointsHom_injective R A (p.2.choose_spec.trans hf.symm)
  exact congrArg (a1ZeroPointsHom R A) heq

/-- For every `p ∈ P_G(c)`, its limit
`lim_{t → 0} c(t) p c(t)⁻¹` commutes with `c`, i.e., lies in the dynamic Levi subgroup `L_G(c)`. -/
theorem limitMap_mem_dynamicLevi (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    (p : dynamicParabolic R A c) :
    limitMap R A c p ∈ dynamicLevi R A c := by
  let f := p.2.choose
  have hf : gmToA1PointsHom R A f = conjOrbitHom R A c p.1 := p.2.choose_spec
  let fAlg : A →ₐ[R] Polynomial R :=
    ((Spec.mapMulEquiv (R := R) (S := A) (T := Polynomial R)).symm f).ofConv
  have hfAlg : Spec.mapMulEquiv (WithConv.toConv fAlg) = f :=
    (Spec.mapMulEquiv (R := R) (S := A) (T := Polynomial R)).apply_symm_apply f
  let cAlg : A →ₐ[R] GmHopf R :=
    ((Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).symm c.hom).ofConv
  have hcAlg : Spec.mapMulEquiv (WithConv.toConv cAlg) = c.hom :=
    (Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).apply_symm_apply c.hom
  let pAlg : A →ₐ[R] R :=
    ((Spec.mapMulEquiv (R := R) (S := A) (T := R)).symm p.1).ofConv
  have hpAlg : Spec.mapMulEquiv (WithConv.toConv pAlg) = p.1 :=
    (Spec.mapMulEquiv (R := R) (S := A) (T := R)).apply_symm_apply p.1
  let T_ST := GmHopf R ⊗[R] Polynomial R
  let T_SS := GmHopf R ⊗[R] GmHopf R
  let mulST : Polynomial R →ₐ[R] T_ST :=
    Polynomial.aeval (LaurentPolynomial.T (1 : ℤ) ⊗ₜ[R] Polynomial.X)
  let inclL : GmHopf R →ₐ[R] T_ST := Algebra.TensorProduct.includeLeft
  let inclR : Polynomial R →ₐ[R] T_ST := Algebra.TensorProduct.includeRight
  let Ψ₁ : WithConv (A →ₐ[R] T_ST) :=
    convPost R A inclL (WithConv.toConv cAlg) *
      convPost R A inclR (WithConv.toConv fAlg) *
      (convPost R A inclL (WithConv.toConv cAlg))⁻¹
  let Ψ₂ : WithConv (A →ₐ[R] T_ST) := convPost R A mulST (WithConv.toConv fAlg)
  let j : T_ST →ₐ[R] T_SS := Algebra.TensorProduct.map (AlgHom.id R (GmHopf R)) (polyToLaurent R)
  have hj_eq : convPost R A j Ψ₁ = convPost R A j Ψ₂ := by
    let inclL' : GmHopf R →ₐ[R] T_SS := Algebra.TensorProduct.includeLeft
    let inclR' : GmHopf R →ₐ[R] T_SS := Algebra.TensorProduct.includeRight
    let mulSS : GmHopf R →ₐ[R] T_SS := Bialgebra.comulAlgHom R (GmHopf R)
    have hc_mul : convPost R A inclL' (WithConv.toConv cAlg) *
        convPost R A inclR' (WithConv.toConv cAlg) =
        convPost R A mulSS (WithConv.toConv cAlg) := by
      have := c.isMonHom
      let hc_bialg := (hopfSpecPreimage R c.hom).hom
      have hc_eq_alg : cAlg = hc_bialg.toAlgHom := by
        have h1 : hopfSpecHom R (hopfSpecPreimage R c.hom) = c.hom := hopfSpec_map_preimage R c.hom
        apply WithConv.toConv_injective
        apply (Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).injective
        rw [hcAlg, ← h1]
        ext1; rfl
      rw [convPost_apply, convPost_apply, convPost_apply]
      apply WithConv.ofConv_injective
      rw [hc_eq_alg]
      apply AlgHom.ext; intro a
      rw [AlgHom.convMul_def]
      change (Algebra.TensorProduct.lmul' R)
        (Algebra.TensorProduct.map (inclL'.comp hc_bialg.toAlgHom) (inclR'.comp hc_bialg.toAlgHom)
          (Coalgebra.comul (R := R) a)) =
        Coalgebra.comul (R := R) (hc_bialg a)
      have hmap : (Algebra.TensorProduct.lmul' R).toLinearMap ∘ₗ
            (Algebra.TensorProduct.map (inclL'.comp hc_bialg.toAlgHom)
              (inclR'.comp hc_bialg.toAlgHom)).toLinearMap =
          (TensorProduct.map hc_bialg.toLinearMap hc_bialg.toLinearMap) := by
        apply TensorProduct.ext'
        intro x y
        change (hc_bialg x ⊗ₜ[R] (1 : GmHopf R)) * ((1 : GmHopf R) ⊗ₜ[R] hc_bialg y) =
          hc_bialg x ⊗ₜ[R] hc_bialg y
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hval := LinearMap.congr_fun hmap (Coalgebra.comul (R := R) a)
      exact hval.trans (LinearMap.congr_fun hc_bialg.map_comp_comul a)
    have hf_conj : convPost R A (polyToLaurent R) (WithConv.toConv fAlg) =
        WithConv.toConv cAlg * convPost R A (Algebra.ofId R (GmHopf R)) (WithConv.toConv pAlg) *
          (WithConv.toConv cAlg)⁻¹ := by
      apply (Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).injective
      rw [convPost_apply, ← gmToA1PointsHom_specMap, hfAlg, hf]
      change c.hom * gmProjPointsHom R A p.1 * c.hom⁻¹ = _
      rw [map_mul, map_mul, map_inv, hcAlg, convPost_apply, ← gmProjPointsHom_specMap, hpAlg]
    have h1 : j.comp inclL = inclL' := by
      apply AlgHom.ext; intro x
      change (Algebra.TensorProduct.map (AlgHom.id R (GmHopf R)) (polyToLaurent R))
        (x ⊗ₜ[R] (1 : Polynomial R)) = x ⊗ₜ[R] (1 : GmHopf R)
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
    have h2 : j.comp inclR = inclR'.comp (polyToLaurent R) := by
      apply AlgHom.ext; intro q
      change (Algebra.TensorProduct.map (AlgHom.id R (GmHopf R)) (polyToLaurent R))
        ((1 : GmHopf R) ⊗ₜ[R] q) = (1 : GmHopf R) ⊗ₜ[R] polyToLaurent R q
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    have h3 : j.comp mulST = mulSS.comp (polyToLaurent R) := by
      apply Polynomial.algHom_ext
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      dsimp only [mulST, polyToLaurent]
      rw [Polynomial.aeval_X, Polynomial.aeval_X]
      change (Algebra.TensorProduct.map (AlgHom.id R (GmHopf R)) (polyToLaurent R))
        (LaurentPolynomial.T (1 : ℤ) ⊗ₜ[R] Polynomial.X) =
        Coalgebra.comul (R := R) (AddMonoidAlgebra.single (1 : ℤ) (1 : R))
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AddMonoidAlgebra.comul_single]
      change LaurentPolynomial.T (1 : ℤ) ⊗ₜ[R] (Polynomial.aeval (LaurentPolynomial.T (1 : ℤ))
          Polynomial.X) =
        LaurentPolynomial.T (1 : ℤ) ⊗ₜ[R] LaurentPolynomial.T (1 : ℤ)
      rw [Polynomial.aeval_X]
    have h4 : inclR'.comp (Algebra.ofId R (GmHopf R)) = Algebra.ofId R T_SS := by
      apply AlgHom.ext; intro r; simp
    have h5 : mulSS.comp (Algebra.ofId R (GmHopf R)) = Algebra.ofId R T_SS := by
      apply AlgHom.ext; intro r; simp
    dsimp only [Ψ₁, Ψ₂]
    have hinv_j : ∀ u, convPost R A j u⁻¹ = (convPost R A j u)⁻¹ := map_inv (convPost R A j)
    have hinv_R : ∀ u, convPost R A inclR' u⁻¹ = (convPost R A inclR' u)⁻¹ :=
      map_inv (convPost R A inclR')
    have hinv_M : ∀ u, convPost R A mulSS u⁻¹ = (convPost R A mulSS u)⁻¹ :=
      map_inv (convPost R A mulSS)
    rw [map_mul, map_mul, hinv_j, convPost_comp, convPost_comp, convPost_comp,
      h1, h2, h3, ← convPost_comp R A inclR' (polyToLaurent R),
      ← convPost_comp R A mulSS (polyToLaurent R), hf_conj,
      map_mul, map_mul, hinv_R, map_mul, map_mul, hinv_M,
      convPost_comp, convPost_comp, h4, h5, ← hc_mul]
    have hgrp : ∀ {G : Type u} [Group G] (a b x : G),
        a * (b * x * b⁻¹) * a⁻¹ = a * b * x * (a * b)⁻¹ := fun a b x => by group
    exact hgrp (G := WithConv (A →ₐ[R] T_SS)) _ _ _
  have hΨ : Ψ₁ = Ψ₂ := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext; intro a
    have hjeq' : WithConv.toConv (j.comp Ψ₁.ofConv) = WithConv.toConv (j.comp Ψ₂.ofConv) := by
      rw [← convPost_apply, ← convPost_apply]
      exact hj_eq
    exact id_tensor_polyToLaurent_injective R
      (AlgHom.congr_fun (congrArg WithConv.ofConv hjeq') a)
  let ev0 : T_ST →ₐ[R] GmHopf R :=
    Algebra.TensorProduct.lift (AlgHom.id R (GmHopf R))
      ((Algebra.ofId R (GmHopf R)).comp (Polynomial.aeval (0 : R)))
      (fun _ _ => Commute.all _ _)
  have hev_eq : convPost R A ev0 Ψ₁ = convPost R A ev0 Ψ₂ := congrArg (convPost R A ev0) hΨ
  have hevL : ev0.comp inclL = AlgHom.id R (GmHopf R) := by
    apply AlgHom.ext; intro x
    change (Algebra.TensorProduct.lift (AlgHom.id R (GmHopf R))
      ((Algebra.ofId R (GmHopf R)).comp (Polynomial.aeval (0 : R)))
      (fun _ _ => Commute.all _ _)) (x ⊗ₜ[R] (1 : Polynomial R)) = x
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_one, mul_one]
  have hevR : ev0.comp inclR = (Algebra.ofId R (GmHopf R)).comp (Polynomial.aeval (0 : R)) := by
    apply AlgHom.ext; intro q
    change (Algebra.TensorProduct.lift (AlgHom.id R (GmHopf R))
      ((Algebra.ofId R (GmHopf R)).comp (Polynomial.aeval (0 : R)))
      (fun _ _ => Commute.all _ _)) ((1 : GmHopf R) ⊗ₜ[R] q) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  have hevM : ev0.comp mulST = (Algebra.ofId R (GmHopf R)).comp (Polynomial.aeval (0 : R)) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    dsimp only [mulST]
    rw [Polynomial.aeval_X, Polynomial.aeval_X]
    change (Algebra.TensorProduct.lift (AlgHom.id R (GmHopf R))
      ((Algebra.ofId R (GmHopf R)).comp (Polynomial.aeval (0 : R)))
      (fun _ _ => Commute.all _ _)) (LaurentPolynomial.T (1 : ℤ) ⊗ₜ[R] Polynomial.X) =
      (Algebra.ofId R (GmHopf R)) 0
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Polynomial.aeval_X, map_zero, mul_zero]
  dsimp only [Ψ₁, Ψ₂] at hev_eq
  have hinv_ev0 : ∀ u, convPost R A ev0 u⁻¹ = (convPost R A ev0 u)⁻¹ := map_inv (convPost R A ev0)
  rw [map_mul, map_mul, hinv_ev0, convPost_comp, convPost_comp, convPost_comp,
    hevL, hevR, hevM] at hev_eq
  have hspec := congrArg (Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)) hev_eq
  rw [map_mul, map_mul, map_inv] at hspec
  have hlim : limitMap R A c p =
      Spec.mapMulEquiv (WithConv.toConv ((Polynomial.aeval (0 : R)).comp fAlg)) := by
    change a1ZeroPointsHom R A f = _
    rw [← hfAlg, a1ZeroPointsHom_specMap]
  rw [mem_dynamicLevi_iff]
  change c.hom * gmProjPointsHom R A (limitMap R A c p) * c.hom⁻¹ =
    gmProjPointsHom R A (limitMap R A c p)
  rw [hlim, gmProjPointsHom_specMap, ← AlgHom.comp_assoc]
  have hId : convPost R A (AlgHom.id R (GmHopf R)) (WithConv.toConv cAlg) = WithConv.toConv cAlg := by
    rw [convPost_apply]; rfl
  rw [hId, convPost_apply, hcAlg] at hspec
  exact hspec

/-- The limit retraction homomorphism `c_λ : P_G(c) →* L_G(c)`, sending
`p ↦ lim_{t → 0} c(t) p c(t)⁻¹`. -/
noncomputable def limitRetract (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    dynamicParabolic R A c →* dynamicLevi R A c where
  toFun p := ⟨limitMap R A c p, limitMap_mem_dynamicLevi R A c p⟩
  map_one' := by ext1; exact map_one (limitMap R A c)
  map_mul' p₁ p₂ := by ext1; exact map_mul (limitMap R A c) p₁ p₂

/-- `limitRetract` restricts to the identity on `L_G(c)`. -/
lemma limitRetract_of_mem_levi (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    (l : dynamicLevi R A c) :
    limitRetract R A c ⟨l.1, dynamicLevi_le_dynamicParabolic R A c l.2⟩ = l := by
  ext1
  change limitMap R A c ⟨l.1, _⟩ = l.1
  have hl : conjOrbitHom R A c l.1 = gmProjPointsHom R A l.1 := l.2
  have hlift : gmToA1PointsHom R A (a1ProjPointsHom R A l.1) = conjOrbitHom R A c l.1 := by
    rw [hl]
    change gmToA1 R ≫ a1Proj R ≫ l.1 = gmProj R ≫ l.1
    rw [← Category.assoc, gmToA1_comp_a1Proj]
  rw [limitMap_eq_of_lift R A c ⟨l.1, dynamicLevi_le_dynamicParabolic R A c l.2⟩
    (a1ProjPointsHom R A l.1) hlift]
  change a1Zero R ≫ a1Proj R ≫ l.1 = l.1
  rw [← Category.assoc, a1Zero_comp_a1Proj, Category.id_comp]

/-- The dynamic subgroup `U_G(c) ≤ G(R)` (the "unipotent radical" of `P_G(c)`): the kernel of `limitRetract : P_G(c) →* L_G(c)`,
i.e., elements `g ∈ P_G(c)` such that `lim_{t → 0} c(t) g c(t)⁻¹ = 1`. -/
noncomputable def dynamicUnipotent (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)) :=
  (limitRetract R A c).ker.map (dynamicParabolic R A c).subtype

lemma dynamicUnipotent_le_dynamicParabolic (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    dynamicUnipotent R A c ≤ dynamicParabolic R A c := by
  rintro g ⟨p, _, rfl⟩
  exact p.2

lemma mem_dynamicUnipotent_iff (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    (g : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)) :
    g ∈ dynamicUnipotent R A c ↔
      ∃ hg : g ∈ dynamicParabolic R A c, limitMap R A c ⟨g, hg⟩ = 1 := by
  constructor
  · rintro ⟨⟨g', hg'⟩, hker, rfl⟩
    exact ⟨hg', congrArg Subtype.val hker⟩
  · rintro ⟨hg, hlim⟩
    exact ⟨⟨g, hg⟩, Subtype.ext hlim, rfl⟩

/-- `U_G(c)` is normalized by `P_G(c)` (i.e., `U_G(c) ⊴ P_G(c)`). -/
lemma dynamicUnipotent_normal_in_parabolic (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    {p u : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)}
    (hp : p ∈ dynamicParabolic R A c) (hu : u ∈ dynamicUnipotent R A c) :
    p * u * p⁻¹ ∈ dynamicUnipotent R A c := by
  obtain ⟨hu_p, hu_lim⟩ := (mem_dynamicUnipotent_iff R A c u).mp hu
  have hmem : p * u * p⁻¹ ∈ dynamicParabolic R A c :=
    mul_mem (mul_mem hp hu_p) (inv_mem hp)
  refine (mem_dynamicUnipotent_iff R A c _).mpr ⟨hmem, ?_⟩
  change limitMap R A c (⟨p, hp⟩ * ⟨u, hu_p⟩ * ⟨p, hp⟩⁻¹) = 1
  rw [map_mul, map_mul, map_inv, hu_lim, mul_one, mul_inv_cancel]

/-- `L_G(c) ∩ U_G(c) = 1`. -/
theorem dynamicLevi_inf_dynamicUnipotent (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    dynamicLevi R A c ⊓ dynamicUnipotent R A c = ⊥ := by
  rw [eq_bot_iff]
  intro g ⟨hl, hu⟩
  obtain ⟨hg, hlim⟩ := (mem_dynamicUnipotent_iff R A c g).mp hu
  have hret := congrArg Subtype.val (limitRetract_of_mem_levi R A c ⟨g, hl⟩)
  change limitMap R A c ⟨g, _⟩ = g at hret
  exact hret.symm.trans hlim

/-- Semidirect product decomposition `P_G(c) = L_G(c) ⋉ U_G(c)` of abstract groups: every element `p ∈ P_G(c)`
factors uniquely as `p = l * u` with `l ∈ L_G(c)` and `u ∈ U_G(c)`. -/
theorem dynamicParabolic_decomp (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    {p : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)} (hp : p ∈ dynamicParabolic R A c) :
    ∃! lu : dynamicLevi R A c × dynamicUnipotent R A c, p = lu.1.1 * lu.2.1 := by
  let l : dynamicLevi R A c := limitRetract R A c ⟨p, hp⟩
  have hl_p : l.1 ∈ dynamicParabolic R A c := dynamicLevi_le_dynamicParabolic R A c l.2
  have hu_p : l.1⁻¹ * p ∈ dynamicParabolic R A c := mul_mem (inv_mem hl_p) hp
  have hu_mem : l.1⁻¹ * p ∈ dynamicUnipotent R A c := by
    refine (mem_dynamicUnipotent_iff R A c _).mpr ⟨hu_p, ?_⟩
    change limitMap R A c (⟨l.1, hl_p⟩⁻¹ * ⟨p, hp⟩) = 1
    rw [map_mul, map_inv]
    have hret : limitMap R A c ⟨l.1, hl_p⟩ = l.1 :=
      congrArg Subtype.val (limitRetract_of_mem_levi R A c l)
    rw [hret]
    exact inv_mul_cancel l.1
  refine ⟨⟨l, ⟨l.1⁻¹ * p, hu_mem⟩⟩, by simp, ?_⟩
  rintro ⟨l', u'⟩ hpeq
  have hu'_p : u'.1 ∈ dynamicParabolic R A c := dynamicUnipotent_le_dynamicParabolic R A c u'.2
  have hl'_p : l'.1 ∈ dynamicParabolic R A c := dynamicLevi_le_dynamicParabolic R A c l'.2
  have hlim_eq : limitMap R A c ⟨p, hp⟩ = l'.1 := by
    have h1 : (⟨p, hp⟩ : dynamicParabolic R A c) = ⟨l'.1, hl'_p⟩ * ⟨u'.1, hu'_p⟩ :=
      Subtype.ext hpeq
    rw [h1, map_mul]
    have hret : limitMap R A c ⟨l'.1, hl'_p⟩ = l'.1 :=
      congrArg Subtype.val (limitRetract_of_mem_levi R A c l')
    obtain ⟨_, hu'0⟩ := (mem_dynamicUnipotent_iff R A c u'.1).mp u'.2
    change limitMap R A c ⟨l'.1, hl'_p⟩ * limitMap R A c ⟨u'.1, hu'_p⟩ = l'.1
    rw [hret, hu'0, mul_one]
  have hl_eq : l' = l := Subtype.ext hlim_eq.symm
  subst hl_eq
  apply Prod.ext
  · rfl
  · exact Subtype.ext (eq_inv_mul_of_mul_eq hpeq.symm)

/-- Helper: `c.neg.hom = c.hom⁻¹` in `Points G (Gm R)`. -/
private lemma cocharacter_neg_hom_eq_inv (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    c.neg.hom = c.hom⁻¹ := by
  have h1 : c.neg.hom * c.hom = 1 := by
    -- `c.neg.hom = Gm.powHom R (-1) ≫ c.hom`; show `Gm.powHom R (-1) * 𝟙 (Gm R) = 1` in `Points (Gm R) (Gm R)`
    have hgm : (Gm.powHom R (-1) : Points (Gm R) (Gm R)) * 𝟙 (Gm R) = 1 := by
      apply (Spec.mapMulEquiv (R := R) (S := GmHopf R) (T := GmHopf R)).symm.injective
      rw [map_mul, map_one]
      apply (Gm.pointsEquiv R (GmHopf R)).injective
      rw [map_mul, map_one]
      apply Units.ext
      have hpow : ((Spec.mapMulEquiv (R := R) (S := GmHopf R) (T := GmHopf R)).symm
          (Gm.powHom R (-1))).ofConv = GmHopf.powAlgHom R (-1) := by
        apply WithConv.toConv_injective
        apply (Spec.mapMulEquiv (R := R) (S := GmHopf R) (T := GmHopf R)).injective
        rw [MulEquiv.apply_symm_apply]; ext1; rfl
      have hid : ((Spec.mapMulEquiv (R := R) (S := GmHopf R) (T := GmHopf R)).symm
          (𝟙 (Gm R))).ofConv = AlgHom.id R (GmHopf R) := by
        apply WithConv.toConv_injective
        apply (Spec.mapMulEquiv (R := R) (S := GmHopf R) (T := GmHopf R)).injective
        rw [MulEquiv.apply_symm_apply]; ext1; exact (Spec.map_id ↧(GmHopf R)).symm
      change ((Spec.mapMulEquiv (R := R) (S := GmHopf R) (T := GmHopf R)).symm
          (Gm.powHom R (-1))).ofConv (LaurentPolynomial.T 1) *
        ((Spec.mapMulEquiv (R := R) (S := GmHopf R) (T := GmHopf R)).symm
          (𝟙 (Gm R))).ofConv (LaurentPolynomial.T 1) = 1
      rw [hpow, hid, GmHopf.powAlgHom_T_one, AlgHom.id_apply, ← LaurentPolynomial.T_add,
        neg_add_cancel, LaurentPolynomial.T_zero]
    have := c.isMonHom
    have hhom := congrArg (homPoints c.hom (Gm R)) hgm
    rw [map_mul, map_one] at hhom
    simpa [homPoints, Cocharacter.neg] using hhom
  exact eq_inv_of_mul_eq_one_left h1

/-- `P_G(c) ∩ P_G(-c) = L_G(c)`. -/
theorem dynamicParabolic_inter_neg (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    dynamicParabolic R A c ⊓ dynamicParabolic R A c.neg = dynamicLevi R A c := by
  apply le_antisymm
  · intro g ⟨hp, hneg⟩
    have hinv_orbit : mapPoints ((Spec ↧A).asOver (Spec ↧R)) (gmInv R) (conjOrbitHom R A c g) =
        conjOrbitHom R A c.neg g := by
      change mapPoints _ (gmInv R) (c.hom * gmProjPointsHom R A g * c.hom⁻¹) =
        c.neg.hom * gmProjPointsHom R A g * c.neg.hom⁻¹
      rw [map_mul, map_mul, map_inv]
      have hproj : mapPoints ((Spec ↧A).asOver (Spec ↧R)) (gmInv R) (gmProjPointsHom R A g) =
          gmProjPointsHom R A g := by
        change gmInv R ≫ gmProj R ≫ g = gmProj R ≫ g
        rw [← Category.assoc, gmInv_comp_gmProj]
      rw [hproj]
      rfl
    have hinf : mapPoints ((Spec ↧A).asOver (Spec ↧R)) (gmInv R) (conjOrbitHom R A c g) ∈
        (gmToA1PointsHom R A).range := by
      rw [hinv_orbit]; exact hneg
    obtain ⟨g', hg'⟩ := eq_const_of_mem_range_and_inv R A (conjOrbitHom R A c g) hp hinf
    let gmOne : baseSpec R ⟶ Gm R :=
      Over.homMk (Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R (GmHopf R)).toRingHom)) (by
        change Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R (GmHopf R)).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (GmHopf R))) =
          Spec.map (CommRingCat.ofHom (algebraMap R R))
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
        exact AlgHom.commutes (Bialgebra.counitAlgHom R (GmHopf R)) r)
    have h1_proj : gmOne ≫ gmProj R = 𝟙 (baseSpec R) := by
      ext1
      change Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R (GmHopf R)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (GmHopf R))) = 𝟙 (Spec ↧R)
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have h : (Bialgebra.counitAlgHom R (GmHopf R)).toRingHom.comp
          (algebraMap R (GmHopf R)) = RingHom.id R := by
        apply RingHom.ext; intro r; exact AlgHom.commutes (Bialgebra.counitAlgHom R (GmHopf R)) r
      rw [h]; exact Spec.map_id ↧R
    have hc_one : mapPoints ((Spec ↧A).asOver (Spec ↧R)) gmOne c.hom = 1 := by
      have hgmOne_eq : gmOne = (baseSpecIsoUnit R).hom ≫ η[Gm R] := by
        ext1
        change Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R (GmHopf R)).toRingHom) =
          𝟙 (Spec ↧R) ≫ (η[Gm R]).left
        rw [Category.id_comp]; rfl
      change gmOne ≫ c.hom =
        CartesianMonoidalCategory.toUnit (baseSpec R) ≫ η[(Spec ↧A).asOver (Spec ↧R)]
      rw [hgmOne_eq, Category.assoc, c.isMonHom.one_hom]
      ext1
      change 𝟙 (Spec ↧R) ≫ (η[(Spec ↧A).asOver (Spec ↧R)]).left =
        (baseSpec R).hom ≫ (η[(Spec ↧A).asOver (Spec ↧R)]).left
      rw [Category.id_comp]
      change (η[(Spec ↧A).asOver (Spec ↧R)]).left =
        Spec.map (CommRingCat.ofHom (algebraMap R R)) ≫ (η[(Spec ↧A).asOver (Spec ↧R)]).left
      rw [show CommRingCat.ofHom (algebraMap R R) = 𝟙 (CommRingCat.of R) from rfl,
        Spec.map_id, Category.id_comp]
    have heval := congrArg (mapPoints ((Spec ↧A).asOver (Spec ↧R)) gmOne) hg'
    rw [show conjOrbitHom R A c g = c.hom * gmProjPointsHom R A g * c.hom⁻¹ from rfl,
      map_mul, map_mul, map_inv, hc_one, one_mul, inv_one, mul_one] at heval
    have hproj_id : ∀ h : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R),
        mapPoints ((Spec ↧A).asOver (Spec ↧R)) gmOne (gmProjPointsHom R A h) = h := fun h => by
      change gmOne ≫ gmProj R ≫ h = h
      rw [← Category.assoc, h1_proj, Category.id_comp]
    rw [hproj_id, hproj_id] at heval
    rw [mem_dynamicLevi_iff, hg', heval]
  · intro g hg
    refine ⟨dynamicLevi_le_dynamicParabolic R A c hg, ?_⟩
    have hg_neg : g ∈ dynamicLevi R A c.neg := by
      rw [mem_dynamicLevi_iff]
      change c.neg.hom * gmProjPointsHom R A g * c.neg.hom⁻¹ = gmProjPointsHom R A g
      rw [cocharacter_neg_hom_eq_inv R A c, inv_inv]
      have hcomm : c.hom * gmProjPointsHom R A g = gmProjPointsHom R A g * c.hom :=
        eq_mul_of_mul_inv_eq hg
      calc c.hom⁻¹ * gmProjPointsHom R A g * c.hom
          = c.hom⁻¹ * (gmProjPointsHom R A g * c.hom) := mul_assoc _ _ _
        _ = c.hom⁻¹ * (c.hom * gmProjPointsHom R A g) := by rw [hcomm]
        _ = gmProjPointsHom R A g := inv_mul_cancel_left _ _
    exact dynamicLevi_le_dynamicParabolic R A c.neg hg_neg

/-- Conjugation equivariance of `P_G(c)`: for any `g ∈ G(R)`,
`x ∈ P_G(g · c) ↔ g⁻¹ x g ∈ P_G(c)`. -/
theorem mem_dynamicParabolic_conj_iff
    (g : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))
    (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    (x : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)) :
    x ∈ dynamicParabolic R A (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) c) ↔
      g⁻¹ * x * g ∈ dynamicParabolic R A c := by
  have hg_proj : gmProjPointsHom R A g =
      CartesianMonoidalCategory.toUnit (Gm R) ≫ ((baseSpecIsoUnit R).inv ≫ g) := by
    ext1
    change (Gm R).hom ≫ g.left = (Gm R).hom ≫ (𝟙 (Spec ↧R) ≫ g.left)
    congr 1
  have hc_conj : (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) c).hom =
      gmProjPointsHom R A g * c.hom * (gmProjPointsHom R A g)⁻¹ := by
    change c.hom ≫ conjBy ((baseSpecIsoUnit R).inv ≫ g) = _
    rw [comp_conjBy, hg_proj]
  have horbit : conjOrbitHom R A (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) c) x =
      gmProjPointsHom R A g * conjOrbitHom R A c (g⁻¹ * x * g) * (gmProjPointsHom R A g)⁻¹ := by
    change (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) c).hom * gmProjPointsHom R A x *
      (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) c).hom⁻¹ = _
    rw [hc_conj]
    simp only [conjOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_inv]
    group
  rw [mem_dynamicParabolic_iff, mem_dynamicParabolic_iff, horbit]
  have hgm_mem : gmProjPointsHom R A g ∈ (gmToA1PointsHom R A).range := by
    refine ⟨a1ProjPointsHom R A g, ?_⟩
    change gmToA1 R ≫ a1Proj R ≫ g = gmProj R ≫ g
    rw [← Category.assoc, gmToA1_comp_a1Proj]
  constructor
  · intro h
    have h' := mul_mem (mul_mem (inv_mem hgm_mem) h) hgm_mem
    simpa [mul_assoc] using h'
  · intro h
    exact mul_mem (mul_mem hgm_mem h) (inv_mem hgm_mem)

/-- Conjugation equivariance of `L_G(c)`: `x ∈ L_G(g · c) ↔ g⁻¹ x g ∈ L_G(c)`. -/
theorem mem_dynamicLevi_conj_iff
    (g : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))
    (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    (x : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)) :
    x ∈ dynamicLevi R A (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) c) ↔
      g⁻¹ * x * g ∈ dynamicLevi R A c := by
  have h1 := mem_dynamicParabolic_conj_iff R A g c x
  have h2 := mem_dynamicParabolic_conj_iff R A g c.neg x
  have hneg_conj : (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) c).neg =
      Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) c.neg := by
    apply Cocharacter.ext
    change Gm.powHom R (-1) ≫ c.hom ≫ conjBy ((baseSpecIsoUnit R).inv ≫ g) =
      (Gm.powHom R (-1) ≫ c.hom) ≫ conjBy ((baseSpecIsoUnit R).inv ≫ g)
    rw [Category.assoc]
  rw [← dynamicParabolic_inter_neg R A, ← dynamicParabolic_inter_neg R A,
    Subgroup.mem_inf, Subgroup.mem_inf, hneg_conj, h1, h2]

end DynamicSubgroups

/-! ### Explicit `GL_n` Weight-Flag Interpretation -/

section GLDynamic

variable (R : Type u) [CommRing R]

/-- Convert an element `M ∈ GL(n, R)` into a point of `GLScheme R n` over `baseSpec R`. -/
noncomputable def GL.ofMatrix {n : Type} [Fintype n] [DecidableEq n] :
    Matrix.GeneralLinearGroup n R ≃* Points (GLScheme R n) (baseSpec R) :=
  (GLHopf.pointsEquiv R R n).symm.trans Spec.mapMulEquiv

/-- Matrix formula for the conjugation orbit `t ↦ diag(t^{w_i}) · M · diag(t^{-w_i})` in
`GL(n, R[T, T⁻¹])`. -/
lemma GL.conjOrbit_cocharOfWeights_entry {n : Type} [Fintype n] [DecidableEq n]
    (w : n → ℤ) (M : Matrix.GeneralLinearGroup n R) (i j : n) :
    ((GLHopf.pointsEquiv R (GmHopf R) n)
      ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm
        (conjOrbitHom R (GLHopf R n) (GL.cocharOfWeights R w) (GL.ofMatrix R M)))).val i j =
      AddMonoidAlgebra.single (w i - w j) (M.val i j) := by
  have hc_mat : (GLHopf.pointsEquiv R (GmHopf R) n)
      ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm
        (GL.cocharOfWeights R w).hom) =
      { val := Matrix.diagonal (fun k : n => LaurentPolynomial.T (w k))
        inv := Matrix.diagonal (fun k : n => LaurentPolynomial.T (-w k))
        val_inv := by
          rw [Matrix.diagonal_mul_diagonal]
          apply Matrix.ext; intro a b
          by_cases hab : a = b
          · subst hab
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
          · rw [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
        inv_val := by
          rw [Matrix.diagonal_mul_diagonal]
          apply Matrix.ext; intro a b
          by_cases hab : a = b
          · subst hab
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
          · rw [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab] } := by
    apply Units.ext; apply Matrix.ext; intro a b
    have hcochar : ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm
        (GL.cocharOfWeights R w).hom).ofConv = (GLHopf.cocharBialgHom R w).toAlgHom := by
      apply WithConv.toConv_injective
      apply (Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).injective
      rw [MulEquiv.apply_symm_apply]; ext1; rfl
    change ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm
      (GL.cocharOfWeights R w).hom).ofConv (glX R n a b) = _
    rw [hcochar]
    change GLHopf.cocharBialgHom R w (glX R n a b) =
      Matrix.diagonal (fun k => LaurentPolynomial.T (w k)) a b
    rw [GLHopf.cocharBialgHom_glX]
    by_cases hab : a = b
    · subst hab; simp
    · rw [Matrix.diagonal_apply_ne _ hab]
      simp [hab]
  have hM_mat : ((GLHopf.pointsEquiv R (GmHopf R) n)
      ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm
        (gmProjPointsHom R (GLHopf R n) (GL.ofMatrix R M)))).val =
      M.val.map (algebraMap R (GmHopf R)) := by
    apply Matrix.ext; intro a b
    have hspec : gmProjPointsHom R (GLHopf R n) (GL.ofMatrix R M) =
        Spec.mapMulEquiv (WithConv.toConv
          ((Algebra.ofId R (GmHopf R)).comp ((GLHopf.pointsEquiv R R n).symm M).ofConv)) :=
      gmProjPointsHom_specMap R (GLHopf R n) _
    rw [hspec, MulEquiv.symm_apply_apply]
    change (algebraMap R (GmHopf R))
      (((GLHopf.pointsEquiv R R n).symm M).ofConv (glX R n a b)) =
      (algebraMap R (GmHopf R)) (M.val a b)
    congr 1
    exact congrArg (fun u => u.val a b) ((GLHopf.pointsEquiv R R n).apply_symm_apply M)
  change ((GLHopf.pointsEquiv R (GmHopf R) n)
      ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm
        ((GL.cocharOfWeights R w).hom * gmProjPointsHom R (GLHopf R n) (GL.ofMatrix R M) *
          (GL.cocharOfWeights R w).hom⁻¹))).val i j = _
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hc_mat]
  simp only [Units.val_mul, hM_mat]
  change ((Matrix.diagonal fun k : n => (LaurentPolynomial.T (w k) : GmHopf R)) *
      M.val.map (algebraMap R (GmHopf R)) *
      Matrix.diagonal fun k : n => (LaurentPolynomial.T (-w k) : GmHopf R)) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
  change LaurentPolynomial.T (w i) * (algebraMap R (GmHopf R) (M.val i j)) *
      LaurentPolynomial.T (-w j) =
    AddMonoidAlgebra.single (w i - w j) (M.val i j)
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
    ← LaurentPolynomial.T_add, ← sub_eq_add_neg]
  change (M.val i j) • AddMonoidAlgebra.single (w i - w j) (1 : R) = _
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Explicit dynamic parabolic of `GL_n`: for weights `w : n → ℤ`, a matrix `M ∈ GL(n, R)`
lies in `P_{GL_n}(w)` if and only if `M i j = 0` whenever `w i < w j`. -/
theorem GL.mem_dynamicParabolic_cocharOfWeights_iff {n : Type} [Fintype n] [DecidableEq n]
    (w : n → ℤ) (M : Matrix.GeneralLinearGroup n R) :
    GL.ofMatrix R M ∈ dynamicParabolic R (GLHopf R n) (GL.cocharOfWeights R w) ↔
      ∀ i j : n, w i < w j → M.val i j = 0 := by
  rw [mem_dynamicParabolic_iff, mem_range_gmToA1PointsHom_iff]
  constructor
  · intro h i j hij
    have hneg : ∃ k : ℕ, w i - w j = Int.negSucc k := ⟨(w j - w i - 1).toNat, by omega⟩
    obtain ⟨k, hk⟩ := hneg
    have hcoeff := h (glX R n i j) k
    have hentry := GL.conjOrbit_cocharOfWeights_entry R w M i j
    change (((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm
      (conjOrbitHom R (GLHopf R n) (GL.cocharOfWeights R w) (GL.ofMatrix R M))).ofConv
        (glX R n i j)) = AddMonoidAlgebra.single (w i - w j) (M.val i j) at hentry
    rw [hentry, hk, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hcoeff
    exact hcoeff
  · intro hzero
    let Pmat : Matrix n n (Polynomial R) := Matrix.of fun i j =>
      if _ : w j ≤ w i then Polynomial.monomial (w i - w j).toNat (M.val i j) else 0
    have hPmat_laurent : Pmat.map (polyToLaurent R) =
        ((GLHopf.pointsEquiv R (GmHopf R) n)
          ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm
            (conjOrbitHom R (GLHopf R n) (GL.cocharOfWeights R w) (GL.ofMatrix R M)))).val := by
      apply Matrix.ext; intro i j
      rw [Matrix.map_apply, GL.conjOrbit_cocharOfWeights_entry]
      dsimp [Pmat]
      split_ifs with hij
      · rw [polyToLaurent_monomial]
        have hnat : ((w i - w j).toNat : ℤ) = w i - w j := Int.toNat_of_nonneg (by omega)
        rw [hnat]
      · rw [map_zero, hzero i j (by omega), AddMonoidAlgebra.single_zero]
    have hdet : polyToLaurent R Pmat.det = algebraMap R (GmHopf R) M.val.det := by
      change (polyToLaurent R).toRingHom Pmat.det = _
      rw [RingHom.map_det]
      have hPmat_map : (polyToLaurent R).toRingHom.mapMatrix Pmat =
          Pmat.map (polyToLaurent R) := rfl
      rw [hPmat_map, hPmat_laurent]
      have hdetM : (Matrix.GeneralLinearGroup.det
          ((GLHopf.pointsEquiv R (GmHopf R) n)
            ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm
              (conjOrbitHom R (GLHopf R n) (GL.cocharOfWeights R w) (GL.ofMatrix R M))))).val =
          algebraMap R (GmHopf R) M.val.det := by
        change (Matrix.GeneralLinearGroup.det
          ((GLHopf.pointsEquiv R (GmHopf R) n)
            ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm
              ((GL.cocharOfWeights R w).hom * gmProjPointsHom R (GLHopf R n) (GL.ofMatrix R M) *
                (GL.cocharOfWeights R w).hom⁻¹)))).val = _
        rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
          mul_comm _ (Matrix.GeneralLinearGroup.det _), mul_inv_cancel_right]
        change ((GLHopf.pointsEquiv R (GmHopf R) n)
          ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm
            (gmProjPointsHom R (GLHopf R n) (GL.ofMatrix R M)))).val.det = _
        have hM_mat : ((GLHopf.pointsEquiv R (GmHopf R) n)
            ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm
              (gmProjPointsHom R (GLHopf R n) (GL.ofMatrix R M)))).val =
            M.val.map (algebraMap R (GmHopf R)) := by
          apply Matrix.ext; intro a b
          have hspec : gmProjPointsHom R (GLHopf R n) (GL.ofMatrix R M) =
              Spec.mapMulEquiv (WithConv.toConv
                ((Algebra.ofId R (GmHopf R)).comp ((GLHopf.pointsEquiv R R n).symm M).ofConv)) :=
            gmProjPointsHom_specMap R (GLHopf R n) _
          rw [hspec, MulEquiv.symm_apply_apply]
          change (algebraMap R (GmHopf R))
            (((GLHopf.pointsEquiv R R n).symm M).ofConv (glX R n a b)) =
            (algebraMap R (GmHopf R)) (M.val a b)
          congr 1
          exact congrArg (fun u => u.val a b) ((GLHopf.pointsEquiv R R n).apply_symm_apply M)
        rw [hM_mat]
        exact (RingHom.map_det (algebraMap R (GmHopf R)) M.val).symm
      exact hdetM
    have hdet_eq : Pmat.det = Polynomial.C M.val.det :=
      polyToLaurent_injective R (hdet.trans (by simp [polyToLaurent]))
    have hdet_unit : IsUnit Pmat.det := by
      rw [hdet_eq]
      exact (Matrix.isUnit_det_of_invertible M.val).map Polynomial.C
    let Pgl : Matrix.GeneralLinearGroup n (Polynomial R) :=
      Matrix.nonsingInvUnit Pmat hdet_unit
    have hmem : conjOrbitHom R (GLHopf R n) (GL.cocharOfWeights R w) (GL.ofMatrix R M) ∈
        (gmToA1PointsHom R (GLHopf R n)).range := by
      refine ⟨Spec.mapMulEquiv ((GLHopf.pointsEquiv R (Polynomial R) n).symm Pgl), ?_⟩
      have hspec : gmToA1PointsHom R (GLHopf R n)
          (Spec.mapMulEquiv ((GLHopf.pointsEquiv R (Polynomial R) n).symm Pgl)) =
          Spec.mapMulEquiv (WithConv.toConv
            ((polyToLaurent R).comp ((GLHopf.pointsEquiv R (Polynomial R) n).symm Pgl).ofConv)) :=
        gmToA1PointsHom_specMap R (GLHopf R n) _
      rw [hspec]
      apply (Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm.injective
      rw [MulEquiv.symm_apply_apply]
      apply (GLHopf.pointsEquiv R (GmHopf R) n).injective
      apply Units.ext; apply Matrix.ext; intro i j
      rw [← hPmat_laurent, Matrix.map_apply]
      change (polyToLaurent R)
        (((GLHopf.pointsEquiv R (Polynomial R) n).symm Pgl).ofConv (glX R n i j)) =
        (polyToLaurent R) (Pmat i j)
      congr 1
      exact congrArg (fun u => u.val i j)
        ((GLHopf.pointsEquiv R (Polynomial R) n).apply_symm_apply Pgl)
    exact (mem_range_gmToA1PointsHom_iff R (GLHopf R n) _).mp hmem

/-- Explicit dynamic Levi of `GL_n`: for weights `w : n → ℤ`, a matrix `M ∈ GL(n, R)` lies in
`L_{GL_n}(w)` if and only if `M i j = 0` whenever `w i ≠ w j`. -/
theorem GL.mem_dynamicLevi_cocharOfWeights_iff {n : Type} [Fintype n] [DecidableEq n]
    (w : n → ℤ) (M : Matrix.GeneralLinearGroup n R) :
    GL.ofMatrix R M ∈ dynamicLevi R (GLHopf R n) (GL.cocharOfWeights R w) ↔
      ∀ i j : n, w i ≠ w j → M.val i j = 0 := by
  have hneg_w : (GL.cocharOfWeights R w).neg = GL.cocharOfWeights R (fun i => -w i) := by
    apply Cocharacter.ext
    apply (Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm.injective
    apply WithConv.ofConv_injective
    apply glHopf_algHom_ext R n
    intro i j
    have hL : ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm
        (GL.cocharOfWeights R w).neg.hom).ofConv =
        (GmHopf.powAlgHom R (-1)).comp (GLHopf.cocharBialgHom R w).toAlgHom := by
      apply WithConv.toConv_injective
      apply (Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).injective
      rw [MulEquiv.apply_symm_apply]
      ext1
      change Spec.map (CommRingCat.ofHom (GmHopf.powAlgHom R (-1)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (GLHopf.cocharBialgHom R w).toAlgHom.toRingHom) =
        Spec.map (CommRingCat.ofHom ((GmHopf.powAlgHom R (-1)).comp
          (GLHopf.cocharBialgHom R w).toAlgHom).toRingHom)
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
    have hR : ((Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).symm
        (GL.cocharOfWeights R (fun i => -w i)).hom).ofConv =
        (GLHopf.cocharBialgHom R (fun i => -w i)).toAlgHom := by
      apply WithConv.toConv_injective
      apply (Spec.mapMulEquiv (R := R) (S := GLHopf R n) (T := GmHopf R)).injective
      rw [MulEquiv.apply_symm_apply]; ext1; rfl
    rw [hL, hR]
    change GmHopf.powAlgHom R (-1) (GLHopf.cocharBialgHom R w (glX R n i j)) =
      GLHopf.cocharBialgHom R (fun i => -w i) (glX R n i j)
    rw [GLHopf.cocharBialgHom_glX, GLHopf.cocharBialgHom_glX]
    split_ifs with hij
    · exact powAlgHom_neg_one_single R (w i) 1
    · exact map_zero _
  rw [← dynamicParabolic_inter_neg, Subgroup.mem_inf, hneg_w,
    GL.mem_dynamicParabolic_cocharOfWeights_iff, GL.mem_dynamicParabolic_cocharOfWeights_iff]
  constructor
  · rintro ⟨h1, h2⟩ i j hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1 i j hlt
    · exact h2 i j (neg_lt_neg hgt)
  · intro h
    refine ⟨fun i j hlt => h i j (ne_of_lt hlt), fun i j hlt => h i j (by omega)⟩

end GLDynamic

end GroupScheme

end AlgebraicGeometry
