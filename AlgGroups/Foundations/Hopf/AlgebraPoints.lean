import AlgGroups.Foundations.HopfPoints

/-! # Algebra-valued points and recognition of Hopf ideals

The low-priority instance supplies the group of points over an arbitrary
commutative algebra. The ideal criterion tests all such algebras, including
nonreduced ones.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

/-! ### A group structure on `WithConv (A →ₐ[R] T)` for every commutative `R`-algebra `T` -/

section ConvGroup

open Algebra.TensorProduct

variable {R A T : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommRing T] [Algebra R T]

/-- The convolution group `WithConv (A →ₐ[R] T)` for a commutative Hopf algebra `A` and an
*arbitrary* commutative `R`-algebra `T`. Mathlib's `AlgHom.convGroup` also asks for a
`Bialgebra R T` instance, which it does not use. This copy of its proof has low priority, so that
Mathlib's instance (which is definitionally equal) is preferred where it applies. -/
noncomputable instance (priority := low) convGroupGen : Group (WithConv (A →ₐ[R] T)) where
  inv f := WithConv.toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom R A))
  inv_mul_cancel f := by
    have H : (lmul' R).comp (Algebra.TensorProduct.map f.ofConv f.ofConv) =
      f.ofConv.comp (lmul' R) := by ext <;> simp
    trans WithConv.toConv <| ((lmul' R).comp (Algebra.TensorProduct.map f.ofConv f.ofConv)).comp
      ((Algebra.TensorProduct.map
      (HopfAlgebra.antipodeAlgHom R A) (.id _ _)).comp (Bialgebra.comulAlgHom R A))
    · rw [AlgHom.comp_assoc, ← AlgHom.comp_assoc (Algebra.TensorProduct.map f.ofConv f.ofConv),
        ← Algebra.TensorProduct.map_comp]; rfl
    rw [H, AlgHom.comp_assoc, WithConv.ext_iff, ← AlgHom.toLinearMap_injective.eq_iff]
    change f.ofConv.toLinearMap.comp
        (WithConv.toConv (HopfAlgebra.antipode R (A := A)) * WithConv.toConv LinearMap.id).ofConv =
      WithConv.ofConv (1 : WithConv <| A →ₗ[R] T)
    rw [LinearMap.antipode_mul_id]
    ext
    simp

lemma convGroupGen_inv_ofConv (f : WithConv (A →ₐ[R] T)) :
    (f⁻¹).ofConv = f.ofConv.comp (HopfAlgebra.antipodeAlgHom R A) := rfl

end ConvGroup

/-! ### A criterion for Hopf ideals via points -/

section HopfIdealCriterion

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- A criterion for an ideal `I` of a commutative Hopf algebra `A` to be a Hopf ideal: for every
commutative `R`-algebra `T`, the set of `g ∈ WithConv (A →ₐ[R] T)` killing `I` is a subgroup. -/
lemma isHopfIdeal_of_forall_subgroup (I : Ideal A)
    (h : ∀ (T : Type u) [CommRing T] [Algebra R T],
      ∃ H : Subgroup (WithConv (A →ₐ[R] T)), ∀ g, g ∈ H ↔ KillsIdeal R A I g) :
    I.IsHopfIdeal R := by
  -- the unit
  have hcounit : ∀ x ∈ I, Coalgebra.counit (R := R) x = 0 := by
    intro x hx
    obtain ⟨H, hH⟩ := h R
    have h1 : KillsIdeal R A I (1 : WithConv (A →ₐ[R] R)) := (hH 1).mp H.one_mem
    exact h1 x hx
  -- the quotient map and its convolution inverse
  let π : WithConv (A →ₐ[R] (A ⧸ I)) := WithConv.toConv (Ideal.Quotient.mkₐ R I)
  have hπ : KillsIdeal R A I π := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hanti : ∀ x ∈ I, HopfAlgebra.antipode R x ∈ I := by
    intro x hx
    obtain ⟨H, hH⟩ := h (A ⧸ I)
    have h1 : KillsIdeal R A I π⁻¹ := (hH _).mp (H.inv_mem ((hH π).mpr hπ))
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h1 x hx)
  -- the comultiplication
  have hcomul : ∀ x ∈ I, Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I)
      (Ideal.Quotient.mkₐ R I) (Bialgebra.comulAlgHom R A x) = 0 := by
    intro x hx
    obtain ⟨H, hH⟩ := h ((A ⧸ I) ⊗[R] (A ⧸ I))
    let jL : (A ⧸ I) →ₐ[R] ((A ⧸ I) ⊗[R] (A ⧸ I)) := Algebra.TensorProduct.includeLeft
    let jR : (A ⧸ I) →ₐ[R] ((A ⧸ I) ⊗[R] (A ⧸ I)) := Algebra.TensorProduct.includeRight
    let ι₁ : WithConv (A →ₐ[R] ((A ⧸ I) ⊗[R] (A ⧸ I))) :=
      WithConv.toConv (jL.comp (Ideal.Quotient.mkₐ R I))
    let ι₂ : WithConv (A →ₐ[R] ((A ⧸ I) ⊗[R] (A ⧸ I))) :=
      WithConv.toConv (jR.comp (Ideal.Quotient.mkₐ R I))
    have hι₁ : KillsIdeal R A I ι₁ := fun y hy => by
      change jL (Ideal.Quotient.mkₐ R I y) = 0
      rw [show Ideal.Quotient.mkₐ R I y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]
    have hι₂ : KillsIdeal R A I ι₂ := fun y hy => by
      change jR (Ideal.Quotient.mkₐ R I y) = 0
      rw [show Ideal.Quotient.mkₐ R I y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]
    have hmul : KillsIdeal R A I (ι₁ * ι₂) :=
      (hH _).mp (H.mul_mem ((hH ι₁).mpr hι₁) ((hH ι₂).mpr hι₂))
    have h2 := hmul x hx
    rw [AlgHom.convMul_def] at h2
    change (Algebra.TensorProduct.lmul' R)
      (Algebra.TensorProduct.map (jL.comp (Ideal.Quotient.mkₐ R I))
        (jR.comp (Ideal.Quotient.mkₐ R I)) (Bialgebra.comulAlgHom R A x)) = 0 at h2
    have hmap : (Algebra.TensorProduct.lmul' R).toLinearMap ∘ₗ
          (Algebra.TensorProduct.map (jL.comp (Ideal.Quotient.mkₐ R I))
            (jR.comp (Ideal.Quotient.mkₐ R I))).toLinearMap =
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I)
          (Ideal.Quotient.mkₐ R I)).toLinearMap := by
      apply TensorProduct.ext'
      intro a b
      change ((Ideal.Quotient.mkₐ R I a) ⊗ₜ[R] (1 : A ⧸ I)) *
          ((1 : A ⧸ I) ⊗ₜ[R] (Ideal.Quotient.mkₐ R I b)) =
        (Ideal.Quotient.mkₐ R I a) ⊗ₜ[R] (Ideal.Quotient.mkₐ R I b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have h3 := LinearMap.congr_fun hmap (Bialgebra.comulAlgHom R A x)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h3
    rw [← h3]
    exact h2
  have : (I.restrictScalars R).IsCoideal :=
    { counit_eq_zero := fun x hx => hcounit x hx
      map_mkQ_comul_eq_zero := fun x hx => hcomul x hx }
  exact { antipode_mem := fun x hx => hanti x hx }

end HopfIdealCriterion

/-! ### Points of the subgroup scheme attached to a Hopf ideal -/

section PointsOfHopfIdeal

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- A morphism `Spec T ⟶ Spec A` over `Spec R` lies in the `T`-points of the closed subgroup scheme
`Spec (A ⧸ I)` attached to a Hopf ideal `I` if and only if the corresponding algebra homomorphism
`A →ₐ[R] T` kills `I`. -/
lemma mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff (I : Ideal A) [I.IsHopfIdeal R]
    (T : Type u) [CommRing T] [Algebra R T] (f : WithConv (A →ₐ[R] T)) :
    Spec.mapMulEquiv f ∈
        (ClosedSubgroupScheme.ofHopfIdeal R A I).pointsSubgroup (Spec[R] T) ↔
      KillsIdeal R A I f := by
  constructor
  · rintro ⟨h, hh⟩
    let hl' : Spec ↧T ⟶ Spec ↧(A ⧸ I) := h.left
    have hl : hl' ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ R I).toRingHom) =
        Spec.map (CommRingCat.ofHom f.ofConv.toRingHom) := congrArg CommaMorphism.left hh
    intro x hx
    have hP : Spec.map (Spec.preimage hl') = hl' := Spec.map_preimage _
    rw [← hP, ← Spec.map_comp] at hl
    have h2 := Spec.map_injective hl
    have h3 := congrArg (fun φ => φ.hom x) h2
    have hx0 : Ideal.Quotient.mkₐ R I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    change (Spec.preimage hl').hom (Ideal.Quotient.mkₐ R I x) = f.ofConv x at h3
    rw [← h3, hx0, map_zero]
  · intro hf
    let ĥ : (A ⧸ I) →ₐ[R] T := Ideal.Quotient.liftₐ I f.ofConv hf
    refine ⟨(Spec.map (CommRingCat.ofHom ĥ.toRingHom)).asOver (Spec ↧R), ?_⟩
    ext1
    change Spec.map (CommRingCat.ofHom ĥ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ R I).toRingHom) =
      Spec.map (CommRingCat.ofHom f.ofConv.toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2

end PointsOfHopfIdeal

end AlgebraicGeometry.GroupScheme
