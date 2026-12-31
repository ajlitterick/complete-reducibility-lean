import AlgGroups.Structure.Lie.Separability.AugmentationProjection

/-! # Smooth centralisers from a split differential

A representation into a group with smooth centraliser of the image
suffices, provided its differential has an equivariant left inverse.
The representation need not be faithful. -/

open AlgebraicGeometry WithConv
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A B R : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [CommRing R] [Algebra k R] {J : Ideal R}
local notation:max "P" S:max T:max => WithConv (S →ₐ[k] T)
local notation:max "L" S:max => PointDerivation k S
local notation:max "C" H:max => centraliserPtsIdeal (k := k) H
local notation:max "π" S:max => convPost k S (Ideal.Quotient.mkₐ k J)
local notation:max "extR" S:max T:max => convPost k S (Algebra.ofId k T)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable (f : B →ₐc[k] A) (H : Subgroup (WithConv (A →ₐ[k] k)))

private theorem ext_pull (x : P A k) :
    pointsPullHom f R (extR A R x) = extR B R (pull f x) := by
  apply WithConv.ofConv_injective
  ext a
  rw [pointsPullHom_ofConv_apply,convPost_ofConv_apply,convPost_ofConv_apply]
  rfl

private theorem image_fixed {z : P A R} (hz : KillsIdeal k A (C H) z) :
    KillsIdeal k B (C (H.map (pull f))) (pointsPullHom f R z) := by
  rw [killsIdeal_centraliserPtsIdeal_iff] at hz ⊢
  rintro _ ⟨g,hg,rfl⟩
  change extR B R (pull f g) * pointsPullHom f R z * (extR B R (pull f g))⁻¹ = _
  rw [← ext_pull,← map_inv,← map_mul,← map_mul,hz g hg]

private theorem lift_fixed (hs : Algebra.FormallySmooth k (A ⧸ C H))
    (hJ : J ^ 2 = ⊥) (z : P A (R ⧸ J)) (hz : KillsIdeal k A (C H) z) :
    ∃ x : P A R, KillsIdeal k A (C H) x ∧ π A x = z := by
  let I := C H
  let t := Ideal.Quotient.liftₐ I z.ofConv hz
  let x := Algebra.FormallySmooth.lift J ⟨2,hJ⟩ t
  refine ⟨toConv (x.comp (Ideal.Quotient.mkₐ k I)),fun a ha => ?_,?_⟩
  · change x (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  · apply WithConv.ofConv_injective
    ext a
    rw [convPost_ofConv_apply]
    exact AlgHom.congr_fun (Algebra.FormallySmooth.comp_lift J ⟨2,hJ⟩ t) (Ideal.Quotient.mk I a)

variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]
    [Algebra.FiniteType k B]

theorem centraliser_smooth_of_retract (r : L B →ₗ[k] L A)
    (hr : Function.LeftInverse r (PointDerivation.map f))
    (heq : ∀ g : P A k, ∀ X : L B, r (Ad (pull f g) X) = Ad g (r X))
    (hs : Algebra.FormallySmooth k (B ⧸ C (H.map (pull f)))) :
    Algebra.FormallySmooth k (A ⧸ C H) := by
  have : Algebra.Smooth k A := smooth_of_reduced_hopfAlgebra
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro R _ _ J hJ t
  let I := C H
  let z : P A (R ⧸ J) := toConv (t.comp (Ideal.Quotient.mkₐ k I))
  have hz : KillsIdeal k A I z := fun a ha => by
    change t (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  let x : P A R := toConv (Algebra.FormallySmooth.lift J ⟨2,hJ⟩ z.ofConv)
  have ex : convPost k A (Ideal.Quotient.mkₐ k J) x = z := by
    apply WithConv.ofConv_injective
    ext a
    rw [convPost_ofConv_apply]
    exact AlgHom.congr_fun (Algebra.FormallySmooth.comp_lift J ⟨2,hJ⟩ z.ofConv) a
  obtain ⟨y,hy,ey⟩ := lift_fixed _ hs hJ _ (image_fixed f H hz)
  have hxy : convPost k B (Ideal.Quotient.mkₐ k J) (pointsPullHom f R x * y⁻¹) = 1 := by
    have he : convPost k B (Ideal.Quotient.mkₐ k J) (pointsPullHom f R x) =
        pointsPullHom f (R ⧸ J) z := by
      rw [← ex]
      apply WithConv.ofConv_injective
      ext b
      rw [pointsPullHom_ofConv_apply,convPost_ofConv_apply,convPost_ofConv_apply,
        pointsPullHom_ofConv_apply]
    rw [map_mul,map_inv,he,ey,mul_inv_cancel]
  let d := AugDeriv.ofKer hJ hxy
  obtain ⟨e,he⟩ := project_augmentation r d
  let w := (e.toConv hJ)⁻¹ * x
  have hw : KillsIdeal k A I w := by
    rw [killsIdeal_centraliserPtsIdeal_iff] at hy
    apply (killsIdeal_centraliserPtsIdeal_iff H w).mpr
    intro g hg
    refine project_fixed f r hr g (heq g) hJ x y ?_ (hy _ (Subgroup.mem_map_of_mem _ hg))
      d (AugDeriv.toConv_ofKer hJ hxy) e he
    have hπ : convPost k A (Ideal.Quotient.mkₐ k J) (extR A R g) =
        extR A (R ⧸ J) g := by
      apply WithConv.ofConv_injective
      ext a
      rw [convPost_ofConv_apply,convPost_ofConv_apply,convPost_ofConv_apply]
      rfl
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,hπ,ex,
      (killsIdeal_centraliserPtsIdeal_iff H z).mp hz g hg,mul_inv_cancel]
  have ew : convPost k A (Ideal.Quotient.mkₐ k J) w = z := by
    dsimp only [w]
    rw [map_mul,map_inv,AugDeriv.toConv_ker,inv_one,one_mul,ex]
  refine ⟨Ideal.Quotient.liftₐ I w.ofConv hw,?_⟩
  apply Ideal.Quotient.algHom_ext
  ext a
  exact (convPost_ofConv_apply k (Ideal.Quotient.mkₐ k J) w a).symm.trans
    (AlgHom.congr_fun (congrArg WithConv.ofConv ew) a)

end AlgebraicGeometry.GroupScheme
