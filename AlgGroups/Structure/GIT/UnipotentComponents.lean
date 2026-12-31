import AlgGroups.Structure.GIT.UnipotentOrbits

/-! # Closedness of affine orbits when the identity component is unipotent

This is the affine qualification to the geometric observation at the end
of GLR Remark 2.3.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open scoped MonoidalCategory MonObj
universe u v
namespace AffineDynamics

variable {k A D : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing D] [Algebra k D] (α : Action (Spec[k] A) (Spec[k] D))
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

theorem actAlg_restrict {B : Type u} [CommRing B] [HopfAlgebra k B]
    (f : A →ₐc[k] B) (x : D →ₐ[k] k) (g : Pt B) :
    actAlg (α.restrict (ofBialgHom f)) g x = actAlg α (kPointsPullHom f g) x := by
  apply affine.injective
  rw [affine_actAlg,affine_actAlg,← affine_conv,← affine_conv]
  change _ = α.smulPoints (affine (g.ofConv.comp f.toAlgHom)) _
  rw [affine_comp]
  simp [Action.restrict,Action.smulPoints]
  rfl

theorem closed_finite_union {Index : Type v} [Finite Index] (Y : Index → Set (D →ₐ[k] k))
    (h : ∀ i, IsZariskiClosedPts (Y i)) :
    IsZariskiClosedPts (⋃ i, Y i) := by
  classical
  let _ := Fintype.ofFinite Index
  rw [isZariskiClosedPts_iff_ptsClosure_eq]
  refine Set.Subset.antisymm ?_ (subset_ptsClosure _)
  intro z hz
  by_contra hn
  have hs (i : Index) : ∃ d ∈ ptsVanishingIdeal (Y i), z d ≠ 0 := by
    by_contra! hc
    have he : z ∈ ptsClosure (Y i) := hc
    rw [isZariskiClosedPts_iff_ptsClosure_eq.mp (h i)] at he
    exact hn (Set.mem_iUnion.mpr ⟨i,he⟩)
  choose d hd he using hs
  have hf := hz (∏ i, d i) (by
    intro w hw
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hw
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((mem_ptsVanishingIdeal.mp (hd i)) w hi))
  rw [map_prod] at hf
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => he i) hf

theorem isZariskiClosedPts_orbit_of_unipotent_component
    [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k D]
    (hu : IsUnipotent k (Spec[k] (A ⧸ identityComponentIdeal k A))) (x : D →ₐ[k] k) :
    IsZariskiClosedPts (Set.range fun g : Pt A => actAlg α g x) := by
  let I := identityComponentIdeal k A
  let f := Bialgebra.Quotient.mkBialgHom (R := k) I
  let β := α.restrict (ofBialgHom f)
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  let Q := Points (Spec[k] A) (baseSpec k) ⧸ (identityComponent k A).pointsSubgroup (baseSpec k)
  have : Finite Q := finite_quotient_identityComponent k A
  let t : Q → Pt A := fun q => e.symm q.out
  let Y (q : Q) := Set.range fun u : Pt (A ⧸ I) => actAlg β u (actAlg α (t q)⁻¹ x)
  have h : (Set.range fun g : Pt A => actAlg α g x) = ⋃ q, Y q := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨g,rfl⟩
      let q : Q := ↑(e g⁻¹)
      have he : (e g⁻¹)⁻¹ * q.out ∈ (identityComponent k A).pointsSubgroup (baseSpec k) :=
        QuotientGroup.eq.mp (Quotient.out_eq q).symm
      have hg : KillsIdeal k A I (g*t q) := by
        apply (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mp
        change e (g*t q) ∈ (identityComponent k A).pointsSubgroup (baseSpec k)
        rw [map_mul,show e (t q) = q.out from e.apply_symm_apply _]
        simpa using he
      obtain ⟨u,hu⟩ := exists_kPointsPullHom_mk_eq I hg
      refine ⟨q,u,?_⟩
      dsimp only [β,f]
      rw [actAlg_restrict,hu,← actAlg_mul,mul_inv_cancel_right]
    · rintro ⟨q,u,rfl⟩
      refine ⟨kPointsPullHom f u * (t q)⁻¹,?_⟩
      dsimp only [β]
      rw [actAlg_restrict,actAlg_mul]
  rw [h]
  exact closed_finite_union Y fun _ => isZariskiClosedPts_orbit_of_unipotent β hu _

end AffineDynamics
