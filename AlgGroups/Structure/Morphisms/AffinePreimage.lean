import AlgGroups.Structure.Dynamic.Pushforward
import AlgGroups.Structure.Dynamic.SubgroupCocharacters
import AlgGroups.Structure.Tori.TorusCent

/-! # Scheme preimages along morphisms of affine groups

The equation on points holds for every test scheme. In particular
the induced cocharacters are exactly the expected ones, including
when the original subgroup or the fibre product is nonreduced.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A D : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing D] [HopfAlgebra k D]

theorem killsIdeal_map_bialgHom_iff (f : A →ₐc[k] D) (I : Ideal A)
    {T : Type u} [CommRing T] [Algebra k T] (g : WithConv (D →ₐ[k] T)) :
    KillsIdeal k D (I.map f.toAlgHom.toRingHom) g ↔ KillsIdeal k A I (pointsPullHom f T g) := by
  change I.map f.toAlgHom.toRingHom ≤ RingHom.ker g.ofConv.toRingHom ↔ _
  rw [Ideal.map_le_iff_le_comap]
  rfl

theorem isHopfIdeal_map_bialgHom (f : A →ₐc[k] D) (I : Ideal A) [I.IsHopfIdeal k] :
    (I.map f.toAlgHom.toRingHom).IsHopfIdeal k := by
  apply isHopfIdeal_of_forall_subgroup
  intro T _ _
  let φ := (Spec.mapMulEquiv (R := k) (S := A) (T := T)).toMonoidHom.comp (pointsPullHom f T)
  refine ⟨((ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (Spec[k] T)).comap φ, fun g => ?_⟩
  rw [killsIdeal_map_bialgHom_iff]
  exact mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff k A I T _

namespace ClosedSubgroupScheme

variable (K : ClosedSubgroupScheme (Spec[k] A)) (f : A →ₐc[k] D)

noncomputable def preimage : ClosedSubgroupScheme (Spec[k] D) :=
  let I := K.exists_ofHopfIdeal_equiv.choose
  have : I.IsHopfIdeal k := K.exists_ofHopfIdeal_equiv.choose_spec.choose
  have := isHopfIdeal_map_bialgHom f I
  ofHopfIdeal k D (I.map f.toAlgHom.toRingHom)

theorem mem_preimage_iff (T : Over (Spec ↧k)) (x : Points (Spec[k] D) T) :
    x ∈ (K.preimage f).pointsSubgroup T ↔ x ≫ ofBialgHom f ∈ K.pointsSubgroup T := by
  let I := K.exists_ofHopfIdeal_equiv.choose
  have : I.IsHopfIdeal k := K.exists_ofHopfIdeal_equiv.choose_spec.choose
  have := isHopfIdeal_map_bialgHom f I
  obtain ⟨hl, hr⟩ := K.exists_ofHopfIdeal_equiv.choose_spec.choose_spec
  have he : K.pointsSubgroup T = (ofHopfIdeal k A I).pointsSubgroup T :=
    le_antisymm (pointsSubgroup_mono hl T) (pointsSubgroup_mono hr T)
  change x ∈ (ofHopfIdeal k D (I.map f.toAlgHom.toRingHom)).pointsSubgroup T ↔ _
  rw [he, mem_ofHopfIdeal_pointsSubgroup_iff, mem_ofHopfIdeal_pointsSubgroup_iff]
  change _ ↔ ∀ a ∈ I, sectionsPullback (affineLeft x ≫
    Spec.map (CommRingCat.ofHom f.toAlgHom.toRingHom)) a = 0
  rw [sectionsPullback_comp_map]
  change I.map f.toAlgHom.toRingHom ≤ RingHom.ker (sectionsPullback (affineLeft x)).hom ↔ _
  rw [Ideal.map_le_iff_le_comap]
  rfl

theorem preimage_pointsSubgroup (T : Over (Spec ↧k)) :
    (K.preimage f).pointsSubgroup T = (K.pointsSubgroup T).comap (homPoints (ofBialgHom f) T) :=
  SetLike.ext fun x => K.mem_preimage_iff f T x

theorem preimage_cocharacter_iff (c : Cocharacter k (Spec[k] D)) :
    c.hom ∈ (K.preimage f).pointsSubgroup (Gm k) ↔
      (cocharPush f c).hom ∈ K.pointsSubgroup (Gm k) :=
  K.mem_preimage_iff f _ _

end ClosedSubgroupScheme

end AlgebraicGeometry.GroupScheme
