import AlgGroups.Structure.Radical.RadicalImage
import AlgGroups.Structure.Subgroups.FiniteIndex
import AlgGroups.Structure.Subgroups.NestedPoints
import AlgGroups.Structure.Subgroups.SubgroupClassSurjective

/-! # Images and restrictions on identity components -/
open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

open Subgroup
open scoped Pointwise
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f

theorem component_maps_into (J : Ideal A) [J.IsHopfIdeal k] :
    V (identityComponentIdeal k (A ⧸ J)) ≤ (V (identityComponentIdeal k A)).comap (inc J) := by
  let I := identityComponentIdeal k A
  let L := Ideal.map (Ideal.Quotient.mk J) I
  have : L.IsHopfIdeal k := isHopfIdeal_map_mk J I
  have h : V L = (V I).comap (inc J) := by
    ext x
    rw [mem_comap,mem_killSubgroup_iff,mem_killSubgroup_iff,killsIdeal_map_mk_iff]
  have : (V I).FiniteIndex := ⟨index_killSubgroup_identityComponentIdeal_ne_zero⟩
  have hj : (V L).FiniteIndex := h.symm ▸ inferInstanceAs ((V I).comap (inc J)).FiniteIndex
  have hl := le_identityComponentIdeal_of_index_ne_zero L hj.index_ne_zero
  rw [← h]
  intro x hx
  rw [mem_killSubgroup_iff] at hx ⊢
  exact fun a ha => hx a (hl ha)

theorem component_le_image {B : Type u} [CommRing B] [HopfAlgebra k B]
    [Algebra.FiniteType k B] (f : B →ₐc[k] A)
    (hs : Function.Surjective (kPointsPullHom (k := k) f)) :
    V (identityComponentIdeal k B) ≤
      (V (identityComponentIdeal k A)).map (kPointsPullHom (k := k) f) := by
  let I := identityComponentIdeal k A
  let J := imageHopfIdeal f I
  have eq : V J = (V I).map (kPointsPullHom (k := k) f) := by
    ext y
    simp only [mem_killSubgroup_iff, Subgroup.mem_map]
    exact killsIdeal_imageHopfIdeal_iff f I y
  have : (V I).FiniteIndex := ⟨index_killSubgroup_identityComponentIdeal_ne_zero⟩
  have hidx := FiniteIndex.map_of_surjective (V I) hs
  rw [← eq] at hidx ⊢
  have hj := le_identityComponentIdeal_of_index_ne_zero J hidx.index_ne_zero
  intro x hx
  rw [mem_killSubgroup_iff] at hx ⊢
  intro a ha
  exact hx a (hj ha)

theorem component_image_eq {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    (q : B →ₐc[k] A)
    (hs : Function.Surjective (pull q)) :
    V (identityComponentIdeal k B) = (V (identityComponentIdeal k A)).map (pull q) := by
  refine le_antisymm (component_le_image q hs) ?_
  have hj : identityComponentIdeal k B ≤ imageHopfIdeal q (identityComponentIdeal k A) :=
    identityComponentIdeal_le_of_isPrime _
  rintro _ ⟨x,hx,rfl⟩
  exact (mem_killSubgroup_iff _ _).mpr fun a ha =>
    (mem_killSubgroup_iff _ _).mp hx (q a) (Ideal.Quotient.eq_zero_iff_mem.mp (hj ha))

variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "idI" R:max => identityComponentIdeal k R

theorem restrict_epi (f : B →ₐc[k] A) (hs : Function.Surjective (pull f)) :
    let I := identityComponentIdeal k A
    let J := identityComponentIdeal k B
    ∃ q : (B ⧸ J) →ₐc[k] (A ⧸ I), Function.Surjective (pull q) ∧
      ∀ x, inc J (pull q x) = pull f (inc I x) := by
  intro I J
  have hle : J ≤ imageHopfIdeal f I := identityComponentIdeal_le_of_isPrime _
  let p := (mkH I).comp f
  have hp (b : B) (hb : b ∈ J) : p b = 0 := hle hb
  let q := quotLiftBialgHom J p hp
  have he : q.comp (mkH J) = p := BialgHom.ext (quotLiftBialgHom_mk J p hp)
  have eq (x : Pt (A ⧸ I)) : inc J (pull q x) = pull f (inc I x) := by
    change ((inc J).comp (pull q)) x = _
    rw [← kPointsPullHom_comp, he]
    unfold p
    rw [kPointsPullHom_comp, MonoidHom.comp_apply]
  refine ⟨q, ?_, eq⟩
  intro z
  have hz : inc J z ∈ V J := (inc_range J).le ⟨_,rfl⟩
  obtain ⟨x,hx,hxz⟩ := component_le_image f hs hz
  obtain ⟨y,rfl⟩ := (inc_range (k := k) I).ge hx
  exact ⟨y,kPointsPullHom_mk_injective J ((eq y).trans hxz)⟩

/-- Factor a map with image the identity component through a surjection
onto that component. -/
theorem factor_component [IsDomain A] [_root_.IsReduced B]
    (f : B →ₐc[k] A) (hf : (pull f).range = V (idI B)) :
    ∃ q : (B ⧸ idI B) →ₐc[k] A, Function.Injective q ∧ (inc (idI B)).comp (pull q) = pull f := by
  have hI (b : B) (hb : b ∈ idI B) : f b = 0 := by
    apply eq_zero_of_forall_ofConv (k := k)
    intro x
    exact (mem_killSubgroup_iff _ _).mp (hf.le ⟨x,rfl⟩) b hb
  let q := quotLiftBialgHom (idI B) f hI
  have hq : (inc (idI B)).comp (pull q) = pull f := by
    rw [← kPointsPullHom_comp,show q.comp (mkH (idI B)) = f from
      BialgHom.ext (quotLiftBialgHom_mk _ f hI)]
  refine ⟨q,?_,hq⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have h : ∀ y ∈ V (idI B), WithConv.ofConv y b = 0 := by
      intro y hy
      obtain ⟨x,rfl⟩ := hf.ge hy
      change x.ofConv (f b) = 0
      rw [show f b = 0 from hz,map_zero]
    rw [← vanishingIdeal_killSubgroup (k := k) (idI B)]
    exact (mem_vanishingIdeal_iff _ _ _ _).mpr h

omit [Algebra.FiniteType k A] in
/-- A connected source has image in the identity component. -/
theorem range_le_component_of_domain [IsDomain A] (f : B →ₐc[k] A) :
    (pull f).range ≤ V (idI B) := by
  let I := RingHom.ker f.toAlgHom.toRingHom
  have : I.IsHopfIdeal k := isHopfIdeal_ker_bialgHom f
  have : I.IsPrime := RingHom.ker_isPrime _
  rintro _ ⟨x,rfl⟩
  apply (mem_killSubgroup_iff _ _).mpr
  intro b hb
  change x.ofConv (f b) = 0
  rw [show f b = 0 from identityComponentIdeal_le_of_isPrime I hb,map_zero]

end AlgebraicGeometry.GroupScheme
