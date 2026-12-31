import AlgGroups.Structure.Disconnected.CocharacterLifts
import AlgGroups.Structure.Dynamic.FiniteImage
import AlgGroups.Structure.Subgroups.NormaliserComponent
import AlgGroups.Structure.Tori.NormaliserComponent

/-! # Finite representatives for the Weyl quotient in Remark 3.6 -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
open MaxTorusNormaliser
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] [CommRing B] [HopfAlgebra k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
variable (hG : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
local notation "N" => normaliserPoints k I
local notation "J" => vanishingIdeal k A N
local notation "U" => identityComponentIdeal k (A ⧸ J)
include hG hT

set_option maxHeartbeats 500000 in
/-- For a maximal torus of a connected reductive group, N° = C = T.
Brion's supplement maps onto the Weyl group. -/
theorem remark_3_6_quotient (π : B →ₐc[k] (A ⧸ J)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I).comap (inc J)) :
    IsReductive k (Spec[k] (A ⧸ J)) ∧
    (V U).map (inc J) = V I ∧ centraliserPoints k I = V I ∧
    Finite (Pt B) ∧ ∃ M : Subgroup (Pt (A ⧸ J)), Finite M ∧ M.map (pull π) = ⊤ := by
  obtain ⟨_,_,_⟩ := comap_mk_hopfIdeal_properties (k := k) J U
  have he : (V U).map (inc J) = V I := by
    rw [← comap_points]
    ext x
    rw [mem_killSubgroup_iff,mem_killSubgroup_iff]
    change KillsIdeal k A (closureIdentityIdeal N) x ↔ _
    rw [component_eq_torus hG I hT]
  have hz := centraliserPoints_eq_killSubgroup_of_isReductive I hG hT
  have hker : (pull π).ker = V U := by
    rw [hk,hz,← he,comap_map_eq_self_of_injective (kPointsPullHom_mk_injective (k := k) J)]
  obtain ⟨M,hM,hrep⟩ := brion_affine k (A ⧸ J)
  have hon : Function.Surjective (fun x : M => pull π x.val) := by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨m,hm,hm'⟩ := hrep x
    have h := MonoidHom.mem_ker.mp (hker.ge hm')
    rw [map_mul,map_inv,inv_mul_eq_one] at h
    exact ⟨⟨m,hm⟩,h.symm⟩
  refine ⟨normaliser_reductive hG I hT,he,hz,Finite.of_surjective _ hon,M,hM,top_unique ?_⟩
  intro y _
  obtain ⟨x,hx⟩ := hon y
  exact ⟨x,x.property,hx⟩

omit hG [IsDomain A] in
/-- A nontrivial Weyl group supplies a cocharacter in the torus whose
image is not central in G. -/
theorem noncentral_of_weyl [Nontrivial (WithConv (B →ₐ[k] k))]
    (π : B →ₐc[k] (A ⧸ J)) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I).comap (inc J)) :
    ∃ c : Cocharacter k (Spec[k] A), CocharFactorsThrough I c ∧
      ¬ ∀ t, cocharEval c t ∈ center (Pt A) := by
  by_contra! h
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  have hm : (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) ≤
      (center (Pt A)).map e.toMonoidHom :=
    (torus_points_le_iff_cocharEval I hT.isTorus).mpr fun c hc t => ⟨_,h c hc t,rfl⟩
  obtain ⟨y,hy⟩ := exists_ne (1 : Pt B)
  obtain ⟨x,rfl⟩ := hs y
  apply hy
  rw [← MonoidHom.mem_ker,hk,mem_comap,central_iff]
  intro a ha
  obtain ⟨z,hz,he⟩ := hm ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I a).mpr
    ((mem_killSubgroup_iff _ _).mp ha))
  have : z = a := e.injective he
  subst z
  exact (mem_center_iff.mp hz _)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
