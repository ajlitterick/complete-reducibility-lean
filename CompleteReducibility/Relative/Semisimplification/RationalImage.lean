import AlgGroups.Structure.Morphisms.ReducedLeviProjection
import AlgGroups.Structure.Rationality.GaloisAction
import CompleteReducibility.DisconnectedKempf
import CompleteReducibility.Relative.Descent.GeometricAscent
import CompleteReducibility.Relative.Rationality.Semisimplification

/-! # Rational semisimplification of a representation over a perfect field

The image of the projected representation is Galois stable, so the
geometric ascent criterion applies. The projection kernel lies inside
a unipotent radical.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped TensorProduct MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {F k A B : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A] [CommRing B] [HopfAlgebra F B]
  [IsAlgClosed k] [Algebra.FiniteType F A]
local notation:max "Geo" R:max => (k ⊗[F] R)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "spec" => MulEquiv.toMonoidHom (Spec.mapMulEquiv (R := k) (S := Geo B) (T := k))

private theorem defined_limit_hom [_root_.IsReduced (k ⊗[F] A)]
    {c : Cocharacter k (Spec[k] (Geo B))} (hc : RationalCochar F c)
    {j : Geo B →ₐc[k] Geo A} (hj : DefinedMap F j)
    (hp : ∀ x, pull j x ∈ parSubgroup k k c) :
    ∃ f : Geo B →ₐc[k] Geo A, DefinedMap F f ∧
      (pull f).range = limitImage c (pull j).range ∧
      ∀ x ∈ (pull f).ker, pull j x ∈ uniSubgroup k k c := by
  obtain ⟨f,hf⟩ := exists_reduced_limit_hom c j hp
  refine ⟨f,?_,?_,?_⟩
  · obtain ⟨d,rfl⟩ := hc
    intro b
    obtain ⟨a,ha⟩ := hj (dynCoeff F d 0 b)
    refine ⟨a,eq_of_forall_point (k := k) fun x => ?_⟩
    change (pull f x).ofConv (1 ⊗ₜ[F] b) = _
    rw [hf,limitMapPoints_ofConv_apply,dynCoeff_cocharExt_one_tmul,← ha]
    rfl
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨⟨_,hp y⟩,⟨y,rfl⟩,(hf y).symm⟩
    · rintro ⟨⟨x,hx⟩,⟨y,hy⟩,rfl⟩
      change pull j y = x at hy
      subst x
      exact ⟨y,hf y⟩
  · intro x hx
    have h := limitMapPoints_inv_mul_mem_uniSubgroup c (hp x)
    rwa [← hf,MonoidHom.mem_ker.mp hx,inv_one,one_mul] at h

variable [PerfectField F] [Algebra.IsAlgebraic F k] [Algebra.FiniteType F B]

omit [Algebra.FiniteType F A] in
private theorem geometric_cr_of_perfect (hG : IsReductive k (Spec[k] (Geo B)))
    {H : Subgroup (Points (Spec[k] (Geo B)) (baseSpec k))} (hf : IsDefinedOver F H)
    (h : IsRelativelyGCompletelyReducibleOver F (ClosedSubgroupScheme.top (Spec[k] (Geo B))) H) :
    IsGCompletelyReducible k (Geo B) H := by
  intro c hp
  have ha := ascent_geometric (E := k) hG hG (defined_top hG) hf h
  obtain ⟨d,hd,hl⟩ := ha c (fun _ _ => ⟨_,rfl⟩)
    (by rw [ClosedSubgroupScheme.top_pointsSubgroup]; trivial) hp
  exact ⟨_,⟨_,hd,rfl⟩,hl⟩

private theorem defined_range [_root_.IsReduced (k ⊗[F] A)] (f : Geo B →ₐc[k] Geo A) (hf : DefinedMap F f) :
    IsDefinedOver F ((pull f).range.map spec) := by
  have he : algPoints (A := Geo B) ((pull f).range.map spec) = (pull f).range :=
    Subgroup.comap_map_eq_self_of_injective
      (Spec.mapMulEquiv (R := k) (S := Geo B) (T := k)).injective _
  apply perfect_defined
  · rw [he]
    rintro γ _ ⟨x,rfl⟩
    exact ⟨twist γ x,hf.transport γ.toAlgHom x⟩
  · rw [he]
    intro y hy
    refine exists_kPointsPullHom_eq_of_killsIdeal_ker f fun b hb => hy b ?_
    rintro _ ⟨x,rfl⟩
    change x.ofConv (f b) = 0
    rw [show f b = 0 from hb,map_zero]

theorem reductive_morphism [_root_.IsReduced (k ⊗[F] A)] (hG : IsReductive k (Spec[k] (Geo B)))
    {j : Geo B →ₐc[k] Geo A} (hj : DefinedMap F j) :
    ∃ (f : Geo B →ₐc[k] Geo A) (c : Cocharacter k (Spec[k] (Geo B))),
      DefinedMap F f ∧ IsReductive k (Spec[k] ((Geo B) ⧸ closureIdentityIdeal (pull f).range)) ∧
      ∀ x ∈ (pull f).ker, pull j x ∈ uniSubgroup k k c := by
  obtain ⟨c,hc,hm,_,hr⟩ := exists_rational_semisimplification hG hG (defined_top hG)
    ((pull j).range.map spec)
  have hp : ∀ x, pull j x ∈ parSubgroup k k c := fun x =>
    (mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mp (hm.prop.2 ⟨_,⟨x,rfl⟩,rfl⟩)
  obtain ⟨f,hf,he,hu⟩ := defined_limit_hom hc.1 hj hp
  rw [leviImage_mapMulEquiv,← he] at hr
  exact ⟨f,c,hf,isReductive_closureIdentity_of_isGCompletelyReducible hG
    (geometric_cr_of_perfect hG (defined_range f hf) hr),hu⟩

end AlgebraicGeometry.GroupScheme
