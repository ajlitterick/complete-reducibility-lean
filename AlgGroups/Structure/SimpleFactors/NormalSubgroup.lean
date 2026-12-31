import AlgGroups.Structure.SimpleFactors.FactorSimple
import AlgGroups.Structure.Subgroups.NormalisedDerived

/-! # Simple factors of a connected reductive normal subgroup

For the first observation in GLR Remark 3.2, we need the relation between
the simple factors of K° and of the connected normaliser.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" J:max => killSubgroup (k := k) J
local notation:max "inc" J:max =>
  kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)

variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] [(killSubgroup (k := k) I).Normal]
    (hI : IsReductive k (Spec[k] (A ⧸ I)))

include hI in
private theorem normal_map_of_connected_normal (S : Subgroup (Pt (A ⧸ I))) [S.Normal] :
    (S.map (inc I)).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ g
  obtain ⟨y,hy,hc⟩ := connected_inner I hI g
  obtain ⟨t,rfl⟩ := (inc_range (k := k) I).ge hy
  refine ⟨_,Normal.conj_mem (H := S) x hx t,?_⟩
  have he := (hc _ ((inc_range I).le ⟨x,rfl⟩)).eq
  rw [map_mul,map_mul,map_inv,eq_mul_inv_iff_mul_eq,mul_assoc,mul_assoc,← he,← mul_assoc,
    mul_inv_cancel_left]

include hI in
theorem simpleFactor_of_connected_normal (J : Ideal (A ⧸ I))
    (hj : IsSimpleFactor k (A ⧸ I) J) :
    IsSimpleFactor k A (J.comap (Ideal.Quotient.mk I)) := by
  obtain ⟨⟨_,_,hn,hd,ht⟩,hmin⟩ := hj
  obtain ⟨hi,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) I J
  let L := J.comap (Ideal.Quotient.mk I)
  have : IsDomain (A ⧸ L) := isDomain_of_bialgEquiv e
  have he : V L = (V J).map (inc I) := comap_points I J
  have hh : V L ≤ derivedPoints k A := by
    rw [he]
    exact (map_mono hd).trans ((derived_map I).le.trans (commutator_mono le_top le_top))
  have hm : V L ≠ ⊥ := by
    rw [he]
    intro h
    apply ht
    apply eq_bot_iff.mpr
    intro x hx
    have heq : inc I x ∈ (V J).map (inc I) := ⟨x,hx,rfl⟩
    rw [h,mem_bot] at heq
    exact mem_bot.mpr (kPointsPullHom_mk_injective I (heq.trans (map_one _).symm))
  have hnorm : (V L).Normal := by rw [he]; exact normal_map_of_connected_normal I hI (V J)
  refine ⟨⟨hi,inferInstance,hnorm,hh,hm⟩,?_⟩
  rintro R ⟨_,_,hN,_,hne⟩ hle
  have hR : V R ≤ V L := fun x hx =>
    (mem_killSubgroup_iff _ _).mpr (hle x ((mem_killSubgroup_iff _ _).mp hx))
  let X := (V R).comap (inc I)
  have hmX : X.map (inc I) = V R :=
    map_comap_eq_self (hR.trans (he.le.trans (map_le_range _ _)))
  have hc : IsConnectedClosedPoints X :=
    (isConnectedClosedPoints_map_pull_iff I X).mp (by rw [hmX]; exact isConnectedClosedPoints_killSubgroup _)
  have hx : X ≤ V J := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := he.le (hR (mem_comap.mp hx))
    rwa [← kPointsPullHom_mk_injective I hyx]
  let T := vanishingIdeal k (A ⧸ I) X
  have : T.IsPrime := hc.2
  have heT : V T = X := killSubgroup_vanishingIdeal_eq hc.1
  have hT : IsConnectedNormalDerived k (A ⧸ I) T := by
    refine ⟨inferInstance,Ideal.Quotient.isDomain _,?_,heT.le.trans (hx.trans hd),?_⟩
    · rw [heT]
      exact hN.comap _
    · intro h
      rw [← heT,h,Subgroup.map_bot] at hmX
      exact hne hmX.symm
  have h' := hmin T hT (fun g hg => (mem_killSubgroup_iff _ _).mp
    (hx (heT.le ((mem_killSubgroup_iff _ _).mpr hg))))
  intro x h
  obtain ⟨y,hy,rfl⟩ := he.le ((mem_killSubgroup_iff _ _).mpr h)
  exact (mem_killSubgroup_iff R _).mp (mem_comap.mp
    (heT.le ((mem_killSubgroup_iff T _).mpr (h' y ((mem_killSubgroup_iff J _).mp hy)))))

end AlgebraicGeometry.GroupScheme
