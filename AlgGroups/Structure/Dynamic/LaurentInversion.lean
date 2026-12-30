import AlgGroups.Structure.Dynamic.DynamicCell

/-! # Inverting the orbit parameter over a commutative ring -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
    {K J L : ClosedSubgroupScheme (Spec[R] A)}

variable {T : Type u} [CommRing T] [Algebra R T]

lemma cocharAlg_neg_ring (c : Cocharacter R (Spec[R] A)) :
    cocharAlg R c.neg = (GmHopf.powAlgHom R (-1)).comp (cocharAlg R c) := by
  apply WithConv.toConv_injective
  apply (Spec.mapMulEquiv (R := R) (S := A) (T := GmHopf R)).injective
  rw [mapMulEquiv_cocharAlg,← specMapMulEquiv_mapPoints, mapMulEquiv_cocharAlg]
  rfl

lemma laurentMap_inversion (f : GmHopf R) :
    laurentMap R (Algebra.ofId R T) (GmHopf.powAlgHom R (-1) f) =
      gmInvAlgHom R T (laurentMap R (Algebra.ofId R T) f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single m t =>
    rw [powAlgHom_neg_one_single,laurentMap,AddMonoidAlgebra.mapAlgHom_single,
      AddMonoidAlgebra.mapAlgHom_single,gmInvAlgHom_single]

theorem orbitHom_neg_ring (c : Cocharacter R (Spec[R] A)) (x : WithConv (A →ₐ[R] T)) :
    orbitHom R T c.neg x = convPost R A (gmInvAlgHom R T) (orbitHom R T c x) := by
  have he : cocharT R T c.neg = convPost R A (gmInvAlgHom R T) (cocharT R T c) := by
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    rw [cocharT,cocharT,cocharAlg_neg_ring,convPost_ofConv_apply]
    exact laurentMap_inversion (cocharAlg R c a)
  have hc : convPost R A (gmInvAlgHom R T) (convPost R A (laurentConst R T) x) =
      convPost R A (laurentConst R T) x := by
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    rw [convPost_ofConv_apply,convPost_ofConv_apply]
    change gmInvAlgHom R T (AddMonoidAlgebra.single (0 : ℤ) (x.ofConv a)) =
      AddMonoidAlgebra.single (0 : ℤ) (x.ofConv a)
    rw [gmInvAlgHom_single,neg_zero]
  dsimp only [orbitHom,MonoidHom.coe_mk,OneHom.coe_mk]
  rw [map_mul,map_mul,map_inv,he,hc]

theorem dynCoeff_neg_ring (c : Cocharacter R (Spec[R] A)) (n : ℤ) (a : A) :
    dynCoeff R c.neg n a = dynCoeff R c (-n) a := by
  unfold dynCoeff univOrbit
  rw [orbitHom_neg_ring,convPost_ofConv_apply,gmInvAlgHom_coeff]

end AlgebraicGeometry.GroupScheme
