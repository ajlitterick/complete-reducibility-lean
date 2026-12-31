import AlgGroups.Structure.Dynamic.DynamicScheme

/-! # Frobenius preimages of closed subgroup schemes -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (p : ℕ) [ExpChar k p] [ExpChar A p] (n : ℕ)

theorem hopf_frobenius (I : Ideal A) [I.IsHopfIdeal k] :
    (I.map (iterateFrobenius A p n)).IsHopfIdeal k := by
  apply isHopfIdeal_of_forall_subgroup
  intro S _ _
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact ⟨⊤,fun _ => ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => trivial⟩⟩
  have : ExpChar S p := expChar_of_injective_algebraMap (algebraMap k S).injective p
  let L := RingHom.ker (iterateFrobenius S p n)
  let f := (Spec.mapMulEquiv (R := k) (S := A) (T := S ⧸ L)).toMonoidHom.comp
    (convPost k A (Ideal.Quotient.mkₐ k L))
  let P := (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (Spec[k] (S ⧸ L))
  refine ⟨P.comap f,fun x => ?_⟩
  change Spec.mapMulEquiv (convPost k A (Ideal.Quotient.mkₐ k L) x) ∈
    (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup _ ↔ _
  rw [mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff]
  change _ ↔ I.map (iterateFrobenius A p n) ≤ RingHom.ker x.ofConv.toRingHom
  rw [Ideal.map_le_iff_le_comap]
  have he (a : A) : (convPost k A (Ideal.Quotient.mkₐ k L) x).ofConv a = 0 ↔
      a ∈ Ideal.comap (iterateFrobenius A p n) (RingHom.ker x.ofConv.toRingHom) := by
    rw [convPost_ofConv_apply]
    change Ideal.Quotient.mk L (x.ofConv a) = 0 ↔ x.ofConv (a ^ p^n) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,map_pow]
    rfl
  exact ⟨fun h _ ha => (he _).mp (h _ ha),fun h a ha => (he _).mpr (h ha)⟩

theorem frobenius_points (I : Ideal A) [I.IsHopfIdeal k] :
    let := hopf_frobenius (k := k) p n I
    killSubgroup (k := k) (I.map (iterateFrobenius A p n)) = killSubgroup (k := k) I := by
  intro
  ext x
  rw [mem_killSubgroup_iff,mem_killSubgroup_iff]
  change I.map _ ≤ RingHom.ker x.ofConv.toRingHom ↔ _
  rw [Ideal.map_le_iff_le_comap]
  have he (a : A) : a ∈ Ideal.comap (iterateFrobenius A p n) (RingHom.ker x.ofConv.toRingHom) ↔
      x.ofConv a = 0 := by
    change x.ofConv (a ^ p^n) = 0 ↔ x.ofConv a = 0
    rw [map_pow,← iterateFrobenius_def,map_eq_zero_iff _ (iterateFrobenius_inj k p n)]
  exact ⟨fun h _ ha => (he _).mp (h ha),fun h a ha => (he _).mpr (h _ ha)⟩

end AlgebraicGeometry.GroupScheme
