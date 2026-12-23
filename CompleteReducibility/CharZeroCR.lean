import CompleteReducibility.CitedSubgroupStructure
import CompleteReducibility.LinearlyReductiveSubgroupCR

/-!
# Complete reducibility in characteristic `0`

Let `k` be an algebraically closed field of characteristic `0`.

* `isGCompletelyReducible_of_charZero`: the image of a connected reductive group in any affine algebraic group `G` is `G`-completely reducible.
* `isGCompletelyReducible_of_isReductive_closureIdentity`: a closed subgroup `X` of a reductive group `G`, possibly disconnected, is `G`-completely reducible
  if `X°` is reductive.
* `isGCompletelyReducible_iff_isReductive_closureIdentity`: hence iff `X°` is reductive (Serre, *Complète réductibilité*, Astérisque 299 (2005), Prop. 4.2).
* `serreCharZeroCR`: the named proposition `SerreCharZeroCR k` holds.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- In characteristic `0`, the image of a connected reductive group in any affine algebraic group `G` is `G`-completely reducible. -/
theorem isGCompletelyReducible_of_charZero [CharZero k] {A C : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
    [CommRing C] [HopfAlgebra k C] [Algebra.FiniteType k C] [IsDomain C] (hC : IsReductive k ((Spec ↧C).asOver (Spec ↧k))) (f : A →ₐc[k] C) :
    IsGCompletelyReducible k A ((kPointsPullHom (k := k) f).range.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) :=
  isGCompletelyReducible_range_of_hasComplements (hasComplements_of_charZero k C hC) f

/-- In characteristic `0`, a closed subgroup `X` of a reductive group is completely reducible if `X°` is reductive. -/
theorem isGCompletelyReducible_of_isReductive_closureIdentity [CharZero k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {X : Subgroup (WithConv (A →ₐ[k] k))} (hX : IsZariskiClosedPoints X)
    (h : IsReductive k ((Spec ↧(A ⧸ closureIdentityIdeal X)).asOver (Spec ↧k))) :
    IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  have := isReduced_of_isReductive hred
  have h1 := isGCompletelyReducible_of_charZero h (Bialgebra.Quotient.mkBialgHom (R := k) (closureIdentityIdeal X))
  rw [MonoidHom.range_eq_map, map_top_pull_mk_eq_killSubgroup] at h1
  refine isGCompletelyReducible_of_relIndex_ne_zero hred ?_ (fun x hx n hn => conj_mem_killSubgroup_closureIdentityIdeal (fun s hs => ?_) hn) ?_ h1
  · exact fun x hx => mem_of_mem_killSubgroup_closureIdentityIdeal hX hx
  · exact mul_mem (mul_mem hx hs) (inv_mem hx)
  · have h2 : killSubgroup (k := k) (vanishingIdeal k A X) = X :=
      le_antisymm (fun x hx => hX x ((mem_killSubgroup_iff _ x).1 hx)) (le_killSubgroup_vanishingIdeal X)
    have h3 := relIndex_closureIdentity_ne_zero X
    rw [h2] at h3
    exact Nat.cast_ne_zero.2 h3

/-- **Serre, Proposition 4.2.** In characteristic `0`, a closed subgroup `X` of a reductive group `G` is `G`-completely reducible iff `X°` is reductive. -/
theorem isGCompletelyReducible_iff_isReductive_closureIdentity [CharZero k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {X : Subgroup (WithConv (A →ₐ[k] k))} (hX : IsZariskiClosedPoints X) :
    IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
      IsReductive k ((Spec ↧(A ⧸ closureIdentityIdeal X)).asOver (Spec ↧k)) :=
  ⟨isReductive_closureIdentity_of_isGCompletelyReducible_disc hred, isGCompletelyReducible_of_isReductive_closureIdentity hred hX⟩

variable (k) in
/-- The named proposition `SerreCharZeroCR k` holds, so it can always be discharged. -/
theorem serreCharZeroCR : SerreCharZeroCR k := by
  intro hk B C _ _ _ _ _ h hh _ _ hred
  have : CharP k 0 := ringChar.eq_iff.mp hk
  have : CharZero k := CharP.charP_to_charZero k
  have hft : Algebra.FiniteType k C := Algebra.FiniteType.of_surjective h.toAlgHom hh
  have hr : (⊤ : Subgroup (WithConv (C →ₐ[k] k))).map (kPointsPullHom (k := k) h) = (kPointsPullHom (k := k) h).range := (MonoidHom.range_eq_map _).symm
  constructor
  · intro hX
    have h1 := isReductive_closureIdentity_of_isGCompletelyReducible_disc hred hX
    have hker : closureIdentityIdeal ((⊤ : Subgroup (WithConv (C →ₐ[k] k))).map (kPointsPullHom (k := k) h)) = RingHom.ker h.toAlgHom.toRingHom := by
      have hK : (RingHom.ker h.toAlgHom.toRingHom).IsHopfIdeal k := isHopfIdeal_ker_bialgHom h
      have hP : (RingHom.ker h.toAlgHom.toRingHom).IsPrime := RingHom.ker_isPrime _
      rw [← closureIdentityIdeal_killSubgroup (k := k) (RingHom.ker h.toAlgHom.toRingHom), hr]
      congr 1
      ext x
      rw [mem_killSubgroup_iff]
      constructor
      · rintro ⟨y, rfl⟩ a ha
        change y.ofConv (h a) = 0
        rw [show h a = 0 from ha, map_zero]
      · exact fun hx => exists_kPointsPullHom_eq_of_surj_of_forall (k := k) hh hx
    exact isReductive_of_bialgEquiv (quotBialgEquivOfSurjective _ h hh fun a => by rw [hker]; rfl).symm h1
  · intro hC
    have _ := isReduced_of_isReductive hred
    have h1 := isGCompletelyReducible_of_charZero hC h
    change IsGCompletelyReducible k B (((⊤ : Subgroup (WithConv (C →ₐ[k] k))).map (kPointsPullHom (k := k) h)).map _)
    rw [hr]; exact h1

end GroupScheme
end AlgebraicGeometry
