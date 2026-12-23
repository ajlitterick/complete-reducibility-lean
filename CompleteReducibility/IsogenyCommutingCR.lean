/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.CommutingProducts
import CompleteReducibility.DisconnectedKempf
import CompleteReducibility.EpimorphismCR
import CompleteReducibility.LinearlyReductiveSubgroupCR
import AlgGroups.Structure.SimpleFactors.ProjectionReductive
import ReductiveReps.Isomorphism.SimplyConnected
import ReductiveReps.Isomorphism.SimplyConnectedCover

/-!
# Products of commuting completely reducible subgroups and isogenies

Write `(∗)` for `CommutingConnectedProductGCR`: the product of two commuting connected `G`-completely reducible subgroups is `G`-completely reducible.

* `commutingConnectedProductGCR_isogeny_iff`: for an isogeny `G' → G` of connected reductive groups, `(∗)` holds for `G'` iff it holds for `G`.
* `commutingConnectedProductGCR_of_sameType`: `(∗)` for a semisimple group depends only on its Dynkin type (compare Bate–Martin–Röhrle, *Complete reducibility
  and commuting subgroups*, J. reine angew. Math. 621 (2008), Lemma 4.3).
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme


variable {k : Type u} [Field k] [IsAlgClosed k]

section Isogeny

variable {A A' : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A'] (f : A →ₐc[k] A')

omit [IsDomain A] [IsDomain A'] in
/-- The image of a connected closed subgroup is a connected closed subgroup. -/
theorem exists_ideal_map_killSubgroup (K' : Ideal A') [K'.IsHopfIdeal k] [K'.IsPrime] :
    ∃ (K : Ideal A) (_ : K.IsHopfIdeal k) (_ : K.IsPrime), killSubgroup (k := k) K = (killSubgroup (k := k) K').map (kPointsPullHom (k := k) f) := by
  have hd' : IsDomain (A' ⧸ K') := Ideal.Quotient.isDomain K'
  let q : A →ₐc[k] (A' ⧸ K') := (Bialgebra.Quotient.mkBialgHom (R := k) K').comp f
  let K : Ideal A := RingHom.ker q.toAlgHom.toRingHom
  have hH : K.IsHopfIdeal k := isHopfIdeal_ker_bialgHom q
  have hP : K.IsPrime := RingHom.ker_isPrime _
  have hd : IsDomain (A ⧸ K) := Ideal.Quotient.isDomain K
  refine ⟨K, hH, hP, ?_⟩
  ext x
  rw [mem_killSubgroup_iff]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := exists_kPointsPullHom_mk_eq K hx
    let q' : (A ⧸ K) →ₐc[k] (A' ⧸ K') := quotLiftBialgHom K q fun a ha => ha
    have hq' : Function.Injective q' := RingHom.kerLift_injective q.toAlgHom.toRingHom
    obtain ⟨z, rfl⟩ := kPointsPullHom_surjective_of_injective (k := k) q' hq' y
    exact ⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K') z, (mem_killSubgroup_iff _ _).2 (killsIdeal_kPointsPullHom_mk K' z), rfl⟩
  · rintro ⟨y, hy, rfl⟩ a ha
    exact (mem_killSubgroup_iff _ _).1 hy (f a) (Ideal.Quotient.eq_zero_iff_mem.1 ha)

variable (hf : Function.Injective f) (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite)
  (hred : IsReductive k (Spec[k] A)) (hred' : IsReductive k (Spec[k] A'))

include hf hfin hred hred'

/-- `(∗)` passes from the target of an isogeny to the source. -/
theorem commutingConnectedProductGCR_of_isogeny (h : CommutingConnectedProductGCR k A) : CommutingConnectedProductGCR k A' := by
  intro K₁ K₂ _ _ _ _ hc h1 h2
  obtain ⟨J₁, _, _, hJ₁⟩ := exists_ideal_map_killSubgroup f K₁
  obtain ⟨J₂, _, _, hJ₂⟩ := exists_ideal_map_killSubgroup f K₂
  rw [← isGCompletelyReducible_map_iff_of_finite_ker hred' f hf hfin hred, Subgroup.map_sup, ← hJ₁, ← hJ₂]
  refine h J₁ J₂ ?_ ?_ ?_
  · rw [hJ₁, hJ₂]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hc x hx y hy).map _
  · rw [hJ₁]; exact (isGCompletelyReducible_map_iff_of_finite_ker hred' f hf hfin hred _).2 h1
  · rw [hJ₂]; exact (isGCompletelyReducible_map_iff_of_finite_ker hred' f hf hfin hred _).2 h2

/-- `(∗)` passes from the source of an isogeny to the target. -/
theorem commutingConnectedProductGCR_of_isogeny' (h : CommutingConnectedProductGCR k A') : CommutingConnectedProductGCR k A := by
  -- the identity component of the inverse image of a connected subgroup
  have key : ∀ (K : Ideal A) [K.IsHopfIdeal k] [K.IsPrime],
      IsGCompletelyReducible k A ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) →
      IsGCompletelyReducible k A' ((killSubgroup (k := k) (closureIdentityIdeal ((killSubgroup (k := k) K).comap (kPointsPullHom (k := k) f)))).map
          (Spec.mapMulEquiv (R := k) (S := A') (T := k)).toMonoidHom) ∧
        (killSubgroup (k := k) (closureIdentityIdeal ((killSubgroup (k := k) K).comap (kPointsPullHom (k := k) f)))).map (kPointsPullHom (k := k) f) =
          killSubgroup (k := k) K := by
    intro K _ _ hK
    set X := (killSubgroup (k := k) K).comap (kPointsPullHom (k := k) f) with hX
    have hsurj := kPointsPullHom_surjective_of_injective (k := k) f hf
    have hmap : X.map (kPointsPullHom (k := k) f) = killSubgroup (k := k) K := Subgroup.map_comap_eq_self_of_surjective hsurj _
    have hcl : IsZariskiClosedPoints X := fun x hx => by
      rw [hX, Subgroup.mem_comap, mem_killSubgroup_iff]
      intro a ha
      refine hx (f a) ((mem_vanishingIdeal_iff k A' _ _).2 fun y hy => ?_)
      exact (mem_killSubgroup_iff _ _).1 (Subgroup.mem_comap.1 hy) a ha
    have hle : killSubgroup (k := k) (closureIdentityIdeal X) ≤ X := fun x hx => mem_of_mem_killSubgroup_closureIdentityIdeal hcl hx
    refine ⟨?_, le_antisymm ?_ fun x hx => ?_⟩
    · refine isGCompletelyReducible_of_normalises hred' hle
        (fun x hx n hn => conj_mem_killSubgroup_closureIdentityIdeal (fun s hs => mul_mem (mul_mem hx hs) (inv_mem hx)) hn) ?_
      rw [← isGCompletelyReducible_map_iff_of_finite_ker hred' f hf hfin hred, hmap]
      exact hK
    · rw [← hmap]; exact Subgroup.map_mono hle
    · obtain ⟨y, hy, rfl⟩ := exists_mem_killSubgroup_closureIdentityIdeal_map f X (g := x) (by
        rw [mem_killSubgroup_iff, hmap, closureIdentityIdeal_killSubgroup]
        exact (mem_killSubgroup_iff _ _).1 hx)
      exact ⟨y, hy, rfl⟩
  intro K₁ K₂ _ _ _ _ hc h1 h2
  obtain ⟨g1, m1⟩ := key K₁ h1
  obtain ⟨g2, m2⟩ := key K₂ h2
  have h3 := h _ _ (fun x hx y hy => commute_of_mem_killSubgroup_closureIdentityIdeal₂ hfin (fun a ha b hb => ?_) hx hy) g1 g2
  · rw [← isGCompletelyReducible_map_iff_of_finite_ker hred' f hf hfin hred, Subgroup.map_sup, m1, m2] at h3
    exact h3
  · change _ ∈ (kPointsPullHom (k := k) f).ker
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, (hc _ (Subgroup.mem_comap.1 ha) _ (Subgroup.mem_comap.1 hb)).eq,
      mul_inv_cancel_right, mul_inv_cancel]

/-- **`(∗)` is invariant under isogenies.** -/
theorem commutingConnectedProductGCR_isogeny_iff : CommutingConnectedProductGCR k A ↔ CommutingConnectedProductGCR k A' :=
  ⟨commutingConnectedProductGCR_of_isogeny f hf hfin hred hred', commutingConnectedProductGCR_of_isogeny' f hf hfin hred hred'⟩

end Isogeny

section Type'

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B]

/-- `(∗)` is invariant under isomorphisms. -/
theorem commutingConnectedProductGCR_of_bialgEquiv (e : A ≃ₐc[k] B) (hA : IsReductive k (Spec[k] A))
    (hB : IsReductive k (Spec[k] B)) (h : CommutingConnectedProductGCR k A) : CommutingConnectedProductGCR k B := by
  refine commutingConnectedProductGCR_of_isogeny e.toBialgHom e.injective ((Set.finite_singleton 1).subset fun x hx => ?_) hA hB h
  have h1 : kPointsPullHom (k := k) e.toBialgHom x = 1 := hx
  rw [Set.mem_singleton_iff]
  exact injective_kPointsPullHom_of_surjective (k := k) (p := e.toBialgHom) e.surjective (h1.trans (map_one _).symm)

/-- **`(∗)` for a semisimple group depends only on its Dynkin type.** -/
theorem commutingConnectedProductGCR_of_sameType {t : SimpleDynkinType} {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I} (hss : IsSemisimpleGroup I hred hT) (ht : IsOfDynkinType I hred hT t)
    {J : Ideal B} [J.IsHopfIdeal k] [IsDomain (B ⧸ J)] {hred' : IsReductive k (Spec[k] B)} {hT' : IsMaxTorusIdeal k B J}
    (hss' : IsSemisimpleGroup J hred' hT') (ht' : IsOfDynkinType J hred' hT' t) (h : CommutingConnectedProductGCR k A) : CommutingConnectedProductGCR k B := by
  have fin : ∀ {A A' : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] [CommRing A'] [HopfAlgebra k A']
      [Algebra.FiniteType k A'] [IsDomain A'] {hred : IsReductive k (Spec[k] A)} {hred' : IsReductive k (Spec[k] A')}
      {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')] {hT : IsMaxTorusIdeal k A I}
      {hT' : IsMaxTorusIdeal k A' I'} {f : A →ₐc[k] A'} {hle : I ≤ I'.comap f}, IsCentralIsogenyData f I I' hred hred' hT hT' hle →
      ((kPointsPullHom (k := k) f).ker : Set (WithConv (A' →ₐ[k] k))).Finite := by
    intro A A' _ _ _ _ _ _ _ _ hred hred' I _ _ I' _ _ hT hT' f hle h
    exact finite_ker_of_algDim_eq_zero f (h.isRootIsogeny.algDim_ker
      (centraliserIdeal_maximalTorus_eq_self hred I hT)
      (centraliserIdeal_maximalTorus_eq_self hred' I' hT'))
  obtain ⟨A₁, _, _, _, _, r₁, I₁, _, _, T₁, f₁, hle₁, h₁⟩ := centralIsogenyFromSimplyConnected (k := k) A hred I hT hss
  obtain ⟨B₁, _, _, _, _, s₁, J₁, _, _, S₁, g₁, hle₂, h₂⟩ := centralIsogenyFromSimplyConnected (k := k) B hred' J hT' hss'
  obtain ⟨e, -⟩ := isomorphismTheoremSC k A₁ B₁ r₁ s₁ I₁ J₁ T₁ S₁ t h₁.2.2.1 (h₁.isOfDynkinType ht) h₂.2.2.1 (h₂.isOfDynkinType ht')
  have h3 := commutingConnectedProductGCR_of_isogeny f₁ h₁.2.1 (fin h₁) hred r₁ h
  have h4 := commutingConnectedProductGCR_of_bialgEquiv e r₁ s₁ h3
  exact commutingConnectedProductGCR_of_isogeny' g₁ h₂.2.1 (fin h₂) hred' s₁ h4

end Type'

end GroupScheme
end AlgebraicGeometry
