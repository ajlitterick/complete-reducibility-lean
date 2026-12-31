/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.Projection
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic
import AlgGroups.Structure.Tori.TorusCent

/-! # Closed subgroups on geometric points and their identity components -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

section

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- The `k`-points of the closed subgroup `C_G(S)` are the centraliser of `S` in `G(k)`. -/
theorem killSubgroup_centraliserSetIdeal (S : Set (WithConv (A →ₐ[k] k))) :
    killSubgroup (k := k) (centraliserSetIdeal k A S) = Subgroup.centralizer S := by
  ext g
  rw [mem_killSubgroup_iff]
  exact killsIdeal_centraliserSetIdeal_kPoints_iff k A S g

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- A point of `B = A ⧸ I` kills `J ≤ B` iff its image in `G(k)` kills the preimage of `J`. -/
lemma killsIdeal_comap_mk_iff_pull (I : Ideal A) [I.IsHopfIdeal k] (J : Ideal (A ⧸ I))
    (x : WithConv ((A ⧸ I) →ₐ[k] k)) :
    KillsIdeal k A (J.comap (Ideal.Quotient.mk I))
        (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) x) ↔
      KillsIdeal k (A ⧸ I) J x := by
  constructor
  · intro h b hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact h a hb
  · intro h a ha
    exact h _ ha

attribute [local instance] isHopfIdeal_comap_mk

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- `pull` of a closed subgroup `Spec ((A ⧸ I) ⧸ J)` of `H = Spec (A ⧸ I)` is the closed subgroup of
`G` with ideal `J.comap mk`. -/
theorem map_pull_killSubgroup (I : Ideal A) [I.IsHopfIdeal k] (J : Ideal (A ⧸ I))
    [J.IsHopfIdeal k] :
    (killSubgroup (k := k) J).map
        (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)) =
      killSubgroup (k := k) (J.comap (Ideal.Quotient.mk I)) := by
  ext g
  rw [mem_killSubgroup_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (killsIdeal_comap_mk_iff_pull I J x).2 ((mem_killSubgroup_iff _ _).1 hx)
  · intro hg
    have hgI : KillsIdeal k A I g := fun a ha => hg a (by
      change Ideal.Quotient.mk I a ∈ J
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact zero_mem _)
    obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq I hgI
    exact ⟨x, (mem_killSubgroup_iff _ _).2 ((killsIdeal_comap_mk_iff_pull I J x).1 hg), rfl⟩

/-- **A reduced closed subgroup with reductive identity component is reductive.** Let
`H = Spec (A ⧸ I)` be a reduced closed subgroup of `G = Spec A`. If `H° = Spec (A ⧸ I°)`, with
`I°` the preimage of `identityComponentIdeal k (A ⧸ I)`, is reductive, then so is `H`: `R_u(H)` is
connected, hence lies in `H°`, where it is a connected normal unipotent subgroup, so it lies in
`R_u(H°) = 1`. -/
theorem isReductive_quotient_of_isReductive_identityComponent (I : Ideal A) [I.IsHopfIdeal k]
    [_root_.IsReduced (A ⧸ I)]
    (h : IsReductive k (Spec[k] (A ⧸ Ideal.comap (Ideal.Quotient.mk I)
      (identityComponentIdeal k (A ⧸ I))))) :
    IsReductive k (Spec[k] (A ⧸ I)) := by
  have : (Ideal.comap (Ideal.Quotient.mk I) (identityComponentIdeal k (A ⧸ I))).IsPrime :=
    Ideal.comap_isPrime _ _
  have : IsDomain (A ⧸ Ideal.comap (Ideal.Quotient.mk I) (identityComponentIdeal k (A ⧸ I))) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr inferInstance
  refine isReductive_quotient_of_forall_isPrime_le (fun a ha => ?_) (fun p _ _ hIp =>
    comap_identityComponentIdeal_le I p hIp (killsIdeal_one (k := k) p)) h
  change Ideal.Quotient.mk I a ∈ identityComponentIdeal k (A ⧸ I)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact zero_mem _

/-- `G°(k)` has finite index in `G(k)`. -/
theorem index_killSubgroup_identityComponentIdeal_ne_zero :
    (killSubgroup (k := k) (identityComponentIdeal k A)).index ≠ 0 := by
  have hfin := finite_quotient_identityComponent k A
  have he : killSubgroup (k := k) (identityComponentIdeal k A) =
      ((identityComponent k A).pointsSubgroup (baseSpec k)).comap
        (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom := rfl
  rw [he, Subgroup.index_comap_of_surjective _ (affinePointsEquiv (R := k) (A := A) (T := k)).surjective]
  exact Subgroup.index_ne_zero_of_finite

end

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- Centralisers are Zariski closed. -/
lemma isZariskiClosedPoints_centraliser_set (S : Set (WithConv (A →ₐ[k] k))) : IsZariskiClosedPoints (Subgroup.centralizer S) := fun x hx =>
  (killsIdeal_centraliserSetIdeal_kPoints_iff k A S x).1 fun a ha => hx a ((mem_vanishingIdeal_iff k A _ a).2 fun g hg =>
    (killsIdeal_centraliserSetIdeal_kPoints_iff k A S g).2 hg a ha)

section
variable {A D : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [CommRing D] [HopfAlgebra k D] [Algebra.FiniteType k D]
  (φ : D →ₐc[k] A) (hφ : Function.Surjective φ)

include hφ in
/-- The identity component of the closure is compatible with closed embeddings. -/
theorem closureIdentityIdeal_map_kPointsPullHom (Γ : Subgroup (WithConv (A →ₐ[k] k))) (a : D) :
    a ∈ closureIdentityIdeal (Γ.map (kPointsPullHom (k := k) φ)) ↔ φ a ∈ closureIdentityIdeal Γ := by
  set J := closureIdentityIdeal (Γ.map (kPointsPullHom (k := k) φ))
  have hker : RingHom.ker φ.toAlgHom.toRingHom ≤ J := fun b hb => vanishingIdeal_le_closureIdentityIdeal _ ((mem_vanishingIdeal_iff k D _ b).2 (by
    rintro _ ⟨x, -, rfl⟩
    change x.ofConv (φ b) = 0
    rw [show φ b = 0 from hb, map_zero]))
  constructor
  · intro ha
    have hle : J ≤ (closureIdentityIdeal Γ).comap φ.toAlgHom.toRingHom := by
      refine closureIdentityIdeal_le _ _ (fun b hb => ?_) (fun b hb => ?_)
      · refine vanishingIdeal_le_closureIdentityIdeal Γ ((mem_vanishingIdeal_iff k A _ _).2 fun x hx => ?_)
        exact (mem_vanishingIdeal_iff k D _ b).1 hb _ ⟨x, hx, rfl⟩
      · have h1 := killsIdeal_one (k := k) (closureIdentityIdeal Γ) (φ b) hb
        rw [← map_one (kPointsPullHom (k := k) φ)]
        exact h1
    exact hle ha
  · intro ha
    have hs : Function.Surjective φ.toAlgHom.toRingHom := hφ
    have hP : (J.map φ.toAlgHom.toRingHom).IsPrime := Ideal.map_isPrime_of_surjective hs hker
    have hle : closureIdentityIdeal Γ ≤ J.map φ.toAlgHom.toRingHom := by
      refine closureIdentityIdeal_le _ _ (fun b hb => ?_) (fun b hb => ?_)
      · obtain ⟨c, rfl⟩ := hφ b
        refine Ideal.mem_map_of_mem φ.toAlgHom.toRingHom (vanishingIdeal_le_closureIdentityIdeal _ ((mem_vanishingIdeal_iff k D _ c).2 ?_))
        rintro _ ⟨x, hx, rfl⟩
        exact (mem_vanishingIdeal_iff k A _ _).1 hb x hx
      · obtain ⟨c, hc, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hs).1 hb
        have h1 := killsIdeal_one (k := k) J c hc
        rw [← map_one (kPointsPullHom (k := k) φ)] at h1
        exact h1
    obtain ⟨c, hc, hca⟩ := (Ideal.mem_map_iff_of_surjective _ hs).1 (hle ha)
    have h2 : a - c ∈ J := hker (by
      rw [RingHom.mem_ker, map_sub, hca]
      exact sub_self _)
    have h3 := J.add_mem h2 hc
    rwa [sub_add_cancel] at h3

end

end AlgebraicGeometry.GroupScheme
