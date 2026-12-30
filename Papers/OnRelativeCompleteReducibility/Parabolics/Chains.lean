import Papers.OnRelativeCompleteReducibility.Opposition.Basic
import AlgGroups.Structure.Dynamic.ParabolicsInParabolic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# The ascending chain condition for R-parabolics

In a finite type affine group scheme over an algebraically closed field,
the intersection of an R-parabolic with the reduced identity component
is irreducible. A strict enlargement either lowers the height of its
prime ideal or meets more components. This gives a natural number bound
on the length of chains. No reductivity or smoothness is required.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] {c d : Cocharacter k (Spec[k] A)}

/-- Taking the preimage of a prime ideal after passing to a quotient. -/
theorem isPrime_sup_of_isPrime_map_mk {B : Type*} [CommRing B] (I J : Ideal B)
    (h : (I.map (Ideal.Quotient.mk J)).IsPrime) : (I ⊔ J).IsPrime := by
  have he := Ideal.comap_isPrime _ (Ideal.Quotient.mk J) (H := h)
  rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at he

/-- The intersection P(c) ∩ G° is a parabolic inside G°. -/
theorem dynamicParabolicIdeal_sup_identityComponent_isPrime (c : Cocharacter k (Spec[k] A)) :
    (dynamicParabolicIdeal k A c ⊔ identityComponentIdeal k A).IsPrime := by
  apply isPrime_sup_of_isPrime_map_mk
  rw [map_mk_dynamicParabolicIdeal _ c (cocharFactorsThrough_identityComponentIdeal' c)]
  exact (Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_dynamicParabolic _)

theorem killsIdeal_parabolic_sup_identityComponent_iff (c : Cocharacter k (Spec[k] A))
    (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (dynamicParabolicIdeal k A c ⊔ identityComponentIdeal k A) g ↔
      Spec.mapMulEquiv g ∈ dynamicParabolic k A c ⊓
        (identityComponent k A).pointsSubgroup (baseSpec k) := by
  rw [CommutingCocharacters.killsIdeal_sup_iff, killsIdeal_parabolic_iff_mem,
    ← mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal]
  rfl

/-- Count the left cosets of D missed by P. -/
noncomputable def missedCosets {G : Type*} [Group G] (D P : Subgroup G) : ℕ :=
  (QuotientGroup.mk (s := D) '' (P : Set G))ᶜ.ncard

/-- For nested subgroups, equality on D and equality of the number
of cosets met imply equality. Normality of D is unnecessary. -/
theorem eq_of_inf_eq_of_missedCosets_le {G : Type*} [Group G] {D P Q : Subgroup G}
    [Finite (G ⧸ D)] (h : P ≤ Q) (he : Q ⊓ D ≤ P ⊓ D)
    (hc : missedCosets D P ≤ missedCosets D Q) : P = Q := by
  have hsub : QuotientGroup.mk (s := D) '' (P : Set G) ⊆
      QuotientGroup.mk (s := D) '' (Q : Set G) := Set.image_mono h
  have him : QuotientGroup.mk (s := D) '' (Q : Set G) ⊆
      QuotientGroup.mk (s := D) '' (P : Set G) := by
    by_contra hn
    exact hc.not_gt (Set.ncard_lt_ncard
      ⟨Set.compl_subset_compl.mpr hsub, fun e => hn (Set.compl_subset_compl.mp e)⟩)
  apply le_antisymm h
  intro q hq
  obtain ⟨p, hp, hpq⟩ := him ⟨q, hq, rfl⟩
  have ht := he (show p⁻¹ * q ∈ Q ⊓ D from
    ⟨Q.mul_mem (Q.inv_mem (h hp)) hq, QuotientGroup.eq.mp hpq⟩)
  simpa using P.mul_mem hp ht.1

/-- A bound on the length of chains of strict R-parabolic overgroups,
including overgroups that only add components. -/
noncomputable def parabolicChainBound (c : Cocharacter k (Spec[k] A)) : ℕ :=
  (dynamicParabolicIdeal k A c ⊔ identityComponentIdeal k A).height.toNat +
    missedCosets ((identityComponent k A).pointsSubgroup (baseSpec k)) (dynamicParabolic k A c)

theorem parabolicChainBound_lt (h : dynamicParabolic k A c < dynamicParabolic k A d) :
    parabolicChainBound d < parabolicChainBound c := by
  have := Algebra.FiniteType.isNoetherianRing k A
  have := finite_quotient_identityComponent k A
  let D := (identityComponent k A).pointsSubgroup (baseSpec k)
  let I := dynamicParabolicIdeal k A c ⊔ identityComponentIdeal k A
  let J := dynamicParabolicIdeal k A d ⊔ identityComponentIdeal k A
  have hI : I.IsPrime := dynamicParabolicIdeal_sup_identityComponent_isPrime c
  have hJ : J.IsPrime := dynamicParabolicIdeal_sup_identityComponent_isPrime d
  have : IsDomain (A ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).mpr hI
  have hin : J ≤ I := by
    apply le_of_forall_killsIdeal (k := k)
    intro g hg
    exact (killsIdeal_parabolic_sup_identityComponent_iff d g).mpr
      (inf_le_inf_right D h.le ((killsIdeal_parabolic_sup_identityComponent_iff c g).mp hg))
  have hcos : missedCosets D (dynamicParabolic k A d) ≤ missedCosets D (dynamicParabolic k A c) :=
    Set.ncard_le_ncard (Set.compl_subset_compl.mpr (Set.image_mono h.le))
  rcases hin.eq_or_lt with he | hlt
  · have hs : dynamicParabolic k A d ⊓ D ≤ dynamicParabolic k A c ⊓ D := by
      intro x hx
      obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
      apply (killsIdeal_parabolic_sup_identityComponent_iff c g).mp
      change KillsIdeal k A I g
      rw [← he]
      exact (killsIdeal_parabolic_sup_identityComponent_iff d g).mpr hx
    exact Nat.add_lt_add_of_le_of_lt (congrArg (fun U : Ideal A => U.height.toNat) he).le
      (lt_of_le_not_ge hcos fun hh => h.ne (eq_of_inf_eq_of_missedCosets_le h.le hs hh))
  · have hl : J.height.toNat < I.height.toNat := by
      rw [← ENat.natCast_lt_natCast, ENat.natCast_toNat Ideal.height_ne_top_of_isPrime,
        ENat.natCast_toNat Ideal.height_ne_top_of_isPrime]
      exact Ideal.height_strict_mono_of_isPrime hlt
    exact Nat.add_lt_add_of_lt_of_le hl hcos

/-- The order of strict overgroups of R-parabolics is well founded. -/
theorem wellFoundedGT_rParabolic (k A : Type u) [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] :
    WellFoundedGT {P // IsRParabolic k A P} := by
  classical
  let r (P : {P // IsRParabolic k A P}) := parabolicChainBound P.property.choose
  have hw : WellFounded (fun Q P : {P // IsRParabolic k A P} => P < Q) := by
    refine Subrelation.wf ?_ (measure r).wf
    intro Q P h
    apply parabolicChainBound_lt
    rw [← P.property.choose_spec, ← Q.property.choose_spec]
    exact h
  exact ⟨hw.apply⟩

end AlgebraicGeometry.GroupScheme
