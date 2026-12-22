import CompleteReducibility.CitedProducts
import CompleteReducibility.CommutingReductive
import CompleteReducibility.Hereditary
import AlgGroups.Structure.SimpleFactors.Classification

/-!
# Complete reducibility and simple factors; `(∗)` and simple factors

Let `G = Spec A` be a connected reductive group over `k = k̄` with simple factors
`H_C = Spec (A ⧸ simpleFactorIdeal I hred hT C)` and connected projections `π_C`
(`AlgGroups.Structure.SimpleFactors`). Write `(∗)` for `CommutingConnectedProductGCR`: the
product of two commuting connected `G`-cr subgroups is `G`-cr.

* `exists_ideal_connectedProjectionInFactor`, `connectedProjectionInFactor_sup`,
  `commute_connectedProjectionInFactor`: `π_C(X)` is a connected closed subgroup of `H_C`, and for
  closed commuting `X, Y` the groups `π_C(X)`, `π_C(Y)` commute with `π_C(XY) = π_C(X) π_C(Y)`.
* `exists_not_isGCompletelyReducible_connectedProjection`: a connected
  reductive non-`G`-cr subgroup has a non-`H_C`-cr connected projection (modulo the cited
  `ProductCRViaIsogeny`, BMR 2008, Lemma 4.2).
* `isGHereditary_of_normal`: a reduced reductive closed normal subgroup is `G`-hereditary (modulo
  `GCRIffNormalSubgroupCR`, BMR 2008, Prop. 2.8).
* `commutingConnectedProductGCR_of_isGHereditary`: `(∗)` passes from `G` to connected
  `G`-hereditary subgroups (no citation).
* `commutingConnectedProductGCR_simpleFactor`: `(∗)` for `G` implies `(∗)` for every `H_C`.
* `commutingConnectedProductGCR_of_simpleFactors`: `(∗)` for every `H_C` implies `(∗)` for `G`,
  modulo `ProductCRViaIsogeny` and `IdentityComponentReductiveOfGCR` (a `G`-cr connected subgroup
  is reductive); `XY` is connected reductive by `isReductive_vanishingIdeal_sup_of_commute`.
* `commutingConnectedProductGCR_iff_simpleFactors`: the equivalence.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient isHopfIdeal_comap_mk

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-! ### Hereditary subgroups and `(∗)` -/

/-- **Reduced reductive closed normal subgroups are `G`-hereditary** (modulo the cited
`GCRIffNormalSubgroupCR`, BMR 2008, Prop. 2.8). -/
theorem isGHereditary_of_normal (hP : GCRIffNormalSubgroupCR k A)
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (I : Ideal A) [I.IsHopfIdeal k]
    [_root_.IsReduced (A ⧸ I)]
    (hI : ∀ g : WithConv (A →ₐ[k] k), ∀ n ∈ killSubgroup (k := k) I,
      g * n * g⁻¹ ∈ killSubgroup (k := k) I)
    (hredI : IsReductive k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) : IsGHereditary k I :=
  (isGHereditary_iff k I).mpr
    ⟨hredI, fun X _ => (isGCompletelyReducible_map_pull_iff_of_normal I hP hred hI X).symm⟩

/-- **`(∗)` passes to connected `G`-hereditary subgroups**. If
the product of any two commuting connected `G`-cr subgroups of `G` is `G`-cr, and
`H = Spec (A ⧸ I)` is a connected `G`-hereditary subgroup, then the same holds for `H`. -/
theorem commutingConnectedProductGCR_of_isGHereditary (hstar : CommutingConnectedProductGCR k A)
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hH : IsGHereditary k I) :
    CommutingConnectedProductGCR k (A ⧸ I) := by
  intro K₁ K₂ _ _ _ _ hc h1 h2
  obtain ⟨-, -, hHX⟩ := hH
  have g1 := (hHX _ (isConnectedClosedPoints_killSubgroup K₁)).mp h1
  have g2 := (hHX _ (isConnectedClosedPoints_killSubgroup K₂)).mp h2
  rw [map_pull_killSubgroup] at g1 g2
  have hc' : ∀ x ∈ killSubgroup (k := k) (K₁.comap (Ideal.Quotient.mk I)),
      ∀ y ∈ killSubgroup (k := k) (K₂.comap (Ideal.Quotient.mk I)), Commute x y := by
    rw [← map_pull_killSubgroup, ← map_pull_killSubgroup]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hc x hx y hy).map _
  have h3 := hstar _ _ hc' g1 g2
  rw [← map_pull_killSubgroup, ← map_pull_killSubgroup, ← Subgroup.map_sup] at h3
  have : IsDomain ((A ⧸ I) ⧸ K₁) := Ideal.Quotient.isDomain K₁
  have : IsDomain ((A ⧸ I) ⧸ K₂) := Ideal.Quotient.isDomain K₂
  obtain ⟨hd, hcl⟩ := isDomain_vanishingIdeal_sup (k := k) (A := A ⧸ I) K₁ K₂
  exact (hHX _ ⟨hcl, (Ideal.Quotient.isDomain_iff_prime _).mp hd⟩).mpr h3

/-! ### Connected projections as subgroups of `H_C` -/

section Projection

variable [IsDomain A] (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

local notation "pullC" C => kPointsPullHom (k := k)
  (Bialgebra.Quotient.mkBialgHom (R := k) (simpleFactorIdeal I hred hT C))

/-- `π_C(K)` is a connected closed subgroup of `H_C`: the points of a prime Hopf ideal of
`A ⧸ simpleFactorIdeal C`. -/
theorem exists_ideal_connectedProjectionInFactor (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    ∃ (P : Ideal (A ⧸ simpleFactorIdeal I hred hT C)) (_ : P.IsHopfIdeal k) (_ : P.IsPrime),
      killSubgroup (k := k) P = connectedProjectionInFactor I hred hT C K := by
  set J := simpleFactorIdeal I hred hT C
  set Y := connectedProjectionInFactor I hred hT C K
  set Q := connectedProjection I hred hT C K
  have hY : Y.map (pullC C) = killSubgroup (k := k) Q := map_connectedProjectionInFactor I hred hT C K
  have hQ : vanishingIdeal k A (killSubgroup (k := k) Q) = Q := vanishingIdeal_killSubgroup Q
  have hcomap : (vanishingIdeal k (A ⧸ J) Y).comap (Ideal.Quotient.mk J) = Q := by
    rw [← vanishingIdeal_map_pull (I := J), hY, hQ]
  have hmap : vanishingIdeal k (A ⧸ J) Y = Q.map (Ideal.Quotient.mk J) := by
    rw [← hcomap, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have hprime : (vanishingIdeal k (A ⧸ J) Y).IsPrime := by
    rw [hmap]
    refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
    rw [Ideal.mk_ker]
    exact simpleFactorIdeal_le_connectedProjection I hred hT C K
  refine ⟨vanishingIdeal k (A ⧸ J) Y, inferInstance, hprime, ?_⟩
  refine Subgroup.map_injective (f := pullC C) (kPointsPullHom_mk_injective J) ?_
  rw [← killSubgroup_vanishingIdeal_map_pull J Y, hY]
  exact le_antisymm (fun x hx => isZariskiClosedPoints_killSubgroup Q x
    ((mem_killSubgroup_iff _ x).mp hx)) (le_killSubgroup_vanishingIdeal _)

/-- For commuting `X, Y`, the connected projections `π_C(X)` and `π_C(Y)` commute in `H_C(k)`. -/
theorem commute_connectedProjectionInFactor (C : GroupRootComponent I hred hT)
    {X Y : Subgroup (WithConv (A →ₐ[k] k))} (hXY : ∀ x ∈ X, ∀ y ∈ Y, Commute x y)
    {a b : WithConv ((A ⧸ simpleFactorIdeal I hred hT C) →ₐ[k] k)}
    (ha : a ∈ connectedProjectionInFactor I hred hT C X)
    (hb : b ∈ connectedProjectionInFactor I hred hT C Y) : Commute a b := by
  have h := commute_connectedProjection I hred hT C hXY ha hb
  apply kPointsPullHom_mk_injective (simpleFactorIdeal I hred hT C)
  rw [map_mul, map_mul]
  exact h.eq

/-- For closed commuting `X, Y`, `π_C(XY) = π_C(X) π_C(Y)` in `H_C(k)`. -/
theorem connectedProjectionInFactor_sup (C : GroupRootComponent I hred hT)
    {X Y : Subgroup (WithConv (A →ₐ[k] k))} (hX : IsZariskiClosedPoints X)
    (hY : IsZariskiClosedPoints Y) (hXY : ∀ x ∈ X, ∀ y ∈ Y, Commute x y) :
    connectedProjectionInFactor I hred hT C (X ⊔ Y) =
      connectedProjectionInFactor I hred hT C X ⊔ connectedProjectionInFactor I hred hT C Y := by
  refine Subgroup.map_injective (f := pullC C)
    (kPointsPullHom_mk_injective (simpleFactorIdeal I hred hT C)) ?_
  rw [Subgroup.map_sup, map_connectedProjectionInFactor, map_connectedProjectionInFactor,
    map_connectedProjectionInFactor, killSubgroup_connectedProjection_sup I hred hT C hX hY hXY]

/-- **Reductions**. If a connected reductive closed subgroup `X = Spec (A ⧸ K)` of `G` is not `G`-cr, then
for some simple factor `H_C` the connected projection `π_C(X)` is not `H_C`-cr. -/
theorem exists_not_isGCompletelyReducible_connectedProjection (hC13 : ProductCRViaIsogeny k A)
    (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)]
    (hK : IsReductive k ((Spec ↧(A ⧸ K)).asOver (Spec ↧k)))
    (hX : ¬ IsGCompletelyReducible k A
      ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    ∃ C : GroupRootComponent I hred hT,
      ¬ IsGCompletelyReducible k (A ⧸ simpleFactorIdeal I hred hT C)
        ((connectedProjectionInFactor I hred hT C (killSubgroup (k := k) K)).map
          (Spec.mapMulEquiv (R := k) (S := A ⧸ simpleFactorIdeal I hred hT C)
            (T := k)).toMonoidHom) := by
  by_contra h
  push Not at h
  exact hX ((hC13 hred I hT K hK).mpr h)

/-! ### `(∗)` and the simple factors -/

/-- **`(∗)` for `G` implies `(∗)` for each simple factor** (modulo
`GCRIffNormalSubgroupCR`, BMR 2008, Prop. 2.8, as `H_C` is normal in `G`). -/
theorem commutingConnectedProductGCR_simpleFactor (hP : GCRIffNormalSubgroupCR k A)
    (hstar : CommutingConnectedProductGCR k A) (C : GroupRootComponent I hred hT) :
    CommutingConnectedProductGCR k (A ⧸ simpleFactorIdeal I hred hT C) :=
  commutingConnectedProductGCR_of_isGHereditary hstar _
    (isGHereditary_of_normal hP hred _
      (fun g n hn => by
        rw [killSubgroup_simpleFactorIdeal] at hn ⊢
        exact (simpleFactorPoints_normal I hred hT C).conj_mem n hn g)
      (isReductive_simpleFactor I hred hT C))

/-- **`(∗)` for every simple factor implies `(∗)` for `G`** (modulo the cited
`ProductCRViaIsogeny`, BMR 2008, Lemma 4.2, and `IdentityComponentReductiveOfGCR`, BMR 2005, §2.4).
Let `X, Y` be commuting connected `G`-cr subgroups. They are reductive, so `XY` is connected
reductive (`isReductive_vanishingIdeal_sup_of_commute`). By Lemma 4.2, `π_C(X)` and `π_C(Y)` are
`H_C`-cr; they commute, so `π_C(XY) = π_C(X) π_C(Y)` is `H_C`-cr by `(∗)` for `H_C`, for every
`C`; hence `XY` is `G`-cr by Lemma 4.2 again. -/
theorem commutingConnectedProductGCR_of_simpleFactors (hC13 : ProductCRViaIsogeny k A)
    (hId : IdentityComponentReductiveOfGCR k A)
    (h : ∀ C : GroupRootComponent I hred hT,
      CommutingConnectedProductGCR k (A ⧸ simpleFactorIdeal I hred hT C)) :
    CommutingConnectedProductGCR k A := by
  intro K₁ K₂ _ _ _ _ hc h1 h2
  have : IsDomain (A ⧸ K₁) := Ideal.Quotient.isDomain K₁
  have : IsDomain (A ⧸ K₂) := Ideal.Quotient.isDomain K₂
  have hr1 := hId hred K₁ h1
  have hr2 := hId hred K₂ h2
  have hr1' := (isReductive_quotient_of_eq _ K₁ (closureIdentityIdeal_killSubgroup K₁)
    ⟨isDomain_closureIdentityIdeal _, hr1⟩).2
  have hr2' := (isReductive_quotient_of_eq _ K₂ (closureIdentityIdeal_killSubgroup K₂)
    ⟨isDomain_closureIdentityIdeal _, hr2⟩).2
  clear hr1 hr2
  obtain ⟨hd, hcl⟩ := isDomain_vanishingIdeal_sup (k := k) K₁ K₂
  set Γ := killSubgroup (k := k) K₁ ⊔ killSubgroup (k := k) K₂
  have hk3 : killSubgroup (k := k) (vanishingIdeal k A Γ) = Γ :=
    le_antisymm (fun x hx => hcl x ((mem_killSubgroup_iff _ x).mp hx))
      (le_killSubgroup_vanishingIdeal Γ)
  have hr3 := isReductive_vanishingIdeal_sup_of_commute K₁ K₂ hr1' hr2' hc
  rw [← hk3]
  refine (hC13 hred I hT _ hr3).mpr fun C => ?_
  rw [hk3, connectedProjectionInFactor_sup I hred hT C (isZariskiClosedPoints_killSubgroup K₁)
    (isZariskiClosedPoints_killSubgroup K₂) hc]
  obtain ⟨P₁, _, _, hP₁⟩ := exists_ideal_connectedProjectionInFactor I hred hT C
    (killSubgroup (k := k) K₁)
  obtain ⟨P₂, _, _, hP₂⟩ := exists_ideal_connectedProjectionInFactor I hred hT C
    (killSubgroup (k := k) K₂)
  have g1 := (hC13 hred I hT K₁ hr1').mp h1 C
  have g2 := (hC13 hred I hT K₂ hr2').mp h2 C
  rw [← hP₁] at g1
  rw [← hP₂] at g2
  rw [← hP₁, ← hP₂]
  refine h C P₁ P₂ (fun a ha b hb => ?_) g1 g2
  rw [hP₁] at ha
  rw [hP₂] at hb
  exact commute_connectedProjectionInFactor I hred hT C hc ha hb

/-- **`(∗)` holds for `G` iff it holds for every simple factor** (modulo `GCRIffNormalSubgroupCR`, `ProductCRViaIsogeny` and `IdentityComponentReductiveOfGCR`). -/
theorem commutingConnectedProductGCR_iff_simpleFactors (hP : GCRIffNormalSubgroupCR k A)
    (hC13 : ProductCRViaIsogeny k A) (hId : IdentityComponentReductiveOfGCR k A) :
    CommutingConnectedProductGCR k A ↔ ∀ C : GroupRootComponent I hred hT,
      CommutingConnectedProductGCR k (A ⧸ simpleFactorIdeal I hred hT C) :=
  ⟨fun hstar C => commutingConnectedProductGCR_simpleFactor I hred hT hP hstar C,
    commutingConnectedProductGCR_of_simpleFactors I hred hT hC13 hId⟩

end Projection

end GroupScheme
end AlgebraicGeometry
