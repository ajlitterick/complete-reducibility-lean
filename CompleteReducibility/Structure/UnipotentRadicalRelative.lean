import CompleteReducibility.Structure.UnipotentRadicalParabolic
import CompleteReducibility.Structure.Lemma62

/-!
# Unipotent radicals relative to a subgroup, and the relative form of Lemma 2.6(ii)

Let `k` be an algebraically closed field and `G = Spec A` an affine algebraic group over `k` of
finite type (not necessarily connected, and reductive only where stated).  This file continues
`CompleteReducibility.Structure.UnipotentRadicalParabolic` (which defines `unipotentRadicalOfPoints` and proves
`R_u(P_c) = U_c` for reductive `G`).

## Main results

* `unipotentRadicalIdealOf_eq_comap`: for Hopf ideals `J ≤ S` of `A` with `A ⧸ S` reduced, the ideal
  of `R_u(Spec (A ⧸ S))` in `A` is the preimage of the ideal of `R_u(Spec ((A ⧸ J) ⧸ S))` in
  `A ⧸ J`.  So `R_u` of a subgroup of `K = Spec (A ⧸ J)` does not depend on the ambient group.
* `isReductive_of_iso`, `isReductive_quotient_of_le_of_le`: reductivity is invariant under
  isomorphism of group schemes, so a reductive closed subgroup scheme `K` which is mutually
  contained with `Spec (A ⧸ I)` gives a reductive `Spec (A ⧸ I)`.
* `mem_dynamicParabolic_iff_pull`, `dynamicParabolic_inf_pointsSubgroup_iff`: **`P_c(K) = P_c(G) ∩ K`**
  on `k`-points, for `K = Spec (A ⧸ J)` and `c` factoring through `K`.
* `dynamicUnipotent_inf_pointsSubgroup_eq_unipotentRadicalOfPoints`: **(B)** for `G` of finite type,
  `K ≤ G` a reductive closed subgroup scheme and `c ∈ Y(K)`:
  `U_c(G)(k) ∩ K(k) = R_u(P_c(G)(k) ∩ K(k))`, i.e. `R_u(P_c(K)) = U_c(K)`.  `G` is not assumed
  reductive.
* `isRelativelyGCompletelyReducible_iff_exists_mem_unipotentRadical`: **(COR)** Lemma 2.6(ii) of
  Attenborough–Bate–Gruchot–Litterick–Röhrle, literally: for `G` and `K` reductive,
  `H` is relatively `G`-completely reducible with respect to `K` iff for every `c ∈ Y(K)` with
  `H ≤ P_c` there is `u ∈ R_u(P_c(K))` with `H ≤ L_{u·c}`.
* `mem_unipotentRadicalOf_iff_of_isReductive_levi`: `R_u(Γ) = Γ ∩ U_σ` for a Zariski closed
  `Γ ≤ G(k)` with `σ(kˣ) ⊆ Γ ⊆ P_σ` and `L_σ(Γ)` reductive.
* `mem_unipotentRadicalOfPoints_parabolic_inf_iff_of_commute`: **(E1)** for `G` reductive and
  commuting `c, d`, `R_u(P_c ∩ P_d) = (L_c ∩ U_d)(U_c ∩ L_d)(U_c ∩ U_d)`.
* `lemma62iii_unipotentRadical`: **(E)** the last clause of Lemma 6.2(iii) of
  Bate–Martin–Röhrle, under the hypotheses of `BMR.Lemma62iii` (`T` a maximal split torus in `L_c`
  and `L_d`): `P_c ∩ P_d = {l a b v}` and `R_u(P_c ∩ P_d) = {a b v}`.

## Proof outline

* **(B).**  By `unipotentRadicalIdealOf_eq_comap`, the ideal of `R_u(P_c(G) ∩ K)` is the preimage of
  `R_u(P_{c'}(K))`, where `c'` is the restriction of `c` to `K = Spec (A ⧸ J)`.  Now `K` is
  reductive, so `R_u(P_{c'}(K)) = U_{c'}(K)` by `unipotentRadicalIdealOf_dynamicParabolicIdeal`
  applied to `K`, and the preimage of `U_{c'}(K)` is `U_c(G) + J` (`map_mk_dynamicUnipotentIdeal`).
  Likewise the preimage of `P_{c'}(K)` is `P_c(G) + J` (`map_mk_dynamicParabolicIdeal`), which is
  `P_c(G) ∩ K` on points.  A closed subgroup scheme `K` is mutually contained with some
  `Spec (A ⧸ J)`, and `isReductive_of_iso` transfers reductivity.
* **(COR)** is `isRelativelyGCompletelyReducible_iff_unipotentConjCondition_of_isReductive`
  (`LeviConjugacy.lean`) together with (B).
* **(E1).**  Take `σ` with `σ(t) = c(t) d(t)` (`exists_sigma_of_commute`).  Then
  `Γ = P_c ∩ P_d ≤ P_σ`, `σ(kˣ) ⊆ Γ`, `L_σ ∩ Γ = L_c ∩ L_d` on points
  (`mem_parabolicInf_and_killsIdeal_levi_iff`: Levi subgroups are centralisers of the images of the
  cocharacters, and the decomposition (6.3) with `L_σ ∩ U_σ = 1` gives the other inclusion), and
  `U_σ ∩ Γ = (L_c ∩ U_d)(U_c ∩ L_d)(U_c ∩ U_d)` (`BMR.mem_dynamicUnipotent_inf_iff`).  The group
  `L_σ(Γ)` is reductive (`isReductive_levi_parabolicInf`): comparing `k`-points, its ideal equals
  that of `L_{c|L_d}(L_d)`, reductive by (N) applied to `G` and `d`, then to `L_d` and the restriction
  of `c`.  So `R_u(Γ) = Γ ∩ U_σ` (`mem_unipotentRadicalOf_iff_of_isReductive_levi`, which is (R)
  applied to `A ⧸ vanishingIdeal Γ` and `σ`).
* **(E)**: `cocharEval_commute_of_isMaximalSplitTorus` (`BMR.cocharEval_commute_of_levi_le`) gives the
  commutation of `c, d` from `T`, and (E1) and `BMR.lemma62iii` finish.
-/

set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

open CommutingCocharacters

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Reductivity is invariant under isomorphism of group schemes -/

section IsoReductive

variable {K : Type u} [Field K] {X Y : Over (Spec ↧K)} [GrpObj X] [GrpObj Y]

/-- **Reductivity is invariant under isomorphism of group schemes over `K`.** -/
theorem isReductive_of_iso (e : X ≅ Y) [IsMonHom e.hom] [IsMonHom e.inv]
    (hX : IsReductive K X) : IsReductive K Y where
  isAffine := by
    have := hX.isAffine
    have : IsIso e.inv.left := (Over.forget _).map_isIso e.inv
    exact IsAffine.of_isIso e.inv.left
  smooth := by
    have := hX.smooth
    have h : e.inv.left ≫ X.hom = Y.hom := Over.w e.inv
    rw [← h]
    infer_instance
  unipotentRadical_trivial U hn hs hc hu := by
    let F := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    let ei : geom K Y ≅ geom K X := (Over.pullback F).mapIso e.symm
    have h1 : IsMonHom ei.hom := instIsMonHomBaseChangeHom F e.inv
    have h2 : IsMonHom ei.inv := instIsMonHomBaseChangeHom F e.hom
    let U' : ClosedSubgroupScheme (geom K X) :=
      { carrier := U.carrier
        incl := U.incl ≫ ei.hom
        isMonHom := inferInstance
        isClosedImmersion := by
          have : IsIso ei.hom.left := (Over.forget _).map_isIso ei.hom
          rw [Over.comp_left]
          infer_instance }
    have hpts : ∀ T, U'.pointsSubgroup T = (U.pointsSubgroup T).map (homPoints ei.hom T) := by
      intro T
      ext g
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨h ≫ U.incl, ⟨h, rfl⟩, by simp [ClosedSubgroupScheme.pointsHom, U']⟩
      · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
        exact ⟨h, by simp [ClosedSubgroupScheme.pointsHom, U']⟩
    have hnorm : U'.IsNormal := by
      refine ⟨fun T => ?_⟩
      rw [hpts]
      refine Subgroup.Normal.map (hn.normal_points T) _ fun x => ⟨x ≫ ei.inv, by simp⟩
    exact hX.unipotentRadical_trivial U' hnorm hs hc hu

end IsoReductive

/-! ### Unipotent radicals and passage to a closed subgroup -/

section Ideals

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

attribute [local instance] finiteType_quotient

/-- For Hopf ideals `J ≤ S`, the bialgebra isomorphism `A ⧸ S ≃ (A ⧸ J) ⧸ (S ⧸ J)`. -/
noncomputable def quotMapBialgEquiv {J S : Ideal A} [J.IsHopfIdeal k] [S.IsHopfIdeal k]
    (hJS : J ≤ S) :
    haveI := isHopfIdeal_map_mk (k := k) J S
    (A ⧸ S) ≃ₐc[k] ((A ⧸ J) ⧸ S.map (Ideal.Quotient.mk J)) :=
  haveI := isHopfIdeal_map_mk (k := k) J S
  quotBialgEquivOfSurjective S
    ((Bialgebra.Quotient.mkBialgHom (R := k) (S.map (Ideal.Quotient.mk J))).comp
      (Bialgebra.Quotient.mkBialgHom (R := k) J))
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
    (fun a => Ideal.Quotient.eq_zero_iff_mem.trans (by
      change a ∈ Ideal.comap (Ideal.Quotient.mk J) (S.map (Ideal.Quotient.mk J)) ↔ a ∈ S
      rw [comap_map_mk_of_le hJS]))

lemma quotMapBialgEquiv_apply {J S : Ideal A} [J.IsHopfIdeal k] [S.IsHopfIdeal k]
    (hJS : J ≤ S) (a : A) :
    haveI := isHopfIdeal_map_mk (k := k) J S
    quotMapBialgEquiv (k := k) hJS (Ideal.Quotient.mk S a) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk J a) := rfl

lemma isReduced_quotient_map_mk {J S : Ideal A} [J.IsHopfIdeal k] [S.IsHopfIdeal k]
    (hJS : J ≤ S) [_root_.IsReduced (A ⧸ S)] :
    haveI := isHopfIdeal_map_mk (k := k) J S
    _root_.IsReduced ((A ⧸ J) ⧸ S.map (Ideal.Quotient.mk J)) := by
  have := isHopfIdeal_map_mk (k := k) J S
  exact isReduced_of_injective (quotMapBialgEquiv (k := k) hJS).symm.toAlgEquiv.toRingEquiv.toRingHom
    (quotMapBialgEquiv (k := k) hJS).symm.toAlgEquiv.injective

/-- **`R_u` of a subgroup does not depend on the ambient group.**  Let `J ≤ S` be Hopf ideals of
`A` with `A ⧸ S` reduced.  The ideal of `R_u(Spec (A ⧸ S))` in `A` is the preimage of the ideal of
`R_u(Spec ((A ⧸ J) ⧸ S))` in `A ⧸ J`. -/
theorem unipotentRadicalIdealOf_eq_comap {J S : Ideal A} [J.IsHopfIdeal k] [S.IsHopfIdeal k]
    (hJS : J ≤ S) [_root_.IsReduced (A ⧸ S)] :
    haveI := isHopfIdeal_map_mk (k := k) J S
    haveI := isReduced_quotient_map_mk (k := k) hJS
    unipotentRadicalIdealOf (k := k) S =
      Ideal.comap (Ideal.Quotient.mk J)
        (unipotentRadicalIdealOf (k := k) (S.map (Ideal.Quotient.mk J))) := by
  have := isHopfIdeal_map_mk (k := k) J S
  have := isReduced_quotient_map_mk (k := k) hJS
  set S' : Ideal (A ⧸ J) := S.map (Ideal.Quotient.mk J) with hS'
  set R := unipotentRadicalIdealOf (k := k) S with hR
  set R' := unipotentRadicalIdealOf (k := k) S' with hR'
  have hSR : S ≤ R := le_unipotentRadicalIdealOf S
  have hJR : J ≤ R := le_trans hJS hSR
  apply le_antisymm
  · -- `R ≤ comap R'`
    obtain ⟨hhopf, e, -⟩ := comap_mk_hopfIdeal_properties (k := k) J R'
    have := hhopf
    have _ : IsDomain ((A ⧸ J) ⧸ R') := isDomain_quotient_unipotentRadicalIdealOf S'
    have _ : IsDomain (A ⧸ Ideal.comap (Ideal.Quotient.mk J) R') := isDomain_of_bialgEquiv e
    have hSR' : S ≤ Ideal.comap (Ideal.Quotient.mk J) R' := fun a ha =>
      le_unipotentRadicalIdealOf S' (Ideal.mem_map_of_mem _ ha)
    refine unipotentRadicalIdealOf_le hSR' (isUnipotent_of_bialgEquiv e
      (isUnipotent_unipotentRadicalIdealOf S')) ?_
    intro h x hh hx
    have hhJ : KillsIdeal k A J h := fun a ha => hh a (hJS ha)
    have hxJ : KillsIdeal k A J x := fun a ha => hx a (by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact zero_mem _)
    obtain ⟨h₀, rfl⟩ := exists_kPointsPullHom_mk_eq J hhJ
    obtain ⟨x₀, rfl⟩ := exists_kPointsPullHom_mk_eq J hxJ
    have hh₀ : KillsIdeal k (A ⧸ J) S' h₀ := (killsIdeal_map_mk_iff_pull J S h₀).mpr hh
    have hx₀ : KillsIdeal k (A ⧸ J) R' x₀ := by
      intro r hr
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact hx a hr
    have h1 := killsIdeal_unipotentRadicalIdealOf_conj S' hh₀ hx₀
    rw [← map_inv, ← map_mul, ← map_mul]
    intro a ha
    exact h1 _ ha
  · -- `comap R' ≤ R`
    have := isHopfIdeal_map_mk (k := k) J R
    let e : (A ⧸ R) ≃ₐc[k] ((A ⧸ J) ⧸ R.map (Ideal.Quotient.mk J)) :=
      quotMapBialgEquiv (k := k) hJR
    have _ : IsDomain (A ⧸ R) := isDomain_quotient_unipotentRadicalIdealOf S
    have _ : IsDomain ((A ⧸ J) ⧸ R.map (Ideal.Quotient.mk J)) := isDomain_of_bialgEquiv e.symm
    have hle : R' ≤ R.map (Ideal.Quotient.mk J) := by
      refine unipotentRadicalIdealOf_le (Ideal.map_mono hSR)
        (isUnipotent_of_bialgEquiv e.symm (isUnipotent_unipotentRadicalIdealOf S)) ?_
      intro h x hh hx
      have hh' : KillsIdeal k A S (kPointsPullHom (k := k)
          (Bialgebra.Quotient.mkBialgHom (R := k) J) h) := (killsIdeal_map_mk_iff_pull J S h).mp hh
      have hx' : KillsIdeal k A R (kPointsPullHom (k := k)
          (Bialgebra.Quotient.mkBialgHom (R := k) J) x) := (killsIdeal_map_mk_iff_pull J R x).mp hx
      have := killsIdeal_unipotentRadicalIdealOf_conj S hh' hx'
      rw [← map_inv, ← map_mul, ← map_mul] at this
      exact (killsIdeal_map_mk_iff_pull J R _).mpr this
    intro a ha
    have h2 : a ∈ Ideal.comap (Ideal.Quotient.mk J) (R.map (Ideal.Quotient.mk J)) := hle ha
    rwa [comap_map_mk_of_le hJR] at h2

/-- Variant of `unipotentRadicalIdealOf_eq_comap` with the image ideal named. -/
theorem unipotentRadicalIdealOf_eq_comap' {J S : Ideal A} {S' : Ideal (A ⧸ J)} [J.IsHopfIdeal k]
    [S.IsHopfIdeal k] [S'.IsHopfIdeal k] (hJS : J ≤ S) [_root_.IsReduced (A ⧸ S)]
    (h : S.map (Ideal.Quotient.mk J) = S') :
    unipotentRadicalIdealOf (k := k) S =
      Ideal.comap (Ideal.Quotient.mk J) (unipotentRadicalIdealOf (k := k) S') := by
  subst h
  exact unipotentRadicalIdealOf_eq_comap hJS

end Ideals

/-! ### `R_u(P_c(G) ∩ K) = U_c(G) ∩ K` for `K = Spec (A ⧸ J)` reductive -/

section Dynamic

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

attribute [local instance] finiteType_quotient isHopfIdeal_comap_mk

/-- `P_G(c) ∩ K` is reduced when `K = Spec (A ⧸ J)` is reduced: the quotient of `A` by the
preimage of `P_{c'}(K)`. -/
lemma isReduced_quotient_comap_dynamicParabolicIdeal (J : Ideal A) [J.IsHopfIdeal k]
    [_root_.IsReduced (A ⧸ J)] (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough J c) :
    _root_.IsReduced (A ⧸ Ideal.comap (Ideal.Quotient.mk J)
      (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc))) := by
  have _ : _root_.IsReduced ((A ⧸ J) ⧸ dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc)) :=
    isReduced_dynamicParabolic _
  obtain ⟨_, e, -⟩ := comap_mk_hopfIdeal_properties (k := k) J
    (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc))
  exact isReduced_of_injective e.toAlgEquiv.toRingEquiv.toRingHom e.toAlgEquiv.injective

/-- **(B), ideal form.**  Let `J` be a Hopf ideal of `A` with `Spec (A ⧸ J)` reductive and `c` a
cocharacter of `G` factoring through `Spec (A ⧸ J)`, with restriction `c'`.  The ideal of
`R_u(P_{c'}(Spec (A ⧸ J)))` in `A` is the preimage of `U_{c'}(Spec (A ⧸ J))`. -/
theorem unipotentRadicalIdealOf_comap_dynamicParabolicIdeal (J : Ideal A) [J.IsHopfIdeal k]
    (hJ : IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c) :
    unipotentRadicalIdealOf (k := k) (Ideal.comap (Ideal.Quotient.mk J)
        (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc))) =
      Ideal.comap (Ideal.Quotient.mk J)
        (dynamicUnipotentIdeal k (A ⧸ J) (cocharRestrict J c hc)) := by
  have _ : _root_.IsReduced (A ⧸ J) := isReduced_of_isReductive hJ
  have _ := isReduced_quotient_comap_dynamicParabolicIdeal J c hc
  set c' := cocharRestrict J c hc with hc'
  set P' := dynamicParabolicIdeal k (A ⧸ J) c' with hP'
  have hJS : J ≤ Ideal.comap (Ideal.Quotient.mk J) P' := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact P'.zero_mem
  rw [unipotentRadicalIdealOf_eq_comap' hJS (Ideal.map_comap_of_surjective _
    Ideal.Quotient.mk_surjective P')]
  rw [unipotentRadicalIdealOf_dynamicParabolicIdeal hJ c']

lemma comap_map_mk_eq_sup (I J : Ideal A) :
    Ideal.comap (Ideal.Quotient.mk J) (I.map (Ideal.Quotient.mk J)) = I ⊔ J := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker]

/-- **(B) for `K = Spec (A ⧸ J)`, on points.**  If `Spec (A ⧸ J)` is reductive and `c` is a
cocharacter of `G` factoring through it, then `R_u(P_c(G)(k) ∩ K(k)) = U_c(G)(k) ∩ K(k)`.  Here
`P_c(K) = P_c(G) ∩ K` (`dynamicParabolic_inf_pointsSubgroup`), so `R_u(P_c(G)(k) ∩ K(k))` is the
unipotent radical of `P_c(K)`. -/
theorem dynamicUnipotent_inf_eq_unipotentRadicalOfPoints_ofHopfIdeal (J : Ideal A)
    [J.IsHopfIdeal k] (hJ : IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c) :
    dynamicUnipotent k A c ⊓ (ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k) =
      unipotentRadicalOfPoints (dynamicParabolic k A c ⊓
        (ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k)) := by
  have _ : _root_.IsReduced (A ⧸ J) := isReduced_of_isReductive hJ
  have _ := isReduced_quotient_comap_dynamicParabolicIdeal J c hc
  set S := Ideal.comap (Ideal.Quotient.mk J)
    (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hc)) with hS
  have hSsup : S = dynamicParabolicIdeal k A c ⊔ J := by
    rw [hS, ← map_mk_dynamicParabolicIdeal J c hc, comap_map_mk_eq_sup]
  have hUsup : Ideal.comap (Ideal.Quotient.mk J)
      (dynamicUnipotentIdeal k (A ⧸ J) (cocharRestrict J c hc)) =
        dynamicUnipotentIdeal k A c ⊔ J := by
    rw [← map_mk_dynamicUnipotentIdeal J c hc, comap_map_mk_eq_sup]
  have hH : (dynamicParabolic k A c ⊓
      (ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k)).comap
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom = killSubgroup (k := k) S := by
    ext g
    rw [Subgroup.mem_comap, mem_killSubgroup_iff, hSsup, killsIdeal_sup_iff, Subgroup.mem_inf,
      MulEquiv.coe_toMonoidHom, ← killsIdeal_parabolic_iff_mem]
    exact and_congr_right fun _ => mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J g
  have hV : vanishingIdeal k A ((dynamicParabolic k A c ⊓
      (ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k)).comap
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) = S := by
    rw [hH]
    exact vanishingIdeal_killSubgroup S
  have hRU : unipotentRadicalIdealOf (k := k) S = dynamicUnipotentIdeal k A c ⊔ J :=
    (unipotentRadicalIdealOf_comap_dynamicParabolicIdeal J hJ c hc).trans hUsup
  ext p
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective p
  rw [mem_unipotentRadicalOfPoints_iff, mem_unipotentRadicalOf_iff_of_eq _ S hV, hRU,
    killsIdeal_sup_iff, Subgroup.mem_inf, ← killsIdeal_unipotent_iff_mem]
  exact and_congr_right fun _ => mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J g

/-- **`P_c(K) = P_c(G) ∩ K`, on points.**  Let `K = Spec (A ⧸ J)` and let `c'` be the restriction
to `K` of a cocharacter `c` of `G` factoring through `K`.  A `k`-point `x` of `K` lies in `P_{c'}(K)`
iff its image in `G(k)` lies in `P_c(G)`.  Equivalently
`P_c(G)(k) ∩ K(k)` is the image of `P_{c'}(K)(k)` under the inclusion `K(k) → G(k)`
(`dynamicParabolic_inf_pointsSubgroup_iff`). -/
lemma mem_dynamicParabolic_iff_pull (J : Ideal A) [J.IsHopfIdeal k]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c)
    (x : WithConv ((A ⧸ J) →ₐ[k] k)) :
    Spec.mapMulEquiv (R := k) (S := A) (T := k)
        (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) x) ∈
        dynamicParabolic k A c ↔
      Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := k) x ∈
        dynamicParabolic k (A ⧸ J) (cocharRestrict J c hc) := by
  rw [← killsIdeal_parabolic_iff_mem, ← killsIdeal_parabolic_iff_mem,
    ← map_mk_dynamicParabolicIdeal J c hc, killsIdeal_map_mk_iff_pull]

/-- **`P_c(K) = P_c(G) ∩ K`.**  For `K = Spec (A ⧸ J)` and a cocharacter `c` of `G` factoring
through `K` with restriction `c'` to `K`, a point of `G(k)` lies in `P_c(G) ∩ K(k)` iff it is the
image of a point of `P_{c'}(K)`. -/
lemma dynamicParabolic_inf_pointsSubgroup_iff (J : Ideal A) [J.IsHopfIdeal k]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c)
    (g : WithConv (A →ₐ[k] k)) :
    Spec.mapMulEquiv (R := k) (S := A) (T := k) g ∈ dynamicParabolic k A c ⊓
        (ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k) ↔
      ∃ x : WithConv ((A ⧸ J) →ₐ[k] k),
        Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := k) x ∈
          dynamicParabolic k (A ⧸ J) (cocharRestrict J c hc) ∧
        kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) x = g := by
  rw [Subgroup.mem_inf]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq J
      ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J g).mp h2)
    exact ⟨x, (mem_dynamicParabolic_iff_pull J c hc x).mp h1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(mem_dynamicParabolic_iff_pull J c hc x).mpr hx,
      (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J _).mpr (killsIdeal_kPointsPullHom_mk J x)⟩

omit [Algebra.FiniteType k A] in
lemma killsIdeal_vanishingIdeal_iff (Γ : Subgroup (WithConv (A →ₐ[k] k))) (hcl : IsZariskiClosedPoints Γ)
    (x : WithConv (A →ₐ[k] k)) : KillsIdeal k A (vanishingIdeal k A Γ) x ↔ x ∈ Γ :=
  ⟨hcl x, fun hx a ha => (mem_vanishingIdeal_iff k A Γ a).mp ha x hx⟩

/-- **`R_u` of a Zariski closed subgroup of `G(k)` with a cocharacter `σ` for which `P_σ = Γ`.**
Let `Γ ≤ G(k)` be Zariski closed, with vanishing ideal `V`, and `σ` a cocharacter of `G` with
`σ(kˣ) ⊆ Γ` and `Γ ≤ P_σ(G)`, so that `σ` is a cocharacter of `Γ` with `P_σ(Γ) = Γ`.  If the Levi
subgroup `L_σ(Γ)` is reductive, then a point `x` lies in `R_u(Γ)` iff `x ∈ Γ ∩ U_σ(G)`. -/
theorem mem_unipotentRadicalOf_iff_of_isReductive_levi (Γ : Subgroup (WithConv (A →ₐ[k] k)))
    (hcl : IsZariskiClosedPoints Γ) (σ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hσ : CocharFactorsThrough (vanishingIdeal k A Γ) σ)
    (hP : ∀ g ∈ Γ, KillsIdeal k A (dynamicParabolicIdeal k A σ) g)
    (hL : IsReductive k ((Spec ↧(A ⧸ Ideal.comap (Ideal.Quotient.mk (vanishingIdeal k A Γ))
      (dynamicLeviIdeal k (A ⧸ vanishingIdeal k A Γ)
        (cocharRestrict (vanishingIdeal k A Γ) σ hσ)))).asOver (Spec ↧k)))
    (x : WithConv (A →ₐ[k] k)) :
    x ∈ unipotentRadicalOf Γ ↔ x ∈ Γ ∧ KillsIdeal k A (dynamicUnipotentIdeal k A σ) x := by
  set V := vanishingIdeal k A Γ with hV
  have _ : V.IsHopfIdeal k := isHopfIdeal_vanishingIdeal k A Γ
  set σB := cocharRestrict V σ hσ with hσB
  set LB := dynamicLeviIdeal k (A ⧸ V) σB with hLB
  have hPB : dynamicParabolicIdeal k (A ⧸ V) σB = ⊥ := by
    rw [hσB, ← map_mk_dynamicParabolicIdeal V σ hσ, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    intro a ha
    exact (mem_vanishingIdeal_iff k A Γ a).mpr fun y hy => hP y hy a ha
  have _ : _root_.IsReduced ((A ⧸ V) ⧸ LB) := isReduced_dynamicLevi σB
  obtain ⟨_, e, -⟩ := comap_mk_hopfIdeal_properties (k := k) V LB
  have _ : _root_.IsReduced (A ⧸ Ideal.comap (Ideal.Quotient.mk V) LB) :=
    isReduced_of_injective e.toAlgEquiv.toRingEquiv.toRingHom e.toAlgEquiv.injective
  have hLred : IsReductive k ((Spec ↧((A ⧸ V) ⧸ LB)).asOver (Spec ↧k)) :=
    isReductive_of_bialgEquiv e.symm hL
  have hR : unipotentRadicalIdeal k (A ⧸ V) = dynamicUnipotentIdeal k (A ⧸ V) σB :=
    unipotentRadicalIdeal_eq_dynamicUnipotentIdeal (k := k) (B := A ⧸ V) σB hPB hLred
  have hRU : unipotentRadicalIdealOf (k := k) V = dynamicUnipotentIdeal k A σ ⊔ V := by
    change Ideal.comap (Ideal.Quotient.mk V) (unipotentRadicalIdeal k (A ⧸ V)) = _
    rw [hR, hσB, ← map_mk_dynamicUnipotentIdeal V σ hσ, comap_map_mk_eq_sup]
  rw [mem_unipotentRadicalOf_iff_of_eq Γ V rfl x, hRU, CommutingCocharacters.killsIdeal_sup_iff,
    hV, killsIdeal_vanishingIdeal_iff Γ hcl, and_comm]

end Dynamic

/-! ### The intersection `P_c ∩ P_d` of two parabolic subgroups -/

section Intersection

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The group `P_c(k) ∩ P_d(k)`, as a subgroup of `G(k) = WithConv (A →ₐ[k] k)`. -/
noncomputable def parabolicInf (c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    Subgroup (WithConv (A →ₐ[k] k)) :=
  (dynamicParabolic k A c ⊓ dynamicParabolic k A d).comap
    (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom

lemma mem_parabolicInf_iff (c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (x : WithConv (A →ₐ[k] k)) :
    x ∈ parabolicInf c d ↔
      KillsIdeal k A (dynamicParabolicIdeal k A c) x ∧ KillsIdeal k A (dynamicParabolicIdeal k A d) x := by
  rw [parabolicInf, Subgroup.mem_comap, Subgroup.mem_inf, MulEquiv.coe_toMonoidHom,
    ← killsIdeal_parabolic_iff_mem, ← killsIdeal_parabolic_iff_mem]

lemma isZariskiClosedPoints_parabolicInf [Algebra.FiniteType k A]
    (c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    IsZariskiClosedPoints (parabolicInf c d) := by
  intro x hx
  rw [mem_parabolicInf_iff]
  have h : ∀ e : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), (∀ y ∈ parabolicInf c d,
      KillsIdeal k A (dynamicParabolicIdeal k A e) y) →
      KillsIdeal k A (dynamicParabolicIdeal k A e) x := fun e he a ha =>
    hx a ((mem_vanishingIdeal_iff k A _ a).mpr fun y hy => he y hy a ha)
  exact ⟨h c fun y hy => ((mem_parabolicInf_iff c d y).mp hy).1,
    h d fun y hy => ((mem_parabolicInf_iff c d y).mp hy).2⟩

open BMR in
/-- Commuting cocharacters `c, d` admit `σ` with `σ(t) = c(t) d(t)`, with `c, d` commuting as
cocharacters and `σ = c + d` in the sense of `IsComb`. -/
lemma exists_sigma_of_commute [Algebra.FiniteType k A]
    (c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s) :
    ∃ σ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      (∀ t : kˣ, cocharEval (k := k) σ t = cocharEval (k := k) c t * cocharEval (k := k) d t) ∧
      CocharsCommute (R := k) c d ∧ IsComb k c d σ 1 := by
  obtain ⟨T, hT, c', d', hc, hd⟩ := exists_commutative_subgroup_of_cocharEval_commute c d hcd
  subst hc hd
  have hσ : ∀ t : kˣ, cocharEval (k := k) (T.cocharacter k (1 • c' + d')) t =
      cocharEval (k := k) (T.cocharacter k c') t * cocharEval (k := k) (T.cocharacter k d') t := by
    intro t
    have h := isComb_cocharacter T c' d' 1 k t
    rwa [cEval_eq_cocharEval, cEval_eq_cocharEval, cEval_eq_cocharEval, pow_one] at h
  exact ⟨_, hσ, cocharsCommute_cocharacter T c' d', isComb_one_of_cocharEval _ _ _ hσ⟩

open BMR in
/-- `L_σ ∩ (P_c ∩ P_d) = L_c ∩ L_d` on `k`-points, for commuting `c, d` and `σ(t) = c(t) d(t)`. -/
lemma mem_parabolicInf_and_killsIdeal_levi_iff [Algebra.FiniteType k A]
    (c d σ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s)
    (hσ : ∀ t : kˣ, cocharEval (k := k) σ t = cocharEval (k := k) c t * cocharEval (k := k) d t)
    (hcomm : CocharsCommute (R := k) c d) (x : WithConv (A →ₐ[k] k)) :
    (x ∈ parabolicInf c d ∧ KillsIdeal k A (dynamicLeviIdeal k A σ) x) ↔
      (KillsIdeal k A (dynamicLeviIdeal k A c) x ∧ KillsIdeal k A (dynamicLeviIdeal k A d) x) := by
  have back : ∀ y : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicLeviIdeal k A c) y → KillsIdeal k A (dynamicLeviIdeal k A d) y →
      KillsIdeal k A (dynamicLeviIdeal k A σ) y := by
    intro y hc hd
    have hc' := (killsIdeal_dynamicLeviIdeal_iff_commute c y).mp hc
    have hd' := (killsIdeal_dynamicLeviIdeal_iff_commute d y).mp hd
    refine (killsIdeal_dynamicLeviIdeal_iff_commute σ y).mpr fun lam => ?_
    rw [hσ lam, mul_assoc, hd' lam, ← mul_assoc, hc' lam, mul_assoc]
  constructor
  · rintro ⟨hΓ, hσL⟩
    obtain ⟨hΓc, hΓd⟩ := (mem_parabolicInf_iff c d x).mp hΓ
    obtain ⟨l, a, b, v, ⟨hlc, hld⟩, ⟨hac, had⟩, ⟨hbc, hbd⟩, ⟨hvc, hvd⟩, hx⟩ :=
      exists_decomp_of_commute c d hcd hΓc hΓd
    have hlσ := back l hlc hld
    have hw : KillsIdeal k A (dynamicUnipotentIdeal k A σ) (a * b * v) := by
      have := (mem_dynamicUnipotent_inf_iff hcomm hσ
        (Spec.mapMulEquiv (R := k) (S := A) (T := k) (a * b * v))).mpr
        ⟨Spec.mapMulEquiv a, ⟨(killsIdeal_levi_iff_mem c a).mp hac,
          (killsIdeal_unipotent_iff_mem d a).mp had⟩, Spec.mapMulEquiv b,
          ⟨(killsIdeal_unipotent_iff_mem c b).mp hbc, (killsIdeal_levi_iff_mem d b).mp hbd⟩,
          Spec.mapMulEquiv v, ⟨(killsIdeal_unipotent_iff_mem c v).mp hvc,
            (killsIdeal_unipotent_iff_mem d v).mp hvd⟩, by rw [map_mul, map_mul]⟩
      exact (killsIdeal_unipotent_iff_mem σ _).mpr (Subgroup.mem_inf.mp this).1
    have hwL : KillsIdeal k A (dynamicLeviIdeal k A σ) (a * b * v) := by
      have h1 : a * b * v = l⁻¹ * x := by rw [hx]; group
      rw [h1, killsIdeal_levi_iff_mem, map_mul, map_inv]
      exact mul_mem (inv_mem ((killsIdeal_levi_iff_mem σ l).mp hlσ))
        ((killsIdeal_levi_iff_mem σ x).mp hσL)
    have h1 := killsIdeal_levi_of_unipotent_inf σ hwL hw
    have hxl : x = l := by
      have h2 : x = l * (a * b * v) := by rw [hx]; group
      rw [h2, h1, mul_one]
    rw [hxl]
    exact ⟨hlc, hld⟩
  · rintro ⟨hc, hd⟩
    refine ⟨(mem_parabolicInf_iff c d x).mpr ⟨?_, ?_⟩, back x hc hd⟩
    · exact killsIdeal_mono (dynamicParabolicIdeal_le_dynamicLeviIdeal k A c) x hc
    · exact killsIdeal_mono (dynamicParabolicIdeal_le_dynamicLeviIdeal k A d) x hd

attribute [local instance] finiteType_quotient isHopfIdeal_comap_mk in
open BMR in
/-- **`L_σ(P_c ∩ P_d)` is reductive.**  For `G` reductive, `c, d` commuting cocharacters with images
in `P_c ∩ P_d` and `σ = c + d`, the Levi subgroup of `P_c ∩ P_d` with respect to `σ` is reductive.
Its group of points is `L_c ∩ L_d`, which is `L_{c|L_d}(L_d)`, reductive by (N) applied twice. -/
theorem isReductive_levi_parabolicInf (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (c d σ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s)
    (hσ : ∀ t : kˣ, cocharEval (k := k) σ t = cocharEval (k := k) c t * cocharEval (k := k) d t)
    (hcomm : CocharsCommute (R := k) c d)
    (hσV : CocharFactorsThrough (vanishingIdeal k A (parabolicInf c d)) σ) :
    IsReductive k ((Spec ↧(A ⧸ Ideal.comap (Ideal.Quotient.mk (vanishingIdeal k A (parabolicInf c d)))
      (dynamicLeviIdeal k (A ⧸ vanishingIdeal k A (parabolicInf c d))
        (cocharRestrict (vanishingIdeal k A (parabolicInf c d)) σ hσV)))).asOver (Spec ↧k)) := by
  have _ := finiteType_of_isReductive hred
  set Γ := parabolicInf c d with hΓ
  set V := vanishingIdeal k A Γ with hV
  have _ : V.IsHopfIdeal k := isHopfIdeal_vanishingIdeal k A Γ
  have hcl : IsZariskiClosedPoints Γ := isZariskiClosedPoints_parabolicInf c d
  -- the target ideal `W` and its reductive comparison ideal `W1`
  set σB := cocharRestrict V σ hσV with hσB
  set W := Ideal.comap (Ideal.Quotient.mk V) (dynamicLeviIdeal k (A ⧸ V) σB) with hW
  have _ : _root_.IsReduced ((A ⧸ V) ⧸ dynamicLeviIdeal k (A ⧸ V) σB) := isReduced_dynamicLevi σB
  obtain ⟨_, eW, -⟩ := comap_mk_hopfIdeal_properties (k := k) V (dynamicLeviIdeal k (A ⧸ V) σB)
  have _ : _root_.IsReduced (A ⧸ W) :=
    isReduced_of_injective eW.toAlgEquiv.toRingEquiv.toRingHom eW.toAlgEquiv.injective
  -- `L_d` is reductive, and so is `L_{c|L_d}(L_d)`
  set Ld := dynamicLeviIdeal k A d with hLd
  have hA' : IsReductive k ((Spec ↧(A ⧸ Ld)).asOver (Spec ↧k)) :=
    isReductive_dynamicLevi_of_isReductive hred d
  have _ : _root_.IsReduced (A ⧸ Ld) := isReduced_of_isReductive hA'
  have hcL : CocharFactorsThrough Ld c :=
    (cocharFactorsThrough_iff_forall_cocharEval Ld c).mpr (killsIdeal_levi_cocharEval_of_commute c d hcd)
  set c' := cocharRestrict Ld c hcL with hc'
  have hA'' : IsReductive k ((Spec ↧((A ⧸ Ld) ⧸ dynamicLeviIdeal k (A ⧸ Ld) c')).asOver (Spec ↧k)) :=
    isReductive_dynamicLevi_of_isReductive hA' c'
  set W1 := Ideal.comap (Ideal.Quotient.mk Ld) (dynamicLeviIdeal k (A ⧸ Ld) c') with hW1
  have _ : _root_.IsReduced ((A ⧸ Ld) ⧸ dynamicLeviIdeal k (A ⧸ Ld) c') := isReduced_dynamicLevi c'
  obtain ⟨_, e1, -⟩ := comap_mk_hopfIdeal_properties (k := k) Ld (dynamicLeviIdeal k (A ⧸ Ld) c')
  have _ : _root_.IsReduced (A ⧸ W1) :=
    isReduced_of_injective e1.toAlgEquiv.toRingEquiv.toRingHom e1.toAlgEquiv.injective
  have hred1 : IsReductive k ((Spec ↧(A ⧸ W1)).asOver (Spec ↧k)) := isReductive_of_bialgEquiv e1 hA''
  -- `W = W1`, by comparing `k`-points
  have hWsup : W = dynamicLeviIdeal k A σ ⊔ V := by
    rw [hW, hσB, ← map_mk_dynamicLeviIdeal V σ hσV, comap_map_mk_eq_sup]
  have hW1sup : W1 = dynamicLeviIdeal k A c ⊔ Ld := by
    rw [hW1, hc', ← map_mk_dynamicLeviIdeal Ld c hcL, comap_map_mk_eq_sup]
  have hk : killSubgroup (k := k) W = killSubgroup (k := k) W1 := by
    ext x
    rw [mem_killSubgroup_iff, mem_killSubgroup_iff, hWsup, hW1sup,
      CommutingCocharacters.killsIdeal_sup_iff, CommutingCocharacters.killsIdeal_sup_iff, hV,
      killsIdeal_vanishingIdeal_iff Γ hcl, and_comm]
    exact mem_parabolicInf_and_killsIdeal_levi_iff c d σ hcd hσ hcomm x
  have hWW1 : W = W1 := by
    rw [← vanishingIdeal_killSubgroup (k := k) W, hk, vanishingIdeal_killSubgroup]
  let e : (A ⧸ W) ≃ₐc[k] (A ⧸ W1) :=
    quotBialgEquivOfSurjective W (Bialgebra.Quotient.mkBialgHom (R := k) W1)
      Ideal.Quotient.mk_surjective (fun a => by rw [hWW1]; exact Ideal.Quotient.eq_zero_iff_mem)
  exact isReductive_of_bialgEquiv e hred1

open BMR in
/-- **`R_u(P_c ∩ P_d)` for commuting cocharacters.**  Let `G` be reductive and `c, d` cocharacters
whose images commute.  A point `g ∈ G(k)` lies in `R_u(P_c(k) ∩ P_d(k))` iff
`g = a b v` with `a ∈ L_c ∩ U_d`, `b ∈ U_c ∩ L_d`, `v ∈ U_c ∩ U_d`. -/
theorem mem_unipotentRadicalOfPoints_parabolic_inf_iff_of_commute
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s)
    (g : Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k)) :
    g ∈ unipotentRadicalOfPoints (dynamicParabolic k A c ⊓ dynamicParabolic k A d) ↔
      ∃ a ∈ dynamicLevi k A c ⊓ dynamicUnipotent k A d,
      ∃ b ∈ dynamicUnipotent k A c ⊓ dynamicLevi k A d,
      ∃ v ∈ dynamicUnipotent k A c ⊓ dynamicUnipotent k A d, g = a * b * v := by
  have _ := finiteType_of_isReductive hred
  obtain ⟨σ, hσ, hcomm, hn⟩ := exists_sigma_of_commute c d hcd
  have hcl := isZariskiClosedPoints_parabolicInf c d
  have hmemΓ : ∀ y : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicLeviIdeal k A c) y →
      KillsIdeal k A (dynamicLeviIdeal k A d) y → y ∈ parabolicInf c d := fun y h1 h2 =>
    (mem_parabolicInf_iff c d y).mpr
      ⟨killsIdeal_mono (dynamicParabolicIdeal_le_dynamicLeviIdeal k A c) y h1,
        killsIdeal_mono (dynamicParabolicIdeal_le_dynamicLeviIdeal k A d) y h2⟩
  have hcLc : ∀ t : kˣ, KillsIdeal k A (dynamicLeviIdeal k A c) (cocharEval (k := k) c t) := fun t =>
    (killsIdeal_dynamicLeviIdeal_iff_commute c _).mpr fun lam => by
      rw [← cocharEval_mul, ← cocharEval_mul, mul_comm]
  have hdLd : ∀ t : kˣ, KillsIdeal k A (dynamicLeviIdeal k A d) (cocharEval (k := k) d t) := fun t =>
    (killsIdeal_dynamicLeviIdeal_iff_commute d _).mpr fun lam => by
      rw [← cocharEval_mul, ← cocharEval_mul, mul_comm]
  have hcLd := killsIdeal_levi_cocharEval_of_commute c d hcd
  have hdLc := killsIdeal_levi_cocharEval_of_commute d c fun s t => (hcd t s).symm
  have hσV : CocharFactorsThrough (vanishingIdeal k A (parabolicInf c d)) σ := by
    refine (cocharFactorsThrough_iff_forall_cocharEval _ σ).mpr fun t => ?_
    rw [killsIdeal_vanishingIdeal_iff _ hcl, hσ t]
    exact mul_mem (hmemΓ _ (hcLc t) (hcLd t)) (hmemΓ _ (hdLc t) (hdLd t))
  have hP : ∀ y ∈ parabolicInf c d, KillsIdeal k A (dynamicParabolicIdeal k A σ) y := fun y hy =>
    (killsIdeal_parabolic_sigma hcomm hn ((mem_parabolicInf_iff c d y).mp hy).1
      ((mem_parabolicInf_iff c d y).mp hy).2).1
  have hL := isReductive_levi_parabolicInf hred c d σ hcd hσ hcomm hσV
  obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective g
  rw [mem_unipotentRadicalOfPoints_iff]
  have hcomap : (dynamicParabolic k A c ⊓ dynamicParabolic k A d).comap
      (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom = parabolicInf c d := rfl
  rw [hcomap, mem_unipotentRadicalOf_iff_of_isReductive_levi _ hcl σ hσV hP hL x,
    ← mem_dynamicUnipotent_inf_iff hcomm hσ, Subgroup.mem_inf, ← killsIdeal_unipotent_iff_mem,
    and_comm]
  rfl

open BMR in
/-- If the R-Levi subgroups `L_c` and `L_d` both contain a maximal split torus `T` of `G`, then the
images of `c` and `d` commute. -/
lemma cocharEval_commute_of_isMaximalSplitTorus [Algebra.FiniteType k A]
    (c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (T : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) (hT : T.IsMaximalSplitTorus k)
    (hc : T ≤ dynamicLeviScheme k A c) (hd : T ≤ dynamicLeviScheme k A d) (s t : kˣ) :
    cocharEval (k := k) c s * cocharEval (k := k) d t =
      cocharEval (k := k) d t * cocharEval (k := k) c s := by
  obtain ⟨I, hIh, hI, hTI, hIT⟩ := exists_isMaxTorusIdeal_of_isMaximalSplitTorus T hT
  have hcI : dynamicLeviIdeal k A c ≤ I :=
    (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I (dynamicLeviIdeal k A c)).mp
      (hIT.trans hc)
  have hdI : dynamicLeviIdeal k A d ≤ I :=
    (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I (dynamicLeviIdeal k A d)).mp
      (hIT.trans hd)
  exact cocharEval_commute_of_levi_le hI c d hcI hdI s t

open BMR in
/-- **The last clause of Lemma 6.2(iii) of Bate–Martin–Röhrle, with `R_u(P_c ∩ P_d)`.**
Let `G` be reductive, `c, d ∈ Y(G)` and `T` a maximal split torus of `G` contained in `L_c` and
`L_d`.  Then `P_c ∩ P_d` is the set of products `l a b v`, with `l ∈ L_c ∩ L_d`, `a ∈ L_c ∩ U_d`,
`b ∈ U_c ∩ L_d`, `v ∈ U_c ∩ U_d` (equation (6.3)), and `R_u(P_c ∩ P_d)` is the set of products
`a b v`. -/
theorem lemma62iii_unipotentRadical (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (T : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) (hT : T.IsMaximalSplitTorus k)
    (hc : T ≤ dynamicLeviScheme k A c) (hd : T ≤ dynamicLeviScheme k A d) :
    (∀ g : Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k),
      g ∈ dynamicParabolic k A c ⊓ dynamicParabolic k A d ↔
        ∃ l ∈ dynamicLevi k A c ⊓ dynamicLevi k A d,
        ∃ a ∈ dynamicLevi k A c ⊓ dynamicUnipotent k A d,
        ∃ b ∈ dynamicUnipotent k A c ⊓ dynamicLevi k A d,
        ∃ v ∈ dynamicUnipotent k A c ⊓ dynamicUnipotent k A d, g = l * a * b * v) ∧
    (∀ g : Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k),
      g ∈ unipotentRadicalOfPoints (dynamicParabolic k A c ⊓ dynamicParabolic k A d) ↔
        ∃ a ∈ dynamicLevi k A c ⊓ dynamicUnipotent k A d,
        ∃ b ∈ dynamicUnipotent k A c ⊓ dynamicLevi k A d,
        ∃ v ∈ dynamicUnipotent k A c ⊓ dynamicUnipotent k A d, g = a * b * v) := by
  have _ := finiteType_of_isReductive hred
  refine ⟨fun g => ⟨fun hg => lemma62iii c d T hT hc hd g hg, ?_⟩, fun g =>
    mem_unipotentRadicalOfPoints_parabolic_inf_iff_of_commute hred c d
      (cocharEval_commute_of_isMaximalSplitTorus c d T hT hc hd) g⟩
  rintro ⟨l, hl, a, ha, b, hb, v, hv, rfl⟩
  exact mul_mem_parabolic_inf_parabolic hl ha hb hv

end Intersection

/-! ### Closed subgroup schemes -/

section Subgroup

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- Closed subgroup schemes `H ≤ H' ≤ H` of `G` are isomorphic as group schemes. -/
noncomputable def ClosedSubgroupScheme.isoOfLeOfLe {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {H H' : ClosedSubgroupScheme G} (h : H ≤ H') (h' : H' ≤ H) : H.carrier ≅ H'.carrier where
  hom := ClosedSubgroupScheme.factor h
  inv := ClosedSubgroupScheme.factor h'
  hom_inv_id := by
    have : Mono H.incl.left := inferInstance
    ext1; apply (cancel_mono H.incl.left).mp
    simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
    have h1 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h')
    have h2 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h)
    rw [Over.comp_left] at h1 h2
    rw [h1, h2]
  inv_hom_id := by
    have : Mono H'.incl.left := inferInstance
    ext1; apply (cancel_mono H'.incl.left).mp
    simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
    have h1 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h)
    have h2 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h')
    rw [Over.comp_left] at h1 h2
    rw [h1, h2]

instance {S : Scheme.{u}} {G : Over S} [GrpObj G] {H H' : ClosedSubgroupScheme G} (h : H ≤ H')
    (h' : H' ≤ H) : IsMonHom (ClosedSubgroupScheme.isoOfLeOfLe h h').hom :=
  inferInstanceAs (IsMonHom (ClosedSubgroupScheme.factor h))

instance {S : Scheme.{u}} {G : Over S} [GrpObj G] {H H' : ClosedSubgroupScheme G} (h : H ≤ H')
    (h' : H' ≤ H) : IsMonHom (ClosedSubgroupScheme.isoOfLeOfLe h h').inv :=
  inferInstanceAs (IsMonHom (ClosedSubgroupScheme.factor h'))

/-- If `K` is a reductive closed subgroup scheme of `G` and `K` is mutually contained with
`Spec (A ⧸ I)`, then `Spec (A ⧸ I)` is reductive. -/
theorem isReductive_quotient_of_le_of_le (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)))
    (hK : K.IsReductive k) (I : Ideal A) [I.IsHopfIdeal k]
    (h1 : K ≤ ClosedSubgroupScheme.ofHopfIdeal k A I)
    (h2 : ClosedSubgroupScheme.ofHopfIdeal k A I ≤ K) :
    IsReductive k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) :=
  isReductive_of_iso (ClosedSubgroupScheme.isoOfLeOfLe h1 h2) (X := K.carrier)
    (Y := (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier) hK

/-- A cocharacter of `K ≤ Spec (A ⧸ I)` factors through `Spec (A ⧸ I)`. -/
lemma cocharFactorsThrough_of_le (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)))
    (I : Ideal A) [I.IsHopfIdeal k] (h1 : K ≤ ClosedSubgroupScheme.ofHopfIdeal k A I)
    (c : Cocharacter k K.carrier) : CocharFactorsThrough I (K.cocharacter k c) := by
  rw [cocharFactorsThrough_iff_forall_cocharEval]
  intro lam
  exact (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mp
    (ClosedSubgroupScheme.pointsSubgroup_mono h1 _ (mapMulEquiv_cocharEval_mem K c lam))

/-- **(B) Theorem.**  Let `G = Spec A` be an affine algebraic group (not necessarily reductive),
`K ≤ G` a reductive closed subgroup scheme and `c ∈ Y(K)`, viewed as a cocharacter of `G`.
Then `R_u(P_c(G)(k) ∩ K(k)) = U_c(G)(k) ∩ K(k)`.

Here `P_c(G)(k) ∩ K(k)` is the group of `k`-points of `P_c(K)`: a `k`-point of `G` lies in it iff it
is the image of a `k`-point of `P_c(K) = P_{c'}(Spec (A ⧸ J))`, where `K ≈ Spec (A ⧸ J)` and `c'`
is the restriction of `c` (`dynamicParabolic_inf_pointsSubgroup_iff`, which uses
`map_mk_dynamicParabolicIdeal`).  So the left-hand side is `U_c(K)(k)`, and the theorem says
`R_u(P_c(K)) = U_c(K)`. -/
theorem dynamicUnipotent_inf_pointsSubgroup_eq_unipotentRadicalOfPoints
    (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) (hK : K.IsReductive k)
    (c : Cocharacter k K.carrier) :
    dynamicUnipotent k A (K.cocharacter k c) ⊓ K.pointsSubgroup (baseSpec k) =
      unipotentRadicalOfPoints (dynamicParabolic k A (K.cocharacter k c) ⊓
        K.pointsSubgroup (baseSpec k)) := by
  obtain ⟨I, hI, h1, h2⟩ := ClosedSubgroupScheme.exists_ofHopfIdeal_equiv K
  have hpts : K.pointsSubgroup (baseSpec k) =
      (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) :=
    le_antisymm (ClosedSubgroupScheme.pointsSubgroup_mono h1 _)
      (ClosedSubgroupScheme.pointsSubgroup_mono h2 _)
  rw [hpts]
  exact dynamicUnipotent_inf_eq_unipotentRadicalOfPoints_ofHopfIdeal I
    (isReductive_quotient_of_le_of_le K hK I h1 h2) _ (cocharFactorsThrough_of_le K I h1 c)

omit [Algebra.FiniteType k A] in
/-- **Lemma 2.6(ii) of Attenborough–Bate–Gruchot–Litterick–Röhrle**, with the unipotent radical
of `P_c(K)`.  Let `G` and `K ≤ G` be reductive (not necessarily connected) over an algebraically
closed field.  A subgroup `H ≤ G(k)` is relatively `G`-completely reducible with respect to `K` iff
for every `c ∈ Y(K)` with `H ≤ P_c(G)` there is `u ∈ R_u(P_c(K))` with `H ≤ L_{u·c}(G)`.
Here `P_c(K)(k) = P_c(G)(k) ∩ K(k)`, and `R_u(P_c(K)) = U_c(G) ∩ K` by
`dynamicUnipotent_inf_pointsSubgroup_eq_unipotentRadicalOfPoints`. -/
theorem isRelativelyGCompletelyReducible_iff_exists_mem_unipotentRadical
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))) (hK : K.IsReductive k)
    (H : Subgroup (Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k))) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ c : Cocharacter k K.carrier, H ≤ dynamicParabolic k A (K.cocharacter k c) →
        ∃ u ∈ unipotentRadicalOfPoints (dynamicParabolic k A (K.cocharacter k c) ⊓
            K.pointsSubgroup (baseSpec k)),
          H ≤ dynamicLevi k A (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ u)
            (K.cocharacter k c)) := by
  have := finiteType_of_isReductive hred
  rw [isRelativelyGCompletelyReducible_iff_unipotentConjCondition_of_isReductive hred K H]
  constructor
  · intro h c hc
    obtain ⟨u, hu, hH⟩ := h _ ⟨c, rfl⟩ hc
    exact ⟨u, by rwa [← dynamicUnipotent_inf_pointsSubgroup_eq_unipotentRadicalOfPoints K hK c],
      hH⟩
  · rintro h _ ⟨c, rfl⟩ hc
    obtain ⟨u, hu, hH⟩ := h c hc
    exact ⟨u, by rwa [dynamicUnipotent_inf_pointsSubgroup_eq_unipotentRadicalOfPoints K hK c],
      hH⟩

end Subgroup

end GroupScheme
end AlgebraicGeometry
