import CompleteReducibility.CitedSubgroupStructure
import CompleteReducibility.BialgEquivTransportCR
import AlgGroups.Structure.LeviComponentType
import AlgGroups.Structure.RootSubgroups.G2Calculus
import AlgGroups.Structure.SimpleFactors.Generation
import AlgGroups.Structure.ReductiveDecomposition

/-!
# The simple factor `H_C` is connected reductive of type `simpleFactorType b C`

For a connected reductive group `G = Spec A` with maximal torus `T`, a base `b` of `Φ(G, T)` and a
component `C` of `Φ(G, T)`, the simple factor `H_C = ⟨U_α : α ∈ C⟩` (`simpleFactorIdeal`) is
connected reductive of Dynkin type `simpleFactorType b C` (`isConnectedReductiveOfType_simpleFactor`).

Proof. `exists_levi_derived_simpleFactorType` (with `f = id`) gives a cocharacter `c` of `T`
vanishing exactly on the simple roots of `C`, with Levi `L = L_G(c)`, such that `[L, L]` is
connected reductive of type `t = simpleFactorType b C`. We show that `[L, L]`, viewed in `G`
(the ideal `K = comap (A → A ⧸ J_L) (derivedIdeal (A ⧸ J_L))`), is `H_C`:

* `H_C(k) ⊆ [L, L](k)`: every `α ∈ C` has `⟨α, c⟩ = 0` (its support lies in `C`, which is the
  range of `ε` by counting), so `x_α(a) = [t, x_α(u)]` with `t ∈ T(k) ⊆ L(k)`, `x_α(u) ∈ L(k)`.
* `[L, L](k) ⊆ H_C(k)`: inside `B = [L, L]`, the preimage `N` of `H_C` is a nontrivial connected
  normal subgroup, so it contains some `U_β(B)` (`exists_rootPt_mem_of_isNormal`), hence the simple
  factor of `B` through `β` (`simpleFactorPoints_le_of_rootPt_mem`). Since `B` has irreducible
  root system (its type `t` is indecomposable), that factor is `⟨U_δ : δ ∈ Φ(B)⟩ = [B, B] = B`.

Then `A ⧸ H_C = A ⧸ K ≃ B` (`quotComapBialgEquiv`), and the type transfers along the bialgebra
isomorphism (`isConnectedReductiveOfType_iff_of_bialgEquiv`).
-/

open CategoryTheory AlgebraicGeometry WithConv RootPairing
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section Generic

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- Transport of `IsConnectedReductiveOfType` along an equality of Hopf ideals. -/
lemma isConnectedReductiveOfType_of_ideal_eq {J K : Ideal A} [J.IsHopfIdeal k] [K.IsHopfIdeal k]
    [Algebra.FiniteType k (A ⧸ J)] [Algebra.FiniteType k (A ⧸ K)] {t : SimpleDynkinType}
    (h : J = K) (hK : IsConnectedReductiveOfType k (A ⧸ K) t) :
    IsConnectedReductiveOfType k (A ⧸ J) t := by
  subst h
  exact hK

end Generic

section Reductive

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

/-- A reductive group whose type (at some base) is an indecomposable Cartan matrix has a single
root component. -/
theorem rootCompOf_eq_of_isOfDynkinType {t : SimpleDynkinType} (ht : t.IsCanonical)
    (hty : IsOfDynkinType I hred hT t) {β δ : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus)
    (hδ : δ ∈ rootSet I hT.isTorus) : rootCompOf I hred hT hδ = rootCompOf I hred hT hβ := by
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  obtain ⟨b, e, he⟩ := hty
  have hrel : ∀ j j' : b.support, cartanRel b j j' := by
    intro j j'
    have hlift : ∀ s u : Fin t.rank,
        Relation.ReflTransGen (fun i j => t.cartanMatrix i j ≠ 0) s u →
        Relation.ReflTransGen (fun u v : b.support => b.cartanMatrix u v ≠ 0) (e s) (e u) := by
      intro s u h
      induction h with
      | refl => exact .refl
      | @tail s' u' _ hsu ih =>
        refine ih.tail ?_
        have := congrFun (congrFun he s') u'
        rw [Matrix.submatrix_apply] at this
        rw [this]; exact hsu
    have h2 := hlift _ _ ((Matrix.isIndecomposable_iff_reflTransGen t.cartanMatrix).mp
      (SimpleDynkinType.isIndecomposable_cartanMatrix ht) (e.symm j) (e.symm j'))
    simp only [Equiv.apply_symm_apply] at h2
    exact h2
  have hcomp : ∀ C C' : Component b, C = C' := by
    intro C C'
    induction C using Quotient.inductionOn with
    | h j =>
    induction C' using Quotient.inductionOn with
    | h j' => exact Quotient.sound (hrel j j')
  exact (rootComp_eq_iff_compOfRoot_eq b).mpr (hcomp _ _)

set_option hygiene false in
local notation "JL" => dynamicLeviIdeal k A c
set_option hygiene false in
local notation "D" => derivedIdeal k (A ⧸ dynamicLeviIdeal k A c)
set_option hygiene false in
local notation "sF" => simpleFactorIdeal I hred hT C

/-- **R8.** The simple factor `H_C` of a connected reductive group is connected reductive of type
`simpleFactorType b C`. -/
theorem isConnectedReductiveOfType_simpleFactor (b : (reductiveRootDatum I hred hT).Base)
    (C : GroupRootComponent I hred hT)
    [Algebra.FiniteType k (A ⧸ simpleFactorIdeal I hred hT C)] :
    IsConnectedReductiveOfType k (A ⧸ simpleFactorIdeal I hred hT C)
      (simpleFactorType I hred hT b C) := by
  classical
  have hfin : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  have htcan : (simpleFactorType I hred hT b C).IsCanonical := by
    obtain ⟨i, rfl⟩ := rootComp_surjective C
    exact compDynkinType_isCanonical b _
  obtain ⟨ε, hε, hεC, -, c, hc, -, hroot, hFT, hdomB, hredB, I', hI'H, hI'D, hT', hty, -⟩ :=
    exists_levi_derived_simpleFactorType I hred hT b C (simpleFactorType I hred hT b C)
      (f := id) Function.injective_id (by rfl)
  -- `range ε` is the set of simple roots in `C`
  have hεsurj : ∀ j : b.support,
      rootComp (reductiveRootDatum I hred hT) (j : rootSet I hT.isTorus) = C → j ∈ Set.range ε := by
    obtain ⟨i, rfl⟩ := rootComp_surjective C
    let S := {j : b.support // rootComp (reductiveRootDatum I hred hT) (j : rootSet I hT.isTorus) =
      rootComp (reductiveRootDatum I hred hT) i}
    have hS : ∀ j : b.support, rootComp (reductiveRootDatum I hred hT) (j : rootSet I hT.isTorus) =
        rootComp (reductiveRootDatum I hred hT) i ↔
        Quotient.mk (cartanSetoid b) j = compOfRoot b i := by
      intro j
      rw [rootComp_eq_iff_compOfRoot_eq b, compOfRoot_of_mem_support]
    let ε' : Fin (simpleFactorType I hred hT b (rootComp _ i)).rank → S := fun s => ⟨ε s, hεC s⟩
    have hε' : Function.Injective ε' := fun s u h => hε (congrArg Subtype.val h)
    let g : S → Fin (simpleFactorType I hred hT b (rootComp _ i)).rank := fun j =>
      (compEquiv b (compOfRoot b i)).symm ⟨j.1, (hS j.1).mp j.2⟩
    have hg : Function.Injective g := fun j j' h => by
      have := congrArg Subtype.val ((compEquiv b (compOfRoot b i)).symm.injective h)
      exact Subtype.ext this
    have hsurj : Function.Surjective (ε' ∘ g) :=
      Finite.surjective_of_injective (hε'.comp hg)
    intro j hj
    obtain ⟨j', hj'⟩ := hsurj ⟨j, hj⟩
    exact ⟨g j', congrArg Subtype.val hj'⟩
  -- every root of `C` vanishes on `c`
  have hαc : ∀ {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus),
      rootCompOf I hred hT hα = C → cocharLatticeOf I c hc α = 0 := by
    intro α hα hαC
    refine (hroot ⟨α, hα⟩).mpr fun j hj => ?_
    by_contra hne
    apply hj
    refine hεsurj j ?_
    rw [← hαC]
    show rootComp _ _ = rootComp _ _
    rw [rootComp_eq_iff_compOfRoot_eq b, compOfRoot_of_mem_support]
    exact compOfRoot_eq_of_rootCoeff_ne_zero b hne
  -- notation
  obtain ⟨hdomL, hredL⟩ := isReductive_dynamicLevi hred c
  have : Algebra.FiniteType k (A ⧸ JL) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  let pL := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) JL)
  let pD := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) D)
  have pL_apply : ∀ (y : WithConv ((A ⧸ JL) →ₐ[k] k)) (a : A),
      (pL y).ofConv a = y.ofConv (Ideal.Quotient.mk JL a) := fun _ _ => rfl
  have pD_apply : ∀ (z : WithConv (((A ⧸ JL) ⧸ D) →ₐ[k] k)) (a : A ⧸ JL),
      (pD z).ofConv a = z.ofConv (Ideal.Quotient.mk D a) := fun _ _ => rfl
  -- T(k) ⊆ L(k), and U_α(k) ⊆ L(k) for α ∈ C
  have htL : ∀ t : WithConv (A →ₐ[k] k), (∀ a ∈ I, t.ofConv a = 0) → KillsIdeal k A JL t := by
    intro t ht
    refine (killsIdeal_dynamicLeviIdeal_iff_commute c t).mpr fun lam => ?_
    exact mul_comm_of_mem_killSubgroup_torus I hT.isTorus
      ((mem_killSubgroup_iff I _).mpr (cocharEval_kills I c hc lam))
      ((mem_killSubgroup_iff I _).mpr ht)
  have hxL : ∀ {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (a : k),
      rootCompOf I hred hT hα = C → KillsIdeal k A JL (rootPt I hred hT hα a) := by
    intro α hα a hαC
    exact (killsIdeal_levi_iff k _).mpr
      (rootPt_mem_leviSubgroup_of_eq_zero I hred hT hα hc (hαc hα hαC) a)
  -- (1) `H_C(k) ⊆ [L, L](k)`
  have hdir1 : simpleFactorPoints I hred hT C ≤ (derivedPoints k (A ⧸ JL)).map pL := by
    rw [simpleFactorPoints, Subgroup.closure_le]
    rintro _ ⟨α, hα, a, hαC, rfl⟩
    obtain ⟨s, hs⟩ := exists_units_zpow_ne_one_of_ne_zero (k := k) (n := 1) one_ne_zero
    rw [zpow_one] at hs
    obtain ⟨t, ht, hts⟩ := exists_torusPtChar_eq I hT.isTorus hα.1 s
    have h1 := torusPt_commutator_rootPt I hred hT hα t ht (a / ((s : k) - 1))
    rw [hts, mul_div_cancel₀ _ (sub_ne_zero.mpr hs)] at h1
    obtain ⟨t', ht'⟩ := exists_kPointsPullHom_mk_eq JL (htL t ht)
    obtain ⟨x', hx'⟩ := exists_kPointsPullHom_mk_eq JL (hxL hα (a / ((s : k) - 1)) hαC)
    refine ⟨t' * x' * t'⁻¹ * x'⁻¹, ?_, ?_⟩
    · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top t') (Subgroup.mem_top x')
    · change pL _ = _
      rw [← h1, map_mul, map_mul, map_mul, map_inv, map_inv]
      change pL t' * pL x' * (pL t')⁻¹ * (pL x')⁻¹ = _
      rw [show pL t' = t from ht', show pL x' = _ from hx']
  -- ideals: `J_L ≤ H_C`, `D ≤ map H_C`
  have hJs : JL ≤ sF := by
    intro a ha g hg
    obtain ⟨y, -, rfl⟩ := hdir1 hg
    rw [pL_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hcomapL : Ideal.comap (Ideal.Quotient.mk JL) (Ideal.map (Ideal.Quotient.mk JL) sF) = sF :=
    comap_map_mk_of_le hJs
  set NL := Ideal.map (Ideal.Quotient.mk JL) sF with hNL
  have : NL.IsHopfIdeal k := isHopfIdeal_map_mk JL sF
  have hDN : D ≤ NL := by
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← Ideal.mem_comap, hcomapL]
    intro g hg
    obtain ⟨y, hy, rfl⟩ := hdir1 hg
    rw [pL_apply]
    exact ((killsIdeal_derivedIdeal_iff y).mpr hy) _ hz
  -- the ideal `N` of `B = [L, L]` corresponding to `H_C`
  set NB := NL.map (Ideal.Quotient.mk D) with hNB
  have : NB.IsHopfIdeal k := isHopfIdeal_map_mk D NL
  have : IsDomain (((A ⧸ JL) ⧸ D) ⧸ NB) := by
    let e1 := DoubleQuot.quotQuotEquivQuotOfLE hDN
    let e2 := DoubleQuot.quotQuotEquivQuotOfLE hJs
    exact (e1.trans e2).injective.isDomain (e1.trans e2).toRingHom
  have hNpts : ∀ z, KillsIdeal k _ NB z ↔ pL (pD z) ∈ simpleFactorPoints I hred hT C := by
    intro z
    rw [← killsIdeal_simpleFactorIdeal_iff]
    constructor
    · intro hz a ha
      change z.ofConv _ = 0
      exact hz _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha))
    · intro hz x hx
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
      exact hz a ha
  have hNsub : killSubgroup (k := k) NB = (simpleFactorPoints I hred hT C).comap (pL.comp pD) := by
    ext z
    rw [mem_killSubgroup_iff, hNpts]
    rfl
  have hnorm : (killSubgroup (k := k) NB).Normal := by
    rw [hNsub]
    exact (simpleFactorPoints_normal I hred hT C).comap _
  -- `[B, B](k) = B(k)`
  have hliftD : ∀ y : WithConv ((A ⧸ JL) →ₐ[k] k), y ∈ derivedPoints k (A ⧸ JL) → ∃ z, pD z = y :=
    fun y hy => exists_kPointsPullHom_mk_eq D ((killsIdeal_derivedIdeal_iff y).mpr hy)
  have hDtop : derivedPoints k ((A ⧸ JL) ⧸ D) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hz : pD z ∈ derivedPoints k (A ⧸ JL) := by
      rw [← killsIdeal_derivedIdeal_iff]
      intro a ha
      rw [pD_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hle : derivedPoints k (A ⧸ JL) ≤ (⊤ : Subgroup (WithConv (((A ⧸ JL) ⧸ D) →ₐ[k] k))).map pD :=
      fun y hy => by
        obtain ⟨w, hw⟩ := hliftD y hy
        exact ⟨w, Subgroup.mem_top w, hw⟩
    rw [← commutator_derivedPoints_eq hredL] at hz
    have hz' := Subgroup.commutator_mono hle hle hz
    rw [← Subgroup.map_commutator] at hz'
    obtain ⟨w, hw, hwz⟩ := hz'
    rwa [kPointsPullHom_mk_injective D hwz] at hw
  -- `N(k) ≠ 1`
  have hne : killSubgroup (k := k) NB ≠ ⊥ := by
    obtain ⟨g, hg, hg1⟩ := (Subgroup.bot_or_exists_ne_one (simpleFactorPoints I hred hT C)).resolve_left
      (simpleFactorPoints_ne_bot I hred hT C)
    obtain ⟨y, hy, rfl⟩ := hdir1 hg
    obtain ⟨z, rfl⟩ := hliftD y hy
    intro hbot
    have hz : z ∈ killSubgroup (k := k) NB := (mem_killSubgroup_iff NB z).mpr ((hNpts z).mpr hg)
    rw [hbot, Subgroup.mem_bot] at hz
    apply hg1
    rw [hz, map_one, map_one]
  -- the simple factor of `B` through some `U_β ⊆ N` is all of `B`
  obtain ⟨β, hβ, hU⟩ := exists_rootPt_mem_of_isNormal I' hredB hT' NB hnorm
    (by rw [hDtop]; exact le_top) hne
  have hle := simpleFactorPoints_le_of_rootPt_mem I' hredB hT' _ hnorm hβ hU
  have hall : rootElements I' hredB hT' ≤ killSubgroup (k := k) NB := by
    refine le_trans ?_ hle
    rw [rootElements, Subgroup.closure_le]
    rintro _ ⟨δ, hδ, a, rfl⟩
    have := rootPt_mem_simpleFactorPoints I' hredB hT' hδ a
    rwa [rootCompOf_eq_of_isOfDynkinType I' hredB hT' htcan hty hβ hδ] at this
  rw [← derivedPoints_eq_rootElements I' hredB hT', hDtop] at hall
  -- (2) `[L, L](k) ⊆ H_C(k)`
  have hdir2 : ∀ y ∈ derivedPoints k (A ⧸ JL), pL y ∈ simpleFactorPoints I hred hT C := by
    intro y hy
    obtain ⟨z, rfl⟩ := hliftD y hy
    exact (hNpts z).mp ((mem_killSubgroup_iff NB z).mp (hall (Subgroup.mem_top z)))
  -- `H_C = K`
  have hK : sF = Ideal.comap (Ideal.Quotient.mk JL) D := by
    apply le_antisymm
    · intro a ha y hy
      exact (killsIdeal_simpleFactorIdeal_iff I hred hT C _).mpr (hdir2 y hy) a ha
    · intro a ha
      rw [← hcomapL]
      exact hDN ha
  have : (Ideal.comap (Ideal.Quotient.mk JL) D).IsHopfIdeal k := isHopfIdeal_comap_mk JL D
  have : Algebra.FiniteType k (A ⧸ Ideal.comap (Ideal.Quotient.mk JL) D) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  refine isConnectedReductiveOfType_of_ideal_eq hK ?_
  refine (isConnectedReductiveOfType_iff_of_bialgEquiv (quotComapBialgEquiv JL D)).mpr ?_
  exact ⟨hdomB, hredB, I', hI'H, hI'D, hT', hty⟩

end Reductive

end GroupScheme
end AlgebraicGeometry
