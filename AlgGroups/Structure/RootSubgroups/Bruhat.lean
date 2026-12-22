import AlgGroups.Structure.RootSubgroups.WeylConj
import AlgGroups.Structure.RootSubgroups.BruhatRankOne
import AlgGroups.Structure.SemisimpleAut

/-!
# The rank-one Bruhat decomposition on `k`-points

`k` is an algebraically closed field, `G = Spec A` a connected reductive group (`A` a commutative
Hopf domain of finite type), `T = Spec (A ⧸ I)` a maximal torus, `α` a root,
`C_α = Spec (A ⧸ J)` with `J = rootLeviIdeal I hT α`, `U_α` the root subgroup and
`x_α = rootPt`. Fix a cocharacter `μ` through `T` with `L_G(μ) = T` and `⟨α, μ⟩ > 0`; then
`B = C_α ∩ P_G(μ)` (ideal `J ⊔ P_G(μ)`) is the Borel subgroup `T U_α` of `C_α` (it contains `T` and
`U_α`, and is a Borel subgroup of `C_α` by `isBorelIdeal_dynamicParabolicIdeal_of_weyl_le_two`).
Let `n ∈ N_G(T)(k) ∩ C_α(k)` with `n α = -α` (e.g. from `exists_weyl_rootPt`).

**Theorem.** Every `g ∈ C_α(k) \ B(k)` is `g = x_α(a) n b` with `a ∈ k`, `b ∈ B(k)`, and `a` (hence
`b`) is unique.

## Route

Existence is `exists_curve_inv_mul_killsIdeal` (`BruhatRankOne.lean`) applied inside `C_α` to the
curve `a ↦ x_α(a) n`: `B` is the stabilizer of a line `[u₀]` with closed orbit cone and a linear form
`ℓ` cuts out `B` on the orbit (the data of `exists_vanishing_in_dynamicParabolic`); after making `ℓ`
a coordinate, the orbit chart ring `R` has dimension `dim C_α - dim B = 1`
(`algDim_orbitChart_add_stabLine`, `algDim_eq_algDim_dynamicParabolicIdeal_add_one`). The curve gives
`ψ : R → k[a]`; some coordinate ratio is nonconstant (else `n⁻¹ U_α n = U_{-α} ⊆ B`), so `k[a]` is
integral over `R`, `ψ` is injective by dimension, and lying over (`exists_aeval_curve_of_chart`,
`BruhatChart.lean`) gives `a` with `[g u₀] = [x_α(a) n u₀]`, i.e. `n⁻¹ x_α(a)⁻¹ g ∈ B`.

Uniqueness: `n⁻¹ U_α n = U_{-α}` (`killsIdeal_conj_rootSubgroupIdeal`) and
`U_{-α} ∩ B ⊆ U_G(-μ) ∩ P_G(μ) = 1` (`eq_one_of_mem_uniSubgroup_neg_of_mem_parSubgroup`).

## Main results

* `rootWeylCurve`, `aeval_comp_rootWeylCurve`: the curve `a ↦ x_α(a) n` as a `k[X]`-point.
* `killsIdeal_rootLevi_sup_of_killsIdeal_rootSubgroup`, `killsIdeal_rootLevi_sup_of_torus`:
  `U_α(k), T(k) ⊆ B(k)`.
* `existsUnique_killsIdeal_inv_mul_rootPt_inv_mul`: for `g ∈ C_α(k) \ B(k)` there is a unique
  `a ∈ k` with `n⁻¹ x_α(a)⁻¹ g ∈ B(k)`.
* `exists_rootPt_mul_weyl_mul`: `C_α(k) = B(k) ∪ U_α(k) n B(k)`, with uniqueness.
* `rankOne_bruhat`: the same with `μ` and `n` (representing `s_α` of `rootDatum`) produced.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section Bruhat

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- The curve `a ↦ x_α(a) n` in `G`, as the `k[X]`-point `A → k[U_α] ≅ k[X]` composed with right
translation by `n`. -/
noncomputable def rootWeylCurve (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (n : WithConv (A →ₐ[k] k)) : A →ₐ[k] Polynomial k :=
  ((GaHopf.aeval k (Polynomial.X : Polynomial k)).comp
    (((rootSubgroupBialgEquiv I hred hT hα).symm : A ⧸ rootSubgroupIdeal I hT α →ₐ[k] GaHopf k).comp
      (Ideal.Quotient.mkₐ k (rootSubgroupIdeal I hT α)))).comp (rightTransAlgHom n)

omit [IsDomain (A ⧸ I)] in
lemma aeval_comp_rootWeylCurve (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (n : WithConv (A →ₐ[k] k)) (a : k) :
    (Polynomial.aeval a).comp (rootWeylCurve I hred hT hα n) =
      (rootPt I hred hT hα a * n).ofConv := by
  rw [← comp_rightTransAlgHom]
  unfold rootWeylCurve rootPt
  rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
  congr 2
  apply GaHopf.algHom_ext k
  rw [AlgHom.comp_apply, GaHopf.aeval_X, GaHopf.aeval_X, Polynomial.aeval_X]

omit [IsDomain (A ⧸ I)] in
/-- `U_α(k) ⊆ B(k)` for `B = C_α ∩ P_G(μ)`, `⟨α, μ⟩ > 0`. -/
lemma killsIdeal_rootLevi_sup_of_killsIdeal_rootSubgroup
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (μ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hμ : CocharFactorsThrough I μ)
    (hpos : 0 < cocharLatticeOf I μ hμ α) {x : WithConv (A →ₐ[k] k)}
    (hx : KillsIdeal k A (rootSubgroupIdeal I hT α) x) :
    KillsIdeal k A (rootLeviIdeal I hT α ⊔ dynamicParabolicIdeal k A μ) x := by
  have hle : rootLeviIdeal I hT α ⊔ dynamicParabolicIdeal k A μ ≤ rootSubgroupIdeal I hT α := by
    rw [← rootSubgroupIdealOf_eq_rootSubgroupIdeal I hred hT hα μ hμ hpos]
    exact sup_le_sup_left (dynamicParabolicIdeal_le_dynamicUnipotentIdeal (c := μ)) _
  exact fun z hz => hx z (hle hz)

omit [IsDomain A] [IsDomain (A ⧸ I)] in
/-- `T(k) ⊆ B(k)` for `B = C_α ∩ P_G(μ)`, `L_G(μ) = T`. -/
lemma killsIdeal_rootLevi_sup_of_torus (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    (μ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hμL : dynamicLeviIdeal k A μ = I)
    {t : WithConv (A →ₐ[k] k)} (ht : KillsIdeal k A I t) :
    KillsIdeal k A (rootLeviIdeal I hT α ⊔ dynamicParabolicIdeal k A μ) t := by
  have hle : rootLeviIdeal I hT α ⊔ dynamicParabolicIdeal k A μ ≤ I :=
    sup_le (rootLeviIdeal_le I hT α) (hμL ▸ dynamicParabolicIdeal_le_dynamicLeviIdeal k A μ)
  exact fun z hz => ht z (hle hz)

/-- **Rank-one Bruhat decomposition.** Let `μ` be a cocharacter through `T` with
`L_G(μ) = T` and `⟨α, μ⟩ > 0`, `B = C_α ∩ P_G(μ)`, and `n ∈ N_G(T)(k) ∩ C_α(k)` with `n α = -α`.
For `g ∈ C_α(k) \ B(k)` there is a unique `a ∈ k` with `n⁻¹ x_α(a)⁻¹ g ∈ B(k)`. -/
theorem existsUnique_killsIdeal_inv_mul_rootPt_inv_mul
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (μ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hμ : CocharFactorsThrough I μ)
    (hμL : dynamicLeviIdeal k A μ = I) (hpos : 0 < cocharLatticeOf I μ hμ α)
    (n : normalizerPoints k I) (hnJ : KillsIdeal k A (rootLeviIdeal I hT α) n.1)
    (hw : (QuotientGroup.mk n : WeylGroup k I) • α = -α)
    {g : WithConv (A →ₐ[k] k)} (hgJ : KillsIdeal k A (rootLeviIdeal I hT α) g)
    (hgB : ¬ KillsIdeal k A (rootLeviIdeal I hT α ⊔ dynamicParabolicIdeal k A μ) g) :
    ∃! a : k, KillsIdeal k A (rootLeviIdeal I hT α ⊔ dynamicParabolicIdeal k A μ)
      (n.1⁻¹ * (rootPt I hred hT hα a)⁻¹ * g) := by
  set J := rootLeviIdeal I hT α with hJ
  have hα' : -α ∈ rootSet I hT.isTorus := neg_mem_rootSet I hred hT hα
  -- `B(k)` is a subgroup
  let HB : Subgroup (WithConv (A →ₐ[k] k)) :=
    killSubgroup (k := k) J ⊓ killSubgroup (k := k) (dynamicParabolicIdeal k A μ)
  have hHB : ∀ x, x ∈ HB ↔ KillsIdeal k A (J ⊔ dynamicParabolicIdeal k A μ) x := by
    intro x
    rw [CommutingCocharacters.killsIdeal_sup_iff (R := k) (T := k), Subgroup.mem_inf,
      mem_killSubgroup_iff, mem_killSubgroup_iff]
  -- `U_{-α}(k) ∩ B(k) = 1`
  have hneg : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A (rootSubgroupIdeal I hT (-α)) x →
      KillsIdeal k A (J ⊔ dynamicParabolicIdeal k A μ) x → x = 1 := by
    intro x hx hxB
    have hμn := cocharFactorsThrough_neg I hμ
    have hposn : 0 < cocharLatticeOf I μ.neg hμn (-α) := by
      rw [cocharLatticeOf_neg, map_neg, neg_neg]; exact hpos
    rw [← rootSubgroupIdealOf_eq_rootSubgroupIdeal I hred hT hα' μ.neg hμn hposn] at hx
    apply eq_one_of_mem_uniSubgroup_neg_of_mem_parSubgroup μ
    · rw [← killsIdeal_unipotent_iff]
      exact fun z hz => hx z (Ideal.mem_sup_right hz)
    · rw [← killsIdeal_parabolic_iff]
      exact fun z hz => hxB z (Ideal.mem_sup_right hz)
  -- `n⁻¹ U_α n ⊆ U_{-α}`
  have hw' : (QuotientGroup.mk n⁻¹ : WeylGroup k I) • α = -α := by
    rw [QuotientGroup.mk_inv, inv_smul_eq_iff, smul_neg, hw, neg_neg]
  have hnJ' : KillsIdeal k A J (n⁻¹ : normalizerPoints k I).1 := by
    rw [← mem_killSubgroup_iff] at hnJ ⊢
    exact inv_mem hnJ
  have hconj : ∀ v, KillsIdeal k A (rootSubgroupIdeal I hT (-α))
      (n.1⁻¹ * rootPt I hred hT hα v * n.1) := fun v => by
    have h := killsIdeal_conj_rootSubgroupIdeal I hred hT hα n⁻¹ hnJ' hw'
      (killsIdeal_rootPt I hred hT hα v)
    simpa only [Subgroup.coe_inv, inv_inv] using h
  have hconj1 : ∀ v : k, v ≠ 0 → ¬ KillsIdeal k A (J ⊔ dynamicParabolicIdeal k A μ)
      (n.1⁻¹ * rootPt I hred hT hα v * n.1) := by
    intro v hv h
    have h1 := hneg _ (hconj v) h
    apply hv
    apply rootPt_injective I hred hT hα
    rw [rootPt_zero]
    calc rootPt I hred hT hα v = n.1 * (n.1⁻¹ * rootPt I hred hT hα v * n.1) * n.1⁻¹ := by group
      _ = 1 := by rw [h1]; group
  have hUB : ∀ a, rootPt I hred hT hα a ∈ HB := fun a => (hHB _).mpr
    (killsIdeal_rootLevi_sup_of_killsIdeal_rootSubgroup I hred hT hα μ hμ hpos
      (killsIdeal_rootPt I hred hT hα a))
  -- `n ∉ B(k)`
  have hnB : n.1 ∉ HB := fun h => hconj1 1 one_ne_zero ((hHB _).mp
    (mul_mem (mul_mem (inv_mem h) (hUB 1)) h))
  refine existsUnique_of_exists_of_unique ?_ ?_
  · -- existence, inside `C_α = Spec (A ⧸ J)`
    have hJred : IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) :=
      (isReductive_dynamicLevi hred (rootLeviCochar I hT α)).2
    have _ : Algebra.FiniteType k (A ⧸ J) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
    have hJI : J ≤ I := rootLeviIdeal_le I hT α
    have hmaxH := IsMaxTorusIdeal.map_mk J hT hJI
    have _ : IsDomain ((A ⧸ J) ⧸ I.map (Ideal.Quotient.mk J)) := hmaxH.isDomain
    set π := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) with hπ
    have hπJ : ∀ x', KillsIdeal k A J (π x') := fun x' z hz => by
      change x'.ofConv (Ideal.Quotient.mk J z) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
    obtain ⟨n', hn'⟩ := exists_kPointsPullHom_mk_eq J hnJ
    obtain ⟨g', hg'⟩ := exists_kPointsPullHom_mk_eq J hgJ
    have hn'N : n' ∈ normalizerPoints k (I.map (Ideal.Quotient.mk J)) := by
      have hnN := n.2
      rw [mem_normalizerPoints_iff] at hnN ⊢
      intro h hh
      obtain ⟨h1, h2⟩ := hnN _ ((killsIdeal_map_mk_iff J I h).mp hh)
      rw [← hn'] at h1 h2
      constructor
      · rw [killsIdeal_map_mk_iff, map_mul, map_mul, map_inv]; exact h1
      · rw [killsIdeal_map_mk_iff, map_mul, map_mul, map_inv]; exact h2
    have hn'T : ¬ KillsIdeal k (A ⧸ J) (I.map (Ideal.Quotient.mk J)) n' := fun h => by
      have h2 := (killsIdeal_map_mk_iff J I n').mp h
      rw [hn'] at h2
      have h1 : (QuotientGroup.mk n : WeylGroup k I) = 1 := by
        refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr ?_)
        rw [centralizerPoints_eq_killSubgroup_of_isReductive I hred hT, mem_killSubgroup_iff]
        exact h2
      rw [h1, one_smul] at hw
      have h3 := congrArg (cocharLatticeOf I μ hμ) hw
      rw [map_neg] at h3
      linarith
    obtain ⟨hc, -, hroot, -⟩ := rootLeviCochar_spec I hT α
    have hWH := normalizerPoints_map_mk_le_two I hred hT J hJI (fun w w' hw hw' =>
      leviWeyl_le_two I hT.isTorus α _ hc (fun β hβ h => (hroot β hβ).mp h) hw hw')
    have hW : ∀ m ∈ normalizerPoints k (I.map (Ideal.Quotient.mk J)),
        KillsIdeal k (A ⧸ J) (I.map (Ideal.Quotient.mk J)) m ∨
          KillsIdeal k (A ⧸ J) (I.map (Ideal.Quotient.mk J)) (n'⁻¹ * m) :=
      fun m hm => (hWH n' m hn'N hm).resolve_left hn'T
    have hμJ : CocharFactorsThrough J μ := cocharFactorsThrough_rootLeviIdeal I hT α hμ
    have hLH : dynamicLeviIdeal k (A ⧸ J) (cocharRestrict J μ hμJ) =
        I.map (Ideal.Quotient.mk J) := by
      rw [← map_mk_dynamicLeviIdeal, hμL]
    have hPB : ∀ x', KillsIdeal k (A ⧸ J) (dynamicParabolicIdeal k (A ⧸ J)
        (cocharRestrict J μ hμJ)) x' ↔ π x' ∈ HB := by
      intro x'
      rw [← map_mk_dynamicParabolicIdeal J μ hμJ, killsIdeal_map_mk_iff_pull, hHB,
        CommutingCocharacters.killsIdeal_sup_iff (R := k) (T := k)]
      exact ⟨fun h => ⟨hπJ x', h⟩, fun h => h.2⟩
    -- the curve `a ↦ x_α(a) n` in `C_α`
    set Γ := rootWeylCurve I hred hT hα n.1 with hΓ
    have hUJ : ∀ a, KillsIdeal k A J (rootPt I hred hT hα a) := by
      intro a z hz
      refine killsIdeal_rootPt I hred hT hα a z ?_
      change z ∈ rootSubgroupIdealOf I hT α (rootCochar I hT α)
      exact Ideal.mem_sup_left hz
    have hΓJ : ∀ z ∈ J, Γ z = 0 := by
      intro z hz
      apply Polynomial.funext
      intro a
      rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, hΓ, aeval_comp_rootWeylCurve,
        map_zero]
      have hm : rootPt I hred hT hα a * n.1 ∈ killSubgroup (k := k) J :=
        mul_mem ((mem_killSubgroup_iff _ _).mpr (hUJ a)) ((mem_killSubgroup_iff _ _).mpr hnJ)
      exact (mem_killSubgroup_iff _ _).mp hm z hz
    let Γ' : A ⧸ J →ₐ[k] Polynomial k := Ideal.Quotient.liftₐ J Γ hΓJ
    have hπγ : ∀ a, π (WithConv.toConv ((Polynomial.aeval a).comp Γ')) =
        rootPt I hred hT hα a * n.1 := by
      intro a
      apply WithConv.ofConv_injective
      rw [← aeval_comp_rootWeylCurve]
      rfl
    obtain ⟨a, ha⟩ := exists_curve_inv_mul_killsIdeal hJred hmaxH hn'N hn'T hW
      (cocharRestrict J μ hμJ) hLH Γ'
      (fun a h => by
        rw [hPB, hπγ] at h
        apply hnB
        have e : n.1 = (rootPt I hred hT hα a)⁻¹ * (rootPt I hred hT hα a * n.1) := by group
        rw [e]
        exact mul_mem (inv_mem (hUB a)) h)
      ⟨1, 0, fun h => by
        rw [hPB, map_mul, map_inv, hπγ, hπγ, rootPt_zero, one_mul] at h
        exact hconj1 1 one_ne_zero ((hHB _).mp (by rw [← mul_assoc] at h; exact h))⟩
      g' (fun h => by rw [hPB, hg'] at h; exact hgB ((hHB _).mp h))
    refine ⟨a, ?_⟩
    rw [hPB, map_mul, map_inv, hπγ, hg', mul_inv_rev] at ha
    exact (hHB _).mp ha
  · -- uniqueness
    intro a a' ha ha'
    have hU : (rootPt I hred hT hα a)⁻¹ * rootPt I hred hT hα a' ∈
        killSubgroup (k := k) (rootSubgroupIdeal I hT α) :=
      mul_mem (inv_mem ((mem_killSubgroup_iff _ _).mpr (killsIdeal_rootPt I hred hT hα a)))
        ((mem_killSubgroup_iff _ _).mpr (killsIdeal_rootPt I hred hT hα a'))
    obtain ⟨v, hv⟩ := exists_rootPt_eq_of_killsIdeal I hred hT hα
      ((mem_killSubgroup_iff _ _).mp hU)
    have hmem : KillsIdeal k A (J ⊔ dynamicParabolicIdeal k A μ)
        (n.1⁻¹ * rootPt I hred hT hα v * n.1) := by
      have e : n.1⁻¹ * rootPt I hred hT hα v * n.1 =
          (n.1⁻¹ * (rootPt I hred hT hα a)⁻¹ * g) *
            (n.1⁻¹ * (rootPt I hred hT hα a')⁻¹ * g)⁻¹ := by
        rw [← hv]; group
      rw [e, ← hHB]
      exact mul_mem ((hHB _).mpr ha) (inv_mem ((hHB _).mpr ha'))
    by_contra hne
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [rootPt_zero] at hv
      exact hne (rootPt_injective I hred hT hα (inv_mul_eq_one.mp hv))
    exact hconj1 v hv0 hmem

/-- **Rank-one Bruhat decomposition, `C_α(k) = B(k) ∪ U_α(k) n B(k)`.** With `μ`, `B` and `n`
as in `existsUnique_killsIdeal_inv_mul_rootPt_inv_mul`, every `g ∈ C_α(k)` lies in `B(k)` or is
`x_α(a) n b` with `b ∈ B(k)`; in the second case `a` and `b` are unique. -/
theorem exists_rootPt_mul_weyl_mul
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (μ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hμ : CocharFactorsThrough I μ)
    (hμL : dynamicLeviIdeal k A μ = I) (hpos : 0 < cocharLatticeOf I μ hμ α)
    (n : normalizerPoints k I) (hnJ : KillsIdeal k A (rootLeviIdeal I hT α) n.1)
    (hw : (QuotientGroup.mk n : WeylGroup k I) • α = -α)
    {g : WithConv (A →ₐ[k] k)} (hgJ : KillsIdeal k A (rootLeviIdeal I hT α) g) :
    KillsIdeal k A (rootLeviIdeal I hT α ⊔ dynamicParabolicIdeal k A μ) g ∨
      ∃! p : k × WithConv (A →ₐ[k] k),
        KillsIdeal k A (rootLeviIdeal I hT α ⊔ dynamicParabolicIdeal k A μ) p.2 ∧
          g = rootPt I hred hT hα p.1 * n.1 * p.2 := by
  by_cases hgB : KillsIdeal k A (rootLeviIdeal I hT α ⊔ dynamicParabolicIdeal k A μ) g
  · exact Or.inl hgB
  right
  obtain ⟨a, ha, huniq⟩ := existsUnique_killsIdeal_inv_mul_rootPt_inv_mul I hred hT hα μ hμ hμL
    hpos n hnJ hw hgJ hgB
  refine ⟨(a, n.1⁻¹ * (rootPt I hred hT hα a)⁻¹ * g), ⟨ha, by group⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨hb', hg⟩
  have e : n.1⁻¹ * (rootPt I hred hT hα a')⁻¹ * g = b' := by rw [hg]; group
  have ha' : a' = a := huniq a' (by beta_reduce; rw [e]; exact hb')
  subst ha'
  simp only [Prod.mk.injEq, true_and]
  exact e.symm

/-- **Rank-one Bruhat decomposition (packaged).** For a root `α` there are a cocharacter `μ`
through `T` with `L_G(μ) = T` and `⟨α, μ⟩ > 0`, and `n ∈ N_G(T)(k) ∩ C_α(k)` representing the
reflection `s_α` of `rootDatum`, such that with `B = C_α ∩ P_G(μ)` (`= T U_α`): every
`g ∈ C_α(k)` lies in `B(k)` or is `x_α(a) n b` with `a ∈ k`, `b ∈ B(k)` both unique. -/
theorem rankOne_bruhat (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    ∃ (μ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hμ : CocharFactorsThrough I μ),
      dynamicLeviIdeal k A μ = I ∧ 0 < cocharLatticeOf I μ hμ α ∧
      ∃ n : normalizerPoints k I, KillsIdeal k A (rootLeviIdeal I hT α) n.1 ∧
        (QuotientGroup.mk n : WeylGroup k I) =
          (rootDatum I hred hT (hasReflections I hred hT)).s α ∧
        ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (rootLeviIdeal I hT α) g →
          KillsIdeal k A (rootLeviIdeal I hT α ⊔ dynamicParabolicIdeal k A μ) g ∨
            ∃! p : k × WithConv (A →ₐ[k] k),
              KillsIdeal k A (rootLeviIdeal I hT α ⊔ dynamicParabolicIdeal k A μ) p.2 ∧
                g = rootPt I hred hT hα p.1 * n.1 * p.2 := by
  obtain ⟨y, hy⟩ := exists_isRegularCochar I hT.isTorus
  obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  have hreg : ∀ (μ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hμ : CocharFactorsThrough I μ),
      (∀ β ∈ rootSet I hT.isTorus, cocharLatticeOf I μ hμ β ≠ 0) →
      dynamicLeviIdeal k A μ = I := fun μ hμ h =>
    dynamicLeviIdeal_eq_of_isRegularCochar I hred hT μ hμ h
  have hcα : cocharLatticeOf I c hc α ≠ 0 := by rw [hcy]; exact hy α hα
  obtain ⟨μ, hμ, hμL, hpos⟩ : ∃ (μ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
      (hμ : CocharFactorsThrough I μ), dynamicLeviIdeal k A μ = I ∧
        0 < cocharLatticeOf I μ hμ α := by
    rcases lt_or_gt_of_ne hcα with h | h
    · refine ⟨c.neg, cocharFactorsThrough_neg I hc, hreg _ (cocharFactorsThrough_neg I hc)
        fun β hβ => ?_, ?_⟩
      · rw [cocharLatticeOf_neg I c hc, hcy, neg_ne_zero]; exact hy β hβ
      · rw [cocharLatticeOf_neg I c hc]; linarith
    · exact ⟨c, hc, hreg _ hc fun β hβ => by rw [hcy]; exact hy β hβ, h⟩
  obtain ⟨n, hnJ, hs, -, hw, -⟩ := exists_weyl_rootPt I hred hT hα
  exact ⟨μ, hμ, hμL, hpos, n, hnJ, hs, fun g hgJ =>
    exists_rootPt_mul_weyl_mul I hred hT hα μ hμ hμL hpos n hnJ hw hgJ⟩

end Bruhat

end GroupScheme

end AlgebraicGeometry
