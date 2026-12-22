import AlgGroups.Structure.NilpotentH1
import AlgGroups.Structure.CocharImage
import AlgGroups.Structure.SubgroupClass
import AlgGroups.Structure.Lie.TwoRootFixed
import CompleteReducibility.CitedLinearlyReductive
import CompleteReducibility.ReductivePair
import CompleteReducibility.UnipotentConjugacy

/-!
# Complete reducibility of `⟨t, w⟩` for `t` in a maximal torus and `w` in its normaliser

`k = k̄`, `G = Spec A` is connected reductive, `T = Spec (A ⧸ I)` is a maximal torus, `c ∈ Y(T)` and
`L = L_G(c)`.

* `exists_uniSubgroup_conj_mem_leviSubgroup`: an element of `P_λ(k)` of order prime to `p` is
  `U_λ(k)`-conjugate into `L_λ(k)`.
* `cocharFactorsThrough_of_commute`: if no root of `L` is trivial on `t ∈ T(k)`, every cocharacter
  of `L` commuting with `t` is a cocharacter of `T`.
* `mem_leviSubgroup_of_mem_normalizerPoints_of_mem_parSubgroup`: `N_G(T)(k) ∩ P_d(k) ≤ L_d(k)` for
  `d ∈ Y(T)`.
* `isGCompletelyReducible_levi_of_torus_of_weyl`: if `t ∈ T(k)` has order prime to `p`, no root of
  `L` is trivial on `t`, and `w ∈ N_L(T)(k)`, then `⟨t, w⟩` is `L`-completely reducible.
* `isGCompletelyReducible_of_torus_of_weyl`: if moreover `⟨t, w⟩` is Zariski closed, it is
  `G`-completely reducible, modulo the cited `LeviSubgroupCR` (Bate–Martin–Röhrle 2005,
  Corollary 3.22).
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonObj

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### Elements of order prime to `p` in `P_λ` -/

section PrimeToP

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- If `t ∈ P_λ(k)` satisfies `tⁿ = 1` with `n ≠ 0` in `k`, then `v t v⁻¹ ∈ L_λ(k)` for some
`v ∈ U_λ(k)`. -/
theorem exists_uniSubgroup_conj_mem_leviSubgroup (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {t : WithConv (A →ₐ[k] k)} (ht : t ∈ parSubgroup k k c) {n : ℕ} (hn0 : 0 < n)
    (hn : (n : k) ≠ 0) (htn : t ^ n = 1) :
    ∃ v ∈ uniSubgroup k k c, v * t * v⁻¹ ∈ leviSubgroup k k c := by
  have _ : IsDomain (A ⧸ dynamicUnipotentIdeal k A c) := isDomain_dynamicUnipotent c
  obtain ⟨hnil, hbij⟩ := NilpotentH1.isNilpotent_and_pow_bijective_kPoints_quotient
    (dynamicUnipotentIdeal k A c) (isUnipotent_dynamicUnipotent c) hn
  obtain ⟨l, v, hl, hv, rfl⟩ := exists_levi_mul_unipotent c
    ((killsIdeal_parabolic_iff (c := c) (T := k) t).mpr ht)
  rw [killsIdeal_levi_iff] at hl
  rw [killsIdeal_unipotent_iff] at hv
  let U := uniSubgroup k k c
  let φ := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k)
    (dynamicUnipotentIdeal k A c))
  have hφ : ∀ x, φ x ∈ U := fun x =>
    (killsIdeal_unipotent_iff (c := c) (T := k) _).mp (killsIdeal_kPointsPullHom_mk _ x)
  let e : WithConv ((A ⧸ dynamicUnipotentIdeal k A c) →ₐ[k] k) ≃* U :=
    MulEquiv.ofBijective (φ.codRestrict U hφ)
      ⟨fun x y h => kPointsPullHom_mk_injective _ (congrArg Subtype.val h), fun u => by
        obtain ⟨x, hx⟩ := exists_kPointsPullHom_mk_eq (dynamicUnipotentIdeal k A c)
          ((killsIdeal_unipotent_iff (c := c) (T := k) _).mpr u.2)
        exact ⟨x, Subtype.ext hx⟩⟩
  have hnilU : Group.IsNilpotent U := Group.nilpotent_of_mulEquiv e
  have hbijU : Function.Bijective fun x : U => x ^ n := by
    have : (fun x : U => x ^ n) = e ∘ (fun x => x ^ n) ∘ e.symm := by
      funext x; simp [map_pow]
    rw [this]
    exact e.bijective.comp (hbij.comp e.symm.bijective)
  have hl' : ∀ {l u : WithConv (A →ₐ[k] k)}, l ∈ leviSubgroup k k c → u ∈ U → l * u * l⁻¹ ∈ U :=
    fun hl hu => conj_mem_uniSubgroup_of_mem_leviSubgroup hl hu
  let σ : MulAut U :=
    { toFun := fun u => ⟨l * u * l⁻¹, hl' hl u.2⟩
      invFun := fun u => ⟨l⁻¹ * u * l, by simpa using hl' (inv_mem hl) u.2⟩
      left_inv := fun u => Subtype.ext (by simp only; group)
      right_inv := fun u => Subtype.ext (by simp only; group)
      map_mul' := fun u v => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have hσ : ∀ u : U, ((σ u : U) : WithConv (A →ₐ[k] k)) = l * u * l⁻¹ := fun _ => rfl
  have hσi : ∀ (i : ℕ) (u : U), (((σ ^ i) u : U) : WithConv (A →ₐ[k] k)) = l ^ i * u * (l ^ i)⁻¹ := by
    intro i
    induction i with
    | zero => intro u; simp
    | succ i ih => intro u; rw [pow_succ', MulAut.mul_apply, hσ, ih, pow_succ']; group
  let u₀ : U := ⟨l * v * l⁻¹, hl' hl hv⟩
  have hN : ∀ m : ℕ, ((((List.range m).map fun i => (σ ^ i) u₀).prod : U) :
      WithConv (A →ₐ[k] k)) * l ^ m = (l * v) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, Subgroup.coe_mul, List.map_singleton,
        List.prod_singleton, hσi, pow_succ (l * v), ← ih, pow_succ l]
      change _ * (l ^ m * (l * v * l⁻¹) * (l ^ m)⁻¹) * (l ^ m * l) = _
      group
  have hNn := hN n
  rw [htn] at hNn
  have hN1 : ((List.range n).map fun i => (σ ^ i) u₀).prod = 1 := by
    apply Subtype.ext
    refine eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c ?_ (Subtype.property _)
    rw [eq_inv_of_mul_eq_one_left hNn]
    exact inv_mem (pow_mem hl n)
  have hln : l ^ n = 1 := by rwa [hN1, Subgroup.coe_one, one_mul] at hNn
  obtain ⟨v', hv'⟩ := NilpotentH1.exists_eq_inv_mul_of_nilpotent hn0 hbijU σ
    (by ext u; rw [hσi, hln]; simp) u₀ hN1
  refine ⟨v', v'.2, ?_⟩
  have h1 : l * v * l⁻¹ = (v' : WithConv (A →ₐ[k] k))⁻¹ * (l * v' * l⁻¹) := congrArg Subtype.val hv'
  have h2 : (v' : WithConv (A →ₐ[k] k)) * (l * v) * (v' : WithConv (A →ₐ[k] k))⁻¹ = l := by
    calc _ = v' * (l * v * l⁻¹) * l * (v' : WithConv (A →ₐ[k] k))⁻¹ := by group
      _ = l := by rw [h1]; group
  rw [h2]; exact hl

end PrimeToP

/-! ### Cocharacters centralising a regular element -/

section Regular

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

omit [IsDomain A] in
/-- Two connected closed subgroups `Spec (A ⧸ J) ≤ Spec (A ⧸ V)` with `Lie (A ⧸ V) ≤ Lie (A ⧸ J)`
are equal. -/
theorem eq_of_le_of_pointDerivationKill_le {V J : Ideal A} [V.IsHopfIdeal k] [J.IsHopfIdeal k]
    [IsDomain (A ⧸ V)] [IsDomain (A ⧸ J)] (hVJ : V ≤ J)
    (hLie : pointDerivationKill (k := k) V ≤ pointDerivationKill (k := k) J) : V = J := by
  by_contra hne
  have hne' : J.map (Ideal.Quotient.mk V) ≠ ⊥ := by
    intro h
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h
    exact hne (le_antisymm hVJ h)
  have e := DoubleQuot.quotQuotEquivQuotOfLE hVJ
  have hJtop : J ≠ ⊤ :=
    Ideal.Quotient.nontrivial_iff.mp (IsDomain.toNontrivial (α := A ⧸ J))
  have htop' : J.map (Ideal.Quotient.mk V) ≠ ⊤ := fun h => by
    have : Subsingleton ((A ⧸ V) ⧸ J.map (Ideal.Quotient.mk V)) :=
      Ideal.Quotient.subsingleton_iff.mpr h
    exact hJtop (Ideal.Quotient.subsingleton_iff.mp e.symm.toEquiv.subsingleton)
  have hVft : Algebra.FiniteType k (A ⧸ V) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hJft : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hlt := algDim_quotient_lt_of_ne_bot (k := k) hne' htop'
  rw [algDim_eq_of_ringEquiv e, ← algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ V),
    ← algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ J),
    (pointDerivationQuotEquiv (k := k) V).finrank_eq,
    (pointDerivationQuotEquiv (k := k) J).finrank_eq] at hlt
  exact absurd (Submodule.finrank_mono hLie) (by omega)

variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hc : CocharFactorsThrough I c)
  {t : WithConv (A →ₐ[k] k)} (ht : ∀ a ∈ I, t.ofConv a = 0)
  (hreg : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I c hc α = 0 →
    torusPtChar I t ht (Multiplicative.ofAdd α) ≠ 1)
include hred hreg

/-- If no root of `L_G(c)` is trivial on `t ∈ T(k)`, then the `t`-fixed vectors of `Lie L_G(c)` lie in
`Lie T`. -/
theorem mem_pointDerivationKill_of_Ad_eq_self {D : PointDerivation k A}
    (hD : D ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c))
    (hfix : Ad t D = D) : D ∈ pointDerivationKill (k := k) I := by
  let f : Module.End k (PointDerivation k A) := (Ad t).toLinearMap
  have hf : ∀ E, f E = Ad t E := fun _ => rfl
  rw [pointDerivationKill_dynamicLeviIdeal_eq_iSup I hT.isTorus c hc] at hD
  have hle : (⨆ α, ⨆ (_ : cocharLatticeOf I c hc α = 0), pdWeightSpace I hT.isTorus α) ≤
      pdWeightSpace I hT.isTorus 0 ⊔ ⨆ (m : k) (_ : m ≠ 1), Module.End.eigenspace f m := by
    refine iSup₂_le fun α hα => ?_
    by_cases h0 : α = 0
    · subst h0; exact le_sup_left
    by_cases hr : α ∈ rootSet I hT.isTorus
    · refine le_sup_of_le_right (le_iSup₂_of_le _ (hreg α hr hα) fun E hE => ?_)
      rw [Module.End.mem_eigenspace_iff, hf]
      exact Ad_of_mem_pdWeightSpace I hT.isTorus t ht hE
    · have hbot : pdWeightSpace I hT.isTorus α = ⊥ := by
        by_contra hne; exact hr ⟨h0, hne⟩
      rw [hbot]; exact bot_le
  obtain ⟨D₀, hD₀, E, hE, rfl⟩ := Submodule.mem_sup.mp (hle hD)
  have hf0 : Ad t D₀ = D₀ := by
    rw [Ad_of_mem_pdWeightSpace I hT.isTorus t ht hD₀, ofAdd_zero, map_one, one_smul]
  have hE1 : E ∈ Module.End.eigenspace f 1 := by
    rw [Module.End.mem_eigenspace_iff, hf, one_smul]
    rw [map_add, hf0] at hfix
    exact add_left_cancel hfix
  have hE0 : E = 0 := by
    have := (Module.End.eigenspaces_iSupIndep f) 1
    exact (Submodule.disjoint_def.mp this) E hE1 hE
  rw [hE0, add_zero, ← pdWeightSpace_zero_of_isReductive I hred hT]
  exact hD₀

/-- **Cocharacters of `C_{L_G(c)}(t)`, `t ∈ T(k)`.** If no root of `L_G(c)` is trivial on `t`,
every cocharacter of `L_G(c)` commuting with `t` is a cocharacter of `T`. -/
theorem cocharFactorsThrough_of_commute (d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hdL : ∀ lam : kˣ, cocharEval (k := k) d lam ∈ leviSubgroup k k c)
    (hdt : ∀ lam : kˣ, Commute t (cocharEval (k := k) d lam)) :
    CocharFactorsThrough I d := by
  let J : Bool → Ideal A := fun i => cond i I (cocharImageIdeal k d)
  have hJ : ∀ i, (J i).IsHopfIdeal k := fun i => by
    cases i
    · exact (inferInstance : (cocharImageIdeal k d).IsHopfIdeal k)
    · exact (inferInstance : I.IsHopfIdeal k)
  have hJd : ∀ i, IsDomain (A ⧸ J i) := fun i => by
    cases i
    · exact (inferInstance : IsDomain (A ⧸ cocharImageIdeal k d))
    · exact (inferInstance : IsDomain (A ⧸ I))
  obtain ⟨hdom, -, hle⟩ := subgroup_generated_by_connected_subgroups (k := k) (A := A) J
  set Γ : Subgroup (WithConv (A →ₐ[k] k)) := Subgroup.closure {g | ∃ i, affinePointsEquiv g ∈
    (ClosedSubgroupScheme.ofHopfIdeal k A (J i)).pointsSubgroup (baseSpec k)} with hΓ
  have hJle : ∀ i, vanishingIdeal k A Γ ≤ J i := fun i =>
    (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff (J i) (vanishingIdeal k A Γ)).mp (hle i)
  have hgen : ∀ g ∈ Γ, Commute t g ∧ g ∈ leviSubgroup k k c := by
    have : Γ ≤ Subgroup.centralizer {t} ⊓ leviSubgroup k k c := by
      rw [hΓ, Subgroup.closure_le]
      rintro x ⟨i, hi⟩
      rw [mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal] at hi
      cases i with
      | true =>
        refine ⟨?_, mem_leviSubgroup_of_torus I hT hc x hi⟩
        refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
        exact mul_comm_of_killsIdeal_isTorus I hT.isTorus hi ht
      | false =>
        have h1 : dynamicLeviIdeal k A c ≤ cocharImageIdeal k d :=
          (cocharFactorsThrough_iff_le_cocharImageIdeal _ d).mp
            ((cocharFactorsThrough_iff_forall_cocharEval _ d).mpr fun lam =>
              (killsIdeal_levi_iff k _).mpr (hdL lam))
        have h2 := centralizerPtsIdeal_le_cocharImageIdeal (Subgroup.closure {t}) d (by
          intro lam x hx
          have : Subgroup.closure {t} ≤ Subgroup.centralizer {cocharEval (k := k) d lam} := by
            rw [Subgroup.closure_le, Set.singleton_subset_iff, SetLike.mem_coe,
              Subgroup.mem_centralizer_singleton_iff]
            exact (hdt lam).eq
          exact Subgroup.mem_centralizer_singleton_iff.mp (this hx))
        refine ⟨?_, (killsIdeal_levi_iff k _).mp fun a ha => hi a (h1 ha)⟩
        have h3 : ∀ a ∈ centralizerPtsIdeal (Subgroup.closure {t}), x.ofConv a = 0 :=
          fun a ha => hi a (h2 ha)
        rw [forall_ofConv_centralizerPtsIdeal_iff, Subgroup.centralizer_closure] at h3
        exact h3
    intro g hg
    obtain ⟨h1, h2⟩ := this hg
    exact ⟨(Subgroup.mem_centralizer_singleton_iff.mp h1).symm, h2⟩
  have hLV : dynamicLeviIdeal k A c ≤ vanishingIdeal k A Γ := fun a ha g hg =>
    (killsIdeal_levi_iff k g).mpr (hgen g hg).2 a ha
  have hVI : vanishingIdeal k A Γ = I :=
    eq_of_le_of_pointDerivationKill_le (hJle true) fun D hD =>
      mem_pointDerivationKill_of_Ad_eq_self I hred hT hc ht hreg (fun x hx => hD x (hLV hx))
        (Ad_eq_self_of_forall_commute (fun g hg => (hgen g hg).1) hD)
  exact (cocharFactorsThrough_iff_le_cocharImageIdeal I d).mpr (hVI ▸ hJle false)

end Regular

/-! ### Elements of `N_G(T) ∩ P_λ` for `λ ∈ Y(T)` -/

section Weyl

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- If `d ∈ Y(T)`, then `N_G(T)(k) ∩ P_d(k) ≤ L_d(k)`. -/
theorem mem_leviSubgroup_of_mem_normalizerPoints_of_mem_parSubgroup
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    {d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hd : CocharFactorsThrough I d)
    {w : WithConv (A →ₐ[k] k)} (hwN : w ∈ normalizerPoints k I) (hwP : w ∈ parSubgroup k k d) :
    w ∈ leviSubgroup k k d := by
  have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A d) := isDomain_dynamicParabolic d
  have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A (cocharConj w d)) := isDomain_dynamicParabolic _
  have hiff : ∀ x, KillsIdeal k A (dynamicParabolicIdeal k A (cocharConj w d)) x ↔
      KillsIdeal k A (dynamicParabolicIdeal k A d) x := fun x => by
    rw [killsIdeal_dynamicParabolicIdeal_cocharConj_iff, killsIdeal_parabolic_iff,
      killsIdeal_parabolic_iff, Subgroup.mul_mem_cancel_right _ hwP,
      Subgroup.mul_mem_cancel_left _ (inv_mem hwP)]
  have hP : dynamicParabolicIdeal k A (cocharConj w d) = dynamicParabolicIdeal k A d :=
    le_antisymm (le_of_forall_killsIdeal (k := k) _ _ fun x hx => (hiff x).mpr hx)
      (le_of_forall_killsIdeal (k := k) _ _ fun x hx => (hiff x).mp hx)
  have hd' : CocharFactorsThrough I (cocharConj w d) := by
    rw [cocharFactorsThrough_iff_forall_cocharEval] at hd ⊢
    intro s
    rw [cocharEval_cocharConj]
    exact ((mem_normalizerPoints_iff I w).mp hwN _ (hd s)).1
  have hL := dynamicLeviIdeal_eq_of_dynamicParabolicIdeal_eq hred hT _ _ hd' hd hP
  obtain ⟨l, v, hl, hv, rfl⟩ := exists_levi_mul_unipotent d ((killsIdeal_parabolic_iff k w).mpr hwP)
  rw [killsIdeal_levi_iff] at hl
  rw [killsIdeal_unipotent_iff] at hv
  have hvc : ∀ s : kˣ, v * cocharEval (k := k) d s * v⁻¹ = cocharEval (k := k) d s := fun s => by
    have h1 : l * v * cocharEval (k := k) d s * (l * v)⁻¹ ∈ leviSubgroup k k d := by
      rw [← killsIdeal_levi_iff, ← hL, killsIdeal_dynamicLeviIdeal_cocharConj_iff,
        killsIdeal_levi_iff]
      convert cocharEval_mem_leviSubgroup d s using 1
      group
    have h2 : v * cocharEval (k := k) d s * v⁻¹ * (cocharEval (k := k) d s)⁻¹ ∈
        leviSubgroup k k d := by
      convert mul_mem (mul_mem (mul_mem (inv_mem hl) h1) hl)
        (inv_mem (cocharEval_mem_leviSubgroup d s)) using 1
      group
    have h3 : v * cocharEval (k := k) d s * v⁻¹ * (cocharEval (k := k) d s)⁻¹ ∈
        uniSubgroup k k d := by
      convert mul_mem hv (conj_mem_uniSubgroup_of_mem_leviSubgroup
        (cocharEval_mem_leviSubgroup d s) (inv_mem hv)) using 1
      group
    exact mul_inv_eq_one.mp (eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup d h2 h3)
  refine mul_mem hl ((killsIdeal_levi_iff k v).mp
    ((killsIdeal_dynamicLeviIdeal_iff_commute d v).mpr fun s => ?_))
  exact (mul_inv_eq_iff_eq_mul.mp (hvc s)).symm

end Weyl

/-! ### The subgroup `⟨t, w⟩` -/

section Main

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hc : CocharFactorsThrough I c)
  {t : WithConv (A →ₐ[k] k)} (ht : ∀ a ∈ I, t.ofConv a = 0)
  (hreg : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I c hc α = 0 →
    torusPtChar I t ht (Multiplicative.ofAdd α) ≠ 1)
  {m : ℕ} (hm0 : 0 < m) (hm : (m : k) ≠ 0) (htm : t ^ m = 1)
  {w : WithConv (A →ₐ[k] k)} (hwN : w ∈ normalizerPoints k I) (hwL : w ∈ leviSubgroup k k c)
include hred hreg hm0 hm htm hwN hwL

local notation "J" => dynamicLeviIdeal k A c
local notation "pull" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)

/-- **`⟨t, w⟩` is `L`-completely reducible.** Let `T` be a maximal torus of the connected reductive
group `G`, `c ∈ Y(T)` and `L = L_G(c)`. Let `t ∈ T(k)` have order prime to `p`, with `α(t) ≠ 1` for
every root `α` of `L`, and let `w ∈ N_L(T)(k)`. Then `⟨t, w⟩` is `L`-completely reducible. -/
theorem isGCompletelyReducible_levi_of_torus_of_weyl :
    IsGCompletelyReducible k (A ⧸ J) (((Subgroup.closure {t, w}).comap pull).map
      (Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := k)).toMonoidHom) := by
  have _ : IsDomain (A ⧸ J) := isDomain_dynamicLevi c
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hinj : Function.Injective pull := kPointsPullHom_mk_injective _
  obtain ⟨t', ht'⟩ := exists_kPointsPullHom_mk_eq J
    ((killsIdeal_levi_iff k t).mpr (mem_leviSubgroup_of_torus I hT hc t ht))
  obtain ⟨w', hw'⟩ := exists_kPointsPullHom_mk_eq J ((killsIdeal_levi_iff k w).mpr hwL)
  have hX : (Subgroup.closure {t, w}).comap pull = Subgroup.closure {t', w'} := by
    rw [← ht', ← hw', ← Set.image_pair, ← MonoidHom.map_closure,
      Subgroup.comap_map_eq_self_of_injective hinj]
  rw [hX]
  apply isGCompletelyReducible_of_forall_conj_le_leviSubgroup
  intro ν hν
  have htP : t' ∈ parSubgroup k k ν := hν (Subgroup.subset_closure (by simp))
  have hwP : w' ∈ parSubgroup k k ν := hν (Subgroup.subset_closure (by simp))
  obtain ⟨v, hv, hvt⟩ := exists_uniSubgroup_conj_mem_leviSubgroup ν htP hm0 hm
    (hinj (by rw [map_pow, ht', htm, map_one]))
  have hvP : v ∈ parSubgroup k k ν := uniSubgroup_le_parSubgroup ν _ hv
  refine ⟨v, hv, ?_⟩
  -- `d = v⁻¹ ν v`, a cocharacter of `L` commuting with `t`
  set ν' := cocharConj v⁻¹ ν with hν'
  have hdJ := cocharFactorsThrough_cocharOfQuotient_self J ν'
  set d := cocharOfQuotient J ν' with hd
  have hde : ∀ s, cocharEval (k := k) d s = pull (cocharEval (k := k) ν' s) := fun s => by
    rw [← kPointsPullHom_cocharEval_cocharRestrict J d hdJ s, cocharRestrict_cocharOfQuotient]
  have hLiff : ∀ x, v * x * v⁻¹ ∈ leviSubgroup k k ν ↔
      ∀ s : kˣ, cocharEval (k := k) ν' s * x = x * cocharEval (k := k) ν' s := fun x => by
    rw [← killsIdeal_dynamicLeviIdeal_iff_commute, killsIdeal_dynamicLeviIdeal_cocharConj_iff,
      inv_inv, killsIdeal_levi_iff]
  have hdI : CocharFactorsThrough I d :=
    cocharFactorsThrough_of_commute I hred hT hc ht hreg d
      (fun s => by
        rw [hde, ← killsIdeal_levi_iff]
        exact killsIdeal_kPointsPullHom_mk _ _)
      (fun s => by
        rw [hde, ← ht', Commute, SemiconjBy, ← map_mul, ← map_mul, (hLiff t').mp hvt s])
  have hwd : w ∈ parSubgroup k k d := by
    rw [← killsIdeal_parabolic_iff, ← hw', ← killsIdeal_map_mk_iff_pull,
      map_mk_dynamicParabolicIdeal _ d hdJ, cocharRestrict_cocharOfQuotient,
      killsIdeal_dynamicParabolicIdeal_cocharConj_iff, inv_inv, killsIdeal_parabolic_iff]
    exact mul_mem (mul_mem hvP hwP) (inv_mem hvP)
  have hwLd := mem_leviSubgroup_of_mem_normalizerPoints_of_mem_parSubgroup hred hT hdI hwN hwd
  have hvw : v * w' * v⁻¹ ∈ leviSubgroup k k ν := (hLiff w').mpr fun s => hinj (by
    have h := (killsIdeal_dynamicLeviIdeal_iff_commute d w).mp ((killsIdeal_levi_iff k w).mpr hwLd) s
    rw [map_mul, map_mul, ← hde, hw']
    exact h)
  rw [conjSubgroup, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact hvt
  · exact hvw

/-- **`⟨t, w⟩` is `G`-completely reducible**, modulo the cited `LeviSubgroupCR` (Bate–Martin–Röhrle
2005, Corollary 3.22), if it is Zariski closed (for instance finite). The hypotheses on `t` and `w`
are those of `isGCompletelyReducible_levi_of_torus_of_weyl`; no condition on the action of `w` on
the roots of `L` is needed. -/
theorem isGCompletelyReducible_of_torus_of_weyl (hLevi : LeviSubgroupCR k A)
    (hcl : IsZariskiClosedPoints (Subgroup.closure {t, w})) :
    IsGCompletelyReducible k A ((Subgroup.closure {t, w}).map
      (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  have hle : Subgroup.closure {t, w} ≤ (pull).range := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact exists_kPointsPullHom_mk_eq J
        ((killsIdeal_levi_iff k _).mpr (mem_leviSubgroup_of_torus I hT hc _ ht))
    · exact exists_kPointsPullHom_mk_eq J ((killsIdeal_levi_iff k _).mpr hwL)
  have hmap : ((Subgroup.closure {t, w}).comap pull).map pull = Subgroup.closure {t, w} := by
    rw [Subgroup.map_comap_eq, inf_eq_right.mpr hle]
  have h := (hLevi hred c ((Subgroup.closure {t, w}).comap pull)
    ((isZariskiClosedPoints_map_pull_iff J _).mp (hmap.symm ▸ hcl))).mp
    (isGCompletelyReducible_levi_of_torus_of_weyl I hred hT hc ht hreg hm0 hm htm hwN hwL)
  rwa [hmap] at h

end Main

end GroupScheme
end AlgebraicGeometry
