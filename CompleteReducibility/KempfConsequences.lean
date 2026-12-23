import AlgGroups.Structure.Kempf.KempfTheorem
import AlgGroups.Structure.Kempf.OrbitBoundary
import CompleteReducibility.CommutingReductive
import CompleteReducibility.LeviCR
import CompleteReducibility.LeviConjugate
import CompleteReducibility.NormalSubgroupRelative
import CompleteReducibility.OptimalCocharacterDisc
import CompleteReducibility.ReductiveCentralizer
import CompleteReducibility.ReductivePair

/-!
# Consequences of Kempf's theorem for complete reducibility

`G = Spec A` is connected reductive over `k = k̄`. Nothing is assumed.

* `kempfOptimalOfInvariantForm`: the named proposition `KempfOptimalOfInvariantForm k A` holds.
* `exists_cochar_of_normalizes`: **the optimal parabolic of a subgroup.** Let `N ≤ P_c(k)` be a subgroup of `G(k)` such that the limit map
  `c_c : N → G(k)` is not given by conjugation by an element of `G(k)`, and let `H ≤ G(k)` normalise `N`. Then there is a cocharacter `γ` with
  `H ≤ P_γ` such that no `P_γ`-conjugate of `γ` centralises `N`.
* `isGCompletelyReducible_of_normalizes`: a normal subgroup `N` of a `G`-completely reducible subgroup `H` is `G`-completely reducible
  (Bate–Martin–Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161 (2005), Theorem 3.10), for abstract subgroups of `G(k)`.
* `isReductive_closureIdentity_of_isGCompletelyReducible`: the identity component of (the closure of) a `G`-completely reducible subgroup is reductive.
* `eq_one_of_mem_uniSubgroup_of_centralizer_le`: if `X` is `G`-completely reducible, `X ≤ L_σ` and `C_G(X) ≤ P_σ`, then `C_G(X) ∩ U_σ = 1`.
* `isGCompletelyReducible_normalizer`, `isGCompletelyReducible_centralizer`: `N_G(X)` and `C_G(X)` are `G`-completely reducible if `X` is; hence
  `N_G(X)°` and `C_G(X)°` are reductive (`isReductive_normalizerIdentity`, `isReductive_centralizerIdentity`).
* `normalSubgroupGCROfGCR`, `identityComponentReductiveOfGCR`, `centralizerGCROfGCR`: the named propositions `NormalSubgroupGCROfGCR k A`,
  `IdentityComponentReductiveOfGCR k A` and `CentralizerGCROfGCR k A` hold for `G` connected (`[IsDomain A]`). For disconnected `G` see
  `CompleteReducibility.DisconnectedKempf`.

The method is that of Kempf (Ann. of Math. 108 (1978)): the state function of the point `(n)_{n ∈ N}` of `N → G(k)`, for functions vanishing on the boundary
of its orbit under simultaneous conjugation.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **Kempf's theorem for the length of an invariant form**: the named proposition `KempfOptimalOfInvariantForm k A` holds. -/
theorem kempfOptimalOfInvariantForm [IsDomain A] : KempfOptimalOfInvariantForm k A := fun hred _ _ _ hT _ hbs hb _ _ hN hNb =>
  kempfOptimal_of_form hred hT hbs hb hN hNb

section Limit

variable (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- Regular functions along `t ↦ c(t) x c(t)⁻¹`, for `x` in `P_c`, are polynomials in `t`, with value at `0` given by the limit. -/
lemma exists_polynomial_tupleFun {Q : Type*} {f : (Q → WithConv (A →ₐ[k] k)) → k} (hf : f ∈ tupleFun k A Q) (x : Q → WithConv (A →ₐ[k] k))
    (hx : ∀ i, x i ∈ parSubgroup k k c) :
    ∃ q : Polynomial k, (∀ t : kˣ, f (conjTuples Q (cocharEval (k := k) c t) x) = q.eval (t : k)) ∧ f (fun i => limitMapPoints c ⟨x i, hx i⟩) = q.eval 0 := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨i, a⟩, rfl⟩ := hf
    obtain ⟨P, hP⟩ := hx i
    refine ⟨P.ofConv a, fun t => ?_, ?_⟩
    · change (conjTuples Q _ x i).ofConv a = _
      rw [conjTuples_apply, ← convPost_laurentEvalT_orbitHom, ← hP, convPost_ofConv_apply, convPost_ofConv_apply]
      have : (laurentEvalT (k := k) k t).comp (polyT k k) = Polynomial.aeval (t : k) := by
        ext
        change laurentEvalT (k := k) k t (polyToLaurent k Polynomial.X) = _
        rw [← Polynomial.monomial_one_one_eq_X, polyToLaurent_monomial, laurentEvalT_single]
        simp
      exact (AlgHom.congr_fun this (P.ofConv a)).trans (Polynomial.aeval_def _ _)
    · change (limitMapPoints c ⟨x i, hx i⟩).ofConv a = _
      rw [limitMapPoints_ofConv_apply]
      have h1 := congrArg (fun φ => φ.ofConv a) hP
      simp only [convPost_ofConv_apply] at h1
      change (x i).ofConv _ = _
      have h2 : (P.ofConv a).coeff 0 = (polyT k k (P.ofConv a)).coeff 0 := by
        have h3 := polyT_coeff_zero k k (P.ofConv a)
        rw [h3]
        exact Polynomial.coeff_zero_eq_aeval_zero _
      rw [← Polynomial.coeff_zero_eq_eval_zero, h2, h1, orbitHom_coeff]
  | algebraMap r => exact ⟨Polynomial.C r, fun t => by rw [Polynomial.eval_C]; rfl, by rw [Polynomial.eval_C]; rfl⟩
  | add f f' _ _ h h' =>
    obtain ⟨q, h1, h2⟩ := h
    obtain ⟨q', h1', h2'⟩ := h'
    exact ⟨q + q', fun t => by rw [Pi.add_apply, h1, h1', Polynomial.eval_add], by rw [Pi.add_apply, h2, h2', Polynomial.eval_add]⟩
  | mul f f' _ _ h h' =>
    obtain ⟨q, h1, h2⟩ := h
    obtain ⟨q', h1', h2'⟩ := h'
    exact ⟨q * q', fun t => by rw [Pi.mul_apply, h1, h1', Polynomial.eval_mul], by rw [Pi.mul_apply, h2, h2', Polynomial.eval_mul]⟩

omit [Algebra.FiniteType k A] in
/-- The limit of a tuple lies in the closure of its orbit. -/
lemma inOrbitClosure_limit {Q : Type*} (v : Q → WithConv (A →ₐ[k] k)) (g : WithConv (A →ₐ[k] k))
    (hx : ∀ i, conjTuples Q g v i ∈ parSubgroup k k c) : InOrbitClosure v fun i => limitMapPoints c ⟨conjTuples Q g v i, hx i⟩ := by
  intro f hf h0
  obtain ⟨q, h1, h2⟩ := exists_polynomial_tupleFun c hf _ hx
  have hq : q = 0 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : k)).infinite_compl.mono fun t ht => ?_)
    have h3 := h1 (Units.mk0 t ht)
    rw [← Equiv.Perm.mul_apply, ← map_mul, h0] at h3
    rw [Set.mem_setOf_eq, Polynomial.eval_zero]
    exact h3.symm
  rw [h2, hq, Polynomial.eval_zero]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- `x = l u` with `l` the limit of `x ∈ P_c` and `u ∈ U_c`. -/
lemma limitMapPoints_inv_mul_mem_uniSubgroup {x : WithConv (A →ₐ[k] k)} (hx : x ∈ parSubgroup k k c) :
    (limitMapPoints c ⟨x, hx⟩)⁻¹ * x ∈ uniSubgroup k k c := by
  have hg' := (mem_dynamicParabolic_mapMulEquiv_iff k A c x).2 hx
  let p : dynamicParabolic k A c := ⟨Spec.mapMulEquiv x, hg'⟩
  let l₀ := limitRetract k A c p
  have hl : l₀.1 ∈ dynamicParabolic k A c := dynamicLevi_le_dynamicParabolic k A c l₀.2
  rw [← mem_dynamicUnipotent_mapMulEquiv_iff, map_mul, map_inv, mapMulEquiv_limitMapPoints, mem_dynamicUnipotent_iff]
  refine ⟨mul_mem (inv_mem hl) hg', ?_⟩
  have h1 : (⟨l₀.1⁻¹ * Spec.mapMulEquiv x, mul_mem (inv_mem hl) hg'⟩ : dynamicParabolic k A c) =
      (⟨l₀.1, hl⟩ : dynamicParabolic k A c)⁻¹ * p := rfl
  have h2 := congrArg Subtype.val (limitRetract_of_mem_levi k A c l₀)
  change limitMap k A c ⟨l₀.1, _⟩ = l₀.1 at h2
  have h3 : limitMap k A c p = l₀.1 := rfl
  refine (congrArg (limitMap k A c) h1).trans ?_
  rw [map_mul, map_inv, h2, h3, inv_mul_cancel]

end Limit

variable [IsDomain A]

/-- **The optimal parabolic of a subgroup.** Let `N ≤ P_c(k)` be such that the limit map `n ↦ lim_{t → 0} c(t) n c(t)⁻¹` on `N` is not conjugation by
an element of `G(k)`, and let `H` normalise `N`. Then for some cocharacter `γ` we have `H ≤ P_γ`, and no `P_γ`-conjugate of `γ` centralises `N`. -/
theorem exists_cochar_of_normalizes (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (N H : Subgroup (WithConv (A →ₐ[k] k)))
    (hHN : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hNc : N ≤ parSubgroup k k c)
    (hlim : ¬ ∃ g : WithConv (A →ₐ[k] k), ∀ n (hn : n ∈ N), limitMapPoints c ⟨n, hNc hn⟩ = g * n * g⁻¹) :
    ∃ γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), H ≤ parSubgroup k k γ ∧
      ∀ p ∈ parSubgroup k k γ, ¬ N ≤ leviSubgroup k k (cocharConj p γ) := by
  classical
  obtain ⟨I, hT, hcI⟩ := exists_isMaxTorusIdeal_cocharFactorsThrough c
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  let v : N → WithConv (A →ₐ[k] k) := Subtype.val
  obtain ⟨V, _, _, _, ρ, ev, hρ, hev, hreg, hev0, hbd⟩ := exists_rationalRep_boundary v
  let Y : Set V := (fun h => ev (conjTuples N h v)) '' (H : Set (WithConv (A →ₐ[k] k)))
  have h1 : ev (conjTuples N 1 v) = ev v := by rw [map_one]; rfl
  have hY : ∃ y ∈ Y, y ≠ 0 := ⟨ev v, ⟨1, one_mem H, h1⟩, hev0⟩
  have hm := isStateFunction_leastWeightSet I hT.isTorus hρ hY
  -- `H`-invariance
  have hinv : ∀ h ∈ H, ∀ γ, leastWeightSet ρ (cocharConj h γ) Y = leastWeightSet ρ γ Y := by
    intro h hh γ
    have : Y = ρ h '' Y := by
      ext y
      constructor
      · rintro ⟨h', hh', rfl⟩
        refine ⟨_, ⟨h⁻¹ * h', mul_mem (inv_mem hh) hh', rfl⟩, ?_⟩
        change ρ h (ev _) = ev _
        rw [hev, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left]
      · rintro ⟨_, ⟨h', hh', rfl⟩, rfl⟩
        refine ⟨h * h', mul_mem hh hh', ?_⟩
        change ev _ = ρ h (ev _)
        rw [hev, ← Equiv.Perm.mul_apply, ← map_mul]
    conv_lhs => rw [this]
    exact leastWeightSet_cocharConj ρ γ Y h
  -- `c` is destabilising
  have hpos : ∃ δ₀, 0 < leastWeightSet ρ δ₀ Y := by
    refine ⟨c, Int.lt_iff_add_one_le.2 ((weightGE_leastWeightSet_iff I hT.isTorus hρ hY c hcI _).2 ?_)⟩
    rintro _ ⟨h, hh, rfl⟩ Λ
    have hx : ∀ i : N, conjTuples N h v i ∈ parSubgroup k k c := fun i => hNc (hHN h hh _ i.2)
    obtain ⟨q, hq1, hq2⟩ := exists_polynomial_tupleFun c (hreg Λ) _ hx
    have hq0 : q.eval 0 = 0 := by
      rw [← hq2]
      change Λ (ev _) = 0
      rw [hbd _ (inOrbitClosure_limit c v h hx) (fun g hg => hlim ⟨g * h⁻¹, fun n hn => ?_⟩), map_zero]
      have hn' : h⁻¹ * n * h ∈ N := by
        have := hHN h⁻¹ (inv_mem hh) n hn
        rwa [inv_inv] at this
      have h2 := congrFun hg ⟨_, hn'⟩
      have h3 : conjTuples N h v ⟨_, hn'⟩ = n := by
        rw [conjTuples_apply]
        change h * (h⁻¹ * n * h) * h⁻¹ = n
        group
      have h4 : limitMapPoints c ⟨n, hNc hn⟩ = limitMapPoints c ⟨conjTuples N h v ⟨_, hn'⟩, hx _⟩ := by
        congr 1; exact Subtype.ext h3.symm
      rw [h4]
      refine h2.trans ?_
      rw [conjTuples_apply]
      change g * (h⁻¹ * n * h) * g⁻¹ = _
      group
    obtain ⟨q', rfl⟩ : Polynomial.X ∣ q := Polynomial.X_dvd_iff.2 (by rw [Polynomial.coeff_zero_eq_eval_zero, hq0])
    refine ⟨q', fun t => ?_⟩
    change Λ (ρ _ (ev _)) = _
    rw [hev]
    exact (hq1 t).trans (by simp)
  obtain ⟨b, hbs, hb⟩ := exists_bilinForm_weylNormSq hT
  have hb' : ∀ y, y ≠ 0 → 0 < b y y := fun y hy => by rw [hb]; exact weylNormSq_pos hT hy
  have hN := isConjInvariantLength_weylLength hT
  have hNb : ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hg : CocharFactorsThrough I γ),
      weylLength hT γ ^ 2 = ((b (cocharLatticeOf I γ hg) (cocharLatticeOf I γ hg) : ℤ) : ℝ) := fun γ hγ => by rw [hb, weylLength_sq hT γ hγ]
  obtain ⟨γ, hγ⟩ := hm.exists_isOptimalFor hT hbs hb' hN hNb hpos
  refine ⟨γ, fun h hh => ?_, fun p hp hle => ?_⟩
  · -- `h γ h⁻¹` is optimal, of the same length as `γ`
    have hNc' : ∀ (x : WithConv (A →ₐ[k] k)) δ, weylLength hT (cocharConj x δ) = weylLength hT δ := fun x δ => hN.2.2 _ δ
    have ho : IsOptimalFor (weylLength hT) (fun γ => leastWeightSet ρ γ Y) (cocharConj h γ) := by
      refine ⟨fun h0 => hγ.1 ?_, fun γ' hγ' => ?_⟩
      · have := congrArg (cocharConj h⁻¹) h0
        rw [cocharConj_cocharConj, inv_mul_cancel, cocharConj_one] at this
        rw [this]
        refine cocharacter_ext_cocharEval fun t => ?_
        rw [cocharEval_cocharConj, cocharEval_trivialCocharacter]; group
      · have := hγ.2 γ' hγ'
        change _ ≤ ((leastWeightSet ρ (cocharConj h γ) Y : ℤ) : ℝ) / weylLength hT (cocharConj h γ)
        rw [hinv h hh, hNc']
        exact this
    obtain ⟨p, hp, hpγ⟩ := (hm.parSubgroup_eq_of_isOptimalFor hred hT hb' hN hNb hpos hγ ho).2 (hNc' h γ).symm
    have hl : p⁻¹ * h ∈ leviSubgroup k k γ := by
      rw [mem_leviSubgroup_iff_commute]
      intro s
      have h2 := congrArg (fun c => cocharEval (k := k) c s) hpγ
      simp only [cocharEval_cocharConj] at h2
      have h3 := congrArg (fun x => p⁻¹ * x * h) h2
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h3
      simp only [mul_assoc]
      exact h3
    have := mul_mem hp (leviSubgroup_le_parSubgroup γ k hl)
    rwa [mul_inv_cancel_left] at this
  · -- an optimal cocharacter does not centralise `N`
    have ho := hm.isOptimalFor_cocharConj hN hγ hp
    obtain ⟨δ₀, hδ₀⟩ := hpos
    have hδ₀0 : δ₀ ≠ trivialCocharacter k _ := hm.ne_trivial hδ₀
    have h2 := ho.2 δ₀ hδ₀0
    have h3 : leastWeightSet ρ (cocharConj p γ) Y ≤ 0 := by
      have hs : {n | ∀ y ∈ Y, WeightGE ρ (cocharConj p γ) n y} ⊆ Set.Iic 0 := by
        intro n hn
        obtain ⟨f, hf⟩ : ∃ f : Module.Dual k V, f (ev v) ≠ 0 := by
          by_contra! h0
          exact hev0 ((Module.forall_dual_apply_eq_zero_iff k _).1 h0)
        obtain ⟨q, hq⟩ := hn (ev v) ⟨1, one_mem H, h1⟩ f
        refine le_of_forall_mul_zpow_eq (m := 0) hf (q := q) fun t => ?_
        rw [zpow_zero, mul_one, ← hq t, hev]
        congr 2
        funext n
        rw [conjTuples_apply, (mem_leviSubgroup_iff_commute _ _).1 (hle n.2) t, mul_inv_cancel_right]
      unfold leastWeightSet
      rcases Set.eq_empty_or_nonempty {n | ∀ y ∈ Y, WeightGE ρ (cocharConj p γ) n y} with h | h
      · rw [h, Int.csSup_empty]
      · exact csSup_le h hs
    have h4 : (0 : ℝ) < leastWeightSet ρ δ₀ Y / weylLength hT δ₀ := div_pos (by exact_mod_cast hδ₀) (hN.2.1 δ₀ hδ₀0)
    have h5 : ((leastWeightSet ρ (cocharConj p γ) Y : ℤ) : ℝ) / weylLength hT (cocharConj p γ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h3) (hN.2.1 _ ho.1).le
    exact absurd (h4.trans_le h2) (not_lt.2 h5)

omit [Algebra.FiniteType k A] [IsDomain A] in
/-- If `x` commutes with `c` and `σ(t) = c(t)ᵐ d(t)`, then `x ∈ P_σ` iff `x ∈ P_d`. -/
lemma mem_parSubgroup_iff_of_commute {c d σ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {m : ℕ}
    (hσ : ∀ t : kˣ, cocharEval (k := k) σ t = cocharEval (k := k) c t ^ m * cocharEval (k := k) d t)
    (hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t = cocharEval (k := k) d t * cocharEval (k := k) c s)
    {x : WithConv (A →ₐ[k] k)} (hx : x ∈ leviSubgroup k k c) : x ∈ parSubgroup k k σ ↔ x ∈ parSubgroup k k d := by
  have h : orbitHom k k σ x = orbitHom k k d x := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    rw [← sub_eq_zero]
    apply eq_zero_of_forall_laurentEvalT_eq_zero
    intro t
    have h1 : cocharEval (k := k) σ t * x * (cocharEval (k := k) σ t)⁻¹ = cocharEval (k := k) d t * x * (cocharEval (k := k) d t)⁻¹ := by
      have e1 : Commute (cocharEval (k := k) c t ^ m) x := Commute.pow_left ((mem_leviSubgroup_iff_commute c x).mp hx t) m
      have e2 : Commute (cocharEval (k := k) c t ^ m) (cocharEval (k := k) d t) := Commute.pow_left (hcd t t) m
      rw [hσ, e2.eq, mul_inv_rev]
      calc _ = cocharEval (k := k) d t * (cocharEval (k := k) c t ^ m * x) * (cocharEval (k := k) c t ^ m)⁻¹ * (cocharEval (k := k) d t)⁻¹ := by group
        _ = _ := by rw [e1.eq]; group
    rw [← convPost_laurentEvalT_orbitHom, ← convPost_laurentEvalT_orbitHom] at h1
    have h2 := congrArg (fun y : WithConv (A →ₐ[k] k) => y.ofConv a) h1
    simp only [convPost_ofConv_apply] at h2
    rw [map_sub, h2, sub_self]
  unfold parSubgroup
  rw [Subgroup.mem_comap, Subgroup.mem_comap, h]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
lemma mem_leviSubgroup_cocharConj_iff' [IsAlgClosed k] (h x : WithConv (A →ₐ[k] k)) (l : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    x ∈ leviSubgroup k k (cocharConj h l) ↔ h⁻¹ * x * h ∈ leviSubgroup k k l := by
  rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_cocharConj_iff, killsIdeal_levi_iff]

/-- A `G`-completely reducible subgroup of `P_c(k)` centralises some `P_c`-conjugate of `c`. -/
lemma exists_le_leviSubgroup_cocharConj (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {H : Subgroup (WithConv (A →ₐ[k] k))}
    (hH : IsGCompletelyReducible k A (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hc : H ≤ parSubgroup k k c) :
    ∃ u ∈ uniSubgroup k k c, H ≤ leviSubgroup k k (cocharConj u c) := by
  obtain ⟨u, hu, hH'⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred c hc hH
  exact ⟨u, hu, fun h hh => (mem_leviSubgroup_cocharConj_iff' u h c).2 (hH' h hh)⟩

omit [Algebra.FiniteType k A] [IsDomain A] in
lemma mem_parSubgroup_of_mem_uniSubgroup {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {u : WithConv (A →ₐ[k] k)} (hu : u ∈ uniSubgroup k k c) :
    u ∈ parSubgroup k k c :=
  (killsIdeal_parabolic_iff k u).1 (killsIdeal_parabolic_of_unipotent _ ((killsIdeal_unipotent_iff k u).2 hu))

/-- **Complete reducibility from the limit maps.** If for every cocharacter `c` with `N ≤ P_c(k)` the limit map `n ↦ lim_{t → 0} c(t) n c(t)⁻¹` on `N` is
conjugation by an element of `G(k)`, then `N` is `G`-completely reducible. -/
theorem isGCompletelyReducible_of_forall_limit_eq_conj (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {N : Subgroup (WithConv (A →ₐ[k] k))}
    (h : ∀ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hNc : N ≤ parSubgroup k k c),
      ∃ g : WithConv (A →ₐ[k] k), ∀ n (hn : n ∈ N), limitMapPoints c ⟨n, hNc hn⟩ = g * n * g⁻¹) :
    IsGCompletelyReducible k A (N.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  classical
  have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  -- a minimal parabolic subgroup containing `N`
  obtain ⟨_, ⟨c, rfl, hNc⟩, hmin⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : _root_.IsNoetherian A A)
    {J : Ideal A | ∃ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), J = dynamicParabolicIdeal k A c ∧ N ≤ parSubgroup k k c}
    ⟨_, trivialCocharacter k _, rfl, fun n _ => by
      rw [← mem_dynamicParabolic_mapMulEquiv_iff, dynamicParabolic_trivial]; trivial⟩
  obtain ⟨g, hg⟩ := h c hNc
  have hN₀ : conjSubgroup g N = limitImage c N := by
    ext j
    rw [mem_limitImage_iff c hNc, conjSubgroup, Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [hg x hx]; simp [MulAut.conj_apply]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [hg x hx]; simp [MulAut.conj_apply]⟩
  rw [← isGCompletelyReducible_conj_iff k A (Spec.mapMulEquiv g) _, ← map_conjSubgroup_mapMulEquiv, hN₀]
  -- the limit is irreducible in `L_c`
  let J := dynamicLeviIdeal k A c
  let X : Subgroup (WithConv ((A ⧸ J) →ₐ[k] k)) := (limitImage c N).comap (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J))
  have hX : X.map (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J)) = limitImage c N := by
    refine Subgroup.map_comap_eq_self fun x hx => ?_
    exact exists_kPointsPullHom_mk_eq J ((killsIdeal_levi_iff k x).2 (limitImage_le_leviSubgroup c N hx))
  rw [← hX]
  refine isGCompletelyReducible_of_levi c hred X (isGCompletelyReducible_of_isGIrreducible k _ fun d₀ hd₀ => ?_)
  obtain ⟨d, hd, rfl⟩ : ∃ d hd, cocharRestrict J d hd = d₀ :=
    ⟨_, _, cocharRestrict_cocharOfQuotient J d₀ (cocharFactorsThrough_cocharOfQuotient_self J d₀)⟩
  have hiff : ∀ y : WithConv ((A ⧸ J) →ₐ[k] k), Spec.mapMulEquiv y ∈ dynamicParabolic k (A ⧸ J) (cocharRestrict J d hd) ↔
      kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) y ∈ parSubgroup k k d := fun y => by
    rw [mem_dynamicParabolic_mapMulEquiv_iff, ← killsIdeal_parabolic_iff, ← map_mk_dynamicParabolicIdeal (J := J) d hd, killsIdeal_map_mk_iff_pull,
      killsIdeal_parabolic_iff]
  have hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t = cocharEval (k := k) d t * cocharEval (k := k) c s := fun s t =>
    (mem_leviSubgroup_iff_commute c _).mp ((killsIdeal_levi_iff k _).mp ((cocharFactorsThrough_iff_forall_cocharEval _ d).mp hd t)) s
  obtain ⟨T, hT, c', d', -, -, m, hm⟩ := BMR.exists_dynamicParabolic_nsmul_add_eq_of_commute c d hcd
  obtain ⟨hσ, hPσ, -, hle⟩ := hm m le_rfl
  set σ := T.cocharacter k (m • c' + d')
  have hNσ : N ≤ parSubgroup k k σ := fun n hn => by
    have h1 : limitMapPoints c ⟨n, hNc hn⟩ ∈ limitImage c N := (mem_limitImage_iff c hNc _).2 ⟨n, hn, rfl⟩
    have h2 := limitMapPoints_mem_leviSubgroup c ⟨n, hNc hn⟩
    have h3 := limitMapPoints_inv_mul_mem_uniSubgroup c (hNc hn)
    have h4 : limitMapPoints c ⟨n, hNc hn⟩ ∈ parSubgroup k k d := by
      rw [← hX] at h1
      obtain ⟨y, hy, hy'⟩ := h1
      rw [← hy']
      exact (hiff y).1 (hd₀ ⟨y, hy, rfl⟩)
    rw [← mem_dynamicParabolic_mapMulEquiv_iff, hPσ, ← mul_inv_cancel_left (limitMapPoints c ⟨n, hNc hn⟩) n, map_mul]
    exact mul_mem (Subgroup.mem_sup_left ⟨(mem_dynamicParabolic_mapMulEquiv_iff k A d _).2 h4, (mem_dynamicLevi_mapMulEquiv_iff k A c _).2 h2⟩)
      (Subgroup.mem_sup_right ((mem_dynamicUnipotent_mapMulEquiv_iff k A c _).2 h3))
  have hJ : dynamicParabolicIdeal k A c = dynamicParabolicIdeal k A σ := by
    have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A σ) := isDomain_dynamicParabolic σ
    have h1 : dynamicParabolicIdeal k A c ≤ dynamicParabolicIdeal k A σ := le_of_forall_killsIdeal (k := k) _ _ fun g hg => by
      rw [killsIdeal_parabolic_iff_mem] at hg ⊢
      exact hle hg
    exact h1.eq_of_not_lt (hmin _ ⟨σ, rfl, hNσ⟩)
  rw [eq_top_iff]
  intro y _
  obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := k)).surjective y
  have hyL := (killsIdeal_levi_iff k _).1 (killsIdeal_kPointsPullHom_mk J y)
  rw [hiff, ← mem_parSubgroup_iff_of_commute hσ hcd hyL, ← killsIdeal_parabolic_iff, ← hJ, killsIdeal_parabolic_iff]
  exact leviSubgroup_le_parSubgroup c k hyL

/-- **Normal subgroups of `G`-completely reducible subgroups** (Bate–Martin–Röhrle, Invent. Math. 161 (2005), Theorem 3.10). Let `G` be connected
reductive, `H ≤ G(k)` a `G`-completely reducible subgroup and `N` a normal subgroup of `H`. Then `N` is `G`-completely reducible. The subgroups are
abstract; `N` need not be closed. -/
theorem isGCompletelyReducible_of_normalizes (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {N H : Subgroup (WithConv (A →ₐ[k] k))}
    (hNH : N ≤ H) (hHN : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N)
    (hH : IsGCompletelyReducible k A (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A (N.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_forall_limit_eq_conj hred fun c hNc => ?_
  by_contra hlim
  obtain ⟨γ, hHγ, hγ⟩ := exists_cochar_of_normalizes hred N H hHN c hNc hlim
  obtain ⟨u, hu, hle⟩ := exists_le_leviSubgroup_cocharConj hred hH hHγ
  exact hγ u (mem_parSubgroup_of_mem_uniSubgroup hu) (hNH.trans hle)

/-- **The named proposition `NormalSubgroupGCROfGCR k A` holds** for `G = Spec A` connected. -/
theorem normalSubgroupGCROfGCR : NormalSubgroupGCROfGCR k A := fun hred _ _ _ _ hNH hHN hH => isGCompletelyReducible_of_normalizes hred hNH hHN hH

/-! ### Unipotent subgroups; the identity component of a completely reducible subgroup -/

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
private lemma mem_par_conj [IsAlgClosed k] (h x : WithConv (A →ₐ[k] k)) (l : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    x ∈ parSubgroup k k (cocharConj h l) ↔ h⁻¹ * x * h ∈ parSubgroup k k l := by
  rw [← killsIdeal_parabolic_iff, killsIdeal_dynamicParabolicIdeal_cocharConj_iff, killsIdeal_parabolic_iff]

omit [Algebra.FiniteType k A] [IsDomain A] in
private lemma mem_uni_conj (h x : WithConv (A →ₐ[k] k)) (l : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    x ∈ uniSubgroup k k (cocharConj h l) ↔ h⁻¹ * x * h ∈ uniSubgroup k k l := by
  rw [← killsIdeal_unipotent_iff, dynamicUnipotentIdeal_cocharConj, killsIdeal_comap_conjAlgEquiv_iff, killsIdeal_unipotent_iff]

omit [Algebra.FiniteType k A] [IsDomain A] in
private lemma eq_one_of_par_neg {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {x : WithConv (A →ₐ[k] k)} (h : x ∈ parSubgroup k k c)
    (h' : x ∈ uniSubgroup k k c.neg) : x = 1 := by
  have h1 := mem_leviSubgroup_of_mem_parSubgroup_neg c h (mem_parSubgroup_of_mem_uniSubgroup h')
  exact eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c.neg (by rw [leviSubgroup_neg]; exact h1) h'

/-- A connected unipotent closed subgroup which is `G`-completely reducible is trivial. -/
theorem eq_one_of_isUnipotent_of_isGCompletelyReducible (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (R : Ideal A) [R.IsHopfIdeal k]
    [IsDomain (A ⧸ R)] (hU : IsUnipotent k ((Spec ↧(A ⧸ R)).asOver (Spec ↧k)))
    (hR : IsGCompletelyReducible k A ((killSubgroup (k := k) R).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    ∀ x ∈ killSubgroup (k := k) R, x = 1 := by
  obtain ⟨I, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨y, hy⟩ := exists_isRegularCochar I hT.isTorus
  obtain ⟨ν, hν, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  have hB := isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar I hred hT ν hν hy
  obtain ⟨I_B, hI_B, hle⟩ := exists_borelIdeal_le_of_solvable (k := k) R (isSolvable_of_isUnipotent hU)
  obtain ⟨g, rfl⟩ := borelIdeals_conjugate hB hI_B
  have hRP : killSubgroup (k := k) R ≤ parSubgroup k k (cocharConj g ν) := fun x hx => by
    rw [mem_par_conj, ← killsIdeal_parabolic_iff, ← killsIdeal_comap_conjAlgEquiv_iff]
    exact fun a ha => (mem_killSubgroup_iff R x).1 hx a (hle ha)
  obtain ⟨u, -, hu⟩ := exists_le_leviSubgroup_cocharConj hred hR hRP
  intro x hx
  have h1 := hu hx
  rw [cocharConj_cocharConj, mem_leviSubgroup_cocharConj_iff', ← killsIdeal_levi_iff, dynamicLeviIdeal_eq_of_isRegularCochar I hred hT ν hν hy] at h1
  have h2 := isSemisimplePoint_of_killsIdeal_isTorus I hT.isTorus h1
  have h3 : IsUnipotentPoint ((u * g)⁻¹ * x * (u * g)) := by
    have := isUnipotentPoint_conj (u * g)⁻¹ (isUnipotentPoint_of_killsIdeal hU ((mem_killSubgroup_iff R x).1 hx))
    rwa [inv_inv] at this
  have h4 := eq_one_of_isSemisimplePoint_of_isUnipotentPoint h2 h3
  calc x = (u * g) * ((u * g)⁻¹ * x * (u * g)) * (u * g)⁻¹ := by group
    _ = 1 := by rw [h4]; group

omit [IsDomain A] in
/-- A closed subgroup is reductive if the points of its unipotent radical are trivial. -/
lemma isReductive_of_forall_unipotentRadical_eq_one (J : Ideal A) [J.IsHopfIdeal k] [_root_.IsReduced (A ⧸ J)]
    (h : ∀ x ∈ killSubgroup (k := k) (unipotentRadicalIdealOf (k := k) J), x = 1) : IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) := by
  have _ : IsDomain (A ⧸ unipotentRadicalIdealOf (k := k) J) := isDomain_quotient_unipotentRadicalIdealOf J
  rw [isReductive_iff_unipotentRadicalIdealOf_eq]
  refine le_antisymm (fun a ha => killsIdeal_one (k := k) _ a ha) (le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_)
  rw [h x ((mem_killSubgroup_iff _ x).2 hx)]
  exact fun a ha => ha

private lemma isReductive_closureIdentity_of_closed (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {H : Subgroup (WithConv (A →ₐ[k] k))} (hHc : IsZariskiClosedPoints H)
    (hH : IsGCompletelyReducible k A (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsReductive k ((Spec ↧(A ⧸ closureIdentityIdeal H)).asOver (Spec ↧k)) := by
  set J := closureIdentityIdeal H with hJ
  have _ : IsDomain (A ⧸ unipotentRadicalIdealOf (k := k) J) := isDomain_quotient_unipotentRadicalIdealOf J
  have hJH : killSubgroup (k := k) J ≤ H := fun x hx => mem_of_mem_killSubgroup_closureIdentityIdeal hHc hx
  have hJcr := isGCompletelyReducible_of_normalizes hred hJH
    (fun h hh n hn => conj_mem_killSubgroup_closureIdentityIdeal (fun s hs => mul_mem (mul_mem hh hs) (inv_mem hh)) hn) hH
  refine isReductive_of_forall_unipotentRadical_eq_one J
    (eq_one_of_isUnipotent_of_isGCompletelyReducible hred _ (isUnipotent_unipotentRadicalIdealOf J) ?_)
  refine isGCompletelyReducible_of_normalizes hred (H := killSubgroup (k := k) J) (fun x hx => ?_) (fun h hh n hn => ?_) hJcr
  · exact (mem_killSubgroup_iff _ x).2 fun a ha => (mem_killSubgroup_iff _ x).1 hx a (le_unipotentRadicalIdealOf J ha)
  · exact (mem_killSubgroup_iff _ _).2 (killsIdeal_unipotentRadicalIdealOf_conj J ((mem_killSubgroup_iff _ _).1 hh) ((mem_killSubgroup_iff _ _).1 hn))

/-- **The identity component of a `G`-completely reducible subgroup is reductive** (Serre; Bate–Martin–Röhrle, Invent. Math. 161 (2005), §2.4), for
`G` connected reductive. Here `H ≤ G(k)` is any subgroup, and the group which is reductive is the identity component of its Zariski closure. -/
theorem isReductive_closureIdentity_of_isGCompletelyReducible (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {H : Subgroup (WithConv (A →ₐ[k] k))}
    (hH : IsGCompletelyReducible k A (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsReductive k ((Spec ↧(A ⧸ closureIdentityIdeal H)).asOver (Spec ↧k)) := by
  have h := isReductive_closureIdentity_of_closed hred (isZariskiClosedPoints_killSubgroup (vanishingIdeal k A H))
    ((isGCompletelyReducible_map_iff_closure H).mp hH)
  have hv : vanishingIdeal k A (killSubgroup (k := k) (vanishingIdeal k A H)) = vanishingIdeal k A H := vanishingIdeal_killSubgroup _
  have heq : closureIdentityIdeal (killSubgroup (k := k) (vanishingIdeal k A H)) = closureIdentityIdeal H :=
    le_antisymm (closureIdentityIdeal_le _ _ (hv.le.trans (vanishingIdeal_le_closureIdentityIdeal H)) (killsIdeal_one (k := k) _))
      (closureIdentityIdeal_le _ _ (hv.ge.trans (vanishingIdeal_le_closureIdentityIdeal _)) (killsIdeal_one (k := k) _))
  have key : ∀ (I I' : Ideal A) [I.IsHopfIdeal k] [I'.IsHopfIdeal k], I = I' →
      IsReductive k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) → IsReductive k ((Spec ↧(A ⧸ I')).asOver (Spec ↧k)) := by
    intro I I' _ _ e hI
    subst e
    exact hI
  exact key _ _ heq h

/-- **The named proposition `IdentityComponentReductiveOfGCR k A` holds** for `G = Spec A` connected. -/
theorem identityComponentReductiveOfGCR : IdentityComponentReductiveOfGCR k A := fun hred _ _ hK =>
  isReductive_closureIdentity_of_isGCompletelyReducible hred hK

/-! ### The centraliser of a completely reducible subgroup -/

omit [IsDomain A] [IsAlgClosed k] [Algebra.FiniteType k A] in
private lemma exists_ofConv_mul_mul (u p : WithConv (A →ₐ[k] k)) (f : A) :
    ∃ a : A, ∀ y : WithConv (A →ₐ[k] k), (u * y * p).ofConv f = y.ofConv a := by
  refine ⟨leftTransAlgHom u (rightTransAlgHom p f), fun y => ?_⟩
  have h1 : ∀ (x z : WithConv (A →ₐ[k] k)) (b : A), (x * z).ofConv b = z.ofConv (leftTransAlgHom x b) := fun x z b => by
    let 𝓡 := Coalgebra.Repr.arbitrary k b
    change _ = z.ofConv ((leftTransAlgHom x).toLinearMap b)
    rw [leftTransAlgHom_toLinearMap, AlgHom.convMul_apply]
    simp only [LinearMap.comp_apply]
    rw [← 𝓡.eq]
    simp
  have h2 : ∀ (x z : WithConv (A →ₐ[k] k)) (b : A), (x * z).ofConv b = x.ofConv (rightTransAlgHom z b) := fun x z b => by
    let 𝓡 := Coalgebra.Repr.arbitrary k b
    change _ = x.ofConv ((rightTransAlgHom z).toLinearMap b)
    rw [rightTransAlgHom_toLinearMap, AlgHom.convMul_apply]
    simp only [LinearMap.comp_apply]
    rw [← 𝓡.eq]
    simp [mul_comm]
  rw [h2, h1]

omit [IsDomain A] in
/-- **`U_c` lies in the open cell `P_b U_{-b}`** if the cocharacters `b` and `c` commute. -/
theorem exists_mul_of_mem_uniSubgroup [_root_.IsReduced A] {b c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hbc : ∀ t, cocharEval (k := k) c t ∈ leviSubgroup k k b) {w : WithConv (A →ₐ[k] k)} (hw : w ∈ uniSubgroup k k c) :
    ∃ q ∈ parSubgroup k k b, ∃ s ∈ uniSubgroup k k b.neg, w = q * s := by
  obtain ⟨f, hf0, hf⟩ := exists_ne_zero_forall_mem_cell b
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : WithConv (A →ₐ[k] k), g₀.ofConv f ≠ 0 := by
    by_contra! h
    have : _root_.IsReduced (A ⧸ (⊥ : Ideal A)) := isReduced_of_injective (RingEquiv.quotientBot A) (RingEquiv.quotientBot A).injective
    have h1 : Ideal.span {f} ≤ (⊥ : Ideal A) := le_of_forall_killsIdeal (k := k) _ _ fun g _ => (killsIdeal_span_iff _ _).2 fun x hx => by
      rw [Set.mem_singleton_iff.1 hx]; exact h g
    exact hf0 ((Submodule.mem_bot A).1 (h1 (Ideal.mem_span_singleton_self f)))
  obtain ⟨u₀, hu₀, p₀, hp₀, rfl⟩ := hf g₀ hg₀
  obtain ⟨a, ha⟩ := exists_ofConv_mul_mul u₀ p₀ f
  have hwP := mem_parSubgroup_of_mem_uniSubgroup (inv_mem hw)
  obtain ⟨q, hq1, hq2⟩ := exists_polynomial_tupleFun c (Q := Unit) (coord_mem_tupleFun () a) (fun _ => w⁻¹) fun _ => hwP
  have hlim : limitMapPoints c ⟨w⁻¹, hwP⟩ = 1 := by
    apply (Spec.mapMulEquiv (R := k) (S := A) (T := k)).injective
    rw [mapMulEquiv_limitMapPoints, map_one]
    exact ((mem_dynamicUnipotent_iff k A c _).1 ((mem_dynamicUnipotent_mapMulEquiv_iff k A c _).2 (inv_mem hw))).2
  have hq0 : q.eval 0 ≠ 0 := by
    rw [← hq2]
    change (limitMapPoints c ⟨w⁻¹, hwP⟩).ofConv a ≠ 0
    rw [hlim, ← ha, mul_one]; exact hg₀
  obtain ⟨t, ht⟩ : ∃ t : kˣ, q.eval (t : k) ≠ 0 := by
    by_contra! h
    refine hq0 ?_
    have : q = 0 := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : k)).infinite_compl.mono fun t ht => ?_)
      rw [Set.mem_setOf_eq, Polynomial.eval_zero]
      exact h (Units.mk0 t ht)
    rw [this, Polynomial.eval_zero]
  set y := cocharEval (k := k) c t * w⁻¹ * (cocharEval (k := k) c t)⁻¹ with hy
  have h1 : (u₀ * y * p₀).ofConv f ≠ 0 := by
    rw [ha]
    have : y.ofConv a = q.eval (t : k) := hq1 t
    rw [this]; exact ht
  obtain ⟨u', hu', p', hp', h2⟩ := hf _ h1
  have hcb := hbc t
  have hcb' : cocharEval (k := k) c t ∈ leviSubgroup k k b.neg := by rw [leviSubgroup_neg]; exact hcb
  refine ⟨(cocharEval (k := k) c t)⁻¹ * (p₀ * p'⁻¹) * cocharEval (k := k) c t, ?_, (cocharEval (k := k) c t)⁻¹ * (u'⁻¹ * u₀) * (cocharEval (k := k) c t)⁻¹⁻¹, ?_, ?_⟩
  · have h3 := leviSubgroup_le_parSubgroup b k hcb
    exact mul_mem (mul_mem (inv_mem h3) (mul_mem hp₀ (inv_mem hp'))) h3
  · exact conj_mem_uniSubgroup_of_mem_parSubgroup _ (inv_mem (leviSubgroup_le_parSubgroup b.neg k hcb')) (mul_mem (inv_mem hu') hu₀)
  · have h3 : y = u₀⁻¹ * (u' * p') * p₀⁻¹ := by rw [← h2]; group
    have h4 : w = (cocharEval (k := k) c t)⁻¹ * y⁻¹ * cocharEval (k := k) c t := by rw [hy]; group
    rw [h4, h3]; group

/-- **The centraliser of a `G`-completely reducible subgroup has no unipotent part in a parabolic subgroup containing it.** Let `X` be `G`-completely
reducible, centralised by the cocharacter `σ`, with `C_G(X) ≤ P_σ`. Then `C_G(X) ∩ U_σ = 1`.

Proof. Let `u ∈ C_G(X) ∩ U_σ`, `P⁻ = P_{-σ}` and `Q = u P⁻ u⁻¹`; then `X ≤ P⁻ ∩ Q`. Let `a`, `b` be commuting cocharacters with `P_a = P⁻`, `P_b = Q`. As `X` is
`G`-completely reducible and contained in `P_c`, `c = m a + b`, some `w ∈ U_c` has `w⁻¹ X w ≤ L_a ∩ L_b`. Write `w = q s` with `q ∈ P_b`, `s ∈ U_{-b}`; then
`z = q s q⁻¹` centralises `X`. Since `C_G(X) ∩ P⁻ ≤ L_σ`, the cocharacters `w · a` and `w · b` commute with `σ`; this gives `z = u⁻¹`, `Q = P⁻` and `u = 1`. -/
theorem eq_one_of_mem_uniSubgroup_of_centralizer_le (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {X : Subgroup (WithConv (A →ₐ[k] k))}
    (hX : IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    {σ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hXσ : X ≤ leviSubgroup k k σ)
    (hZσ : Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k))) ≤ parSubgroup k k σ) {u : WithConv (A →ₐ[k] k)}
    (hu : u ∈ uniSubgroup k k σ) (huZ : u ∈ Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k)))) : u = 1 := by
  classical
  set Z := Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k))) with hZ
  have hZm : ∀ {z}, z ∈ Z ↔ ∀ x ∈ X, z⁻¹ * x * z = x := fun {z} => by
    rw [hZ, Subgroup.mem_centralizer_iff]
    refine forall₂_congr fun x _ => ?_
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  have huP := mem_parSubgroup_of_mem_uniSubgroup hu
  have hσZ : ∀ t, cocharEval (k := k) σ t ∈ Z := fun t => hZm.2 fun x hx => by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]; exact ((mem_leviSubgroup_iff_commute σ x).1 (hXσ hx) t).symm
  have hLU : ∀ {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {x}, x ∈ leviSubgroup k k c → x ∈ uniSubgroup k k c → x = 1 := fun {c _} h h' =>
    eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c h h'
  have hLn : ∀ {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {x}, x ∈ leviSubgroup k k c → x ∈ parSubgroup k k c.neg := fun {c _} h =>
    leviSubgroup_le_parSubgroup c.neg k (by rw [leviSubgroup_neg]; exact h)
  -- `C_G(X) ∩ P⁻ ≤ L_σ`
  have F1 : ∀ y ∈ Z, y ∈ parSubgroup k k σ.neg → y ∈ leviSubgroup k k σ := by
    intro y hy hyP
    have h1 : y ∈ parSubgroup k k σ := hZσ hy
    exact mem_leviSubgroup_of_mem_parSubgroup_neg σ h1 hyP
  -- commuting cocharacters `a₁`, `b₁` with parabolic subgroups `P⁻` and `Q`
  obtain ⟨I, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨g, p, hp, q₀, hq₀, hpT, hqT⟩ := exists_common_maxTorus I hred hT σ.neg (cocharConj u σ.neg)
  set a₁ := cocharConj p σ.neg with ha₁
  set b₁ := cocharConj q₀ (cocharConj u σ.neg) with hb₁
  have hPa : parSubgroup k k a₁ = parSubgroup k k σ.neg := parSubgroup_cocharConj_of_mem hp
  have hPb : ∀ x, x ∈ parSubgroup k k b₁ ↔ u⁻¹ * x * u ∈ parSubgroup k k σ.neg := fun x => by
    rw [hb₁, parSubgroup_cocharConj_of_mem hq₀, mem_par_conj]
  have hab : ∀ s t : kˣ, cocharEval (k := k) a₁ s * cocharEval (k := k) b₁ t = cocharEval (k := k) b₁ t * cocharEval (k := k) a₁ s := by
    intro s t
    have h1 := mul_comm_of_killsIdeal_isTorus I hT.isTorus ((cocharFactorsThrough_iff_forall_cocharEval I _).1 hpT s)
      ((cocharFactorsThrough_iff_forall_cocharEval I _).1 hqT t)
    rw [cocharEval_cocharConj g a₁, cocharEval_cocharConj g b₁] at h1
    have h2 := congrArg (fun x => g⁻¹ * x * g) h1
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h2
  have haLb : ∀ s, cocharEval (k := k) a₁ s ∈ leviSubgroup k k b₁ := fun s => (mem_leviSubgroup_iff_commute _ _).2 fun t => (hab s t).symm
  have hbLa : ∀ t, cocharEval (k := k) b₁ t ∈ leviSubgroup k k a₁ := fun t => (mem_leviSubgroup_iff_commute _ _).2 fun s => hab s t
  obtain ⟨T, hTc, a', b', -, -, m, hm⟩ := BMR.exists_dynamicParabolic_nsmul_add_eq_of_commute a₁ b₁ hab
  obtain ⟨hc, hPc, hLc, hle⟩ := hm m le_rfl
  set c := T.cocharacter k (m • a' + b')
  -- `X ≤ P_c`
  have hXa : X ≤ parSubgroup k k a₁ := fun x hx => by rw [hPa]; exact hLn (hXσ hx)
  have hXb : X ≤ parSubgroup k k b₁ := fun x hx => by rw [hPb, hZm.1 huZ x hx]; exact hLn (hXσ hx)
  have hXc : X ≤ parSubgroup k k c := fun x hx => by
    obtain ⟨l, hl, hlb, hlu⟩ := BMR.exists_limit_mem a₁ (dynamicParabolicIdeal k A b₁) ((killsIdeal_parabolic_iff k x).2 (hXa hx)) fun s =>
      (killsIdeal_parabolic_iff k _).2 (mul_mem (mul_mem (leviSubgroup_le_parSubgroup b₁ k (haLb s)) (hXb hx))
        (inv_mem (leviSubgroup_le_parSubgroup b₁ k (haLb s))))
    rw [← mem_dynamicParabolic_mapMulEquiv_iff, hPc, ← mul_inv_cancel_left l x, map_mul]
    exact mul_mem (Subgroup.mem_sup_left ⟨(killsIdeal_parabolic_iff_mem _ _).1 hlb, (killsIdeal_levi_iff_mem _ _).1 hl⟩)
      (Subgroup.mem_sup_right ((killsIdeal_unipotent_iff_mem _ _).1 hlu))
  obtain ⟨w, hw, hwX⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred c hXc hX
  have hwa : ∀ x ∈ X, w⁻¹ * x * w ∈ leviSubgroup k k a₁ ∧ w⁻¹ * x * w ∈ leviSubgroup k k b₁ := fun x hx => by
    have h1 := (mem_dynamicLevi_mapMulEquiv_iff k A c _).2 (hwX x hx)
    rw [hLc] at h1
    exact ⟨(mem_dynamicLevi_mapMulEquiv_iff k A a₁ _).1 h1.1, (mem_dynamicLevi_mapMulEquiv_iff k A b₁ _).1 h1.2⟩
  have hwP : w ∈ parSubgroup k k a₁ := (mem_dynamicParabolic_mapMulEquiv_iff k A a₁ w).1
    (hle ((mem_dynamicParabolic_mapMulEquiv_iff k A c w).2 (mem_parSubgroup_of_mem_uniSubgroup hw)))
  -- `w = q s` in the open cell of `b₁`
  obtain ⟨q, hq, s, hs, hwqs⟩ := exists_mul_of_mem_uniSubgroup (b := b₁) (c := c) (fun t => by
    rw [hc]
    exact mul_mem (pow_mem (haLb t) m) (mem_leviSubgroup_cocharEval b₁ t)) hw
  have hql : ∀ x ∈ X, q⁻¹ * x * q = w⁻¹ * x * w := by
    intro x hx
    have hl := (hwa x hx).2
    have h1 : (q⁻¹ * x * q) * (w⁻¹ * x * w)⁻¹ = s * ((w⁻¹ * x * w) * s⁻¹ * (w⁻¹ * x * w)⁻¹) := by rw [hwqs]; group
    have h2 : (q⁻¹ * x * q) * (w⁻¹ * x * w)⁻¹ = 1 := by
      refine eq_one_of_par_neg (c := b₁) ?_ ?_
      · exact mul_mem (mul_mem (mul_mem (inv_mem hq) (hXb hx)) hq) (inv_mem (leviSubgroup_le_parSubgroup b₁ k hl))
      · rw [h1]
        exact mul_mem hs (conj_mem_uniSubgroup_of_mem_parSubgroup _ (hLn hl) (inv_mem hs))
    exact mul_inv_eq_one.1 h2
  set z := q * s * q⁻¹ with hz
  have hzq : z * q = w := by rw [hz, hwqs]; group
  have hzZ : z ∈ Z := hZm.2 fun x hx => by
    have h1 := hql x hx
    have h2 : z⁻¹ * x * z = q * (w⁻¹ * x * w) * q⁻¹ := by rw [← hzq]; group
    rw [h2, ← h1]; group
  -- the cocharacters `b = q · b₁`, `a = w · a₁`, `b' = w · b₁ = z · b` centralise `X`
  have hconjZ : ∀ (r : WithConv (A →ₐ[k] k)) (d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))), (∀ x ∈ X, r⁻¹ * x * r ∈ leviSubgroup k k d) →
      ∀ t, r * cocharEval (k := k) d t * r⁻¹ ∈ Z := fun r d h t => hZm.2 fun x hx => by
    have h1 := (mem_leviSubgroup_iff_commute d _).1 (h x hx) t
    have h2 : (r * cocharEval (k := k) d t * r⁻¹)⁻¹ * x * (r * cocharEval (k := k) d t * r⁻¹) =
        r * (cocharEval (k := k) d t)⁻¹ * ((r⁻¹ * x * r) * cocharEval (k := k) d t) * r⁻¹ := by group
    rw [h2, ← h1]; group
  have hbZ : ∀ t, q * cocharEval (k := k) b₁ t * q⁻¹ ∈ Z := hconjZ q b₁ fun x hx => by rw [hql x hx]; exact (hwa x hx).2
  have hb'Z : ∀ t, w * cocharEval (k := k) b₁ t * w⁻¹ ∈ Z := hconjZ w b₁ fun x hx => (hwa x hx).2
  -- `u⁻¹ b(t) u ∈ L_σ`
  have hbu : ∀ t, u⁻¹ * (q * cocharEval (k := k) b₁ t * q⁻¹) * u ∈ leviSubgroup k k σ := fun t => by
    refine F1 _ (mul_mem (mul_mem (inv_mem huZ) (hbZ t)) huZ) ((hPb _).1 ?_)
    exact mul_mem (mul_mem hq (leviSubgroup_le_parSubgroup b₁ k (mem_leviSubgroup_cocharEval b₁ t))) (inv_mem hq)
  -- `b'(t) ∈ L_σ`
  have hb'σ : ∀ t, w * cocharEval (k := k) b₁ t * w⁻¹ ∈ leviSubgroup k k σ := fun t => by
    refine F1 _ (hb'Z t) ?_
    rw [← hPa]
    exact mul_mem (mul_mem hwP (leviSubgroup_le_parSubgroup a₁ k (hbLa t))) (inv_mem hwP)
  -- `z ∈ U_σ`
  have hzb : z ∈ uniSubgroup k k (cocharConj q b₁).neg := by
    rw [cocharConj_neg, mem_uni_conj]
    rwa [show q⁻¹ * z * q = s by rw [hz]; group]
  have hzσ : z ∈ uniSubgroup k k σ := by
    have hz₁ : u⁻¹ * z * u ∈ parSubgroup k k σ := mul_mem (mul_mem (inv_mem huP) (hZσ hzZ)) huP
    obtain ⟨l, hl, hlJ, hlu⟩ := BMR.exists_limit_mem (cocharConj u σ) (dynamicUnipotentIdeal k A (cocharConj q b₁).neg)
      ((killsIdeal_parabolic_iff k z).2 ((mem_par_conj u z σ).2 hz₁)) fun t => by
        refine (killsIdeal_unipotent_iff k _).2 (conj_mem_uniSubgroup_of_mem_parSubgroup _ (hLn ?_) hzb)
        rw [mem_leviSubgroup_iff_commute]
        intro t'
        have h1 := (mem_leviSubgroup_iff_commute σ _).1 (hbu t') t
        have h2 := congrArg (fun x => u * x * u⁻¹) h1
        rw [cocharEval_cocharConj q b₁, cocharEval_cocharConj u σ]
        simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at h2 ⊢
        exact h2.symm
    have hl1 : l = 1 := by
      refine eq_one_of_par_neg (c := cocharConj q b₁) ?_ ((killsIdeal_unipotent_iff k l).1 hlJ)
      rw [parSubgroup_cocharConj_of_mem hq, hPb]
      exact hLn ((mem_leviSubgroup_cocharConj_iff' u l σ).1 ((killsIdeal_levi_iff k l).1 hl))
    rw [hl1, inv_one, one_mul, killsIdeal_unipotent_iff, mem_uni_conj] at hlu
    have := mul_mem (mul_mem hu hlu) (inv_mem hu)
    rwa [show u * (u⁻¹ * z * u) * u⁻¹ = z by group] at this
  -- `v = z u` commutes with `b'`, hence is `1`
  have hv : z * u ∈ uniSubgroup k k σ := mul_mem hzσ hu
  have hvb : ∀ t, (z * u)⁻¹ * (w * cocharEval (k := k) b₁ t * w⁻¹) * (z * u) = w * cocharEval (k := k) b₁ t * w⁻¹ := fun t => by
    set β := w * cocharEval (k := k) b₁ t * w⁻¹ with hβ
    have h1 : (z * u)⁻¹ * β * (z * u) = u⁻¹ * (q * cocharEval (k := k) b₁ t * q⁻¹) * u := by rw [hβ, ← hzq]; group
    have h2 : (z * u)⁻¹ * β * (z * u) * β⁻¹ = 1 := by
      refine hLU (c := σ) (mul_mem (h1 ▸ hbu t) (inv_mem (hb'σ t))) ?_
      rw [show (z * u)⁻¹ * β * (z * u) * β⁻¹ = (z * u)⁻¹ * (β * (z * u) * β⁻¹) by group]
      exact mul_mem (inv_mem hv) (conj_mem_uniSubgroup_of_mem_parSubgroup _ (leviSubgroup_le_parSubgroup σ k (hb'σ t)) hv)
    exact mul_inv_eq_one.1 h2
  have hPb' : ∀ x, x ∈ parSubgroup k k (cocharConj w b₁) ↔ (z * u)⁻¹ * x * (z * u) ∈ parSubgroup k k σ.neg := fun x => by
    rw [← hzq, ← cocharConj_cocharConj, mem_par_conj, parSubgroup_cocharConj_of_mem hq, hPb]
    rw [show u⁻¹ * (z⁻¹ * x * z) * u = (z * u)⁻¹ * x * (z * u) by group]
  have hv1 : z * u = 1 := by
    refine eq_one_of_par_neg (c := σ.neg) ?_ (by rw [show σ.neg.neg = σ from cocharacter_ext_cocharEval fun t => by
      rw [cocharEval_neg, cocharEval_neg, inv_inv]]; exact hv)
    have h1 : z * u ∈ parSubgroup k k (cocharConj w b₁) := by
      refine leviSubgroup_le_parSubgroup _ k ((mem_leviSubgroup_iff_commute _ _).2 fun t => ?_)
      rw [cocharEval_cocharConj]
      have := hvb t
      rw [mul_assoc, inv_mul_eq_iff_eq_mul] at this
      exact this
    have h2 := (hPb' _).1 h1
    rwa [inv_mul_cancel, one_mul] at h2
  -- so `Q = P⁻`
  have hσu : ∀ t, u⁻¹ * cocharEval (k := k) σ t * u ∈ leviSubgroup k k σ := fun t => by
    refine F1 _ (mul_mem (mul_mem (inv_mem huZ) (hσZ t)) huZ) ((hPb _).1 ?_)
    have h1 : w * cocharEval (k := k) σ t * w⁻¹ ∈ parSubgroup k k (cocharConj w b₁) := by
      rw [hPb', hv1, inv_one, one_mul, mul_one, ← hPa]
      refine mul_mem (mul_mem hwP ?_) (inv_mem hwP)
      rw [hPa]; exact hLn (mem_leviSubgroup_cocharEval σ t)
    rw [mem_par_conj] at h1
    rwa [show w⁻¹ * (w * cocharEval (k := k) σ t * w⁻¹) * w = cocharEval (k := k) σ t by group] at h1
  refine hLU ((mem_leviSubgroup_iff_commute σ u).2 fun t => ?_) hu
  have hσL := mem_leviSubgroup_cocharEval σ t
  have h2 : u⁻¹ * cocharEval (k := k) σ t * u * (cocharEval (k := k) σ t)⁻¹ = 1 := by
    refine hLU (c := σ) (mul_mem (hσu t) (inv_mem hσL)) ?_
    rw [show u⁻¹ * cocharEval (k := k) σ t * u * (cocharEval (k := k) σ t)⁻¹ = u⁻¹ * (cocharEval (k := k) σ t * u * (cocharEval (k := k) σ t)⁻¹) by group]
    exact mul_mem (inv_mem hu) (conj_mem_uniSubgroup_of_mem_parSubgroup _ (leviSubgroup_le_parSubgroup σ k hσL) hu)
  have h3 := mul_inv_eq_one.1 h2
  rwa [mul_assoc, inv_mul_eq_iff_eq_mul] at h3

/-- **The normaliser of a `G`-completely reducible subgroup is `G`-completely reducible** (compare Bate–Martin–Röhrle, Invent. Math. 161 (2005),
Section 3), for `G` connected reductive and any subgroup `X ≤ G(k)`. -/
theorem isGCompletelyReducible_normalizer (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {X : Subgroup (WithConv (A →ₐ[k] k))}
    (hX : IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A
      ((Subgroup.normalizer (X : Set (WithConv (A →ₐ[k] k)))).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_forall_conj_le_leviSubgroup fun c hc => ?_
  obtain ⟨r, hr, hXr⟩ := exists_le_leviSubgroup_cocharConj hred hX (Subgroup.le_normalizer.trans hc)
  set σ := cocharConj r c
  have hPσ : parSubgroup k k σ = parSubgroup k k c := parSubgroup_cocharConj_of_mem (mem_parSubgroup_of_mem_uniSubgroup hr)
  have hZ : Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k))) ≤ parSubgroup k k σ := by
    rw [hPσ]; exact (Subgroup.centralizer_le_normalizer _).trans hc
  refine ⟨r⁻¹, inv_mem hr, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  have hnP : n ∈ parSubgroup k k σ := by rw [hPσ]; exact hc hn
  obtain ⟨l, u, hl, hu, rfl⟩ := exists_levi_mul_unipotent σ ((killsIdeal_parabolic_iff k n).2 hnP)
  rw [killsIdeal_levi_iff] at hl
  rw [killsIdeal_unipotent_iff] at hu
  have huZ : u ∈ Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k))) := by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    have h1 := hXr ((Subgroup.mem_normalizer_iff.1 hn x).1 hx)
    have h2 : u * x * u⁻¹ ∈ leviSubgroup k k σ := by
      have := mul_mem (mul_mem (inv_mem hl) h1) hl
      rwa [show l⁻¹ * (l * u * x * (l * u)⁻¹) * l = u * x * u⁻¹ by group] at this
    have h3 : u * x * u⁻¹ * x⁻¹ = 1 := by
      refine eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup σ (mul_mem h2 (inv_mem (hXr hx))) ?_
      rw [show u * x * u⁻¹ * x⁻¹ = u * (x * u⁻¹ * x⁻¹) by group]
      exact mul_mem hu (conj_mem_uniSubgroup_of_mem_parSubgroup _ (leviSubgroup_le_parSubgroup σ k (hXr hx)) (inv_mem hu))
    have h4 := mul_inv_eq_one.1 h3
    exact (mul_inv_eq_iff_eq_mul.1 h4).symm
  rw [eq_one_of_mem_uniSubgroup_of_centralizer_le hred hX hXr hZ hu huZ, mul_one]
  have := (mem_leviSubgroup_cocharConj_iff' r l c).1 hl
  simpa [MulAut.conj_apply] using this

/-- **The centraliser of a `G`-completely reducible subgroup is `G`-completely reducible** (Bate–Martin–Röhrle, Invent. Math. 161 (2005),
Corollary 3.17), for `G` connected reductive and any subgroup `X ≤ G(k)`. -/
theorem isGCompletelyReducible_centralizer (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {X : Subgroup (WithConv (A →ₐ[k] k))}
    (hX : IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A
      ((Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k)))).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_normalizes hred (Subgroup.centralizer_le_normalizer _) (fun h hh z hz => ?_) (isGCompletelyReducible_normalizer hred hX)
  rw [Subgroup.mem_centralizer_iff] at hz ⊢
  intro x hx
  have h1 := hz _ ((Subgroup.mem_normalizer_iff''.1 hh x).1 hx)
  have h2 := congrArg (fun y => h * y * h⁻¹) h1
  simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, mul_one] using h2

/-- **The named proposition `CentralizerGCROfGCR k A` holds** for `G = Spec A` connected. -/
theorem centralizerGCROfGCR : CentralizerGCROfGCR k A := fun hred _ _ hK => isGCompletelyReducible_centralizer hred hK

/-- **The connected normaliser of a `G`-completely reducible subgroup is reductive** (Bate–Martin–Röhrle, Invent. Math. 161 (2005), Proposition 3.12). -/
theorem isReductive_normalizerIdentity (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {X : Subgroup (WithConv (A →ₐ[k] k))}
    (hX : IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsReductive k ((Spec ↧(A ⧸ closureIdentityIdeal (Subgroup.normalizer (X : Set (WithConv (A →ₐ[k] k)))))).asOver (Spec ↧k)) :=
  isReductive_closureIdentity_of_isGCompletelyReducible hred (isGCompletelyReducible_normalizer hred hX)

/-- **The connected centraliser `C_G(X)°` of a `G`-completely reducible subgroup is reductive.** -/
theorem isReductive_centralizerIdentity (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {X : Subgroup (WithConv (A →ₐ[k] k))}
    (hX : IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsReductive k ((Spec ↧(A ⧸ centralizerIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))).asOver (Spec ↧k)) :=
  isReductive_centralizerIdentity_of_isGCompletelyReducible centralizerGCROfGCR identityComponentReductiveOfGCR hred X hX

end GroupScheme
end AlgebraicGeometry
