/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Kempf.OrbitBoundary
import CompleteReducibility.NormalSubgroupRelative
import CompleteReducibility.OptimalCocharacterDisc

/-!
# Kempf's theorem for connected reductive groups: consequences used for complete reducibility

`G = Spec A` is an affine algebraic group over `k = k̄`. Nothing is assumed beyond the hypotheses stated.

* `kempfOptimalOfInvariantForm`: the named proposition `KempfOptimalOfInvariantForm k A` holds for `G` connected.
* `exists_polynomial_tupleFun`, `inOrbitClosure_limit`: the limit of a tuple along a cocharacter lies in the closure of its orbit under simultaneous
  conjugation.
* `eq_one_of_isUnipotent_of_isGCompletelyReducible`: a connected unipotent subgroup which is `G`-completely reducible is trivial, for `G` connected
  reductive.
* `isReductive_of_forall_unipotentRadical_eq_one`: a criterion for reductivity.
* `exists_mul_of_mem_uniSubgroup`: `U_c` lies in the open cell `P_b U_{-b}` if the cocharacters `b` and `c` commute.

The theorems on normal subgroups, normalisers and centralisers of completely reducible subgroups are in `CompleteReducibility.DisconnectedKempf`, for `G`
connected or not.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

variable (k A) in
/-- **Kempf's theorem for the length of an invariant form.** Let `G = Spec A` be connected reductive,
`T` a maximal torus, `b` a positive definite integral form on `Y(T)` invariant under the Weyl group, and `N` the
conjugation-invariant length on the cocharacters of `G` with `N(γ)² = b(γ, γ)` for `γ ∈ Y(T)`. Then
`KempfOptimal k A N`. The proof `kempfOptimalOfInvariantForm` is below.

Source: G. R. Kempf, *Instability in invariant theory*, Ann. of Math. 108 (1978), Theorem 3.4, p. 305. -/
def KempfOptimalOfInvariantForm [IsDomain A] : Prop :=
  IsReductive k (Spec[k] A) →
    ∀ (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)], IsMaxTorusIdeal k A I →
    ∀ b : LinearMap.BilinForm ℤ (CocharLattice k I),
      (∀ y z, b y z = b z y) → (∀ y, y ≠ 0 → 0 < b y y) →
      (∀ (w : WeylGroup k I) (y z : CocharLattice k I), b (w • y) (w • z) = b y z) →
    ∀ N : Cocharacter k (Spec[k] A) → ℝ, IsConjInvariantLength k A N →
      (∀ (γ : Cocharacter k (Spec[k] A)) (hg : CocharFactorsThrough I γ),
        N γ ^ 2 = ((b (cocharLatticeOf I γ hg) (cocharLatticeOf I γ hg) : ℤ) : ℝ)) →
      KempfOptimal k A N

/-- **Kempf's theorem for the length of an invariant form**: the named proposition `KempfOptimalOfInvariantForm k A` holds. -/
theorem kempfOptimalOfInvariantForm [IsDomain A] : KempfOptimalOfInvariantForm k A := fun hred _ _ _ hT _ hbs hb _ _ hN hNb =>
  kempfOptimal_of_form hred hT hbs hb hN hNb

section Limit

variable (c : Cocharacter k (Spec[k] A))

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
    rw [Set.mem_ofPred_eq, Polynomial.eval_zero]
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

omit [Algebra.FiniteType k A] [IsDomain A] in
/-- If `x` commutes with `c` and `σ(t) = c(t)ᵐ d(t)`, then `x ∈ P_σ` iff `x ∈ P_d`. -/
lemma mem_parSubgroup_iff_of_commute {c d σ : Cocharacter k (Spec[k] A)} {m : ℕ}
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

omit [Algebra.FiniteType k A] [IsDomain A] in
/-- A `G`-completely reducible subgroup of `P_c(k)` centralises some `P_c`-conjugate of `c`. -/
lemma exists_le_leviSubgroup_cocharConj (hred : IsReductive k (Spec[k] A)) {H : Subgroup (WithConv (A →ₐ[k] k))}
    (hH : IsGCompletelyReducible k A (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    {c : Cocharacter k (Spec[k] A)} (hc : H ≤ parSubgroup k k c) :
    ∃ u ∈ uniSubgroup k k c, H ≤ leviSubgroup k k (cocharConj u c) := by
  obtain ⟨u, hu, hH'⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred c hc hH
  exact ⟨u, hu, fun h hh => (mem_leviSubgroup_conj_iff u h c).2 (hH' h hh)⟩

omit [Algebra.FiniteType k A] [IsDomain A] in
omit [IsAlgClosed k] in
lemma mem_parSubgroup_of_mem_uniSubgroup {c : Cocharacter k (Spec[k] A)} {u : WithConv (A →ₐ[k] k)} (hu : u ∈ uniSubgroup k k c) :
    u ∈ parSubgroup k k c :=
  (killsIdeal_parabolic_iff k u).1 (killsIdeal_parabolic_of_unipotent _ ((killsIdeal_unipotent_iff k u).2 hu))

/-! ### Unipotent subgroups; the identity component of a completely reducible subgroup -/

omit [Algebra.FiniteType k A] [IsDomain A] in
lemma eq_one_of_par_neg {c : Cocharacter k (Spec[k] A)} {x : WithConv (A →ₐ[k] k)} (h : x ∈ parSubgroup k k c)
    (h' : x ∈ uniSubgroup k k c.neg) : x = 1 := by
  have h1 := mem_leviSubgroup_of_mem_parSubgroup_of_neg c h (mem_parSubgroup_of_mem_uniSubgroup h')
  exact eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c.neg (by rw [leviSubgroup_neg]; exact h1) h'

/-- A connected unipotent closed subgroup which is `G`-completely reducible is trivial. -/
theorem eq_one_of_isUnipotent_of_isGCompletelyReducible (hred : IsReductive k (Spec[k] A)) (R : Ideal A) [R.IsHopfIdeal k]
    [IsDomain (A ⧸ R)] (hU : IsUnipotent k (Spec[k] (A ⧸ R)))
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
    rw [mem_parSubgroup_conj_iff, ← killsIdeal_parabolic_iff, ← killsIdeal_comap_conjAlgEquiv_iff]
    exact fun a ha => (mem_killSubgroup_iff R x).1 hx a (hle ha)
  obtain ⟨u, -, hu⟩ := exists_le_leviSubgroup_cocharConj hred hR hRP
  intro x hx
  have h1 := hu hx
  rw [cocharConj_cocharConj, mem_leviSubgroup_conj_iff, ← killsIdeal_levi_iff, dynamicLeviIdeal_eq_of_isRegularCochar I hred hT ν hν hy] at h1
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
    (h : ∀ x ∈ killSubgroup (k := k) (unipotentRadicalIdealOf (k := k) J), x = 1) : IsReductive k (Spec[k] (A ⧸ J)) := by
  have _ : IsDomain (A ⧸ unipotentRadicalIdealOf (k := k) J) := isDomain_quotient_unipotentRadicalIdealOf J
  rw [isReductive_iff_unipotentRadicalIdealOf_eq]
  refine le_antisymm (fun a ha => killsIdeal_one (k := k) _ a ha) (le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_)
  rw [h x ((mem_killSubgroup_iff _ x).2 hx)]
  exact fun a ha => ha

/-! ### The centraliser of a completely reducible subgroup -/

omit [IsDomain A] [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma exists_ofConv_mul_mul (u p : WithConv (A →ₐ[k] k)) (f : A) :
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
theorem exists_mul_of_mem_uniSubgroup [_root_.IsReduced A] {b c : Cocharacter k (Spec[k] A)}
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
      rw [Set.mem_ofPred_eq, Polynomial.eval_zero]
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

end GroupScheme
end AlgebraicGeometry
