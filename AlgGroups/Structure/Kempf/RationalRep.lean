/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Kempf.StateFunction
import AlgGroups.Foundations.Rational.Basic
import AlgGroups.Structure.RootDatum.LevelsIrreducible

/-!
# The least weight of a cocharacter in a vector of a rational representation

Let `G = Spec A` over `k = k̄` and let `ρ` be a finite-dimensional representation of `G(k)` which is rational: its matrix coefficients are regular
functions (`IsRational`). For a cocharacter `γ` and a vector `v`, `leastWeight ρ γ v` is the largest `n` such that `t⁻ⁿ ρ(γ(t)) v` is polynomial in `t`;
this is the least weight of `γ` occurring in `v`.

* `isStateFunction_leastWeight`: for `v ≠ 0` the function `γ ↦ leastWeight ρ γ v` is a state function (`IsStateFunction`), so Kempf's theorem
  `IsStateFunction.exists_isOptimalFor`, `IsStateFunction.parSubgroup_eq_of_isOptimalFor` applies to it.
* `isStateFunction_leastWeightSet`: the same for the least weight in a set of vectors.
* `exists_rationalRep_dual`: a finite-dimensional `G(k)`-stable space of functions on a set with `G(k)`-action gives a rational representation.
* `leastWeight_eq_zero_of_fixed`: the least weight is `0` if `γ` fixes `v ≠ 0`.
-/

universe u v

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]
variable {V : Type v} [AddCommGroup V] [Module k V]

/-- All weights of `γ` in `v` are at least `n`: the coordinates of `t⁻ⁿ ρ(γ(t)) v` are polynomials in `t`. -/
def WeightGE (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (γ : Cocharacter k (Spec[k] A)) (n : ℤ) (v : V) : Prop :=
  ∀ f : Module.Dual k V, ∃ q : Polynomial k, ∀ t : kˣ, f (ρ (cocharEval (k := k) γ t) v) = (t : k) ^ n * q.eval (t : k)

/-- The least weight of `γ` in `v`. -/
noncomputable def leastWeight (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (γ : Cocharacter k (Spec[k] A)) (v : V) : ℤ :=
  sSup {n | WeightGE ρ γ n v}

variable [IsAlgClosed k]

/-- If `c t^m = t^n q(t)` for all `t ∈ kˣ`, with `c ≠ 0`, then `n ≤ m`. -/
lemma le_of_forall_mul_zpow_eq {c : k} (hc : c ≠ 0) {m n : ℤ} {q : Polynomial k} (h : ∀ t : kˣ, c * (t : k) ^ m = (t : k) ^ n * q.eval (t : k)) : n ≤ m := by
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hlt.le)
  have hd0 : d ≠ 0 := by rintro rfl; omega
  have h1 : Polynomial.C c = Polynomial.X ^ d * q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : k)).infinite_compl.mono fun t ht => ?_)
    have h2 : c * t ^ m = t ^ n * q.eval t := h (Units.mk0 t ht)
    have h3 : t ^ m ≠ 0 := zpow_ne_zero _ ht
    simp only [Set.mem_ofPred_eq, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← mul_left_inj' h3, h2, show n = d + m by omega, zpow_add₀ ht, zpow_natCast]
    ring
  have h2 := congrArg (Polynomial.eval 0) h1
  simp [hd0] at h2
  exact hc h2

section Parabolic

omit [IsAlgClosed k] in
/-- For `p ∈ P_γ(k)` the coordinates of `γ(t) p γ(t)⁻¹` are polynomials in `t`. -/
lemma exists_polynomial_conj_eq {γ : Cocharacter k (Spec[k] A)} {p : WithConv (A →ₐ[k] k)} (hp : p ∈ parSubgroup k k γ) (a : A) :
    ∃ q : Polynomial k, ∀ t : kˣ, (cocharEval (k := k) γ t * p * (cocharEval (k := k) γ t)⁻¹).ofConv a = q.eval (t : k) := by
  obtain ⟨P, hP⟩ := hp
  refine ⟨P.ofConv a, fun t => ?_⟩
  rw [← convPost_laurentEvalT_orbitHom, ← hP, convPost_ofConv_apply, convPost_ofConv_apply]
  have : (laurentEvalT (k := k) k t).comp (polyT k k) = Polynomial.aeval (t : k) := by
    ext
    change laurentEvalT (k := k) k t (polyToLaurent k Polynomial.X) = _
    rw [← Polynomial.monomial_one_one_eq_X, polyToLaurent_monomial, laurentEvalT_single]
    simp
  exact (AlgHom.congr_fun this (P.ofConv a)).trans (Polynomial.aeval_def _ _)

omit [IsAlgClosed k] in
/-- `P_γ(k)` preserves the filtration of `V` by the weights of `γ`. -/
lemma WeightGE.map_of_mem [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hρ : IsRational ρ)
    {γ : Cocharacter k (Spec[k] A)} {n : ℤ} {v : V} (h : WeightGE ρ γ n v) {p : WithConv (A →ₐ[k] k)} (hp : p ∈ parSubgroup k k γ) :
    WeightGE ρ γ n (ρ p v) := by
  intro f
  let e := Module.finBasis k V
  choose q hq using fun i => h (e.coord i)
  choose a ha using fun i => hρ f (e i)
  choose r hr using fun i => exists_polynomial_conj_eq hp (a i)
  refine ⟨∑ i, q i * r i, fun t => ?_⟩
  have e1 : ρ (cocharEval (k := k) γ t) (ρ p v) =
      ρ (cocharEval (k := k) γ t * p * (cocharEval (k := k) γ t)⁻¹) (ρ (cocharEval (k := k) γ t) v) := by
    simp only [← mul_apply_eq_comp, ← map_mul]
    congr 2; group
  rw [e1, ← e.sum_repr (ρ (cocharEval (k := k) γ t) v), map_sum, map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := hq i t
  rw [Module.Basis.coord_apply] at h2
  rw [map_smul, map_smul, ha, hr, h2, smul_eq_mul, Polynomial.eval_mul]
  ring

omit [IsAlgClosed k] in
lemma weightGE_cocharConj_iff {ρ : Representation k (WithConv (A →ₐ[k] k)) V}
    {γ : Cocharacter k (Spec[k] A)} {n : ℤ} {v : V} (g : WithConv (A →ₐ[k] k)) :
    WeightGE ρ (cocharConj g γ) n (ρ g v) ↔ WeightGE ρ γ n v := by
  have e1 : ∀ t : kˣ, ρ (cocharEval (k := k) (cocharConj g γ) t) (ρ g v) = ρ g (ρ (cocharEval (k := k) γ t) v) := fun t => by
    rw [cocharEval_cocharConj]
    simp only [← mul_apply_eq_comp, ← map_mul]
    congr 2; group
  constructor
  · intro h f
    obtain ⟨q, hq⟩ := h (f ∘ₗ ρ g⁻¹)
    refine ⟨q, fun t => ?_⟩
    rw [← hq t, e1, LinearMap.comp_apply, ← mul_apply_eq_comp (ρ g⁻¹), ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  · intro h f
    obtain ⟨q, hq⟩ := h (f ∘ₗ ρ g)
    exact ⟨q, fun t => by rw [← hq t, e1, LinearMap.comp_apply]⟩

omit [IsAlgClosed k] in
lemma leastWeight_cocharConj (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (γ : Cocharacter k (Spec[k] A)) (v : V)
    (g : WithConv (A →ₐ[k] k)) : leastWeight ρ (cocharConj g γ) (ρ g v) = leastWeight ρ γ v := by
  unfold leastWeight
  simp only [weightGE_cocharConj_iff]

-- Keep the original instance argument for callers of this theorem.
omit [IsAlgClosed k] in
lemma leastWeight_cocharConj_of_mem [IsAlgClosed k] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hρ : IsRational ρ)
    {γ : Cocharacter k (Spec[k] A)} (v : V) {p : WithConv (A →ₐ[k] k)} (hp : p ∈ parSubgroup k k γ) :
    leastWeight ρ (cocharConj p γ) v = leastWeight ρ γ v := by
  have h1 : ∀ x y : WithConv (A →ₐ[k] k), ρ x (ρ y v) = ρ (x * y) v := fun x y => by rw [map_mul, mul_apply_eq_comp]
  have h2 : ρ p (ρ p⁻¹ v) = v := by rw [h1, mul_inv_cancel, map_one, one_apply_eq_self]
  conv_lhs => rw [← h2, leastWeight_cocharConj]
  unfold leastWeight
  congr 1
  ext n
  refine ⟨fun h => ?_, fun h => h.map_of_mem hρ (inv_mem hp)⟩
  have := h.map_of_mem hρ hp
  rwa [h2] at this

omit [IsAlgClosed k] in
lemma leastWeight_smul (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (γ : Cocharacter k (Spec[k] A)) (v : V)
    {c : k} (hc : c ≠ 0) : leastWeight ρ γ (c • v) = leastWeight ρ γ v := by
  have key : ∀ (c : k) (v : V) (n : ℤ), WeightGE ρ γ n v → WeightGE ρ γ n (c • v) := fun c v n h f => by
    obtain ⟨q, hq⟩ := h f
    exact ⟨Polynomial.C c * q, fun t => by rw [map_smul, map_smul, hq, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C]; ring⟩
  unfold leastWeight
  congr 1
  ext n
  refine ⟨fun h => ?_, key c v n⟩
  have := key c⁻¹ _ n h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- If `γ` fixes `v ≠ 0` then its least weight in `v` is `0`. -/
lemma leastWeight_eq_zero_of_fixed (ρ : Representation k (WithConv (A →ₐ[k] k)) V) {γ : Cocharacter k (Spec[k] A)} {v : V}
    (hv : v ≠ 0) (h : ∀ t : kˣ, ρ (cocharEval (k := k) γ t) v = v) : leastWeight ρ γ v = 0 := by
  have : {n | WeightGE ρ γ n v} = Set.Iic 0 := by
    ext n
    rw [Set.mem_Iic]
    constructor
    · intro hn
      obtain ⟨f, hf⟩ : ∃ f : Module.Dual k V, f v ≠ 0 := by
        by_contra! h0
        exact hv ((Module.forall_dual_apply_eq_zero_iff k _).1 h0)
      obtain ⟨q, hq⟩ := hn f
      exact le_of_forall_mul_zpow_eq (m := 0) hf (q := q) fun t => by rw [zpow_zero, mul_one, ← hq t, h t]
    · intro hn f
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hn)
      refine ⟨Polynomial.C (f v) * Polynomial.X ^ d, fun t => ?_⟩
      rw [h t, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, show n = -d by omega, zpow_neg, zpow_natCast]
      have : (t : k) ^ d ≠ 0 := pow_ne_zero _ t.ne_zero
      field_simp
  rw [leastWeight, this, csSup_Iic]

end Parabolic

/-! ### Weights of a maximal torus -/

section Torus

section
variable (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k (Spec[k] (A ⧸ I)))

include hT in
/-- The restriction of a regular function to `T` is a linear combination of characters. -/
private lemma exists_finsupp_char (a : A) : ∃ c : CharLattice k I →₀ k, ∀ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0),
    t.ofConv a = c.sum fun χ x => x * torusPtChar I t ht (Multiplicative.ofAdd χ) := by
  obtain ⟨r, ⟨e⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  have h1 : Ideal.Quotient.mk I a ∈ Submodule.span k (Set.range (GroupLike.val : GroupLike k (A ⧸ I) → A ⧸ I)) := by
    rw [span_groupLike_eq_top_of_bialgEquiv e]; trivial
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h1
  refine ⟨c.mapDomain Additive.ofMul, fun t ht => ?_⟩
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  have h2 : t.ofConv a = Ideal.Quotient.liftₐ I t.ofConv ht (Ideal.Quotient.mk I a) := rfl
  rw [h2, ← hc, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun χ _ => by rw [map_smul, smul_eq_mul]; rfl

variable [IsDomain A]

include hT in
/-- Independence of characters of `T`, with coefficients in a vector space. -/
private lemma eq_zero_of_forall_sum_char {M : Type*} [AddCommGroup M] [Module k M] (Φ : Finset (CharLattice k I)) (x : CharLattice k I → M)
    (h : ∀ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0), ∑ χ ∈ Φ, torusPtChar I t ht (Multiplicative.ofAdd χ) • x χ = 0) :
    ∀ χ ∈ Φ, x χ = 0 := by
  intro χ₀ hχ₀
  rw [← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  let θ : CharLattice k I → (killSubgroup (k := k) I →* k) := fun χ =>
    { toFun := fun t => torusPtChar I t.1 ((mem_killSubgroup_iff I _).1 t.2) (Multiplicative.ofAdd χ)
      map_one' := by
        have h1 : Ideal.Quotient.liftₐ I (1 : WithConv (A →ₐ[k] k)).ofConv ((mem_killSubgroup_iff I _).1 (one_mem (killSubgroup (k := k) I))) =
            Bialgebra.counitAlgHom k (A ⧸ I) := by
          ext a; rfl
        refine (AlgHom.congr_fun h1 (Additive.toMul χ).val).trans ?_
        exact (Additive.toMul χ).isGroupLikeElem_val.counit_eq_one
      map_mul' := fun s t => torusPtChar_mul I _ _ _ _ }
  have hθ : Function.Injective θ := fun χ ψ hχψ => by
    by_contra hne
    obtain ⟨t, ht, h1⟩ := exists_torusPtChar_ne I hT hne
    exact h1 (DFunLike.congr_fun hχψ (⟨t, (mem_killSubgroup_iff I t).2 ht⟩ : killSubgroup (k := k) I))
  have hli := (linearIndependent_monoidHom (killSubgroup (k := k) I) k).comp θ hθ
  refine linearIndependent_iff'.1 hli Φ (fun χ => f (x χ)) ?_ χ₀ hχ₀
  funext t
  have h1 := congrArg f (h t.1 ((mem_killSubgroup_iff I _).1 t.2))
  rw [map_sum, map_zero] at h1
  rw [Finset.sum_apply, Pi.zero_apply, ← h1]
  exact Finset.sum_congr rfl fun χ _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

open scoped Classical in
include hT in
/-- **Weight projections of `T` on a rational representation.** -/
private lemma exists_weight_projections [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hρ : IsRational ρ) :
    ∃ (Φ : Finset (CharLattice k I)) (E : CharLattice k I → (V →ₗ[k] V)),
      (∀ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0), ρ t = ∑ χ ∈ Φ, torusPtChar I t ht (Multiplicative.ofAdd χ) • E χ) ∧
      ∀ χ ∈ Φ, ∀ ψ ∈ Φ, E χ * E ψ = if χ = ψ then E ψ else 0 := by
  classical
  let e := Module.finBasis k V
  choose a ha using fun i j => hρ (e.coord i) (e j)
  choose c hc using fun i j => exists_finsupp_char I hT (a i j)
  let Φ : Finset (CharLattice k I) := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (c i j).support
  let E : CharLattice k I → (V →ₗ[k] V) := fun χ => ∑ i, ∑ j, c i j χ • (e.coord j).smulRight (e i)
  have h1 : ∀ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0), ρ t = ∑ χ ∈ Φ, torusPtChar I t ht (Multiplicative.ofAdd χ) • E χ := by
    intro t ht
    refine e.ext fun j => ?_
    have h2 : ∀ χ, E χ (e j) = ∑ i, c i j χ • e i := fun χ => by
      simp only [E, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [Finsupp.single_eq_of_ne hj']
      · simp
    rw [← e.sum_repr (ρ t (e j)), LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, h2, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : e.repr (ρ t (e j)) i = t.ofConv (a i j) := ha i j t
    rw [h3, hc i j t ht, Finsupp.sum_of_support_subset (s := Φ) _ (fun χ hχ =>
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hχ⟩⟩) _ (by simp), Finset.sum_smul]
    exact Finset.sum_congr rfl fun χ _ => by rw [smul_smul, mul_comm]
  have hmul : ∀ {s t : WithConv (A →ₐ[k] k)}, (∀ a ∈ I, s.ofConv a = 0) → (∀ a ∈ I, t.ofConv a = 0) → ∀ a ∈ I, (s * t).ofConv a = 0 := fun hs ht =>
    (mem_killSubgroup_iff I _).1 (mul_mem ((mem_killSubgroup_iff I _).2 hs) ((mem_killSubgroup_iff I _).2 ht))
  have h2 : ∀ (s : WithConv (A →ₐ[k] k)) (hs : ∀ a ∈ I, s.ofConv a = 0), ∀ ψ ∈ Φ, ρ s * E ψ = torusPtChar I s hs (Multiplicative.ofAdd ψ) • E ψ := by
    intro s hs ψ hψ
    have h3 := eq_zero_of_forall_sum_char I hT Φ (fun ψ => ρ s * E ψ - torusPtChar I s hs (Multiplicative.ofAdd ψ) • E ψ) (fun t ht => by
      have h4 : ρ (s * t) = ρ s * ρ t := map_mul _ _ _
      rw [h1 _ (hmul hs ht), h1 t ht, Finset.mul_sum] at h4
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      calc _ = ∑ χ ∈ Φ, ρ s * torusPtChar I t ht (Multiplicative.ofAdd χ) • E χ := Finset.sum_congr rfl fun χ _ => by rw [mul_smul_comm]
        _ = _ := h4.symm
        _ = _ := Finset.sum_congr rfl fun χ _ => by rw [torusPtChar_mul I hs ht, smul_smul, mul_comm]) ψ hψ
    exact sub_eq_zero.1 h3
  refine ⟨Φ, E, h1, fun χ hχ ψ hψ => ?_⟩
  have h3 := eq_zero_of_forall_sum_char I hT Φ (fun χ => E χ * E ψ - if χ = ψ then E ψ else 0) (fun s hs => by
    have h4 := h2 s hs ψ hψ
    rw [h1 s hs, Finset.sum_mul] at h4
    simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq', hψ, ite_true]
    rw [sub_eq_zero, ← h4]
    exact Finset.sum_congr rfl fun χ _ => by rw [smul_mul_assoc]) χ hχ
  exact sub_eq_zero.1 h3

include hT in
/-- **The states of the vectors of `V`.** -/
private lemma exists_states [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hρ : IsRational ρ) :
    ∃ Φ : Finset (CharLattice k I), ∀ v : V, v ≠ 0 → ∃ S ⊆ Φ, S.Nonempty ∧
      ∀ (γ : Cocharacter k (Spec[k] A)) (hγ : CocharFactorsThrough I γ) (n : ℤ),
        WeightGE ρ γ n v ↔ ∀ χ ∈ S, n ≤ cocharLatticeOf I γ hγ χ := by
  classical
  obtain ⟨Φ, E, h1, h2⟩ := exists_weight_projections I hT hρ
  refine ⟨Φ, fun v hv => ⟨Φ.filter fun χ => E χ v ≠ 0, Finset.filter_subset _ _, ?_, fun γ hγ n => ?_⟩⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply hv
    have h3 := LinearMap.congr_fun (h1 1 ((mem_killSubgroup_iff I _).1 (one_mem _))) v
    rw [map_one, one_apply_eq_self, LinearMap.sum_apply] at h3
    rw [h3]
    exact Finset.sum_eq_zero fun χ hχ => by rw [LinearMap.smul_apply, not_not.1 (h hχ), smul_zero]
  · have h3 : ∀ t : kˣ, ρ (cocharEval (k := k) γ t) v = ∑ χ ∈ Φ, (t : k) ^ (cocharLatticeOf I γ hγ χ) • E χ v := fun t => by
      rw [h1 _ (cocharFactorsThrough_iff_forall_cocharEval I γ |>.1 hγ t), LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun χ _ => by rw [LinearMap.smul_apply, torusPtChar_cocharEval I γ hγ]
    constructor
    · intro h χ hχ
      obtain ⟨hχΦ, hχv⟩ := Finset.mem_filter.1 hχ
      obtain ⟨f, hf⟩ : ∃ f : Module.Dual k V, f (E χ v) ≠ 0 := by
        by_contra! h0
        exact hχv ((Module.forall_dual_apply_eq_zero_iff k _).1 h0)
      obtain ⟨q, hq⟩ := h (f ∘ₗ E χ)
      refine le_of_forall_mul_zpow_eq hf (q := q) fun t => ?_
      rw [← hq t, h3, LinearMap.comp_apply, map_sum, Finset.sum_eq_single χ]
      · rw [map_smul, map_smul, ← mul_apply_eq_comp, h2 χ hχΦ χ hχΦ, ite_eq_left rfl, smul_eq_mul, mul_comm]
      · intro ψ hψ hne
        rw [map_smul, ← mul_apply_eq_comp, h2 χ hχΦ ψ hψ, ite_eq_right hne.symm, LinearMap.zero_apply, smul_zero]
      · exact fun h => absurd hχΦ h
    · intro h f
      choose! d hd using fun χ (hχ : χ ∈ Φ.filter fun χ => E χ v ≠ 0) => Int.eq_ofNat_of_zero_le (sub_nonneg.2 (h χ hχ))
      refine ⟨∑ χ ∈ Φ.filter fun χ => E χ v ≠ 0, Polynomial.C (f (E χ v)) * Polynomial.X ^ d χ, fun t => ?_⟩
      rw [h3, ← Finset.sum_filter_of_ne (p := fun χ => E χ v ≠ 0) (fun χ _ hne h0 => hne (by rw [h0, smul_zero])), map_sum,
        Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ hχ => ?_
      rw [map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        show cocharLatticeOf I γ hγ χ = n + d χ by have := hd χ hχ; omega, zpow_add₀ t.ne_zero, zpow_natCast]
      ring

end

-- Keep the class parameters of the three public theorems in their original order.
/-- **`γ ↦ leastWeight ρ γ v` is a state function**, for a rational representation `ρ` and `v ≠ 0`. -/
theorem isStateFunction_leastWeight [Algebra.FiniteType k A] [IsDomain A]
    (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k (Spec[k] (A ⧸ I)))
    [IsDomain (A ⧸ I)] [FiniteDimensional k V]
    {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hρ : IsRational ρ) {v : V} (hv : v ≠ 0) :
    IsStateFunction I fun γ => leastWeight ρ γ v := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_states I hT hρ
  refine ⟨⟨Φ, fun g => ?_⟩, fun γ p hp => (leastWeight_cocharConj_of_mem hρ v hp).ge⟩
  have hgv : ρ g v ≠ 0 := fun h => hv <| by
    have := congrArg (ρ g⁻¹) h
    rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, map_zero] at this
  obtain ⟨S, hS, hne, h1⟩ := hΦ _ hgv
  refine ⟨S, hS, fun γ hγ => ?_⟩
  have h2 : leastWeight ρ γ v = S.inf' hne fun χ => cocharLatticeOf I _ hγ χ := by
    rw [← leastWeight_cocharConj ρ γ v g, leastWeight]
    have : {n | WeightGE ρ (cocharConj g γ) n (ρ g v)} = Set.Iic (S.inf' hne fun χ => cocharLatticeOf I _ hγ χ) := by
      ext n
      rw [Set.mem_Iic, Finset.le_inf'_iff]
      exact h1 _ hγ n
    rw [this, csSup_Iic]
  constructor
  · intro χ hχ
    rw [h2]
    exact Finset.inf'_le _ hχ
  · obtain ⟨χ, hχ, e⟩ := Finset.exists_mem_eq_inf' hne fun χ => cocharLatticeOf I _ hγ χ
    exact ⟨χ, hχ, h2.trans e⟩

/-- The least weight of `γ` in a set `Y` of vectors: the largest `n` such that all weights of `γ` in all `y ∈ Y` are at least `n`. -/
noncomputable def leastWeightSet (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (γ : Cocharacter k (Spec[k] A)) (Y : Set V) : ℤ :=
  sSup {n | ∀ y ∈ Y, WeightGE ρ γ n y}

/-- For a set `Y ⊆ V` with a nonzero element: the least weight of `γ` in `Y` is attained, and is at least `n` iff all weights in `Y` are. -/
theorem weightGE_leastWeightSet_iff [Algebra.FiniteType k A] [IsDomain A]
    (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k (Spec[k] (A ⧸ I)))
    [IsDomain (A ⧸ I)] [FiniteDimensional k V]
    {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hρ : IsRational ρ) {Y : Set V}
    (hY : ∃ y ∈ Y, y ≠ 0) (γ : Cocharacter k (Spec[k] A)) (hγ : CocharFactorsThrough I γ) (n : ℤ) :
    n ≤ leastWeightSet ρ γ Y ↔ ∀ y ∈ Y, WeightGE ρ γ n y := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_states I hT hρ
  choose! S hS hSn hS1 using hΦ
  obtain ⟨y₀, hy₀, h0⟩ := hY
  have hzero : ∀ n, WeightGE ρ γ n 0 := fun n f => ⟨0, fun t => by simp⟩
  have hiff : ∀ n, (∀ y ∈ Y, WeightGE ρ γ n y) ↔ ∀ y ∈ Y, y ≠ 0 → ∀ χ ∈ S y, n ≤ cocharLatticeOf I γ hγ χ := fun n => by
    refine forall₂_congr fun y _ => ?_
    by_cases hy : y = 0
    · subst hy; exact ⟨fun _ h => absurd rfl h, fun _ => hzero n⟩
    · exact ((hS1 y hy γ hγ n).trans ⟨fun h _ => h, fun h => h hy⟩)
  let T : Finset (CharLattice k I) := Φ.filter fun χ => ∃ y ∈ Y, y ≠ 0 ∧ χ ∈ S y
  have hT0 : T.Nonempty := by
    obtain ⟨χ, hχ⟩ := hSn y₀ h0
    exact ⟨χ, Finset.mem_filter.2 ⟨hS y₀ h0 hχ, y₀, hy₀, h0, hχ⟩⟩
  have : {n | ∀ y ∈ Y, WeightGE ρ γ n y} = Set.Iic (T.inf' hT0 fun χ => cocharLatticeOf I γ hγ χ) := by
    ext n
    rw [Set.mem_Iic, Finset.le_inf'_iff]
    refine (hiff n).trans ⟨fun h χ hχ => ?_, fun h y hy h1 χ hχ => h χ (Finset.mem_filter.2 ⟨hS y h1 hχ, y, hy, h1, hχ⟩)⟩
    obtain ⟨-, y, hy, h1, h2⟩ := Finset.mem_filter.1 hχ
    exact h y hy h1 χ h2
  change _ ↔ n ∈ {n | ∀ y ∈ Y, WeightGE ρ γ n y}
  rw [leastWeightSet, this, csSup_Iic, Set.mem_Iic]

omit [IsAlgClosed k] in
lemma leastWeightSet_cocharConj (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (γ : Cocharacter k (Spec[k] A)) (Y : Set V)
    (g : WithConv (A →ₐ[k] k)) : leastWeightSet ρ (cocharConj g γ) (ρ g '' Y) = leastWeightSet ρ γ Y := by
  unfold leastWeightSet
  simp only [Set.forall_mem_image, weightGE_cocharConj_iff]

/-- **`γ ↦ leastWeightSet ρ γ Y` is a state function**, for a rational representation `ρ` and a set `Y` with a nonzero element. -/
theorem isStateFunction_leastWeightSet [Algebra.FiniteType k A] [IsDomain A]
    (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k (Spec[k] (A ⧸ I)))
    [IsDomain (A ⧸ I)] [FiniteDimensional k V]
    {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hρ : IsRational ρ) {Y : Set V}
    (hY : ∃ y ∈ Y, y ≠ 0) : IsStateFunction I fun γ => leastWeightSet ρ γ Y := by
  classical
  have hinv : ∀ (g : WithConv (A →ₐ[k] k)) (y : V), ρ g⁻¹ (ρ g y) = y := fun g y => by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have hinv' : ∀ (g : WithConv (A →ₐ[k] k)) (y : V), ρ g (ρ g⁻¹ y) = y := fun g y => by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  obtain ⟨Φ, hΦ⟩ := exists_states I hT hρ
  choose! S hS hSn hS1 using hΦ
  refine ⟨⟨Φ, fun g => ?_⟩, fun γ p hp => ?_⟩
  · obtain ⟨y₀, hy₀, h0⟩ := hY
    have hg0 : ∀ y, y ≠ 0 → ρ g y ≠ 0 := fun y hy h => hy <| by rw [← hinv g y, h, map_zero]
    let T : Finset (CharLattice k I) := Φ.filter fun χ => ∃ y ∈ Y, y ≠ 0 ∧ χ ∈ S (ρ g y)
    have hT0 : T.Nonempty := by
      obtain ⟨χ, hχ⟩ := hSn _ (hg0 y₀ h0)
      exact ⟨χ, Finset.mem_filter.2 ⟨hS _ (hg0 y₀ h0) hχ, y₀, hy₀, h0, hχ⟩⟩
    refine ⟨T, Finset.filter_subset _ _, fun γ hγ => ?_⟩
    have h2 : leastWeightSet ρ γ Y = T.inf' hT0 fun χ => cocharLatticeOf I _ hγ χ := by
      rw [← leastWeightSet_cocharConj ρ γ Y g]
      refine eq_of_forall_le_iff fun n => ?_
      rw [weightGE_leastWeightSet_iff I hT hρ (Y := ρ g '' Y) ⟨ρ g y₀, Set.mem_image_of_mem _ hy₀, hg0 y₀ h0⟩ _ hγ, Set.forall_mem_image, Finset.le_inf'_iff]
      constructor
      · intro h χ hχ
        obtain ⟨-, y, hy, h1, h2⟩ := Finset.mem_filter.1 hχ
        exact (hS1 _ (hg0 y h1) _ hγ n).1 (h hy) χ h2
      · intro h y hy
        by_cases h1 : y = 0
        · rw [h1, map_zero]; exact fun f => ⟨0, fun t => by simp⟩
        · exact (hS1 _ (hg0 y h1) _ hγ n).2 fun χ hχ => h χ (Finset.mem_filter.2 ⟨hS _ (hg0 y h1) hχ, y, hy, h1, hχ⟩)
    constructor
    · intro χ hχ
      rw [h2]
      exact Finset.inf'_le _ hχ
    · obtain ⟨χ, hχ, e⟩ := Finset.exists_mem_eq_inf' hT0 fun χ => cocharLatticeOf I _ hγ χ
      exact ⟨χ, hχ, h2.trans e⟩
  · refine le_of_eq ?_
    unfold leastWeightSet
    congr 1
    ext n
    refine forall₂_congr fun y _ => ?_
    have e : WeightGE ρ (cocharConj p γ) n y ↔ WeightGE ρ γ n (ρ p⁻¹ y) := by
      conv_lhs => rw [← hinv' p y, weightGE_cocharConj_iff]
    rw [e]
    exact ⟨fun h => h.map_of_mem hρ (inv_mem hp), fun h => by have := h.map_of_mem hρ hp; rwa [hinv'] at this⟩

end Torus

/-! ### Representations on spaces of functions -/

section Functions

omit [IsAlgClosed k] in
/-- **Rational representations from functions.** Let `G(k)` act on a set `X` and let `F` be a finite-dimensional space of functions on `X`, stable under
`G(k)`, such that the orbit maps composed with `f ∈ F` are regular. Then `G(k)` has a rational representation `ρ` on the dual of `F`, and the
evaluations satisfy `ρ(g) ev_x = ev_{g x}`. -/
theorem exists_rationalRep_dual {X : Type*} (act : WithConv (A →ₐ[k] k) →* Equiv.Perm X) (F : Submodule k (X → k)) [FiniteDimensional k F]
    (hF : ∀ g, ∀ f ∈ F, (fun x => f (act g x)) ∈ F) (hreg : ∀ f ∈ F, ∀ x, ∃ a : A, ∀ g : WithConv (A →ₐ[k] k), f (act g x) = g.ofConv a) :
    ∃ (ρ : Representation k (WithConv (A →ₐ[k] k)) (Module.Dual k F)) (ev : X → Module.Dual k F),
      IsRational ρ ∧ (∀ g x, ρ g (ev x) = ev (act g x)) ∧ (∀ x (f : F), ev x f = f.1 x) ∧
      ∀ Λ : Module.Dual k (Module.Dual k F), ∃ f : F, ∀ φ : Module.Dual k F, Λ φ = φ f := by
  let τ : WithConv (A →ₐ[k] k) → (F →ₗ[k] F) := fun g =>
    { toFun := fun f => ⟨fun x => f.1 (act g x), hF g f.1 f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ρ : Representation k (WithConv (A →ₐ[k] k)) (Module.Dual k F) :=
    { toFun := fun g => (τ g).dualMap
      map_one' := by
        ext φ f
        change φ (τ 1 f) = φ f
        congr 1
        ext x
        change f.1 (act 1 x) = f.1 x
        rw [map_one]; rfl
      map_mul' := fun g h => by
        ext φ f
        change φ (τ (g * h) f) = φ (τ h (τ g f))
        congr 1
        ext x
        change f.1 (act (g * h) x) = f.1 (act g (act h x))
        rw [map_mul]; rfl }
  let ev : X → Module.Dual k F := fun x => { toFun := fun f => f.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hdual : ∀ Λ : Module.Dual k (Module.Dual k F), ∃ f : F, ∀ φ : Module.Dual k F, Λ φ = φ f := fun Λ => by
    refine ⟨(Module.evalEquiv k F).symm Λ, fun φ => ?_⟩
    exact (Module.apply_evalEquiv_symm_apply (R := k) (M := F) φ Λ).symm
  refine ⟨ρ, ev, fun Λ φ => ?_, fun g x => rfl, fun x f => rfl, hdual⟩
  obtain ⟨f, hf⟩ := hdual Λ
  have hspan : Submodule.span k (Set.range ev) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span k (Set.range ev))]
    have : (Submodule.span k (Set.range ev)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro f hf
      rw [Submodule.mem_dualCoannihilator] at hf
      rw [Submodule.mem_bot]
      ext x
      exact hf (ev x) (Submodule.subset_span ⟨x, rfl⟩)
    rw [this, Submodule.dualAnnihilator_bot]
  simp only [hf]
  have hφ : φ ∈ Submodule.span k (Set.range ev) := hspan ▸ Submodule.mem_top
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    exact hreg f.1 f.2 x
  | zero => exact ⟨0, fun g => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, fun g => by rw [map_add, LinearMap.add_apply, ha, hb, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨c • a, fun g => by rw [map_smul, LinearMap.smul_apply, ha, map_smul]⟩

end Functions

end GroupScheme
end AlgebraicGeometry
