/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.HighestWeight.Restricted

/-!
# Weights of simple modules with restricted highest weight (after Premet)

Let `G = Spec A` be connected reductive over an algebraically closed field `k` of characteristic `p`, and let `V` be a simple rational module with
restricted highest weight.

* `rootOp g`: the operator `X 1` for the root `g`, and zero if `g` is not a root.
* `rootOp_comm`: `[rootOp a, rootOp b]` is a multiple of `rootOp (a + b)` if `a + b ≠ 0`.
* `adjoin_rootOp_eq_top`: the operators `rootOp g` generate the algebra of all endomorphisms of `V`.
* `le_of_rootOp_eq_zero`: if a nonzero vector of weight `η` is killed by `rootOp g` for all roots `g` with `y g < 0`, then `y` takes its smallest
  value on the weights of `V` at `η`.
* `wt_sub_ne_bot_of_typeA`: if `μ` is a weight and `α` is a root in a component of type `A` of the root system, then `μ - n • α` is a weight for
  `0 ≤ n ≤ ⟨μ, α^∨⟩`. There is no condition on `p`.
* `wt_sub_ne_bot_of_typeB`: the same for a component of type `B` (including `B_2 = C_2`), for `p ≠ 2`.

The type of the component is given by the hypotheses `IsTypeAFamily` and `IsTypeBFamily`. Premet proved the statement for all types, if `p` is larger than the
ratios of the squared root lengths (Math. USSR Sb. 61 (1988), 167–183). The types `C_n` (`n ≥ 3`), `D_n` (`n ≥ 4`), `E`, `F_4` and `G_2` are not treated here.

The proof is not Premet's. Suppose that `μ = ν - α` is not a weight. One moves a nonzero vector along the weights `μ + d` for roots `d` by the operators
for the roots until it is killed by all operators which lower a suitable linear form `y` with `y d > 0`. This contradicts `le_of_rootOp_eq_zero`, because
`μ` lies between `ν` and `s_α ν`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### First-order expansions -/

section Jet

open Polynomial

variable {k B : Type*} [Field k] [Ring B] [Algebra k B]

/-- `F` is a rational function, regular at `0`, with `F t = u + t z + O(t ^ 2)`. -/
def Jet (F : k → B) (u z : B) : Prop := ∃ (P : B[X]) (q : k[X]), q.coeff 0 = 1 ∧
  {t | q.eval t • F t ≠ P.eval (algebraMap k B t)}.Finite ∧ P.coeff 0 = u ∧ P.coeff 1 = q.coeff 1 • u + z

namespace Jet

variable {F G : k → B} {u z u' z' : B}

theorem congr (h : Jet F u z) (hs : {t | F t ≠ G t}.Finite) : Jet G u z := by
  obtain ⟨P, q, h1, h2, h3, h4⟩ := h
  refine ⟨P, q, h1, (h2.union hs).subset fun t ht => ?_, h3, h4⟩
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
  exact ht (by rw [← hn.2, hn.1])

theorem congr' (h : Jet F u z) (hs : ∀ t, F t = G t) : Jet G u z := by rwa [← funext hs]

theorem eval_mul' (P Q : B[X]) (t : k) : (P * Q).eval (algebraMap k B t) = P.eval (algebraMap k B t) * Q.eval (algebraMap k B t) :=
  eval₂_mul_noncomm _ _ fun _ => (Algebra.commutes _ _).symm

theorem mul (h : Jet F u z) (h' : Jet G u' z') : Jet (fun t => F t * G t) (u * u') (u * z' + z * u') := by
  obtain ⟨P, q, h1, h2, h3, h4⟩ := h
  obtain ⟨P', q', h1', h2', h3', h4'⟩ := h'
  refine ⟨P * P', q * q', by rw [mul_coeff_zero, h1, h1', one_mul], (h2.union h2').subset fun t ht => ?_, by rw [mul_coeff_zero, h3, h3'], ?_⟩
  · by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact ht (by rw [eval_mul', ← hn.1, ← hn.2, eval_mul, smul_mul_smul_comm])
  · rw [mul_coeff_one, mul_coeff_one, h1, h1', h3, h3', h4, h4']
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, add_smul]
    abel

theorem const (u : B) : Jet (fun _ : k => u) u 0 := ⟨C u, 1, by simp, by simp, by simp, by simp [coeff_one]⟩

theorem id : Jet (fun t : k => t) (0 : k) 1 := ⟨X, 1, by simp, by simp, by simp, by simp [coeff_one]⟩

theorem add (h : Jet F u z) (h' : Jet G u' z') : Jet (fun t => F t + G t) (u + u') (z + z') := by
  obtain ⟨P, q, h1, h2, h3, h4⟩ := h
  obtain ⟨P', q', h1', h2', h3', h4'⟩ := h'
  have hc : ∀ (r : k[X]) (t : k), (r.map (algebraMap k B)).eval (algebraMap k B t) = algebraMap k B (r.eval t) := fun r t => by
    rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
  refine ⟨q'.map (algebraMap k B) * P + q.map (algebraMap k B) * P', q * q', by rw [mul_coeff_zero, h1, h1', one_mul],
    (h2.union h2').subset fun t ht => ?_, ?_, ?_⟩
  · by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    refine ht ?_
    rw [eval_add, eval_mul', eval_mul', ← hn.1, ← hn.2, hc, hc, eval_mul, ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, smul_smul, smul_add,
      mul_comm (eval t q')]
  · simp [mul_coeff_zero, h1, h1', h3, h3']
  · rw [coeff_add, mul_coeff_one, mul_coeff_one, mul_coeff_one]
    simp only [coeff_map, h1, h1', h3, h3', h4, h4', map_one, one_mul, ← Algebra.smul_def, mul_one, add_smul, smul_add]
    abel

theorem sum {ι : Type*} (s : Finset ι) {F : ι → k → B} {u z : ι → B} (h : ∀ i ∈ s, Jet (F i) (u i) (z i)) :
    Jet (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, u i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (k := k) (0 : B)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem algMap {s : k → k} {a b : k} (h : Jet s a b) : Jet (fun t => algebraMap k B (s t)) (algebraMap k B a) (algebraMap k B b) := by
  obtain ⟨P, q, h1, h2, h3, h4⟩ := h
  refine ⟨P.map (algebraMap k B), q, h1, h2.subset fun t ht h0 => ht ?_, by rw [coeff_map, h3], by
    rw [coeff_map, h4, map_add, smul_eq_mul, map_mul, ← Algebra.smul_def]⟩
  rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, Algebra.smul_def, ← map_mul]
  exact congrArg _ h0

theorem smul {s : k → k} {a b : k} (h : Jet s a b) (h' : Jet F u z) : Jet (fun t => s t • F t) (a • u) (a • z + b • u) := by
  have := (h.algMap (B := B)).mul h'
  simpa only [← Algebra.smul_def] using this

theorem unique [Infinite k] (h : Jet F u z) (h' : Jet F u' z') : u = u' ∧ z = z' := by
  obtain ⟨P, q, h1, h2, h3, h4⟩ := h
  obtain ⟨P', q', h1', h2', h3', h4'⟩ := h'
  have hc : ∀ (r : k[X]) (t : k), (r.map (algebraMap k B)).eval (algebraMap k B t) = algebraMap k B (r.eval t) := fun r t => by
    rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
  let R : B[X] := q'.map (algebraMap k B) * P - q.map (algebraMap k B) * P'
  have hR : ∀ n, R.coeff n = 0 := fun n => by
    by_cases hn : n < R.natDegree + 1
    · refine coeff_eq_zero_of_forall_notMem (k := k) (h2.union h2') (N := R.natDegree + 1) (v := fun n => R.coeff n) (fun t ht => ?_) hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at ht
      have h5 : R.eval (algebraMap k B t) = 0 := by
        rw [eval_sub, eval_mul', eval_mul', ← ht.1, ← ht.2, hc, hc, ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, smul_smul, mul_comm, sub_self]
      rw [← h5, eval_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by rw [← map_pow, ← Algebra.commutes, Algebra.smul_def]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have e0 := hR 0
  have e1 := hR 1
  simp only [R, coeff_sub, mul_coeff_zero, mul_coeff_one, coeff_map, h1, h1', h3, h3', h4, h4', map_one, one_mul, ← Algebra.smul_def] at e0 e1
  obtain rfl := sub_eq_zero.1 e0
  refine ⟨rfl, sub_eq_zero.1 ?_⟩
  rw [← e1]; abel

theorem pow {s : k → k} {a b : k} (h : Jet s a b) (n : ℕ) : Jet (fun t => s t ^ n) (a ^ n) (n * a ^ (n - 1) * b) := by
  induction n with
  | zero => simpa using const (k := k) (1 : k)
  | succ n ih =>
    have := ih.mul h
    simp only [← pow_succ] at this
    convert this using 1
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring

/-- `1 / (1 + a t) = 1 - a t + ...`. -/
theorem inv (a : k) : Jet (fun t => (1 + a * t)⁻¹) (1 : k) (-a) := by
  refine ⟨1, 1 + C a * X, by simp, ?_, by simp, by simp [coeff_one]⟩
  by_cases ha : a = 0
  · simp [ha]
  refine (Set.finite_singleton (-a⁻¹)).subset fun t ht => ?_
  rw [Set.mem_singleton_iff]
  by_contra hn
  have h0 : 1 + a * t ≠ 0 := fun h0 => hn (by field_simp; linear_combination h0)
  exact ht (by simp [h0])

theorem linear (a : k) : Jet (fun t => 1 + a * t) (1 : k) a := by
  simpa using (const (k := k) (1 : k)).add ((const (k := k) a).mul id)

theorem zpow (a : k) (m : ℤ) : Jet (fun t => (1 + a * t) ^ m) (1 : k) (m * a) := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using (linear a).pow n
  · simpa using (inv a).pow n

end Jet

end Jet

theorem jet_ofFn {k B : Type*} [Field k] [Ring B] [Algebra k B] {n : ℕ} {G : Fin n → k → B} {z : Fin n → B} (h : ∀ i, Jet (G i) 1 (z i)) :
    Jet (fun t => (List.ofFn fun i => G i t).prod) 1 (∑ i, z i) := by
  induction n with
  | zero => simpa using Jet.const (k := k) (1 : B)
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    have := (h 0).mul (ih fun i => h i.succ)
    rw [one_mul, one_mul, mul_one] at this
    rwa [add_comm (z 0)]

/-- The part of `f (t, b)` which is linear in `b`. -/
noncomputable def linPart {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k) (t : k) : k := ∑ d ∈ f.support with d 1 = 1, f.coeff d * t ^ d 0

theorem jet_pow_id {k : Type*} [Field k] (n : ℕ) : Jet (fun t : k => t ^ n) (if n = 0 then 1 else 0 : k) (if n = 1 then 1 else 0) := by
  convert (Jet.id (k := k)).pow n using 1
  · split_ifs with h <;> simp [h]
  · rcases n with _ | _ | n <;> simp

theorem jet_mvPolynomial {k : Type*} [Field k] {f : MvPolynomial (Fin 2) k} (hf : ∀ d ∈ f.support, 0 < d 1) (t : k) :
    Jet (fun b => MvPolynomial.eval ![t, b] f) (0 : k) (linPart f t) := by
  have h1 : ∀ b, MvPolynomial.eval ![t, b] f = ∑ d ∈ f.support, f.coeff d * t ^ d 0 * b ^ d 1 := fun b => by
    rw [MvPolynomial.eval_eq']
    exact Finset.sum_congr rfl fun d _ => by rw [Fin.prod_univ_two]; simp [mul_assoc]
  simp only [h1]
  convert Jet.sum f.support fun d _ => (Jet.const (k := k) (f.coeff d * t ^ d 0)).mul (jet_pow_id (d 1)) using 1
  · refine (Finset.sum_eq_zero fun d hd => ?_).symm
    rw [ite_eq_right (hf d hd).ne', mul_zero]
  · rw [linPart, Finset.sum_filter]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp

theorem jet_linPart {k : Type*} [Field k] {f : MvPolynomial (Fin 2) k} (hf : ∀ d ∈ f.support, 0 < d 0) :
    Jet (linPart f) (0 : k) (∑ d ∈ f.support with d 1 = 1, if d 0 = 1 then f.coeff d else 0) := by
  change Jet (fun t => linPart f t) _ _
  simp only [linPart]
  convert Jet.sum (f.support.filter fun d => d 1 = 1) fun d _ => (Jet.const (k := k) (f.coeff d)).mul (jet_pow_id (d 0)) using 1
  · refine (Finset.sum_eq_zero fun d hd => ?_).symm
    rw [ite_eq_right (hf d (Finset.mem_filter.1 hd).1).ne', mul_zero]
  · exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp

/-! ### The operators for the roots -/

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k (WithConv (A →ₐ[k] k)) V)

open Classical in
/-- The coefficient of `t` in `ρ (x_g(t))` if `g` is a root, and zero otherwise. -/
noncomputable def rootOp (g : CharLattice k I) : Module.End k V :=
  if h : ∃ (hg : g ∈ rootSet I hT.isTorus) (N : ℕ) (X : ℕ → Module.End k V), IsRootOps hred hT ρ hg N X then h.choose_spec.choose_spec.choose 1 else 0

variable {ρ}

omit [IsDomain (A ⧸ I)] in
theorem rootOp_eq {g : CharLattice k I} {hg : g ∈ rootSet I hT.isTorus} {N : ℕ} {X : ℕ → Module.End k V} (h : IsRootOps hred hT ρ hg N X) :
    rootOp hred hT ρ g = X 1 := by
  have h' : ∃ (hg : g ∈ rootSet I hT.isTorus) (N : ℕ) (X : ℕ → Module.End k V), IsRootOps hred hT ρ hg N X := ⟨hg, N, X, h⟩
  rw [rootOp, dite_eq_left h']
  exact IsRootOps.unique hred hT h'.choose_spec.choose_spec.choose_spec h 1

omit [IsDomain (A ⧸ I)] in
theorem rootOp_of_notMem {g : CharLattice k I} (hg : g ∉ rootSet I hT.isTorus) : rootOp hred hT ρ g = 0 := by
  rw [rootOp, dite_eq_right fun h => hg h.choose]

omit [IsDomain (A ⧸ I)] in
theorem rootOp_mem_wt [FiniteDimensional k V] (hρ : IsRational ρ) {ν : CharLattice k I} {v : V} (hv : v ∈ wt I ρ ν) (g : CharLattice k I) :
    rootOp hred hT ρ g v ∈ wt I ρ (ν + g) := by
  by_cases hg : g ∈ rootSet I hT.isTorus
  · obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hg
    have := hX.mem_wt hv 1
    rwa [one_nsmul, ← rootOp_eq hred hT hX] at this
  · rw [rootOp_of_notMem hred hT hg]; exact zero_mem _

omit [IsDomain (A ⧸ I)] in
theorem jet_rootPt [FiniteDimensional k V] (hρ : IsRational ρ) {g : CharLattice k I} (hg : g ∈ rootSet I hT.isTorus) {s : k → k} {c : k} (hs : Jet s 0 c) :
    Jet (fun t => ρ (rootPt I hred hT hg (s t))) 1 (c • rootOp hred hT ρ g) := by
  obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hg
  have h1 := hX.mono (show N ≤ N + 2 by omega)
  simp only [h1.rep, rootOp_eq hred hT hX]
  convert Jet.sum (Finset.range (N + 2)) fun n _ => (hs.pow n).smul (Jet.const (k := k) (X n)) using 1
  · rw [Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => by simp, hX.zero]; simp
  · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => by simp]; simp

omit [IsDomain (A ⧸ I)] in
theorem jet_conj [FiniteDimensional k V] (hρ : IsRational ρ) {g : CharLattice k I} (hg : g ∈ rootSet I hT.isTorus) (x : WithConv (A →ₐ[k] k)) :
    Jet (fun t => ρ (x * rootPt I hred hT hg t * x⁻¹)) 1 (ρ x * rootOp hred hT ρ g * ρ x⁻¹) := by
  simp only [map_mul]
  have := ((Jet.const (k := k) (ρ x)).mul (jet_rootPt hred hT hρ hg Jet.id)).mul (Jet.const (k := k) (ρ x⁻¹))
  simpa [rep_mul_inv_self] using this

omit [IsDomain (A ⧸ I)] in
/-- The coefficient of `t` in `x_a(t) d x_a(t)⁻¹`. -/
theorem jet_ad [FiniteDimensional k V] (hρ : IsRational ρ) {a : CharLattice k I} (ha : a ∈ rootSet I hT.isTorus) (d : Module.End k V) :
    Jet (fun t => ρ (rootPt I hred hT ha t) * d * ρ (rootPt I hred hT ha t)⁻¹) d (rootOp hred hT ρ a * d - d * rootOp hred hT ρ a) := by
  simp only [← rootPt_neg]
  have h1 : Jet (fun t : k => -t) (0 : k) (-1) := by simpa using (Jet.const (k := k) (-1 : k)).mul Jet.id
  have := ((jet_rootPt hred hT hρ ha Jet.id).mul (Jet.const (k := k) d)).mul (jet_rootPt hred hT hρ ha h1)
  simpa [sub_eq_neg_add] using this

/-- The action of `x_a(t)` on the operators for the roots `b ≠ ±a`. -/
theorem exists_conj_rootOp [FiniteDimensional k V] (hρ : IsRational ρ) {a b : CharLattice k I} (ha : a ∈ rootSet I hT.isTorus) (hb : b ∈ rootSet I hT.isTorus)
    (hne : b ≠ a) (hne' : b ≠ -a) : ∃ (n : ℕ) (αs : Fin n → CharLattice k I) (f : Fin n → MvPolynomial (Fin 2) k),
      (∀ t, ρ (rootPt I hred hT ha t) * rootOp hred hT ρ b * ρ (rootPt I hred hT ha t)⁻¹ =
        ∑ i, linPart (f i) t • rootOp hred hT ρ (αs i) + rootOp hred hT ρ b) ∧
      ∀ i, ∀ d ∈ (f i).support, 0 < d 0 ∧ 0 < d 1 ∧ ((d 0 : ℕ) : ℤ) • a + ((d 1 : ℕ) : ℤ) • b = αs i := by
  have := IsAlgClosed.instInfinite (K := k)
  obtain ⟨n, αs, hαs, -, f, h1, h2⟩ := commutator_rootPt I hred hT ha hb hne hne'
  refine ⟨n, αs, f, fun t => ?_, h2⟩
  have h3 := (jet_ofFn fun i => jet_rootPt hred hT hρ (hαs i) (jet_mvPolynomial (fun d hd => (h2 i d hd).2.1) t)).mul (jet_rootPt hred hT hρ hb Jet.id)
  refine ((jet_conj hred hT hρ hb (rootPt I hred hT ha t)).unique (h3.congr' fun s => ?_)).2.trans (by simp [add_comm])
  rw [mul_inv_eq_iff_eq_mul.1 (h1 t s), map_mul, map_list_prod, List.map_ofFn]
  rfl

/-- The relations between the operators for `a` and `-a`. -/
theorem exists_conj_rootOp_neg [FiniteDimensional k V] (hρ : IsRational ρ) {a : CharLattice k I} (ha : a ∈ rootSet I hT.isTorus) : ∃ c : k, ∀ t : k,
    ∀ {ν : CharLattice k I} {v : V}, v ∈ wt I ρ ν → (ρ (rootPt I hred hT ha t) * rootOp hred hT ρ (-a) * ρ (rootPt I hred hT ha t)⁻¹) v =
      rootOp hred hT ρ (-a) v + (c * t * ((weylRootDatum I hred hT).coroot a ν : k)) • v - (c * t ^ 2) • rootOp hred hT ρ a v := by
  have := IsAlgClosed.instInfinite (K := k)
  obtain ⟨c, hc, -, -, -, -, -, h⟩ := steinberg_calculus I hred hT ha
  obtain ⟨γ, hγ, hγa⟩ := exists_cocharLatticeOf_eq I hT.isTorus ((weylRootDatum I hred hT).coroot a)
  have hst := (h γ hγ hγa).2
  refine ⟨c⁻¹, fun t ν v hv => ?_⟩
  set m := (weylRootDatum I hred hT).coroot a ν with hm
  have hna := neg_mem_rootSet I hred hT ha
  obtain ⟨π, hπ0, hπ1, -⟩ := exists_wtProj hT hρ ν
  have j1 : Jet (fun b => -(c * (b / (1 + t * b)))) (0 : k) (-c) := by
    simpa [div_eq_mul_inv] using (Jet.const (k := k) (-c)).mul (Jet.id.mul (Jet.inv t))
  have j2 : Jet (fun b => c * b) (0 : k) c := by simpa using (Jet.const (k := k) c).mul Jet.id
  have j3 : Jet (fun b => t - t / (1 + t * b)) (0 : k) (t * t) := by
    simpa [div_eq_mul_inv, sub_eq_add_neg] using (Jet.const (k := k) t).add ((Jet.const (k := k) (-t)).mul (Jet.inv t))
  have j4 := (((jet_rootPt hred hT hρ hna j1).mul
    (((Jet.const (k := k) (ρ (rootPt I hred hT ha t))).mul (jet_rootPt hred hT hρ hna j2)).mul (Jet.const (k := k) (ρ (rootPt I hred hT ha t)⁻¹)))).mul
    (jet_rootPt hred hT hρ ha j3)).mul (Jet.const (k := k) π)
  have j5 := (Jet.zpow t m).smul (Jet.const (k := k) π)
  have hfin : {b : k | 1 + t * b = 0}.Finite := by
    by_cases ht : t = 0
    · simp [ht]
    · refine (Set.finite_singleton (-t⁻¹)).subset fun b hb => ?_
      have hb' : 1 + t * b = 0 := hb
      rw [Set.mem_singleton_iff]; field_simp; linear_combination hb'
  have h1 := (j4.unique (j5.congr (hfin.subset fun b hb => ?_))).2
  · have h2 := LinearMap.congr_fun h1 v
    simp only [mul_one, one_mul, mul_zero, zero_add, add_zero, smul_zero, rep_mul_inv_self, mul_smul_comm, smul_mul_assoc, LinearMap.add_apply,
      LinearMap.smul_apply, mul_apply_eq_comp, hπ1 v hv] at h2
    simp only [mul_apply_eq_comp]
    have h3 : ∀ x y z w : V, c • y + -c • x + (t * t) • z = ((m : k) * t) • w → y = x + (c⁻¹ * t * (m : k)) • w - (c⁻¹ * t ^ 2) • z := fun x y z w h => by
      have h4 : c • y = c • x + ((m : k) * t) • w - (t * t) • z := by rw [← h]; module
      rw [← inv_smul_smul₀ hc y, h4, smul_sub, smul_add, inv_smul_smul₀ hc, smul_smul, smul_smul]
      congr 2 <;> ring_nf
    exact h3 _ _ _ _ (by simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h2)
  · by_contra h0
    refine hb ?_
    have h0' : 1 + t * b ≠ 0 := h0
    ext w
    simp only [mul_apply_eq_comp, LinearMap.smul_apply]
    have hw := hπ0 w
    have h5 : rootPt I hred hT hna (-(c * (b / (1 + t * b)))) * (rootPt I hred hT ha t * rootPt I hred hT hna (c * b) * (rootPt I hred hT ha t)⁻¹) *
        rootPt I hred hT ha (t - t / (1 + t * b)) = cocharEval (k := k) γ (Units.mk0 _ h0') := by
      have h6 := hst t b h0'
      rw [steinY, steinY] at h6
      rw [h6, sub_eq_add_neg t, rootPt_add, rootPt_neg, rootPt_neg]
      group
    have h7 := congrArg (fun g => ρ g (π w)) h5
    simp only [map_mul, mul_apply_eq_comp] at h7
    have h8 : (weylRootDatum I hred hT).coroot a ν = m := rfl
    rw [hw _ (cocharEval_kills I γ hγ _), torusPtChar_cocharEval I γ hγ, hγa, h8] at h7
    rw [h7]; simp

/-- The bracket of the operators for `a` and `b` is a multiple of the operator for `a + b`. -/
theorem rootOp_comm [FiniteDimensional k V] (hρ : IsRational ρ) {a b : CharLattice k I} (hab : a + b ≠ 0) : ∃ n : k,
    rootOp hred hT ρ a * rootOp hred hT ρ b - rootOp hred hT ρ b * rootOp hred hT ρ a = n • rootOp hred hT ρ (a + b) := by
  have := IsAlgClosed.instInfinite (K := k)
  by_cases ha : a ∈ rootSet I hT.isTorus
  swap; · exact ⟨0, by rw [rootOp_of_notMem hred hT ha]; simp⟩
  by_cases hb : b ∈ rootSet I hT.isTorus
  swap; · exact ⟨0, by rw [rootOp_of_notMem hred hT hb]; simp⟩
  by_cases hne : b = a
  · exact ⟨0, by rw [hne]; simp⟩
  obtain ⟨n, αs, f, h1, h2⟩ := exists_conj_rootOp hred hT hρ ha hb hne fun h => hab (by rw [h, add_neg_cancel])
  have j1 := jet_ad hred hT hρ ha (rootOp hred hT ρ b)
  simp only [h1] at j1
  have j2 := (Jet.sum Finset.univ fun i _ => (jet_linPart fun d hd => (h2 i d hd).1).smul (Jet.const (k := k) (rootOp hred hT ρ (αs i)))).add
    (Jet.const (k := k) (rootOp hred hT ρ b))
  refine ⟨∑ i, ∑ d ∈ (f i).support with d 1 = 1, if d 0 = 1 then (f i).coeff d else 0, (j1.unique j2).2.trans ?_⟩
  rw [add_zero, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_zero, zero_add, Finset.sum_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun d hd => ?_
  split_ifs with h
  · have h3 := (h2 i d (Finset.mem_filter.1 hd).1).2.2
    rw [h, (Finset.mem_filter.1 hd).2, Nat.cast_one, one_zsmul, one_zsmul] at h3
    rw [h3]
  · simp

/-- The bracket of the operators for `a` and `-a`, and the action of `x_a(t)` on the latter. -/
theorem exists_rootOp_comm_neg [FiniteDimensional k V] (hρ : IsRational ρ) {a : CharLattice k I} (ha : a ∈ rootSet I hT.isTorus) : ∃ c : k,
    ∀ {ν : CharLattice k I} {v : V}, v ∈ wt I ρ ν →
      (∀ t : k, (ρ (rootPt I hred hT ha t) * rootOp hred hT ρ (-a) * ρ (rootPt I hred hT ha t)⁻¹) v =
        rootOp hred hT ρ (-a) v + (c * t * ((weylRootDatum I hred hT).coroot a ν : k)) • v - (c * t ^ 2) • rootOp hred hT ρ a v) ∧
      rootOp hred hT ρ a (rootOp hred hT ρ (-a) v) - rootOp hred hT ρ (-a) (rootOp hred hT ρ a v) =
        (c * ((weylRootDatum I hred hT).coroot a ν : k)) • v := by
  have := IsAlgClosed.instInfinite (K := k)
  obtain ⟨c, hc⟩ := exists_conj_rootOp_neg hred hT hρ ha
  refine ⟨c, fun {ν v} hv => ⟨fun t => hc t hv, ?_⟩⟩
  obtain ⟨π, hπ0, hπ1, -⟩ := exists_wtProj hT hρ ν
  set m := ((weylRootDatum I hred hT).coroot a ν : k) with hm
  have j1 := (jet_ad hred hT hρ ha (rootOp hred hT ρ (-a))).mul (Jet.const (k := k) π)
  have j2 := ((Jet.const (k := k) (rootOp hred hT ρ (-a) * π)).add (((Jet.const (k := k) (c * m)).mul Jet.id).smul (Jet.const (k := k) π))).add
    (((Jet.const (k := k) (-c)).mul (jet_pow_id 2)).smul (Jet.const (k := k) (rootOp hred hT ρ a * π)))
  have h1 := (j1.unique (j2.congr' fun t => ?_)).2
  · have h2 := LinearMap.congr_fun h1 v
    simpa [mul_apply_eq_comp, hπ1 v hv] using h2
  · ext w
    have h3 := hc t (hπ0 w)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply] at h3 ⊢
    rw [h3]; module

/-- The bracket of the operators for `a` and `-a` is a scalar on each weight space. -/
theorem rootOp_comm_neg [FiniteDimensional k V] (hρ : IsRational ρ) {a ν : CharLattice k I} {v : V} (hv : v ∈ wt I ρ ν) : ∃ n : k,
    rootOp hred hT ρ a (rootOp hred hT ρ (-a) v) - rootOp hred hT ρ (-a) (rootOp hred hT ρ a v) = n • v := by
  by_cases ha : a ∈ rootSet I hT.isTorus
  swap; · exact ⟨0, by rw [rootOp_of_notMem hred hT ha]; simp⟩
  obtain ⟨c, hc⟩ := exists_rootOp_comm_neg hred hT hρ ha
  exact ⟨_, (hc hv).2⟩

include hT in
/-- Two operators which agree on the weight vectors are equal. -/
theorem end_ext [FiniteDimensional k V] (hρ : IsRational ρ) {d d' : Module.End k V} (h : ∀ ν, ∀ v ∈ wt I ρ ν, d v = d' v) : d = d' := by
  refine sub_eq_zero.1 (LinearMap.ker_eq_top.1 (eq_top_iff.2 ?_))
  rw [← iSup_wt_eq_top hT.isTorus hρ]
  exact iSup_le fun ν v hv => by rw [LinearMap.mem_ker, LinearMap.sub_apply, h ν v hv, sub_self]

/-- The algebra generated by the operators for the roots is normalised by `G(k)`. -/
theorem conj_mem_adjoin_rootOp [FiniteDimensional k V] (hρ : IsRational ρ) (g : WithConv (A →ₐ[k] k)) {d : Module.End k V}
    (hd : d ∈ Algebra.adjoin k (Set.range (rootOp hred hT ρ))) : ρ g * d * ρ g⁻¹ ∈ Algebra.adjoin k (Set.range (rootOp hred hT ρ)) := by
  have := IsAlgClosed.instInfinite (K := k)
  set D := Algebra.adjoin k (Set.range (rootOp hred hT ρ)) with hD
  have hE : ∀ b, rootOp hred hT ρ b ∈ D := fun b => Algebra.subset_adjoin ⟨b, rfl⟩
  -- it suffices to consider the generators
  have key : ∀ g, (∀ b ∈ rootSet I hT.isTorus, ρ g * rootOp hred hT ρ b * ρ g⁻¹ ∈ D) → ∀ d ∈ D, ρ g * d * ρ g⁻¹ ∈ D := fun g h d hd => by
    induction hd using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      by_cases hb : b ∈ rootSet I hT.isTorus
      · exact h b hb
      · rw [rootOp_of_notMem hred hT hb]; simp
    | algebraMap r =>
      rw [← Algebra.commutes, mul_assoc, rep_mul_inv_self, mul_one]
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => rw [mul_add, add_mul]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      have : ρ g * (x * y) * ρ g⁻¹ = (ρ g * x * ρ g⁻¹) * (ρ g * y * ρ g⁻¹) := by
        rw [show (ρ g * x * ρ g⁻¹) * (ρ g * y * ρ g⁻¹) = ρ g * x * (ρ g⁻¹ * ρ g) * y * ρ g⁻¹ by simp only [mul_assoc], rep_inv_mul_self, mul_one]
        simp only [mul_assoc]
      rw [this]; exact mul_mem hx hy
  have hroot : ∀ (a : CharLattice k I) (ha : a ∈ rootSet I hT.isTorus) (t : k), ∀ d ∈ D,
      ρ (rootPt I hred hT ha t) * d * ρ (rootPt I hred hT ha t)⁻¹ ∈ D := fun a ha t => key _ fun b hb => by
    by_cases h1 : b = a
    · subst h1
      have j1 := jet_conj hred hT hρ hb (rootPt I hred hT ha t)
      have h2 : ∀ s, rootPt I hred hT ha t * rootPt I hred hT hb s * (rootPt I hred hT ha t)⁻¹ = rootPt I hred hT hb s := fun s => by
        rw [← rootPt_neg, ← rootPt_add, ← rootPt_add]; congr 1; ring
      simp only [h2] at j1
      rw [← (jet_rootPt hred hT hρ hb Jet.id).unique j1 |>.2, one_smul]
      exact hE b
    by_cases h2 : b = -a
    · subst h2
      obtain ⟨c, hc⟩ := exists_rootOp_comm_neg hred hT hρ ha
      have h3 : ρ (rootPt I hred hT ha t) * rootOp hred hT ρ (-a) * ρ (rootPt I hred hT ha t)⁻¹ = rootOp hred hT ρ (-a) +
          t • (rootOp hred hT ρ a * rootOp hred hT ρ (-a) - rootOp hred hT ρ (-a) * rootOp hred hT ρ a) - (c * t ^ 2) • rootOp hred hT ρ a :=
        end_ext hT hρ fun ν v hv => by
          rw [(hc hv).1 t, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
            (hc hv).2, LinearMap.smul_apply]
          module
      rw [h3]
      exact sub_mem (add_mem (hE _) (Subalgebra.smul_mem _ (sub_mem (mul_mem (hE _) (hE _)) (mul_mem (hE _) (hE _))) _)) (Subalgebra.smul_mem _ (hE _) _)
    · obtain ⟨n, αs, f, h3, -⟩ := exists_conj_rootOp hred hT hρ ha hb h1 h2
      rw [h3]
      exact add_mem (sum_mem fun i _ => Subalgebra.smul_mem _ (hE _) _) (hE _)
  have htor : ∀ s ∈ killSubgroup (k := k) I, ∀ d ∈ D, ρ s * d * ρ s⁻¹ ∈ D := fun s hs => key _ fun b hb => by
    have hs' := (mem_killSubgroup_iff I s).1 hs
    have j1 := jet_conj hred hT hρ hb s
    simp only [torusPt_mul_rootPt_mul_inv I hred hT hb s hs'] at j1
    have j2 := jet_rootPt hred hT hρ hb (s := fun t => torusPtChar I s hs' (Multiplicative.ofAdd b) * t) (by
      have := (Jet.const (k := k) (torusPtChar I s hs' (Multiplicative.ofAdd b))).mul Jet.id
      rwa [mul_zero] at this)
    rw [← (j2.unique j1).2]
    exact Subalgebra.smul_mem _ (hE _) _
  have hg : g ∈ Subgroup.closure ((killSubgroup (k := k) I : Set (WithConv (A →ₐ[k] k))) ∪ rootPtSet I hred hT) := by
    rw [closure_killSubgroup_union_rootPtSet_eq_top I hred hT]; trivial
  have h1 : (∀ d ∈ D, ρ g * d * ρ g⁻¹ ∈ D) ∧ ∀ d ∈ D, ρ g⁻¹ * d * ρ g⁻¹⁻¹ ∈ D := by
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨α, hα, a, rfl⟩
      · exact ⟨htor x hx, htor _ (inv_mem hx)⟩
      · refine ⟨hroot α hα a, ?_⟩
        rw [← rootPt_neg]; exact hroot α hα (-a)
    | one => simp
    | mul x y _ _ hx hy =>
      refine ⟨fun d hd => ?_, fun d hd => ?_⟩
      · have := hx.1 _ (hy.1 d hd)
        rwa [mul_inv_rev, map_mul, map_mul, show ρ x * ρ y * d * (ρ y⁻¹ * ρ x⁻¹) = ρ x * (ρ y * d * ρ y⁻¹) * ρ x⁻¹ by simp only [mul_assoc]]
      · have := hy.2 _ (hx.2 d hd)
        rw [inv_inv] at this ⊢
        rw [inv_inv] at this
        rwa [mul_inv_rev, map_mul, map_mul, show ρ y⁻¹ * ρ x⁻¹ * d * (ρ x * ρ y) = ρ y⁻¹ * (ρ x⁻¹ * d * ρ x) * ρ y by simp only [mul_assoc]]
    | inv x _ hx => exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩
  exact h1.1 d hd

variable {hred hT} {b : (reductiveRootDatum I hred hT).Base}

/-- **The operators for the roots generate the algebra of all endomorphisms** of a simple module with restricted highest weight. -/
theorem adjoin_rootOp_eq_top (p : ℕ) [Fact p.Prime] [CharP k p] [FiniteDimensional k V] (hρ : IsRational ρ) (hs : NoSub ρ) {lam : CharLattice k I}
    (h : IsHighest b ρ lam) (hr : Restricted b p lam) : Algebra.adjoin k (Set.range (rootOp hred hT ρ)) = ⊤ := by
  rw [eq_top_iff, ← infAlg_eq_top p hρ hs h hr]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨α, hα, N, X, g, hX, rfl⟩
  rw [← rootOp_eq hred hT hX]
  exact conj_mem_adjoin_rootOp hred hT hρ g (Algebra.subset_adjoin ⟨α, rfl⟩)

/-- **Extremal vectors.** Suppose that the operators for the roots generate `End V`. If a nonzero vector of weight `η` is killed by the operators for all
roots `g` with `y g < 0`, then `y η ≤ y ν` for all weights `ν`. -/
theorem le_of_rootOp_eq_zero [FiniteDimensional k V] (hρ : IsRational ρ) (htop : Algebra.adjoin k (Set.range (rootOp hred hT ρ)) = ⊤)
    (y : CharLattice k I →+ ℤ) {η : CharLattice k I} {x : V} (hx : x ∈ wt I ρ η) (hx0 : x ≠ 0)
    (hkill : ∀ g ∈ rootSet I hT.isTorus, y g < 0 → rootOp hred hT ρ g x = 0) {ν : CharLattice k I} (hν : wt I ρ ν ≠ ⊥) : y η ≤ y ν := by
  let S : Submodule k V := sInf {M | x ∈ M ∧ ∀ a, 0 ≤ y a → ∀ w ∈ M, rootOp hred hT ρ a w ∈ M}
  have hxS : x ∈ S := Submodule.mem_sInf.2 fun M hM => hM.1
  have hS1 : ∀ a, 0 ≤ y a → ∀ w ∈ S, rootOp hred hT ρ a w ∈ S := fun a ha w hw =>
    Submodule.mem_sInf.2 fun M hM => hM.2 a ha w (Submodule.mem_sInf.1 hw M hM)
  -- the subspace spanned by the weight vectors in `S` whose images under all operators lie in `S`
  let Q : Set V := {w | ∃ κ, w ∈ wt I ρ κ ∧ y η ≤ y κ ∧ w ∈ S ∧ ∀ a, y a < 0 → rootOp hred hT ρ a w ∈ S}
  have hQ : S ≤ Submodule.span k Q := by
    refine sInf_le ⟨Submodule.subset_span ⟨η, hx, le_rfl, hxS, fun a ha => ?_⟩, fun a ha w hw => ?_⟩
    · by_cases h : a ∈ rootSet I hT.isTorus
      · rw [hkill a h ha]; exact zero_mem _
      · rw [rootOp_of_notMem hred hT h]; exact zero_mem _
    · induction hw using Submodule.span_induction with
      | zero => rw [map_zero]; exact zero_mem _
      | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
      | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ _ hu
      | mem w hw =>
        obtain ⟨κ, h1, h2, h3, h4⟩ := hw
        refine Submodule.subset_span ⟨κ + a, rootOp_mem_wt hred hT hρ h1 a, by rw [map_add]; omega, hS1 a ha w h3, fun c hc => ?_⟩
        have h5 := hS1 a ha _ (h4 c hc)
        by_cases h0 : c + a = 0
        · obtain rfl : c = -a := eq_neg_of_add_eq_zero_left h0
          obtain ⟨n, hn⟩ := rootOp_comm_neg hred hT hρ (a := a) h1
          rw [show rootOp hred hT ρ (-a) (rootOp hred hT ρ a w) = rootOp hred hT ρ a (rootOp hred hT ρ (-a) w) - n • w by rw [← hn]; abel]
          exact sub_mem h5 (S.smul_mem _ h3)
        · obtain ⟨n, hn⟩ := rootOp_comm hred hT hρ h0
          have h6 := LinearMap.congr_fun hn w
          rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply, sub_eq_iff_eq_add] at h6
          rw [h6]
          refine add_mem (S.smul_mem _ ?_) h5
          by_cases h7 : 0 ≤ y (c + a)
          · exact hS1 _ h7 w h3
          · exact h4 _ (not_le.1 h7)
  have hS2 : ∀ a, ∀ w ∈ S, rootOp hred hT ρ a w ∈ S := fun a w hw => by
    by_cases ha : 0 ≤ y a
    · exact hS1 a ha w hw
    · have h1 : Submodule.span k Q ≤ S.comap (rootOp hred hT ρ a) := Submodule.span_le.2 fun w ⟨_, _, _, _, h⟩ => h a (not_le.1 ha)
      exact h1 (hQ hw)
  have hS3 : ∀ d : Module.End k V, ∀ w ∈ S, d w ∈ S := fun d => by
    have hd : d ∈ Algebra.adjoin k (Set.range (rootOp hred hT ρ)) := htop ▸ trivial
    induction hd using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hS2 a
    | algebraMap r => exact fun w hw => S.smul_mem r hw
    | add d e _ _ h1 h2 => exact fun w hw => add_mem (h1 w hw) (h2 w hw)
    | mul d e _ _ h1 h2 => exact fun w hw => h1 _ (h2 w hw)
  have hS4 : S = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hx0
    have h1 := hS3 (f.smulRight ((f x)⁻¹ • w)) x hxS
    rwa [LinearMap.smulRight_apply, smul_inv_smul₀ hf] at h1
  by_contra hlt
  have h1 := iSupIndep_wt (ρ := ρ) hT.isTorus ν
  have h2 : (⨆ (j) (_ : j ≠ ν), wt I ρ j) = ⊤ := by
    rw [eq_top_iff, ← hS4]
    refine hQ.trans (Submodule.span_le.2 fun w ⟨κ, h3, h4, _⟩ => ?_)
    exact Submodule.mem_iSup_of_mem κ (Submodule.mem_iSup_of_mem (fun h => hlt (h ▸ h4)) h3)
  rw [h2, disjoint_top] at h1
  exact hν h1

/-! ### Single steps suffice -/

theorem coroot_reflect {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (ν : CharLattice k I) (n : ℕ) :
    (weylRootDatum I hred hT).coroot α (ν - n • α) = (weylRootDatum I hred hT).coroot α ν - 2 * n := by
  rw [map_sub, map_nsmul, (weylRootDatum I hred hT).coroot_self hα, nsmul_eq_mul]; ring

/-- If `ν - α` is a weight whenever `ν` is a weight with `⟨ν, α^∨⟩ ≥ 1`, then all weights of the `α`-string between `ν` and `s_α ν` occur. -/
theorem wt_sub_ne_bot_of_step [FiniteDimensional k V] {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (hstep : ∀ ν, wt I ρ ν ≠ ⊥ → 1 ≤ (weylRootDatum I hred hT).coroot α ν → wt I ρ (ν - α) ≠ ⊥) {ν : CharLattice k I} (hν : wt I ρ ν ≠ ⊥)
    {n : ℕ} (hn : (n : ℤ) ≤ (weylRootDatum I hred hT).coroot α ν) : wt I ρ (ν - n • α) ≠ ⊥ := by
  have h1 : ∀ n : ℕ, 2 * (n : ℤ) ≤ (weylRootDatum I hred hT).coroot α ν + 1 → wt I ρ (ν - n • α) ≠ ⊥ := fun n => by
    induction n with
    | zero => intro _; rwa [zero_nsmul, sub_zero]
    | succ n ih =>
      intro h
      push_cast at h
      have := hstep _ (ih (by omega)) (by rw [coroot_reflect hα]; omega)
      rwa [sub_sub, ← succ_nsmul] at this
  by_cases h2 : 2 * (n : ℤ) ≤ (weylRootDatum I hred hT).coroot α ν + 1
  · exact h1 n h2
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (weylRootDatum I hred hT).coroot α ν - n by omega)
    have h3 := wt_smul_ne_bot ((weylRootDatum I hred hT).s α) (h1 m (by omega))
    rw [(weylRootDatum I hred hT).s_smul hα, coroot_reflect hα] at h3
    convert h3 using 2
    rw [← natCast_zsmul, ← natCast_zsmul, sub_sub, ← add_zsmul]
    congr 2; omega

/-- The value of a linear form at `ν - α` is at least its smallest value on the weights, if `⟨ν, α^∨⟩ ≥ 1`. -/
theorem exists_wt_le [FiniteDimensional k V] {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) {ν : CharLattice k I} (hν : wt I ρ ν ≠ ⊥)
    (h1 : 1 ≤ (weylRootDatum I hred hT).coroot α ν) (y : CharLattice k I →+ ℤ) : ∃ κ, wt I ρ κ ≠ ⊥ ∧ y κ ≤ y (ν - α) := by
  rcases le_total 0 (y α) with h | h
  · refine ⟨_, wt_smul_ne_bot ((weylRootDatum I hred hT).s α) hν, ?_⟩
    rw [(weylRootDatum I hred hT).s_smul hα, map_sub, map_sub, map_zsmul, smul_eq_mul]
    nlinarith
  · exact ⟨ν, hν, by rw [map_sub]; omega⟩

/-! ### Components of type `A` -/

section TypeA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (hred hT) in
/-- The roots `r i j`, `i ≠ j`, form a component of type `A` of the root system (or are absent, if `ι` has at most one element), with `r i j = e_i - e_j` in the usual coordinates: the other
roots are orthogonal to them. -/
structure IsTypeAFamily (r : ι → ι → CharLattice k I) : Prop where
  mem : ∀ i j, i ≠ j → r i j ∈ rootSet I hT.isTorus
  add : ∀ i j l, r i j + r j l = r i l
  pairing : ∀ i j, i ≠ j → ∀ l m, (weylRootDatum I hred hT).coroot (r i j) (r l m) =
    (if i = l then 1 else 0) - (if i = m then 1 else 0) - (if j = l then 1 else 0) + (if j = m then 1 else 0)
  orth : ∀ g ∈ rootSet I hT.isTorus, (∀ i j, g ≠ r i j) → ∀ i j, i ≠ j → (weylRootDatum I hred hT).coroot (r i j) g = 0

/-- The coordinates for a family of type `A`, up to a common factor. -/
noncomputable def coordA (r : ι → ι → CharLattice k I) (i : ι) : CharLattice k I →+ ℤ :=
  ∑ j ∈ Finset.univ.erase i, (weylRootDatum I hred hT).coroot (r i j)

theorem IsTypeAFamily.coordA_apply {r : ι → ι → CharLattice k I} (h : IsTypeAFamily hred hT r) (l i j : ι) :
    coordA (hred := hred) (hT := hT) r l (r i j) = Fintype.card ι * ((if l = i then 1 else 0) - (if l = j then 1 else 0)) := by
  have h1 : ∀ a : ι, ∑ m ∈ Finset.univ.erase l, (if m = a then (1 : ℤ) else 0) = if l = a then 0 else 1 := fun a => by
    rw [Finset.sum_ite_eq']; simp [eq_comm]
  have hc : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨l⟩
  have h2 : ((Finset.univ.erase l).card : ℤ) = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  rw [coordA, AddMonoidHom.finsetSum_apply, Finset.sum_congr rfl fun m hm => h.pairing l m (Finset.ne_of_mem_erase hm).symm i j]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h1, Finset.sum_const, nsmul_eq_mul, h2]
  split_ifs <;> ring

theorem IsTypeAFamily.coordA_eq_zero {r : ι → ι → CharLattice k I} (h : IsTypeAFamily hred hT r) (l : ι) {g : CharLattice k I}
    (hg : g ∈ rootSet I hT.isTorus) (hg' : ∀ i j, g ≠ r i j) : coordA (hred := hred) (hT := hT) r l g = 0 := by
  rw [coordA, AddMonoidHom.finsetSum_apply]
  exact Finset.sum_eq_zero fun m hm => h.orth g hg hg' l m (Finset.ne_of_mem_erase hm).symm

/-- Walks along nonzero vectors: from `x` in state `s` one may pass to `rootOp (r s' s) x` in state `s' ≠ t`. -/
inductive WalkA (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (r : ι → ι → CharLattice k I) (t : ι) (s : ι) (x : V) : ι → V → Prop
  | refl : WalkA ρ r t s x s x
  | step {s' s'' : ι} {x' : V} : WalkA ρ r t s x s' x' → s'' ≠ t → rootOp hred hT ρ (r s'' s') x' ≠ 0 →
      WalkA ρ r t s x s'' (rootOp hred hT ρ (r s'' s') x')

omit [IsDomain (A ⧸ I)] [Fintype ι] [DecidableEq ι] in
theorem WalkA.trans {r : ι → ι → CharLattice k I} {t s s' s'' : ι} {x x' x'' : V} (h : WalkA (hred := hred) (hT := hT) ρ r t s x s' x')
    (h' : WalkA (hred := hred) (hT := hT) ρ r t s' x' s'' x'') : WalkA (hred := hred) (hT := hT) ρ r t s x s'' x'' := by
  induction h' with
  | refl => exact h
  | step _ h1 h2 ih => exact ih.step h1 h2

/-- The single step for components of type `A`. -/
theorem wt_sub_ne_bot_of_typeA_step [FiniteDimensional k V] (hρ : IsRational ρ) (htop : Algebra.adjoin k (Set.range (rootOp hred hT ρ)) = ⊤)
    {r : ι → ι → CharLattice k I} (hr : IsTypeAFamily hred hT r) {q t : ι} (hqt : q ≠ t) {ν : CharLattice k I} (hν : wt I ρ ν ≠ ⊥)
    (h1 : 1 ≤ (weylRootDatum I hred hT).coroot (r q t) ν) : wt I ρ (ν - r q t) ≠ ⊥ := by
  classical
  intro hbot
  set μ := ν - r q t with hμ
  have hself : ∀ i, r i i = 0 := fun i => by have := hr.add i i i; simpa using this
  have hneg : ∀ i j, r i j + r j i = 0 := fun i j => by rw [hr.add, hself]
  have hN : (0 : ℤ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨q⟩
  -- the states
  let St : ι × V → Prop := fun w => w.1 ≠ t ∧ w.2 ∈ wt I ρ (μ + r w.1 t) ∧ w.2 ≠ 0
  have hwalk : ∀ {s x s' x'}, WalkA (hred := hred) (hT := hT) ρ r t s x s' x' → St (s, x) → St (s', x') := fun {s x s' x'} h hs => by
    induction h with
    | refl => exact hs
    | @step a c z _ h2 h3 ih =>
      refine ⟨h2, ?_, h3⟩
      have := rootOp_mem_wt hred hT hρ ih.2.1 (r c a)
      rwa [add_assoc, add_comm (r a t), hr.add] at this
  let R : ι × V → Finset ι := fun w => Finset.univ.filter fun s' => ∃ x', WalkA (hred := hred) (hT := hT) ρ r t w.1 w.2 s' x'
  obtain ⟨v, hv, hv0⟩ := (wt I ρ ν).ne_bot_iff.1 hν
  have hex : ∃ n, ∃ w, St w ∧ (R w).card = n := ⟨_, (q, v), ⟨hqt, by rwa [hμ, sub_add_cancel], hv0⟩, rfl⟩
  obtain ⟨⟨s, x⟩, hx, hcard⟩ := Nat.find_spec hex
  set S := R (s, x) with hS
  have hRS : ∀ {s' x'}, WalkA (hred := hred) (hT := hT) ρ r t s x s' x' → R (s', x') = S := fun {s' x'} h => by
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨x'', h''⟩ := (Finset.mem_filter.1 ha).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x'', h.trans h''⟩
    · rw [hcard]; exact Nat.find_min' hex ⟨_, hwalk h hx, rfl⟩
  have hmemS : ∀ {s' x'}, WalkA (hred := hred) (hT := hT) ρ r t s x s' x' → s' ∈ S := fun {s' x'} h => Finset.mem_filter.2 ⟨Finset.mem_univ _, x', h⟩
  -- in the state `s'` the operators for `r l s'`, `l ∉ S`, vanish
  have hkill : ∀ {s' x'}, WalkA (hred := hred) (hT := hT) ρ r t s x s' x' → ∀ l ∉ S, rootOp hred hT ρ (r l s') x' = 0 := fun {s' x'} h l hl => by
    by_cases hlt : l = t
    · subst hlt
      have h2 := rootOp_mem_wt hred hT hρ (hwalk h hx).2.1 (r l s')
      rwa [add_assoc, hneg, add_zero, hbot, Submodule.mem_bot] at h2
    · by_contra h0
      exact hl (hmemS (h.step hlt h0))
  -- the set of killed states grows along a walk
  have hgrow : ∀ {s' x'}, WalkA (hred := hred) (hT := hT) ρ r t s x s' x' → ∀ {s'' x''}, WalkA (hred := hred) (hT := hT) ρ r t s' x' s'' x'' →
      ∀ a ∈ S, (∀ l ∉ S, rootOp hred hT ρ (r l a) x' = 0) → ∀ l ∉ S, rootOp hred hT ρ (r l a) x'' = 0 := fun {s' x'} h {s'' x''} h' a ha hka => by
    induction h' with
    | refl => exact hka
    | @step c e z hw h2 h3 ih =>
      intro l hl
      have hz := h.trans hw
      have he := hmemS (hz.step h2 h3)
      have hc := hmemS hz
      by_cases hae : a = e
      · subst hae; exact hkill (hz.step h2 h3) l hl
      have hla : l ≠ a := fun h => hl (h ▸ ha)
      have hlc : l ≠ c := fun h => hl (h ▸ hc)
      have hle : l ≠ e := fun h => hl (h ▸ he)
      have hec : e ≠ c := fun h => h3 (by rw [h, hself, rootOp_of_notMem hred hT fun h => h.1 rfl]; rfl)
      have e1 : coordA (hred := hred) (hT := hT) r l (r l a + r e c) = Fintype.card ι := by
        rw [map_add, hr.coordA_apply, hr.coordA_apply]; simp [hla, hlc, hle]
      have e2 : 0 < coordA (hred := hred) (hT := hT) r e (r l a + r e c) := by
        rw [map_add, hr.coordA_apply, hr.coordA_apply]; simpa [Ne.symm hae, hec, Ne.symm hle] using hN
      have hsum : r l a + r e c ≠ 0 := fun h => by rw [h, map_zero] at e1; omega
      have hnot : r l a + r e c ∉ rootSet I hT.isTorus := fun hg => by
        by_cases h5 : ∀ i j, r l a + r e c ≠ r i j
        · rw [hr.coordA_eq_zero l hg h5] at e1; omega
        · push Not at h5
          obtain ⟨i, j, h5⟩ := h5
          rw [h5, hr.coordA_apply] at e1 e2
          have hli : l = i := by
            by_contra h; rw [ite_eq_right h] at e1
            split_ifs at e1 <;> nlinarith
          have hei : e = i := by
            by_contra h; rw [ite_eq_right h] at e2
            split_ifs at e2 <;> nlinarith
          exact hle (hli.trans hei.symm)
      obtain ⟨n, hn⟩ := rootOp_comm hred hT hρ hsum
      rw [rootOp_of_notMem hred hT hnot, smul_zero, sub_eq_zero] at hn
      have h6 := LinearMap.congr_fun hn z
      rw [mul_apply_eq_comp, mul_apply_eq_comp, ih l hl, map_zero] at h6
      exact h6
  -- a walk through all states
  have hall : ∀ B : Finset ι, B ⊆ S → ∃ s' x', WalkA (hred := hred) (hT := hT) ρ r t s x s' x' ∧ ∀ a ∈ B, ∀ l ∉ S, rootOp hred hT ρ (r l a) x' = 0 := fun B => by
    induction B using Finset.induction_on with
    | empty => exact fun _ => ⟨s, x, .refl, by simp⟩
    | insert a B _ ih =>
      intro hB
      obtain ⟨s', x', h, hk⟩ := ih ((Finset.subset_insert _ _).trans hB)
      have ha : a ∈ R (s', x') := by rw [hRS h]; exact hB (Finset.mem_insert_self _ _)
      obtain ⟨x'', h''⟩ := (Finset.mem_filter.1 ha).2
      refine ⟨a, x'', h.trans h'', fun c hc => ?_⟩
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact hkill (h.trans h'')
      · exact hgrow h h'' c (hB (Finset.mem_insert_of_mem hc)) (hk c hc)
  obtain ⟨s', x', h, hk⟩ := hall S subset_rfl
  have hst := hwalk h hx
  have htS : t ∉ S := fun ht => by
    obtain ⟨x'', h''⟩ := (Finset.mem_filter.1 ht).2
    exact (hwalk h'' hx).1 rfl
  have hy : ∀ i j, (∑ a ∈ S, coordA (hred := hred) (hT := hT) r a) (r i j) =
      Fintype.card ι * ((if i ∈ S then 1 else 0) - (if j ∈ S then 1 else 0)) := fun i j => by
    rw [AddMonoidHom.finsetSum_apply, Finset.sum_congr rfl fun a _ => hr.coordA_apply a i j, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
  obtain ⟨κ, hκ, hle⟩ := exists_wt_le (hr.mem q t hqt) hν h1 (∑ a ∈ S, coordA (hred := hred) (hT := hT) r a)
  have h7 := le_of_rootOp_eq_zero hρ htop (∑ a ∈ S, coordA (hred := hred) (hT := hT) r a) hst.2.1 hst.2.2 (fun g hg hlt => ?_) hκ
  · rw [map_add, hy, ite_eq_left (hmemS h), ite_eq_right htS] at h7
    have : (0 : ℤ) < Fintype.card ι := hN
    change _ ≤ (∑ a ∈ S, coordA (hred := hred) (hT := hT) r a) μ at hle
    linarith
  · by_cases h5 : ∀ i j, g ≠ r i j
    · rw [AddMonoidHom.finsetSum_apply, Finset.sum_eq_zero fun a _ => hr.coordA_eq_zero a hg h5] at hlt
      exact absurd hlt (lt_irrefl _)
    · push Not at h5
      obtain ⟨i, j, rfl⟩ := h5
      rw [hy] at hlt
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi] at hlt; split_ifs at hlt <;> nlinarith
      · by_cases hj : j ∈ S
        · exact hk j hj i hi
        · simp [hi, hj] at hlt

/-- **Weights of simple modules with restricted highest weight, type `A`.** Let `α = r i j` be a root in a component of type `A`. If `μ` is a weight and
`0 ≤ n ≤ ⟨μ, α^∨⟩`, then `μ - n • α` is a weight. -/
theorem wt_sub_ne_bot_of_typeA (p : ℕ) [Fact p.Prime] [CharP k p] [FiniteDimensional k V] (hρ : IsRational ρ) (hs : NoSub ρ) {lam : CharLattice k I}
    (h : IsHighest b ρ lam) (hlam : Restricted b p lam) {r : ι → ι → CharLattice k I} (hr : IsTypeAFamily hred hT r) {i j : ι} (hij : i ≠ j)
    {μ : CharLattice k I} (hμ : wt I ρ μ ≠ ⊥) {n : ℕ} (hn : (n : ℤ) ≤ (weylRootDatum I hred hT).coroot (r i j) μ) : wt I ρ (μ - n • r i j) ≠ ⊥ :=
  wt_sub_ne_bot_of_step (hr.mem i j hij) (fun _ h1 h2 => wt_sub_ne_bot_of_typeA_step hρ (adjoin_rootOp_eq_top p hρ hs h hlam) hr hij h1 h2) hμ hn

end TypeA

/-! ### Sums of two short roots -/

theorem coroot_neg_apply {a : CharLattice k I} (ha : a ∈ rootSet I hT.isTorus) (ν : CharLattice k I) :
    (weylRootDatum I hred hT).coroot (-a) ν = -(weylRootDatum I hred hT).coroot a ν := by
  have : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  have := Fintype.ofFinite (WeylGroup k I)
  set y := (weylRootDatum I hred hT).coroot a with hy
  have h1 := (weylRootDatum I hred hT).coroot_mul_form (y := y) ha ν
  have h2 := (weylRootDatum I hred hT).coroot_mul_form (y := y) (neg_mem_rootSet I hred hT ha) ν
  have h3 := LatticeReflectionDatum.form_self_pos (W := WeylGroup k I) (y := y) (x := a)
    (by rw [hy, (weylRootDatum I hred hT).coroot_self ha]; norm_num)
  rw [← neg_one_zsmul a] at h2 ⊢
  simp only [LatticeReflectionDatum.form_zsmul_left, LatticeReflectionDatum.form_zsmul_right] at h2
  rw [← hy] at h1
  refine mul_right_cancel₀ h3.ne' ?_
  linarith

section Bracket

/-- The value of a first-order expansion under a linear map. -/
theorem Jet.map {k B B' : Type*} [Field k] [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] {F : k → B} {u z : B} (h : Jet F u z) (φ : B →ₗ[k] B') :
    Jet (fun t => φ (F t)) (φ u) (φ z) := by
  obtain ⟨P, q, h1, h2, h3, h4⟩ := h
  let P' : Polynomial B' := ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (φ (P.coeff i))
  have hP : ∀ n, P'.coeff n = φ (P.coeff n) := fun n => by
    rw [Polynomial.finsetSum_coeff]
    by_cases h : n < P.natDegree + 1
    · rw [Finset.sum_eq_single n (fun i _ hi => Polynomial.coeff_monomial_of_ne _ hi.symm) fun h' => absurd (Finset.mem_range.2 h) h',
        Polynomial.coeff_monomial_same]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact Finset.sum_eq_zero fun i hi => Polynomial.coeff_monomial_of_ne _ (by have := Finset.mem_range.1 hi; omega)
  refine ⟨P', q, h1, h2.subset fun t ht h0 => ht ?_, by rw [hP, h3], by rw [hP, h4, map_add, map_smul]⟩
  rw [← map_smul, h0, Polynomial.eval_eq_sum_range, map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_monomial, ← map_pow, ← map_pow, ← Algebra.commutes, ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]

variable (hred hT)

theorem weyl_conj_rootOp [FiniteDimensional k V] (hρ : IsRational ρ) (w : WeylGroup k I) {g : CharLattice k I} (hg : g ∈ rootSet I hT.isTorus)
    (h0 : rootOp hred hT ρ g = 0) : rootOp hred hT ρ (w • g) = 0 := by
  have := IsAlgClosed.instInfinite (K := k)
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  obtain ⟨d, hd, hconj⟩ := exists_conj_rootPt_smul I hred hT hg n
  have j1 := jet_conj hred hT hρ hg n.1
  simp only [hconj] at j1
  have j2 := jet_rootPt hred hT hρ (smul_mem_rootSet I hT.isTorus (QuotientGroup.mk n) hg) (s := fun t => d * t) (c := d) (by
      simpa using (Jet.const (k := k) d).mul Jet.id)
  have h1 := (j2.unique j1).2
  rw [h0, mul_zero, zero_mul] at h1
  exact (smul_eq_zero.1 h1).resolve_left hd

omit [IsDomain (A ⧸ I)] in
theorem rootOp_mem_wt_linHom [FiniteDimensional k V] (hρ : IsRational ρ) (g : CharLattice k I) : rootOp hred hT ρ g ∈ wt I (ρ.linHom ρ) g := by
  have := IsAlgClosed.instInfinite (K := k)
  by_cases hg : g ∈ rootSet I hT.isTorus
  swap; · rw [rootOp_of_notMem hred hT hg]; exact zero_mem _
  intro s hs
  have j1 := jet_conj hred hT hρ hg s
  simp only [torusPt_mul_rootPt_mul_inv I hred hT hg s hs] at j1
  have j2 := jet_rootPt hred hT hρ hg (s := fun t => torusPtChar I s hs (Multiplicative.ofAdd g) * t) (by
    have := (Jet.const (k := k) (torusPtChar I s hs (Multiplicative.ofAdd g))).mul Jet.id
    rwa [mul_zero] at this)
  have h1 := (j1.unique j2).2
  rw [mul_one, zero_mul, add_zero] at h1
  exact h1

omit [IsDomain (A ⧸ I)] in
/-- The operator for the root `a` on `End V` is the bracket with the operator for `a` on `V`. -/
theorem rootOp_linHom [FiniteDimensional k V] (hρ : IsRational ρ) {a : CharLattice k I} (ha : a ∈ rootSet I hT.isTorus) (d : Module.End k V) :
    rootOp hred hT (ρ.linHom ρ) a d = rootOp hred hT ρ a * d - d * rootOp hred hT ρ a := by
  have := IsAlgClosed.instInfinite (K := k)
  have j1 := (jet_rootPt hred hT (hρ.linHom hρ) ha Jet.id).map (LinearMap.applyₗ d)
  have j2 := jet_ad hred hT hρ ha d
  have h1 := (j1.unique (j2.congr' fun t => ?_)).2
  · rw [one_smul] at h1; exact h1
  · rfl

/-- Let `a`, `b`, `b - a` and `a + b` be roots such that `b - n a` is not a root for `n ≥ 2`, and let `⟨b, a^∨⟩ = 0`. If the characteristic is not two,
then the operator for `a + b` is a multiple of the bracket of the operators for `a` and `b`. -/
theorem rootOp_add_eq_zero [FiniteDimensional k V] (hρ : IsRational ρ) (h2 : (2 : k) ≠ 0) {a b : CharLattice k I} (ha : a ∈ rootSet I hT.isTorus)
    (hb : b ∈ rootSet I hT.isTorus) (hba : b - a ∈ rootSet I hT.isTorus) (hno : ∀ n : ℕ, 2 ≤ n → b - n • a ∉ rootSet I hT.isTorus) (hab0 : a + b ≠ 0)
    (hpair : (weylRootDatum I hred hT).coroot a b = 0) {x : V} (hax : rootOp hred hT ρ a x = 0) (hbx : rootOp hred hT ρ b x = 0) :
    rootOp hred hT ρ (a + b) x = 0 := by
  obtain ⟨n, hn⟩ := rootOp_comm hred hT hρ hab0
  have h3 : n • rootOp hred hT ρ (a + b) x = 0 := by
    rw [← LinearMap.smul_apply, ← hn, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hax, hbx, map_zero, map_zero, sub_zero]
  rcases smul_eq_zero.1 h3 with h0 | h0
  swap; · exact h0
  rw [h0, zero_smul] at hn
  -- now the bracket vanishes
  suffices hZ : rootOp hred hT ρ (b - a) = 0 by
    have h4 := weyl_conj_rootOp hred hT hρ ((weylRootDatum I hred hT).s a) hba hZ
    rw [(weylRootDatum I hred hT).s_smul ha, map_sub, hpair, (weylRootDatum I hred hT).coroot_self ha] at h4
    rw [show a + b = b - a - (0 - 2 : ℤ) • a by module, h4]; rfl
  set Z := rootOp hred hT ρ (b - a) with hZdef
  have hσ := hρ.linHom hρ
  have hna := neg_mem_rootSet I hred hT ha
  obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hσ hna
  obtain ⟨N', Y, hY⟩ := exists_rootOps hred hT hσ (neg_mem_rootSet I hred hT hna)
  obtain ⟨c, hc, hstr⟩ := exists_string hred hT hσ hna hX hY
  have hfix : ∀ t : k, (ρ.linHom ρ) (rootPt I hred hT hna t) Z = Z := fun t => by
    change ρ (rootPt I hred hT hna t) * (Z * ρ (rootPt I hred hT hna t)⁻¹) = Z
    have hne : b - a ≠ -a := fun h => hb.1 (by simpa [sub_eq_add_neg] using h)
    have hne' : b - a ≠ - -a := fun h => by
      have h5 := congrArg ((weylRootDatum I hred hT).coroot a) h
      rw [neg_neg, map_sub, hpair, (weylRootDatum I hred hT).coroot_self ha] at h5; omega
    obtain ⟨n, αs, f, h5, h6⟩ := exists_conj_rootOp hred hT hρ hna hba hne hne'
    rw [← mul_assoc, h5, Finset.sum_eq_zero, zero_add]
    intro i _
    by_cases h7 : ∃ d ∈ (f i).support, d 1 = 1
    · obtain ⟨d, hd, hd1⟩ := h7
      have h8 := h6 i d hd
      rw [rootOp_of_notMem hred hT (fun hr => hno (d 0 + 1) (by omega) ?_), smul_zero]
      rw [← h8.2.2, hd1] at hr
      convert hr using 1
      push_cast; module
    · rw [linPart, Finset.sum_eq_zero, zero_smul]
      intro d hd
      exact absurd ⟨d, (Finset.mem_filter.1 hd).1, (Finset.mem_filter.1 hd).2⟩ h7
  have hXZ : ∀ n, 1 ≤ n → X n Z = 0 := fun n hn => by
    rw [hX.eq_of_forall (w := fun _ => Z) (M := 1) (fun t => by rw [hfix]; simp) n, ite_eq_right (by omega)]
  have hm : (weylRootDatum I hred hT).coroot (-a) (b - a) = (2 : ℕ) := by
    rw [coroot_neg_apply ha, map_sub, hpair, (weylRootDatum I hred hT).coroot_self ha]; rfl
  have h5 := hstr (rootOp_mem_wt_linHom hred hT hρ (b - a)) hXZ hm 2
  have h6 := hY.pow_one 2 Z
  have h7 : Y 1 = rootOp hred hT (ρ.linHom ρ) a := by rw [← rootOp_eq hred hT hY, neg_neg]
  rw [h7, pow_two, mul_apply_eq_comp, rootOp_linHom hred hT hρ ha Z] at h6
  obtain ⟨n', hn'⟩ := rootOp_comm hred hT hρ (a := a) (b := b - a) (by rw [add_sub_cancel]; exact hb.1)
  rw [hn', add_sub_cancel, map_smul, rootOp_linHom hred hT hρ ha, hn, smul_zero] at h6
  have h8 : Y 2 Z = 0 := (smul_eq_zero.1 h6.symm).resolve_left (by simpa using h2)
  rw [h8, map_zero, smul_zero] at h5
  simpa using h5.symm

end Bracket

/-! ### Components of type `B` -/

section TypeB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (hred hT) in
/-- The roots `± e i` and `± e i ± e j`, `i ≠ j`, form a component of type `B` of the root system (type `A_1` if there is one index, and type `B_2 = C_2`
if there are two): the other roots are orthogonal to all `e i`. -/
structure IsTypeBFamily (e : ι → CharLattice k I) : Prop where
  mem : ∀ i, e i ∈ rootSet I hT.isTorus
  add_mem : ∀ i j, i ≠ j → e i + e j ∈ rootSet I hT.isTorus
  sub_mem : ∀ i j, i ≠ j → e i - e j ∈ rootSet I hT.isTorus
  pairing : ∀ i j, (weylRootDatum I hred hT).coroot (e i) (e j) = if i = j then 2 else 0
  cases : ∀ g ∈ rootSet I hT.isTorus, (∃ i, g = e i ∨ g = -e i) ∨
    (∃ i j, i ≠ j ∧ (g = e i + e j ∨ g = e i - e j ∨ g = -e i - e j)) ∨ ∀ i, (weylRootDatum I hred hT).coroot (e i) g = 0

/-- The opposite sign. -/
def opp (a : ι × Bool) : ι × Bool := (a.1, !a.2)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem opp_opp (a : ι × Bool) : opp (opp a) = a := by simp [opp]

omit [Fintype ι] [DecidableEq ι] in
theorem opp_ne (a : ι × Bool) : opp a ≠ a := fun h => by have := congrArg Prod.snd h; simp [opp] at this

omit [Fintype ι] [DecidableEq ι] in
theorem opp_eq_iff {a b : ι × Bool} : opp a = b ↔ a = opp b := ⟨fun h => by rw [← h, opp_opp], fun h => by rw [h, opp_opp]⟩

/-- The signed vectors `± e i`. -/
noncomputable def sgnE (e : ι → CharLattice k I) (a : ι × Bool) : CharLattice k I := if a.2 then e a.1 else -e a.1

omit [Fintype ι] [DecidableEq ι] [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
theorem sgnE_opp (e : ι → CharLattice k I) (a : ι × Bool) : sgnE e (opp a) = -sgnE e a := by
  obtain ⟨i, s⟩ := a; cases s <;> simp [sgnE, opp]

/-- The signed coordinates. -/
noncomputable def sgnC (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) (e : ι → CharLattice k I) (a : ι × Bool) :
    CharLattice k I →+ ℤ :=
  if a.2 then (weylRootDatum I hred hT).coroot (e a.1) else -(weylRootDatum I hred hT).coroot (e a.1)

namespace IsTypeBFamily

variable {e : ι → CharLattice k I} (h : IsTypeBFamily hred hT e)
include h

omit [Fintype ι] in
theorem sgnC_apply (a c : ι × Bool) : sgnC hred hT e a (sgnE e c) = 2 * ((if a = c then 1 else 0) - (if a = opp c then 1 else 0)) := by
  obtain ⟨i, s⟩ := a; obtain ⟨j, u⟩ := c
  cases s <;> cases u <;> simp [sgnC, sgnE, opp, h.pairing]

omit [Fintype ι] in
theorem sgnE_mem (a : ι × Bool) : sgnE e a ∈ rootSet I hT.isTorus := by
  obtain ⟨i, s⟩ := a
  cases s
  · simpa [sgnE] using neg_mem_rootSet I hred hT (h.mem i)
  · simpa [sgnE] using h.mem i

omit [Fintype ι] in
theorem sgnE_add_mem {a c : ι × Bool} (h1 : c ≠ a) (h2 : c ≠ opp a) : sgnE e a + sgnE e c ∈ rootSet I hT.isTorus := by
  obtain ⟨i, s⟩ := a; obtain ⟨j, u⟩ := c
  have hij : i ≠ j := by
    rintro rfl
    cases s <;> cases u <;> simp [opp] at h1 h2
  cases s <;> cases u <;> simp only [sgnE, ite_true, Bool.false_eq_true, ite_false]
  · rw [← neg_add]; exact neg_mem_rootSet I hred hT (h.add_mem i j hij)
  · rw [neg_add_eq_sub]; exact h.sub_mem j i hij.symm
  · rw [← sub_eq_add_neg]; exact h.sub_mem i j hij
  · exact h.add_mem i j hij

omit [Fintype ι] in
/-- The roots in terms of the signed vectors. -/
theorem root_cases {g : CharLattice k I} (hg : g ∈ rootSet I hT.isTorus) : (∃ a, g = sgnE e a) ∨ (∃ a c, c ≠ a ∧ c ≠ opp a ∧ g = sgnE e a + sgnE e c) ∨
    ∀ a, sgnC hred hT e a g = 0 := by
  rcases h.cases g hg with ⟨i, h1 | h1⟩ | ⟨i, j, hij, h1 | h1 | h1⟩ | h1
  · exact .inl ⟨(i, true), by simpa [sgnE] using h1⟩
  · exact .inl ⟨(i, false), by simpa [sgnE] using h1⟩
  · exact .inr (.inl ⟨(i, true), (j, true), by simp [hij.symm], by simp [opp], by simpa [sgnE] using h1⟩)
  · exact .inr (.inl ⟨(i, true), (j, false), by simp, by simp [opp, hij.symm], by simpa [sgnE, sub_eq_add_neg] using h1⟩)
  · exact .inr (.inl ⟨(i, false), (j, false), by simp [hij.symm], by simp [opp], by simpa [sgnE, sub_eq_add_neg] using h1⟩)
  · refine .inr (.inr fun a => ?_)
    obtain ⟨i, s⟩ := a
    cases s <;> simp [sgnC, h1]

/-- A sum of at least three of the signed vectors, no two of them opposite, is not a root and is not zero. -/
theorem sum_notMem (L : List (ι × Bool)) (hL : 3 ≤ L.length) (hopp : ∀ a ∈ L, opp a ∉ L) :
    (L.map (sgnE e)).sum ≠ 0 ∧ (L.map (sgnE e)).sum ∉ rootSet I hT.isTorus := by
  let y : CharLattice k I →+ ℤ := ∑ i, sgnC hred hT e (i, decide ((i, true) ∈ L))
  have h1 : ∀ a, y (sgnE e a) = 2 * ((if a.2 = decide ((a.1, true) ∈ L) then 1 else 0) - (if (!a.2) = decide ((a.1, true) ∈ L) then 1 else 0)) := fun a => by
    rw [AddMonoidHom.finsetSum_apply, Finset.sum_eq_single a.1]
    · rw [h.sgnC_apply]
      obtain ⟨i, s⟩ := a
      simp only [opp, Prod.mk.injEq, true_and, eq_comm]
    · intro j _ hj
      rw [h.sgnC_apply]
      simp [opp, Prod.ext_iff, hj]
    · simp
  have h2 : ∀ a, y (sgnE e a) ≤ 2 := fun a => by rw [h1]; split_ifs <;> norm_num
  have h3 : ∀ a ∈ L, y (sgnE e a) = 2 := fun a ha => by
    rw [h1]
    obtain ⟨i, s⟩ := a
    cases s
    · have := hopp _ ha
      simp only [opp, Bool.not_false] at this
      simp [this]
    · simp [ha]
  have h4 : y (L.map (sgnE e)).sum = 2 * L.length := by
    rw [map_list_sum, List.map_map, List.map_congr_left (f := y ∘ sgnE e) (g := fun _ => (2 : ℤ)) fun a ha => h3 a ha]
    simp [mul_comm]
  have hL' : (3 : ℤ) ≤ L.length := by exact_mod_cast hL
  refine ⟨fun h0 => by rw [h0, map_zero] at h4; omega, fun hg => ?_⟩
  rcases h.root_cases hg with ⟨a, h5⟩ | ⟨a, c, -, -, h5⟩ | h5
  · rw [h5] at h4; have := h2 a; omega
  · rw [h5, map_add] at h4; have := h2 a; have := h2 c; omega
  · rw [AddMonoidHom.finsetSum_apply, Finset.sum_eq_zero fun i _ => h5 _] at h4; omega

omit [Fintype ι] in
theorem two_smul_notMem (a : ι × Bool) : sgnE e a + sgnE e a ∉ rootSet I hT.isTorus := fun hg => by
  have h0 : ∀ c, sgnC hred hT e a (sgnE e c) ≤ 2 := fun c => by rw [h.sgnC_apply]; split_ifs <;> norm_num
  have h1 : sgnC hred hT e a (sgnE e a + sgnE e a) = 4 := by rw [map_add, h.sgnC_apply]; simp [(opp_ne a).symm]
  rcases h.root_cases hg with ⟨c, h5⟩ | ⟨c, d, h6, h7, h5⟩ | h5
  · rw [h5] at h1; have := h0 c; omega
  · rw [h5, map_add, h.sgnC_apply, h.sgnC_apply] at h1
    have h8 : a = c ∧ a = d := by constructor <;> · by_contra h9; rw [ite_eq_right h9] at h1; split_ifs at h1 <;> omega
    exact h6 (h8.2.symm.trans h8.1)
  · rw [h5] at h1; omega

/-- The operators for `± e i ± e j` are generated by those for the short roots, if `p ≠ 2`. -/
theorem rootOp_add_eq_zero [FiniteDimensional k V] (hρ : IsRational ρ) (h2 : (2 : k) ≠ 0) (a c : ι × Bool) {x : V}
    (ha : rootOp hred hT ρ (sgnE e a) x = 0) (hc : rootOp hred hT ρ (sgnE e c) x = 0) : rootOp hred hT ρ (sgnE e a + sgnE e c) x = 0 := by
  by_cases h1 : c = a
  · subst h1; rw [rootOp_of_notMem hred hT (h.two_smul_notMem c)]; rfl
  by_cases h3 : c = opp a
  · subst h3
    rw [sgnE_opp, add_neg_cancel, rootOp_of_notMem hred hT fun h => h.1 rfl]; rfl
  have h4 : c ≠ opp (opp a) := by rwa [opp_opp]
  have h5 := h.sgnE_add_mem h3 h4
  refine GroupScheme.rootOp_add_eq_zero hred hT hρ h2 (h.sgnE_mem a) (h.sgnE_mem c) (by rw [sgnE_opp, neg_add_eq_sub] at h5; exact h5) (fun n hn => ?_)
    (h.sgnE_add_mem h1 h3).1 ?_ ha hc
  · have h6 := (h.sum_notMem (c :: List.replicate n (opp a)) (by simp; omega) fun d hd => ?_).2
    · rw [List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate, sgnE_opp, neg_nsmul, ← sub_eq_add_neg] at h6
      exact h6
    · rcases List.mem_cons.1 hd with rfl | hd
      · simp only [List.mem_cons, not_or]
        exact ⟨opp_ne _, fun h7 => h1 (by simpa using congrArg opp (List.eq_of_mem_replicate h7))⟩
      · obtain rfl := List.eq_of_mem_replicate hd
        simp only [List.mem_cons, not_or, opp_opp]
        exact ⟨Ne.symm h1, fun h7 => opp_ne a (List.eq_of_mem_replicate h7).symm⟩
  · have h6 : ∀ ν, sgnC hred hT e a ν = 0 → (weylRootDatum I hred hT).coroot (sgnE e a) ν = 0 := fun ν hν => by
      obtain ⟨i, s⟩ := a
      cases s
      · simp only [sgnE, Bool.false_eq_true, ite_false, coroot_neg_apply (h.mem i)]; simpa [sgnC] using hν
      · simpa [sgnE, sgnC] using hν
    refine h6 _ ?_
    rw [h.sgnC_apply, ite_eq_right (Ne.symm h1), ite_eq_right fun h7 => h3 (by rw [h7, opp_opp])]; norm_num

omit [Fintype ι] in
theorem sgnE_add_ne_zero {a c : ι × Bool} (hac : c ≠ opp a) : sgnE e a + sgnE e c ≠ 0 := fun h0 => by
  have h1 := congrArg (sgnC hred hT e a) h0
  rw [map_add, map_zero, h.sgnC_apply, h.sgnC_apply, ite_eq_left rfl, ite_eq_right (opp_ne a).symm,
    ite_eq_right (fun h2 => hac (by rw [h2, opp_opp]) : ¬a = opp c)] at h1
  split_ifs at h1 <;> omega

end IsTypeBFamily

omit [Fintype ι] [DecidableEq ι] in
theorem noOpp_four {a b c d : ι × Bool} (h1 : b ≠ opp a) (h2 : c ≠ opp a) (h3 : d ≠ opp a) (h4 : c ≠ opp b) (h5 : d ≠ opp b) (h6 : d ≠ opp c) :
    ∀ x ∈ [a, b, c, d], opp x ∉ [a, b, c, d] := by
  have key : ∀ {x y : ι × Bool}, y ≠ opp x → opp x ≠ y ∧ opp y ≠ x := fun h => ⟨h.symm, fun h' => h (opp_eq_iff.1 h')⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨opp_ne _, (key h1).1, (key h2).1, (key h3).1⟩
  · exact ⟨(key h1).2, opp_ne _, (key h4).1, (key h5).1⟩
  · exact ⟨(key h2).2, (key h4).2, opp_ne _, (key h6).1⟩
  · exact ⟨(key h3).2, (key h5).2, (key h6).2, opp_ne _⟩

omit [Fintype ι] [DecidableEq ι] in
theorem noOpp_three {a b c : ι × Bool} (h1 : b ≠ opp a) (h2 : c ≠ opp a) (h4 : c ≠ opp b) : ∀ x ∈ [a, b, c], opp x ∉ [a, b, c] := fun x hx h => by
  have h3 := noOpp_four h1 h2 h2 h4 h4 (opp_ne c).symm x (by simp only [List.mem_cons] at hx ⊢; tauto)
  exact h3 (by simp only [List.mem_cons] at h ⊢; tauto)

/-- Walks along nonzero vectors: a state is a set `T` of signed indices, and one may replace `c ∈ T` by `d` if neither `d` nor its opposite is in `T`. -/
inductive WalkB (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (e : ι → CharLattice k I) (T : Finset (ι × Bool)) (x : V) : Finset (ι × Bool) → V → Prop
  | refl : WalkB ρ e T x T x
  | step {T' : Finset (ι × Bool)} {x' : V} {c d : ι × Bool} : WalkB ρ e T x T' x' → c ∈ T' → d ∉ T' → opp d ∉ T' →
      rootOp hred hT ρ (sgnE e d + sgnE e (opp c)) x' ≠ 0 →
      WalkB ρ e T x (insert d (T'.erase c)) (rootOp hred hT ρ (sgnE e d + sgnE e (opp c)) x')

omit [IsDomain (A ⧸ I)] [Fintype ι] in
theorem WalkB.trans {e : ι → CharLattice k I} {T T' T'' : Finset (ι × Bool)} {x x' x'' : V} (h : WalkB (hred := hred) (hT := hT) ρ e T x T' x')
    (h' : WalkB (hred := hred) (hT := hT) ρ e T' x' T'' x'') : WalkB (hred := hred) (hT := hT) ρ e T x T'' x'' := by
  induction h' with
  | refl => exact h
  | step _ h1 h2 h3 h4 ih => exact ih.step h1 h2 h3 h4

/-- The single step for components of type `B`, for `p ≠ 2`. -/
theorem wt_sub_ne_bot_of_typeB_step [FiniteDimensional k V] (hρ : IsRational ρ) (htop : Algebra.adjoin k (Set.range (rootOp hred hT ρ)) = ⊤)
    (h2 : (2 : k) ≠ 0) {e : ι → CharLattice k I} (he : IsTypeBFamily hred hT e) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (hne : ∃ i, (weylRootDatum I hred hT).coroot (e i) α ≠ 0) {ν : CharLattice k I} (hν : wt I ρ ν ≠ ⊥)
    (h1 : 1 ≤ (weylRootDatum I hred hT).coroot α ν) : wt I ρ (ν - α) ≠ ⊥ := by
  classical
  intro hbot
  set μ := ν - α with hμ
  let w : Finset (ι × Bool) → CharLattice k I := fun T => ∑ a ∈ T, sgnE e a
  let Adm : Finset (ι × Bool) → Prop := fun T => ∀ a ∈ T, opp a ∉ T
  have hclos : ∀ (a c : ι × Bool) {x : V}, rootOp hred hT ρ (sgnE e a) x = 0 → rootOp hred hT ρ (sgnE e c) x = 0 →
      rootOp hred hT ρ (sgnE e a + sgnE e c) x = 0 := fun a c x => he.rootOp_add_eq_zero hρ h2 a c
  have hcz : ∀ (g m : CharLattice k I) (z : V), g + m ≠ 0 → rootOp hred hT ρ g z = 0 → rootOp hred hT ρ (g + m) z = 0 →
      rootOp hred hT ρ g (rootOp hred hT ρ m z) = 0 := fun g m z h0 hg hgm => by
    obtain ⟨n, hn⟩ := rootOp_comm hred hT hρ h0
    have := LinearMap.congr_fun hn z
    rwa [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply, hg, hgm, map_zero, smul_zero, sub_zero] at this
  -- the least size of a state
  have hex : ∃ n, ∃ T, T.card = n ∧ Adm T ∧ wt I ρ (μ + w T) ≠ ⊥ := by
    have hν' : wt I ρ (μ + α) ≠ ⊥ := by rwa [hμ, sub_add_cancel]
    rcases he.root_cases hα with ⟨a, rfl⟩ | ⟨a, c, h3, h4, rfl⟩ | h3
    · refine ⟨_, {a}, rfl, fun d hd => ?_, by simpa [w] using hν'⟩
      rw [Finset.mem_singleton] at hd ⊢; subst hd; exact opp_ne d
    · refine ⟨_, {a, c}, rfl, fun d hd => ?_, by simpa [w, Finset.sum_pair h3.symm] using hν'⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd ⊢
      rcases hd with rfl | rfl
      · exact ⟨opp_ne d, h4.symm⟩
      · exact ⟨fun h5 => h4 (by rw [← h5, opp_opp]), opp_ne d⟩
    · obtain ⟨i, hi⟩ := hne
      exact absurd (by simpa [sgnC] using h3 (i, true)) hi
  set n := Nat.find hex with hndef
  have hmin : ∀ T, T.card < n → Adm T → wt I ρ (μ + w T) = ⊥ := fun T hT' hA => by
    by_contra h0
    exact Nat.find_min hex hT' ⟨T, rfl, hA, h0⟩
  let St : Finset (ι × Bool) × V → Prop := fun s => s.1.card = n ∧ Adm s.1 ∧ s.2 ∈ wt I ρ (μ + w s.1) ∧ s.2 ≠ 0
  have hwalk : ∀ {T x T' x'}, WalkB (hred := hred) (hT := hT) ρ e T x T' x' → St (T, x) → St (T', x') := fun {T x T' x'} h hs => by
    induction h with
    | refl => exact hs
    | @step T' z c d _ hc hd hd' h0 ih =>
      obtain ⟨i1, i2, i3, -⟩ := ih
      have hd2 : d ∉ T'.erase c := fun h => hd (Finset.mem_of_mem_erase h)
      refine ⟨?_, fun a ha => ?_, ?_, h0⟩
      · change (insert d (T'.erase c)).card = n
        rw [Finset.card_insert_of_notMem hd2, Finset.card_erase_add_one hc]; exact i1
      · rw [Finset.mem_insert, not_or]
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact ⟨opp_ne a, fun h => hd' (Finset.mem_of_mem_erase h)⟩
        · have ha' := Finset.mem_of_mem_erase ha
          exact ⟨fun h => hd' (by rwa [← h, opp_opp]), fun h => i2 a ha' (Finset.mem_of_mem_erase h)⟩
      · have h5 := rootOp_mem_wt hred hT hρ i3 (sgnE e d + sgnE e (opp c))
        have h6 : μ + w T' + (sgnE e d + sgnE e (opp c)) = μ + w (insert d (T'.erase c)) := by
          change μ + ∑ a ∈ T', sgnE e a + _ = μ + ∑ a ∈ insert d (T'.erase c), sgnE e a
          rw [Finset.sum_insert hd2, ← Finset.add_sum_erase T' _ hc, sgnE_opp]; abel
        rwa [h6] at h5
  -- in a state `T'` the operators for `-c`, `c ∈ T'`, vanish
  have hk1 : ∀ {T' z}, St (T', z) → ∀ c ∈ T', rootOp hred hT ρ (sgnE e (opp c)) z = 0 := fun {T' z} hs c hc => by
    have h5 := rootOp_mem_wt hred hT hρ hs.2.2.1 (sgnE e (opp c))
    have h6 : μ + w T' + sgnE e (opp c) = μ + w (T'.erase c) := by
      change μ + ∑ a ∈ T', sgnE e a + _ = μ + ∑ a ∈ T'.erase c, sgnE e a
      rw [← Finset.add_sum_erase T' _ hc, sgnE_opp]; abel
    have h7 : (T'.erase c).card < n := by rw [← hs.1]; exact Finset.card_erase_lt_of_mem hc
    rwa [h6, hmin _ h7 fun a ha h => hs.2.1 a (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase h), Submodule.mem_bot] at h5
  -- one never passes from a state with `a` to a state with the opposite of `a`
  have hno : ∀ {T x T' x'}, WalkB (hred := hred) (hT := hT) ρ e T x T' x' → St (T, x) → ∀ a ∈ T,
      opp a ∉ T' ∧ rootOp hred hT ρ (sgnE e (opp a)) x' = 0 := fun {T x T' x'} h hs a ha => by
    induction h with
    | refl => exact ⟨hs.2.1 a ha, hk1 hs a ha⟩
    | @step T' z c d hw hc hd hd' h0 ih =>
      have hz := hwalk hw hs
      refine ⟨fun hm => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hm with rfl | hm
        · exact h0 (hclos _ _ ih.2 (hk1 hz c hc))
        · exact ih.1 (Finset.mem_of_mem_erase hm)
      · by_cases had : a = d
        · subst had
          have h5 : sgnE e (opp a) + (sgnE e a + sgnE e (opp c)) = sgnE e (opp c) := by rw [sgnE_opp e a]; abel
          exact hcz _ _ z (by rw [h5]; exact (he.sgnE_mem _).1) ih.2 (by rw [h5]; exact hk1 hz c hc)
        · have hac : opp a ≠ c := fun h => ih.1 (h ▸ hc)
          have hdc : d ≠ c := fun h => hd (h ▸ hc)
          have h5 := he.sum_notMem [opp a, d, opp c] (by simp) (noOpp_three (by rw [opp_opp]; exact Ne.symm had)
            (by rw [opp_opp]; exact fun h => hac (by rw [← h, opp_opp])) fun h => hdc (by simpa using (congrArg opp h).symm))
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h5
          exact hcz _ _ z h5.1 ih.2 (by rw [rootOp_of_notMem hred hT h5.2]; rfl)
  -- a state for which few states can be reached
  let R : Finset (ι × Bool) × V → Finset (Finset (ι × Bool)) := fun s =>
    Finset.univ.filter fun T' => ∃ x', WalkB (hred := hred) (hT := hT) ρ e s.1 s.2 T' x'
  have hexR : ∃ m, ∃ s, St s ∧ (R s).card = m := by
    obtain ⟨T, t1, t2, t3⟩ := Nat.find_spec hex
    obtain ⟨v, hv, hv0⟩ := (wt I ρ _).ne_bot_iff.1 t3
    exact ⟨_, (T, v), ⟨t1, t2, hv, hv0⟩, rfl⟩
  obtain ⟨⟨T, x⟩, hx, hcard⟩ := Nat.find_spec hexR
  have hRS : ∀ {T' x'}, WalkB (hred := hred) (hT := hT) ρ e T x T' x' → R (T', x') = R (T, x) := fun {T' x'} h => by
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨x'', h''⟩ := (Finset.mem_filter.1 ha).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x'', h.trans h''⟩
    · rw [hcard]; exact Nat.find_min' hexR ⟨_, hwalk h hx, rfl⟩
  let S : Finset (ι × Bool) := (R (T, x)).biUnion id
  have hmemS : ∀ {T' x'}, WalkB (hred := hred) (hT := hT) ρ e T x T' x' → ∀ a ∈ T', a ∈ S := fun {T' x'} h a ha =>
    Finset.mem_biUnion.2 ⟨T', Finset.mem_filter.2 ⟨Finset.mem_univ _, x', h⟩, ha⟩
  have hreach : ∀ {T' x'}, WalkB (hred := hred) (hT := hT) ρ e T x T' x' → ∀ a ∈ S, ∃ T'' x'',
      WalkB (hred := hred) (hT := hT) ρ e T' x' T'' x'' ∧ a ∈ T'' := fun {T' x'} h a ha => by
    obtain ⟨T'', h5, h6⟩ := Finset.mem_biUnion.1 ha
    rw [← hRS h] at h5
    obtain ⟨x'', h''⟩ := (Finset.mem_filter.1 h5).2
    exact ⟨T'', x'', h'', h6⟩
  have hSopp : ∀ a ∈ S, opp a ∉ S := fun a ha ha' => by
    obtain ⟨T1, x1, w1, m1⟩ := hreach .refl a ha
    obtain ⟨T2, x2, w2, m2⟩ := hreach w1 _ ha'
    exact (hno w2 (hwalk w1 hx) a m1).1 m2
  have hk2 : ∀ {T' z}, WalkB (hred := hred) (hT := hT) ρ e T x T' z → ∀ c ∈ T', ∀ b ∉ S, rootOp hred hT ρ (sgnE e b + sgnE e (opp c)) z = 0 :=
    fun {T' z} hw c hc b hb => by
      by_cases h5 : opp b ∈ T'
      · have h6 := hk1 (hwalk hw hx) _ h5
        rw [opp_opp] at h6
        exact hclos _ _ h6 (hk1 (hwalk hw hx) c hc)
      · by_contra h0
        exact hb (hmemS (hw.step hc (fun h => hb (hmemS hw b h)) h5 h0) b (Finset.mem_insert_self _ _))
  let Q : ι × Bool → V → Prop := fun a z => rootOp hred hT ρ (sgnE e (opp a)) z = 0 ∧ ∀ b ∉ S, rootOp hred hT ρ (sgnE e b + sgnE e (opp a)) z = 0
  have hQself : ∀ {T' z}, WalkB (hred := hred) (hT := hT) ρ e T x T' z → ∀ a ∈ T', Q a z := fun hw a ha =>
    ⟨hk1 (hwalk hw hx) a ha, hk2 hw a ha⟩
  have hgrow : ∀ {T' x'}, WalkB (hred := hred) (hT := hT) ρ e T x T' x' → ∀ {T'' x''}, WalkB (hred := hred) (hT := hT) ρ e T' x' T'' x'' →
      ∀ a ∈ S, Q a x' → Q a x'' := fun {T' x'} h {T'' x''} h' a ha hka => by
    induction h' with
    | refl => exact hka
    | @step T' z c d hw' hc hd hd' h0 ih =>
      have hw := h.trans hw'
      have hz := hwalk hw hx
      by_cases had : a = d
      · subst had; exact hQself (hw.step hc hd hd' h0) a (Finset.mem_insert_self _ _)
      have hcS := hmemS hw c hc
      have hac : opp a ≠ c := fun h => hSopp a ha (h ▸ hcS)
      have hdc : d ≠ c := fun h => hd (h ▸ hc)
      refine ⟨?_, fun b hb => ?_⟩
      · have h5 := he.sum_notMem [opp a, d, opp c] (by simp) (noOpp_three (by rw [opp_opp]; exact Ne.symm had)
            (by rw [opp_opp]; exact fun h => hac (by rw [← h, opp_opp])) fun h => hdc (by simpa using (congrArg opp h).symm))
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h5
        exact hcz _ _ z h5.1 ih.1 (by rw [rootOp_of_notMem hred hT h5.2]; rfl)
      · have hba : b ≠ a := fun h => hb (h ▸ ha)
        have hbc : b ≠ c := fun h => hb (h ▸ hcS)
        by_cases h6 : b = opp a
        · rw [h6, rootOp_of_notMem hred hT (he.two_smul_notMem (opp a))]; rfl
        by_cases h7 : b = opp d
        · have h8 : sgnE e b + sgnE e (opp a) + (sgnE e d + sgnE e (opp c)) = sgnE e (opp a) + sgnE e (opp c) := by rw [h7, sgnE_opp e d]; abel
          refine hcz _ _ z ?_ (ih.2 b hb) ?_
          · rw [h8]; exact he.sgnE_add_ne_zero fun h => hac (by simpa using (congrArg opp h).symm)
          · rw [h8]; exact hclos _ _ ih.1 (hk1 hz c hc)
        · have h5 := he.sum_notMem [b, opp a, d, opp c] (by simp) (noOpp_four (fun h => hba (by simpa using (congrArg opp h).symm))
            (fun h => h7 (by rw [h, opp_opp])) (fun h => hbc (by simpa using (congrArg opp h).symm)) (by rw [opp_opp]; exact Ne.symm had)
            (by rw [opp_opp]; exact fun h => hac (by rw [← h, opp_opp])) fun h => hdc (by simpa using (congrArg opp h).symm))
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h5
          rw [← add_assoc] at h5
          exact hcz _ _ z h5.1 (ih.2 b hb) (by rw [rootOp_of_notMem hred hT h5.2]; rfl)
  have hall : ∀ B : Finset (ι × Bool), B ⊆ S → ∃ T' x', WalkB (hred := hred) (hT := hT) ρ e T x T' x' ∧ ∀ a ∈ B, Q a x' := fun B => by
    induction B using Finset.induction_on with
    | empty => exact fun _ => ⟨T, x, .refl, by simp⟩
    | insert a B _ ih =>
      intro hB
      obtain ⟨T', x', h, hk⟩ := ih ((Finset.subset_insert _ _).trans hB)
      obtain ⟨T'', x'', h'', ha⟩ := hreach h a (hB (Finset.mem_insert_self _ _))
      refine ⟨T'', x'', h.trans h'', fun c hc => ?_⟩
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact hQself (h.trans h'') c ha
      · exact hgrow h h'' c (hB (Finset.mem_insert_of_mem hc)) (hk c hc)
  obtain ⟨T', x', hw, hk⟩ := hall S subset_rfl
  have hst := hwalk hw hx
  let y : CharLattice k I →+ ℤ := ∑ a ∈ S, sgnC hred hT e a
  have hy : ∀ b, y (sgnE e b) = 2 * ((if b ∈ S then 1 else 0) - (if opp b ∈ S then 1 else 0)) := fun b => by
    simp only [y, AddMonoidHom.finsetSum_apply, he.sgnC_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  obtain ⟨κ, hκ, hle⟩ := exists_wt_le hα hν h1 y
  have hn0 : 0 < n := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    obtain ⟨T0, t1, -, t3⟩ := Nat.find_spec hex
    rw [← hndef, h0, Finset.card_eq_zero] at t1
    exact t3 (by simpa [w, t1] using hbot)
  have h7 := le_of_rootOp_eq_zero hρ htop y hst.2.2.1 hst.2.2.2 (fun g hg hlt => ?_) hκ
  · have h8 : y (w T') = 2 * n := by
      change y (∑ a ∈ T', sgnE e a) = _
      rw [map_sum, Finset.sum_congr rfl (g := fun _ => (2 : ℤ)) fun a ha => ?_, Finset.sum_const, nsmul_eq_mul, hst.1, mul_comm]
      have haS := hmemS hw a ha
      rw [hy, ite_eq_left haS, ite_eq_right (hSopp a haS)]; norm_num
    rw [map_add] at h7
    change y κ ≤ y μ at hle
    dsimp only at h7
    omega
  · rcases he.root_cases hg with ⟨b, rfl⟩ | ⟨b, d, -, -, rfl⟩ | h5
    · have hb : opp b ∈ S := by by_contra h0; rw [hy, ite_eq_right h0] at hlt; split_ifs at hlt <;> omega
      have := (hk _ hb).1
      rwa [opp_opp] at this
    · rw [map_add, hy, hy] at hlt
      by_cases hd : opp d ∈ S
      · have hb : b ∉ S := fun hb => by rw [ite_eq_left hb, ite_eq_right (hSopp b hb), ite_eq_left hd] at hlt; split_ifs at hlt <;> omega
        have := (hk _ hd).2 b hb
        rwa [opp_opp] at this
      · have hb : opp b ∈ S := by by_contra h0; rw [ite_eq_right h0, ite_eq_right hd] at hlt; split_ifs at hlt <;> omega
        have hd' : d ∉ S := fun hd' => by rw [ite_eq_left hd', ite_eq_right hd, ite_eq_left hb] at hlt; split_ifs at hlt <;> omega
        have := (hk _ hb).2 d hd'
        rwa [opp_opp, add_comm] at this
    · simp only [y, AddMonoidHom.finsetSum_apply, h5, Finset.sum_const_zero, lt_irrefl] at hlt

/-- **Weights of simple modules with restricted highest weight, type `B`** (including `B_2 = C_2`), for `p ≠ 2`. Let `α` be a root in a component of type `B`.
If `μ` is a weight and `0 ≤ n ≤ ⟨μ, α^∨⟩`, then `μ - n • α` is a weight. -/
theorem wt_sub_ne_bot_of_typeB (p : ℕ) [Fact p.Prime] [CharP k p] (hp : p ≠ 2) [FiniteDimensional k V] (hρ : IsRational ρ) (hs : NoSub ρ)
    {lam : CharLattice k I} (h : IsHighest b ρ lam) (hlam : Restricted b p lam) {e : ι → CharLattice k I} (he : IsTypeBFamily hred hT e)
    {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (hne : ∃ i, (weylRootDatum I hred hT).coroot (e i) α ≠ 0) {μ : CharLattice k I}
    (hμ : wt I ρ μ ≠ ⊥) {n : ℕ} (hn : (n : ℤ) ≤ (weylRootDatum I hred hT).coroot α μ) : wt I ρ (μ - n • α) ≠ ⊥ := by
  have h2 : (2 : k) ≠ 0 := fun h0 => hp (by
    have h3 : ((2 : ℕ) : k) = 0 := by exact_mod_cast h0
    rw [CharP.cast_eq_zero_iff k p] at h3
    exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h3)
  exact wt_sub_ne_bot_of_step hα (fun _ h1 h3 => wt_sub_ne_bot_of_typeB_step hρ (adjoin_rootOp_eq_top p hρ hs h hlam) h2 he hα hne h1 h3) hμ hn

end TypeB

end GroupScheme
end AlgebraicGeometry
