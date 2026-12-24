/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.SL2.PolynomialReps
import ReductiveReps.Weights.Linearise

/-!
# Extensions of the trivial module by a simple module for `SL₂`

Let `k` be algebraically closed of odd characteristic `p`, and let `ω : SL₂(k) → GL(V)` be a rational representation. Let `W` be a submodule such that `SL₂` acts trivially
on `V / W`.
* `SL2Ext.IsLink p i ω W`: the submodule `W` has a basis of weight vectors with the weights `± 2 j pⁱ`, `1 ≤ j ≤ p - 1`, and the vector of weight `2 (p - 1) pⁱ` is fixed by the
  matrices `x(s)`. If `W` is simple this says that `W` is the simple module of highest weight `2 (p - 1) pⁱ = ((p - 2) + p) pⁱ`, i.e. the Frobenius twist
  `(L(p - 2) ⊗ L(1)^[1])^[i]`.
* `SL2Ext.exists_fixed_or_link_poly`: **if `W` is simple then either every coset of `W` contains a fixed vector, or `W` is one of these modules.** Hence `H¹(SL₂, W) = 0` for all other
  simple modules `W` (Andersen, Jørgensen and Landrock, "The projective indecomposable modules of `SL(2, pⁿ)`", 1983; Cline 1979).
* `SL2Ext.exists_fixed_or_section`: for an arbitrary submodule `W`, either every coset contains a fixed vector, or some composition factor of `W` is one of these modules
  (`SL2Ext.HasLink`).
* `DiagonalCocharacter.exists_cochar`: a homomorphism from `SL₂` restricts to a cocharacter on the diagonal torus.

The proof is elementary. Let `(E, H, F)` be the action of the Lie algebra, and let `v` be a vector of weight `0`. If the Casimir operator is nonzero on `W` then its kernel gives
a fixed vector. Otherwise `F E v = 0`, `ω(x(t)) v` and `ω(y(t)) v` are the truncated exponentials, and the vectors `E ^ j v`, `F ^ j v`, `1 ≤ j ≤ p - 1`, are a basis of `W`.
-/

universe u

open Matrix Polynomial

namespace SL2Ext

open SL2Restricted SL2Restricted.IsRestricted SL2Poly ReductiveReps

attribute [local instance 100] LieRing.ofAssociativeRing

section Operators
variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {E H F : Module.End k V}

/-- The triple `(F, -H, E)`. -/
theorem triple_symm (R : IsTriple (k := k) E H F) : IsTriple (k := k) F (-H) E where
  h_e := by have := R.h_f; rw [neg_mul, mul_neg, ← neg_inj, ← this]; abel
  h_f := by have := R.h_e; rw [neg_mul, mul_neg, ← this]; abel
  e_f := by rw [← R.e_f]; abel

/-- `F E^{n+1} v = -(n+1) n E^n v` if `H v = 0` and `F E v = 0`. -/
theorem f_pow_of (R : IsTriple (k := k) E H F) {v : V} (h0 : H v = 0) (h1 : F (E v) = 0) (n : ℕ) :
    F ((E ^ (n + 1)) v) = -((n + 1) * n : k) • (E ^ n) v := by
  have h3 : E (F v) = 0 := by rw [R.e_f_apply, h1, h0, add_zero]
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    have h4 : F ((E ^ (n + 1 + 1)) v) = E (F ((E ^ (n + 1)) v)) - H ((E ^ (n + 1)) v) := by
      rw [pow_succ', mul_apply_eq_comp, R.e_f_apply]; abel
    rw [h4, ih, R.h_e_pow, h0, map_zero, map_smul, ← mul_apply_eq_comp, ← pow_succ']
    push_cast; module

/-- The operators on a submodule `W` which has no trivial submodule and is semisimple for the triple. -/
structure Good (E F : Module.End k V) (W : Submodule k V) : Prop where
  e_mem : ∀ v, E v ∈ W
  f_mem : ∀ v, F v ∈ W
  fe : ∀ x ∈ W, F (E x) = 0 → E x = 0
  ef : ∀ x ∈ W, E (F x) = 0 → F x = 0
  inv : ∀ x ∈ W, E x = 0 → F x = 0 → x = 0

theorem Good.symm {W : Submodule k V} (h : Good E F W) : Good F E W := ⟨h.f_mem, h.e_mem, h.ef, h.fe, fun x hx a b => h.inv x hx b a⟩

/-- The one-parameter group acts on `v` through the truncated exponential. -/
theorem apply_eq_tex {p : ℕ} [CharP k p] (hp : p.Prime) (R : IsTriple (k := k) E H F) (hE : E ^ p = 0) {W : Submodule k V} (G : Good E F W) {v : V} (h0 : H v = 0)
    (h1 : F (E v) = 0) (t : k) {X X' : Module.End k V} (hX : X * X' = 1) (hX' : X' * X = 1) (hX'W : ∀ x ∈ W, X' x ∈ W) (hXv : X v - v ∈ W) (hXE : X * E = E * X)
    (hXH : X * H = (H - (2 * t) • E) * X) (hXF : X * F = (F + t • H - t ^ 2 • E) * X) : X v = tex p E t v := by
  have app : ∀ {A B : Module.End k V} (v), A = B → A v = B v := fun v h => by rw [h]
  set s := tex p E t v with hs
  have hsW : s - v ∈ W := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
    rw [hs, tex_apply, Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one, one_smul, one_apply_eq_self, add_sub_cancel_right]
    exact Submodule.sum_mem _ fun n _ => W.smul_mem _ (by rw [pow_succ', mul_apply_eq_comp]; exact G.e_mem _)
  -- shifted sums
  have hsh : ∀ g : ℕ → V, g p = 0 → ∑ n ∈ Finset.range p, (t ^ n * (n.factorial : k)⁻¹) • ((n : k) • g n) =
      t • ∑ n ∈ Finset.range p, (t ^ n * (n.factorial : k)⁻¹) • g (n + 1) := fun g hg => by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ _ q, hg, smul_zero, Nat.cast_zero, zero_smul, smul_zero, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h1 : ((n + 1).factorial : k) ≠ 0 := fact_ne_zero k hp (by have := Finset.mem_range.1 hn; omega)
    rw [Nat.factorial_succ, Nat.cast_mul] at h1 ⊢
    have h2 := left_ne_zero_of_mul h1
    have h3 := right_ne_zero_of_mul h1
    rw [smul_smul, smul_smul]; congr 1; field_simp; ring
  have hEn : ∀ n, p ≤ n → (E ^ n) v = 0 := fun n hn => by rw [← Nat.sub_add_cancel hn, pow_add, hE, mul_zero]; rfl
  have hEs : ∀ m : ℕ, (E ^ m) s = ∑ n ∈ Finset.range p, (t ^ n * (n.factorial : k)⁻¹) • (E ^ (n + m)) v := fun m => by
    rw [hs, tex_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, ← mul_apply_eq_comp, ← pow_add, add_comm]
  have hEs1 : E s = ∑ n ∈ Finset.range p, (t ^ n * (n.factorial : k)⁻¹) • (E ^ (n + 1)) v := by simpa using hEs 1
  have hHs : H s = (2 * t) • E s := by
    rw [hEs1, mul_smul, ← hsh (fun n => (E ^ n) v) (hEn p le_rfl), hs, tex_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, R.h_e_pow, h0, map_zero, zero_add]; module
  have hFs : F (E s) = -((2 * t) • E s) - t ^ 2 • (E ^ 2) s := by
    have e1 := hsh (fun n => (n + 1 : k) • (E ^ n) v) (by rw [hEn p le_rfl, smul_zero])
    have e2 := hsh (fun n => (E ^ (n + 1)) v) (hEn (p + 1) (by omega))
    have e3 : F (E s) = -∑ n ∈ Finset.range p, (t ^ n * (n.factorial : k)⁻¹) • ((n : k) • ((n + 1 : k) • (E ^ n) v)) := by
      rw [hEs1, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_smul, f_pow_of R h0 h1]; module
    rw [e3, e1, hEs1, hEs 2, pow_two, mul_smul t t, show (2 : k) * t = t * 2 by ring, mul_smul t (2 : k), ← smul_neg, ← smul_neg, ← smul_sub]
    congr 1
    have e4 : ∑ n ∈ Finset.range p, (t ^ n * (n.factorial : k)⁻¹) • (((n + 1 : ℕ) + 1 : k) • (E ^ (n + 1)) v) =
        t • (∑ n ∈ Finset.range p, (t ^ n * (n.factorial : k)⁻¹) • (E ^ (n + 2)) v) + (2 : k) • ∑ n ∈ Finset.range p, (t ^ n * (n.factorial : k)⁻¹) • (E ^ (n + 1)) v := by
      rw [← e2, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast; module
    rw [e4]; module
  -- the difference
  set y := X v - s with hy
  have hyW : y ∈ W := by have := W.sub_mem hXv hsW; rwa [sub_sub_sub_cancel_right] at this
  have a1 : H (X v) = (2 * t) • E (X v) := by
    have := app v hXH
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, h0, map_zero] at this
    exact (sub_eq_zero.1 this.symm)
  have a2 : ∀ x, X (E x) = E (X x) := fun x => app x hXE
  have a3 : ∀ x, X (F (E x)) = F (E (X x)) + t • H (E (X x)) - t ^ 2 • E (E (X x)) := fun x => by
    have := app (E x) hXF
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, a2] at this
    exact this
  have b1 : H y = (2 * t) • E y := by rw [hy, map_sub, a1, hHs, map_sub, smul_sub]
  have b2 : F (E y) + t • H (E y) - t ^ 2 • E (E y) = 0 := by
    have c1 := a3 v
    rw [h1, map_zero] at c1
    have c2 : F (E s) + t • H (E s) - t ^ 2 • E (E s) = 0 := by
      rw [R.h_e_apply, hFs, hHs, map_smul, pow_two E, mul_apply_eq_comp]; module
    rw [hy]; simp only [map_sub]
    calc _ = (F (E (X v)) + t • H (E (X v)) - t ^ 2 • E (E (X v))) - (F (E s) + t • H (E s) - t ^ 2 • E (E s)) := by module
      _ = 0 := by rw [← c1, c2, sub_zero]
  have hXX : ∀ x, X (X' x) = x := fun x => app x hX
  have hinj : ∀ x, X x = 0 → x = 0 := fun x hx => by rw [← show X' (X x) = x from app x hX', hx, map_zero]
  have b3 : E y = 0 := by
    have c1 : F (E (X' y)) = 0 := hinj _ (by rw [a3, hXX, b2])
    have c2 := G.fe _ (hX'W y hyW) c1
    rw [← hXX y, ← a2, c2, map_zero]
  have b4 : H y = 0 := by rw [b1, b3, smul_zero]
  have b5 : F y = 0 := G.ef y hyW (by rw [R.e_f_apply, b3, b4, map_zero, add_zero])
  exact sub_eq_zero.1 (G.inv y hyW b3 b5)

/-- The Casimir operator `4 F E + H² + 2 H`. -/
def cas (E H F : Module.End k V) : Module.End k V := (4 : k) • (F * E) + H * H + (2 : k) • H

theorem cas_symm (R : IsTriple (k := k) E H F) : cas F (-H) E = cas E H F := by
  have := R.e_f
  rw [cas, cas, show E * F = F * E + H by rw [← this]; abel]
  simp only [mul_neg, neg_mul, neg_neg]; module

/-- The Casimir operator commutes with the one-parameter groups. -/
theorem cas_comm (R : IsTriple (k := k) E H F) (t : k) {X : Module.End k V} (hXE : X * E = E * X)
    (hXH : X * H = (H - (2 * t) • E) * X) (hXF : X * F = (F + t • H - t ^ 2 • E) * X) : X * cas E H F = cas E H F * X := by
  have h1 : X * (F * E) = (F + t • H - t ^ 2 • E) * E * X := by rw [← mul_assoc, hXF, mul_assoc, hXE, ← mul_assoc]
  have h2 : X * (H * H) = (H - (2 * t) • E) * (H - (2 * t) • E) * X := by rw [← mul_assoc, hXH, mul_assoc, hXH, ← mul_assoc]
  have h3 : H * E = E * H + (2 : k) • E := by rw [← R.h_e]; abel
  rw [cas, mul_add, mul_add, mul_smul_comm, mul_smul_comm, h1, h2, hXH, ← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← add_mul, ← add_mul]
  congr 1
  simp only [add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h3]
  module

end Operators

/-! ### The group -/

/-- The matrix `diag(t, t⁻¹)`. -/
def tor {k : Type*} [Field k] (t : kˣ) : SpecialLinearGroup (Fin 2) k := ⟨!![(t : k), 0; 0, ((t⁻¹ : kˣ) : k)], by simp [det_fin_two]⟩

section Triple
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

open AlgebraicGeometry AlgebraicGeometry.GroupScheme TensorProduct

omit [IsAlgClosed k] [Fact p.Prime] [CharP k p] in
theorem grading_slRep {U : Type u} [AddCommGroup U] [Module k U] [FiniteDimensional k U] (ρ : Comodule k (SLHopf k (Fin 2)) U) : ∃ P, IsGrading (fun t => ρ.slRep (tor t)) P := by
  obtain ⟨P, hP⟩ := (ρ.push (SL2.diagComorph k)).exists_isGrading
  refine ⟨P, ?_⟩
  convert hP using 2 with t
  rw [Comodule.rep_push, Comodule.slRep_apply]
  congr 1
  refine WithConv.ofConv_injective (SLHopf.algHom_ext fun i j => ?_)
  rw [SLHopf.pt_glX]
  change _ = GmHopf.evalUnit k t (SL2.diagComorph k (SL2.coord k i j))
  rw [SL2.diagComorph_coord]
  fin_cases i <;> fin_cases j <;> simp [tor, GmHopf.evalUnit_T]

/-- The action of the Lie algebra and the weights, for a representation which is polynomial on the root subgroups. -/
theorem exists_triple (h2 : Odd p) {D : ℕ} {ω : SpecialLinearGroup (Fin 2) k →* Module.End k V} (hx : PolyLE D fun t => ω (upper t)) (hy : PolyLE D fun t => ω (lower t)) :
    ∃ E H F : Module.End k V, IsRestricted (k := k) p E H F ∧ (∀ g, AdRel ω E H F g) ∧ PD D (fun t => ω (upper t)) E ∧ PD D (fun t => ω (lower t)) F ∧
      ∃ P, IsGrading (fun t => ω (tor t)) P := by
  have : Infinite k := IsAlgClosed.instInfinite
  let e := (Module.finBasis k V).equivFun
  obtain ⟨σ, hσ⟩ := exists_glHopf (isRational hx hy) (Module.finBasis k V)
  let ρ := stdComodule σ
  have hr : ∀ g v, e (ω g v) = ρ.slRep g (e v) := fun g v => by
    have h1 := hσ ((SLHopf.pointsEquiv k k (Fin 2)).symm g) v
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at h1
    exact h1
  let c : Module.End k (Fin (Module.finrank k V) → k) ≃ₐ[k] Module.End k V := e.symm.conjAlgEquiv k
  have hc : ∀ T v, c T v = e.symm (T (e v)) := fun T v => rfl
  have hω : ∀ g, ω g = c (ρ.slRep g) := fun g => LinearMap.ext fun v => by rw [hc, ← hr, e.symm_apply_apply]
  refine ⟨c (lE ρ), c (lH ρ), c (lF ρ), (isRestricted_lact ρ p h2).map c.toAlgHom, fun g => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := adRel_slRep ρ p g
    have a1' := congrArg c a1; have a2' := congrArg c a2; have a3' := congrArg c a3
    simp only [adE, adH, adF, map_mul, map_sub, map_add, map_smul, ← hω] at a1' a2' a3'
    exact ⟨a1', a2', a3'⟩
  · refine pd_of hx fun f v => ?_
    obtain ⟨q, h3, h4⟩ := exists_poly_upper ρ (f ∘ₗ e.symm.toLinearMap) (e v)
    exact ⟨q, fun t => by rw [← h3, hω]; rfl, h4⟩
  · refine pd_of hy fun f v => ?_
    obtain ⟨q, h3, h4⟩ := exists_poly_lower ρ (f ∘ₗ e.symm.toLinearMap) (e v)
    exact ⟨q, fun t => by rw [← h3, hω]; rfl, h4⟩
  · obtain ⟨P, ⟨S, hS, hS'⟩, h3, h4⟩ := grading_slRep ρ
    refine ⟨fun n => c (P n), ⟨S, fun n hn => by rw [hS n hn, map_zero], by rw [← map_sum, hS', map_one]⟩, fun t n => ?_, fun t n => ?_⟩
    · have := congrArg c (h3 t n); rwa [map_mul, map_smul, ← hω] at this
    · have := congrArg c (h4 t n); rwa [map_mul, map_smul, ← hω] at this

end Triple

section Weights
variable {k : Type*} [Field k] [Infinite k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The characters `t ↦ tⁿ` of `kˣ` are linearly independent. -/
theorem zpow_indep {ι : Type*} (S : Finset ι) (w : ι → ℤ) (hw : Function.Injective w) (c : ι → k) (h : ∀ t : kˣ, ∑ i ∈ S, ((t ^ w i : kˣ) : k) * c i = 0) :
    ∀ i ∈ S, c i = 0 := by
  let χ : ι → kˣ →* k := fun i => (Units.coeHom k).comp (zpowGroupHom (w i))
  have hχ : Function.Injective χ := fun i j hij => hw (by
    by_contra hne
    obtain ⟨t, ht⟩ := exists_unit_zpow_ne k hne
    exact ht (DFunLike.congr_fun hij t))
  refine linearIndependent_iff'.1 ((linearIndependent_monoidHom kˣ k).comp χ hχ) S c ?_
  funext t
  rw [Finset.sum_apply, Pi.zero_apply, ← h t]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Nonzero vectors with different weights are linearly independent. -/
theorem linearIndependent_of_weights {ι : Type*} [Fintype ι] {T : kˣ → Module.End k V} {b : ι → V} (w : ι → ℤ) (hw : Function.Injective w)
    (hb : ∀ t i, T t (b i) = ((t ^ w i : kˣ) : k) • b i) (h0 : ∀ i, b i ≠ 0) : LinearIndependent k b := by
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  have h1 : ∀ f : Module.Dual k V, c i * f (b i) = 0 := fun f => zpow_indep Finset.univ w hw (fun i => c i * f (b i)) (fun t => by
    have h2 := congrArg (fun v => f (T t v)) hc
    simp only [map_sum, map_smul, hb, map_zero, smul_eq_mul] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => by ring) i (Finset.mem_univ i)
  have h2 : c i • b i = 0 := (Module.forall_dual_apply_eq_zero_iff k _).1 fun f => by rw [map_smul]; exact h1 f
  exact (smul_eq_zero.1 h2).resolve_right (h0 i)

/-- Weight vectors of a quotient module lift to weight vectors: the lift is the projection to the weight space. -/
theorem weight_lift {T : kˣ → Module.End k V} {P : ℤ → Module.End k V} (hP : IsGrading T P) {W : Submodule k V} (hT : ∀ t, ∀ v ∈ W, T t v ∈ W) (n : ℤ) {v₀ : V}
    (hq : ∀ t, T t v₀ - ((t ^ n : kˣ) : k) • v₀ ∈ W) : P n v₀ - v₀ ∈ W ∧ ∀ t, T t (P n v₀) = ((t ^ n : kˣ) : k) • P n v₀ := by
  obtain ⟨S, hS, hS'⟩ := hP.finite
  have hsum : ∀ x, ∑ n ∈ S, P n x = x := fun x => by rw [← LinearMap.sum_apply, hS']; rfl
  have h1 : ∀ n, ∀ x ∈ W, P n x ∈ W := fun n x hx => by
    by_cases hn : n ∈ S
    · by_contra hc
      obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
      have hf : ∀ w ∈ W, f w = 0 := fun w hw => (Submodule.mem_bot k).1 (hf2 ▸ Submodule.mem_map_of_mem hw)
      refine hf1 (zpow_indep S id Function.injective_id (fun n => f (P n x)) (fun t => ?_) n hn)
      rw [← hf _ (hT t x hx)]
      conv_rhs => rw [← hsum x, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_apply_eq_comp, hP.act, LinearMap.smul_apply, map_smul, smul_eq_mul]; rfl
    · rw [hS n hn]; exact W.zero_mem
  have h2 : ∀ m ≠ n, P m v₀ ∈ W := fun m hn => by
    obtain ⟨t, ht⟩ := exists_unit_zpow_ne k hn
    have h3 := h1 m _ (hq t)
    rw [map_sub, ← mul_apply_eq_comp, hP.act', LinearMap.smul_apply, map_smul, ← sub_smul] at h3
    exact (W.smul_mem_iff (sub_ne_zero.2 ht)).1 h3
  refine ⟨?_, fun t => ?_⟩
  · rw [← Submodule.neg_mem_iff, neg_sub]
    by_cases h0 : n ∈ S
    · conv => enter [2, 1]; rw [← hsum v₀, ← Finset.add_sum_erase S _ h0]
      rw [add_sub_cancel_left]
      exact Submodule.sum_mem _ fun n hn => h2 n (Finset.ne_of_mem_erase hn)
    · rw [hS n h0, LinearMap.zero_apply, sub_zero]
      conv => enter [2]; rw [← hsum v₀]
      exact Submodule.sum_mem _ fun m hm => h2 m (fun h => h0 (h ▸ hm))
  · rw [← mul_apply_eq_comp, hP.act]; rfl

theorem exists_weight_lift {T : kˣ → Module.End k V} {P : ℤ → Module.End k V} (hP : IsGrading T P) {W : Submodule k V} (hT : ∀ t, ∀ v ∈ W, T t v ∈ W) (n : ℤ) {v₀ : V}
    (hq : ∀ t, T t v₀ - ((t ^ n : kˣ) : k) • v₀ ∈ W) : ∃ v, v - v₀ ∈ W ∧ ∀ t, T t v = ((t ^ n : kˣ) : k) • v := ⟨_, weight_lift hP hT n hq⟩

end Weights

section Simple
variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {ω : SpecialLinearGroup (Fin 2) k →* Module.End k V}

/-- The restriction of `ω` to a submodule. -/
def res (ω : SpecialLinearGroup (Fin 2) k →* Module.End k V) (M : Submodule k V) (hM : ∀ g, ∀ v ∈ M, ω g v ∈ M) : SpecialLinearGroup (Fin 2) k →* Module.End k M where
  toFun g := (ω g).restrict (hM g)
  map_one' := LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (map_one ω) v.1)
  map_mul' g h := LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (map_mul ω g h) v.1)

theorem PolyLE.res {D : ℕ} {M : Submodule k V} (hM : ∀ g, ∀ v ∈ M, ω g v ∈ M) {s : k → SpecialLinearGroup (Fin 2) k} (h : PolyLE D fun t => ω (s t)) :
    PolyLE D fun t => res ω M hM (s t) := fun f v => by
  obtain ⟨f', hf'⟩ := LinearMap.exists_extend f
  obtain ⟨q, h1, h2⟩ := h f' v
  exact ⟨q, h1, fun t => by rw [← h2, ← hf']; rfl⟩

/-- If `ω` acts trivially on `V / W` then the derivatives map `V` to `W`. -/
theorem PD.apply_mem_of_trivial [Infinite k] {D : ℕ} {P : k → Module.End k V} {T : Module.End k V} (h : PD D P T) {W : Submodule k V} (hW : ∀ t v, P t v - v ∈ W) (v : V) :
    T v ∈ W := by
  by_contra hn
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hf : ∀ w ∈ W, f w = 0 := fun w hw => (Submodule.mem_bot k).1 (hf2 ▸ Submodule.mem_map_of_mem hw)
  obtain ⟨q, -, h3, h4⟩ := h f v
  have : q = C (f v) := Polynomial.funext fun t => by rw [← h3, eval_C, ← sub_eq_zero, ← map_sub, hf _ (hW t v)]
  rw [this, coeff_C, ite_eq_right one_ne_zero] at h4
  exact hf1 h4.symm

/-- A simple module, not killed by the Lie algebra, is `Good`. -/
theorem good_of_simple [IsAlgClosed k] [FiniteDimensional k V] {p : ℕ} [Fact p.Prime] [CharP k p] (h2 : Odd p) {D : ℕ} {E H F : Module.End k V}
    (R : IsRestricted (k := k) p E H F) (had : ∀ g, AdRel ω E H F g) (hx : PD D (fun t => ω (upper t)) E) (hy : PD D (fun t => ω (lower t)) F) {W : Submodule k V}
    (hW : ∀ g, ∀ v ∈ W, ω g v ∈ W) (hq : ∀ g v, ω g v - v ∈ W) (hs : ∀ N ≤ W, (∀ g, ∀ v ∈ N, ω g v ∈ N) → N = ⊥ ∨ N = W)
    (hn : ∃ x ∈ W, ¬ (E x = 0 ∧ F x = 0)) : Good E F W := by
  have : Infinite k := IsAlgClosed.instInfinite
  have app : ∀ {A B : Module.End k V} (v), A = B → A v = B v := fun v h => by rw [h]
  have hE : ∀ v, E v ∈ W := PD.apply_mem_of_trivial hx fun t => hq _
  have hF : ∀ v, F v ∈ W := PD.apply_mem_of_trivial hy fun t => hq _
  have hH : ∀ v, H v ∈ W := fun v => by rw [← R.e_f]; exact W.sub_mem (hE _) (hF _)
  -- the restriction to `W` is semisimple for the Lie algebra
  let E' := E.restrict (p := W) (q := W) fun v _ => hE v
  let H' := H.restrict (p := W) (q := W) fun v _ => hH v
  let F' := F.restrict (p := W) (q := W) fun v _ => hF v
  have R' : IsRestricted (k := k) p E' H' F' := R.of_injective W.subtype W.injective_subtype (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hss : HasStableComplements E' F' := by
    refine ss_of_isSemisimpleFor (ω := res ω W hW) (D := D) R'.toIsTriple (fun g => ⟨?_, ?_, ?_⟩) (fun f v => ?_) (fun f v => ?_) fun N hN => ?_
    · exact LinearMap.ext fun v => Subtype.ext (app v.1 (had g).1)
    · exact LinearMap.ext fun v => Subtype.ext (app v.1 (had g).2.1)
    · exact LinearMap.ext fun v => Subtype.ext (app v.1 (had g).2.2)
    · obtain ⟨f', hf'⟩ := LinearMap.exists_extend f
      obtain ⟨q, h1, h2, h3⟩ := hx f' v
      exact ⟨q, h1, fun t => by rw [← h2, ← hf']; rfl, by rw [h3, ← hf']; rfl⟩
    · obtain ⟨f', hf'⟩ := LinearMap.exists_extend f
      obtain ⟨q, h1, h2, h3⟩ := hy f' v
      exact ⟨q, h1, fun t => by rw [← h2, ← hf']; rfl, by rw [h3, ← hf']; rfl⟩
    · rcases hs (N.map W.subtype) (Submodule.map_subtype_le W N) (by
        rintro g _ ⟨v, hv, rfl⟩; exact ⟨_, hN _ ⟨g, rfl⟩ v hv, rfl⟩) with h | h
      · refine ⟨⊤, fun _ _ _ _ => trivial, ?_⟩
        rw [show N = ⊥ from eq_bot_iff.2 fun v hv => (Submodule.mem_bot k).2 (Subtype.ext ((Submodule.mem_bot k).1 (h ▸ Submodule.mem_map_of_mem hv)))]
        exact isCompl_bot_top
      · refine ⟨⊥, fun f _ v hv => ?_, ?_⟩
        · rw [(Submodule.mem_bot k).1 hv, map_zero]; exact Submodule.zero_mem _
        · rw [show N = ⊤ from eq_top_iff.2 fun v _ => by
            have h3 : v.1 ∈ N.map W.subtype := by rw [h]; exact v.2
            obtain ⟨w, hw, hwv⟩ := h3
            rwa [← Subtype.ext hwv]]
          exact isCompl_top_bot
  have s1 := fun x => R'.f_eq_zero_of_ss Fact.out hss (x := x)
  have s2 := fun x => (R'.symm h2).f_eq_zero_of_ss Fact.out hss.symm (x := x)
  refine ⟨hE, hF, fun x hxW h => ?_, fun x hxW h => ?_, fun x hxW h1 h2 => ?_⟩
  · exact congrArg Subtype.val (s2 ⟨x, hxW⟩ (Subtype.ext h))
  · exact congrArg Subtype.val (s1 ⟨x, hxW⟩ (Subtype.ext h))
  · -- the invariants of the Lie algebra are a submodule
    let N : Submodule k V := W ⊓ (LinearMap.ker E ⊓ LinearMap.ker F)
    have hker : ∀ {x}, x ∈ N ↔ x ∈ W ∧ E x = 0 ∧ F x = 0 := fun {x} => Iff.rfl
    have hinv : ∀ g : SpecialLinearGroup (Fin 2) k, ∀ v, ω g⁻¹ (ω g v) = v := fun g v => by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    have hinv' : ∀ g : SpecialLinearGroup (Fin 2) k, ∀ v, ω g (ω g⁻¹ v) = v := fun g v => by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    have hNs : ∀ g, ∀ v ∈ N, ω g v ∈ N := fun g v hv => by
      obtain ⟨h3, h4, h5⟩ := hker.1 hv
      have h6 : H v = 0 := by rw [← R.e_f, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h4, h5, map_zero, map_zero, sub_zero]
      -- `ω g⁻¹ T = (Ad g⁻¹ T) ω g⁻¹`, so `ω g⁻¹ T ω g v = 0`
      have key : ∀ T T' : Module.End k V, ω g⁻¹ * T = T' * ω g⁻¹ → T' v = 0 → T (ω g v) = 0 := fun T T' h7 h8 => by
        have h9 := app (ω g v) h7
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hinv, h8] at h9
        rw [← hinv' g (T (ω g v)), h9, map_zero]
      refine hker.2 ⟨hW g v h3, key _ _ (had g⁻¹).1 ?_, key _ _ (had g⁻¹).2.2 ?_⟩
      · simp only [adE, LinearMap.sub_apply, LinearMap.smul_apply, h4, h5, h6, smul_zero, sub_zero]
      · simp only [adF, LinearMap.add_apply, LinearMap.smul_apply, h4, h5, h6, smul_zero, add_zero]
    rcases hs N inf_le_left hNs with h | h
    · have : x ∈ N := hker.2 ⟨hxW, h1, h2⟩
      rw [h] at this; exact (Submodule.mem_bot k).1 this
    · obtain ⟨y, hy, hy'⟩ := hn
      rw [← h] at hy
      exact absurd (hker.1 hy).2 hy'

/-- The submodule spanned by the vectors `E ^ n v` and `F ^ n v`. -/
def gen (E F : Module.End k V) (v : V) : Submodule k V := Submodule.span k (Set.range (fun n : ℕ => (E ^ n) v) ∪ Set.range fun n : ℕ => (F ^ n) v)

theorem gen_symm (E F : Module.End k V) (v : V) : gen F E v = gen E F v := by rw [gen, gen, Set.union_comm]

theorem gen_e {E F : Module.End k V} {v : V} (n : ℕ) : (E ^ n) v ∈ gen E F v := Submodule.subset_span (Or.inl ⟨n, rfl⟩)
theorem gen_f {E F : Module.End k V} {v : V} (n : ℕ) : (F ^ n) v ∈ gen E F v := Submodule.subset_span (Or.inr ⟨n, rfl⟩)

theorem gen_stab {E H F : Module.End k V} (R : IsTriple (k := k) E H F) {v : V} (h0 : H v = 0) (h1 : F (E v) = 0) :
    ∀ x ∈ gen E F v, E x ∈ gen E F v ∧ F x ∈ gen E F v := by
  have h1' : E (F v) = 0 := by rw [R.e_f_apply, h1, h0, add_zero]
  have key : ∀ {E H F : Module.End k V}, IsTriple (k := k) E H F → H v = 0 → F (E v) = 0 → ∀ n : ℕ, E ((E ^ n) v) ∈ gen E F v ∧ F ((E ^ n) v) ∈ gen E F v :=
    fun {E H F} R h0 h1 n => by
      refine ⟨by rw [← mul_apply_eq_comp, ← pow_succ']; exact gen_e _, ?_⟩
      cases n with
      | zero => simpa using gen_f (E := E) (F := F) (v := v) 1
      | succ n => rw [f_pow_of R h0 h1]; exact Submodule.smul_mem _ _ (gen_e _)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact key R h0 h1 n
    · have := key (triple_symm R) (by rw [LinearMap.neg_apply, h0, neg_zero]) h1' n
      rw [gen_symm] at this; exact this.symm
  | zero => simp only [map_zero]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  | add x y _ _ hx hy => simp only [map_add]; exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
  | smul c x _ hx => simp only [map_smul]; exact ⟨Submodule.smul_mem _ _ hx.1, Submodule.smul_mem _ _ hx.2⟩

/-- `gen E F v` is stable under a one-parameter group if it contains the image of `v`. -/
theorem gen_group {E H F : Module.End k V} (R : IsTriple (k := k) E H F) {v : V} (h0 : H v = 0) (h1 : F (E v) = 0) {t : k} {X : Module.End k V} (hXv : X v ∈ gen E F v)
    (hXE : X * E = E * X) (hXF : X * F = (F + t • H - t ^ 2 • E) * X) : ∀ x ∈ gen E F v, X x ∈ gen E F v := by
  have hst := gen_stab R h0 h1
  have hH : ∀ x ∈ gen E F v, H x ∈ gen E F v := fun x hx => by
    rw [← R.e_f]; exact Submodule.sub_mem _ (hst _ (hst x hx).2).1 (hst _ (hst x hx).1).2
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · induction n with
      | zero => exact hXv
      | succ n ih =>
        have := LinearMap.congr_fun hXE ((E ^ n) v)
        rw [mul_apply_eq_comp, mul_apply_eq_comp] at this
        dsimp only at ih ⊢
        rw [pow_succ', mul_apply_eq_comp, this]; exact (hst _ ih).1
    · induction n with
      | zero => exact hXv
      | succ n ih =>
        have := LinearMap.congr_fun hXF ((F ^ n) v)
        rw [mul_apply_eq_comp, mul_apply_eq_comp] at this
        dsimp only at ih ⊢
        rw [pow_succ', mul_apply_eq_comp, this]
        exact Submodule.sub_mem _ (Submodule.add_mem _ (hst _ ih).2 (Submodule.smul_mem _ _ (hH _ ih))) (Submodule.smul_mem _ _ (hst _ ih).1)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem tex_mem_gen (p : ℕ) (E F : Module.End k V) (v : V) (t : k) : tex p E t v ∈ gen E F v := by
  rw [tex_apply]; exact Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (gen_e n)

/-- The relations for `x(t)`. -/
theorem rel_upper {E H F : Module.End k V} (had : ∀ g, AdRel ω E H F g) (t : k) : ω (upper t) * E = E * ω (upper t) ∧
    ω (upper t) * H = (H - (2 * t) • E) * ω (upper t) ∧ ω (upper t) * F = (F + t • H - t ^ 2 • E) * ω (upper t) := by
  obtain ⟨a1, a2, a3⟩ := IsRestricted.ad_upper t E H F
  obtain ⟨b1, b2, b3⟩ := had (upper t)
  rw [a1] at b1; rw [a2] at b2; rw [a3] at b3
  exact ⟨b1, b2, b3⟩

/-- The relations for `y(t)`. -/
theorem rel_lower {E H F : Module.End k V} (had : ∀ g, AdRel ω E H F g) (t : k) : ω (lower t) * F = F * ω (lower t) ∧
    ω (lower t) * (-H) = (-H - (2 * t) • F) * ω (lower t) ∧ ω (lower t) * E = (E + t • (-H) - t ^ 2 • F) * ω (lower t) := by
  obtain ⟨b1, b2, b3⟩ := had (lower t)
  have e1 : lower t 0 0 = 1 := rfl
  have e2 : lower t 0 1 = 0 := rfl
  have e3 : lower t 1 0 = t := rfl
  have e4 : lower t 1 1 = 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [b3, adF, e2, e4]; congr 1; module
  · rw [mul_neg, b2, adH, e1, e2, e3, e4, ← neg_mul]; congr 1; module
  · rw [b1, adE, e1, e3]; congr 1; module

/-- The relations for `diag(t, t⁻¹)`. -/
theorem rel_tor {E H F : Module.End k V} (had : ∀ g, AdRel ω E H F g) (t : kˣ) : ω (tor t) * E = ((t ^ (2 : ℤ) : kˣ) : k) • (E * ω (tor t)) ∧
    ω (tor t) * H = H * ω (tor t) ∧ ω (tor t) * F = ((t ^ (-2 : ℤ) : kˣ) : k) • (F * ω (tor t)) := by
  obtain ⟨b1, b2, b3⟩ := had (tor t)
  have e1 : tor t 0 0 = (t : k) := rfl
  have e2 : tor t 0 1 = 0 := rfl
  have e3 : tor t 1 0 = 0 := rfl
  have e4 : tor t 1 1 = ((t⁻¹ : kˣ) : k) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [b1, adE, e1, e3, ← smul_mul_assoc]; congr 1
    rw [zpow_ofNat, Units.val_pow_eq_pow_val]; module
  · rw [b2, adH, e1, e2, e3, e4, ← Units.val_mul, mul_inv_cancel, Units.val_one]; congr 1; module
  · rw [b3, adF, e2, e4, ← smul_mul_assoc]; congr 1
    rw [_root_.zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]; module

theorem tor_pow {T : kˣ → Module.End k V} {E : Module.End k V} {m : ℤ} (h : ∀ t, T t * E = ((t ^ m : kˣ) : k) • (E * T t)) {v : V} (hv : ∀ t, T t v = v) (n : ℕ) (t : kˣ) :
    T t ((E ^ n) v) = ((t ^ (m * n) : kˣ) : k) • (E ^ n) v := by
  induction n with
  | zero => simp [hv]
  | succ n ih =>
    have := LinearMap.congr_fun (h t) ((E ^ n) v)
    rw [mul_apply_eq_comp, LinearMap.smul_apply, mul_apply_eq_comp, ih, map_smul, smul_smul, ← Units.val_mul, ← _root_.zpow_add] at this
    rw [pow_succ', mul_apply_eq_comp, this]; congr 3; push_cast; ring

end Simple

/-! ### The theorem for simple modules -/

section Main
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The submodule `W` has a basis of weight vectors with the weights `± 2 j pⁱ`, `1 ≤ j ≤ p - 1`, each once, and the vector of weight `2 (p - 1) pⁱ` is fixed by `x(s)`. For a
simple module this says that `W` has highest weight `2 (p - 1) pⁱ`, so that `W` is `(L(p - 2) ⊗ L(1)^[1])^[i]`. -/
def IsLink (p i : ℕ) (ω : SpecialLinearGroup (Fin 2) k →* Module.End k V) (W : Submodule k V) : Prop :=
  ∃ b : Fin (p - 1) ⊕ Fin (p - 1) → V, LinearIndependent k b ∧ Submodule.span k (Set.range b) = W ∧
    (∀ t j, ω (tor t) (b (.inl j)) = ((t ^ (2 * ((j : ℤ) + 1) * p ^ i) : kˣ) : k) • b (.inl j)) ∧
    (∀ t j, ω (tor t) (b (.inr j)) = ((t ^ (-(2 * ((j : ℤ) + 1) * p ^ i)) : kˣ) : k) • b (.inr j)) ∧
    ∀ (s : k) (j : Fin (p - 1)), (j : ℕ) + 2 = p → ω (upper s) (b (.inl j)) = b (.inl j)

omit [FiniteDimensional k V] in
/-- The case where the Lie algebra does not act as zero. -/
theorem core {ω : SpecialLinearGroup (Fin 2) k →* Module.End k V} {E H F : Module.End k V} (R : IsRestricted (k := k) p E H F) (had : ∀ g, AdRel ω E H F g)
    {W : Submodule k V} (G : Good E F W) (hW : ∀ g, ∀ v ∈ W, ω g v ∈ W) (hq : ∀ g v, ω g v - v ∈ W) (hs : ∀ N ≤ W, (∀ g, ∀ v ∈ N, ω g v ∈ N) → N = ⊥ ∨ N = W)
    {v : V} (hvW : v ∉ W) (hT : ∀ t, ω (tor t) v = v) (h0 : H v = 0) (h1 : F (E v) = 0) : (∀ g, ω g v = v) ∨ IsLink p 0 ω W := by
  have hp : p.Prime := Fact.out
  have : Infinite k := IsAlgClosed.instInfinite
  have R₀ := R.toIsTriple
  have h1' : E (F v) = 0 := by rw [R₀.e_f_apply, h1, h0, add_zero]
  have hinv : ∀ g : SpecialLinearGroup (Fin 2) k, ω g * ω g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  have hinv' : ∀ g : SpecialLinearGroup (Fin 2) k, ω g⁻¹ * ω g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  have hU : ∀ t, ω (upper t) v = tex p E t v := fun t => by
    obtain ⟨b1, b2, b3⟩ := rel_upper had t
    exact apply_eq_tex hp R₀ R.e_pow G h0 h1 t (hinv _) (hinv' _) (hW _) (hq _ _) b1 b2 b3
  have hL : ∀ t, ω (lower t) v = tex p F t v := fun t => by
    obtain ⟨b1, b2, b3⟩ := rel_lower had t
    exact apply_eq_tex hp (triple_symm R₀) R.f_pow G.symm (by rw [LinearMap.neg_apply, h0, neg_zero]) h1' t (hinv _) (hinv' _) (hW _) (hq _ _) b1 b2 b3
  -- `gen E F v` is a submodule
  have hgen : ∀ g, ∀ x ∈ gen E F v, ω g x ∈ gen E F v := fun g => by
    induction g using SL2Poly.induction with
    | hx t => obtain ⟨b1, b2, b3⟩ := rel_upper had t; exact gen_group R₀ h0 h1 (by rw [hU]; exact tex_mem_gen _ _ _ _ _) b1 b3
    | hy t =>
      obtain ⟨b1, b2, b3⟩ := rel_lower had t
      have := gen_group (triple_symm R₀) (by rw [LinearMap.neg_apply, h0, neg_zero]) h1' (X := ω (lower t)) (by rw [hL]; exact tex_mem_gen _ _ _ _ _) b1 b3
      rwa [gen_symm] at this
    | hm g h hg hh => intro x hx; rw [map_mul, mul_apply_eq_comp]; exact hg _ (hh _ hx)
  have hE0 : ∀ n : ℕ, (E ^ (n + 1)) v ∈ W := fun n => by rw [pow_succ', mul_apply_eq_comp]; exact G.e_mem _
  have hF0 : ∀ n : ℕ, (F ^ (n + 1)) v ∈ W := fun n => by rw [pow_succ', mul_apply_eq_comp]; exact G.f_mem _
  -- `E v = 0` iff `F v = 0`
  let w : SpecialLinearGroup (Fin 2) k := ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩
  have e1 : w 0 0 = 0 := rfl
  have e2 : w 0 1 = 1 := rfl
  have e3 : w 1 0 = -1 := rfl
  have e4 : w 1 1 = 0 := rfl
  obtain ⟨b1, -, b3⟩ := had w
  rw [adE, e1, e3] at b1
  rw [adF, e2, e4] at b3
  have hEF : E v = 0 → F v = 0 := fun h => by
    have h3 := LinearMap.congr_fun b1 v
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, h, map_zero] at h3
    have h4 : F (ω w v) = 0 := by
      have : -F (ω w v) = 0 := by rw [h3]; module
      exact neg_eq_zero.1 this
    have h5 : F (ω w v - v) = -F v := by rw [map_sub, h4, zero_sub]
    have h6 := G.ef _ (hq w v) (by rw [h5, map_neg, h1', neg_zero])
    rw [h5] at h6; exact neg_eq_zero.1 h6
  have hFE : F v = 0 → E v = 0 := fun h => by
    have h3 := LinearMap.congr_fun b3 v
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, h, map_zero] at h3
    have h4 : E (ω w v) = 0 := by
      have : -E (ω w v) = 0 := by rw [h3]; module
      exact neg_eq_zero.1 this
    have h5 : E (ω w v - v) = -E v := by rw [map_sub, h4, zero_sub]
    have h6 := G.fe _ (hq w v) (by rw [h5, map_neg, h1, neg_zero])
    rw [h5] at h6; exact neg_eq_zero.1 h6
  by_cases hEv : E v = 0
  · left
    have hz : ∀ T : Module.End k V, T v = 0 → ∀ t, tex p T t v = v := fun T hT t => by
      rw [tex_apply, Finset.sum_eq_single 0 (fun n _ hn => ?_) (fun h => absurd (Finset.mem_range.2 hp.pos) h)]
      · simp
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [show T ^ m.succ = T ^ m * T from pow_succ T m, mul_apply_eq_comp, hT, map_zero, smul_zero]
    intro g
    induction g using SL2Poly.induction with
    | hx t => rw [hU, hz E hEv]
    | hy t => rw [hL, hz F (hEF hEv)]
    | hm g h hg hh => rw [map_mul, mul_apply_eq_comp, hh, hg]
  have hFv : F v ≠ 0 := fun h => hEv (hFE h)
  right
  have key : ∀ {E H F : Module.End k V}, IsTriple (k := k) E H F → H v = 0 → F (E v) = 0 → E v ≠ 0 → ∀ n, n + 1 < p → (E ^ (n + 1)) v ≠ 0 := fun {E H F} R h0 h1 h n => by
    induction n with
    | zero => intro _; simpa using h
    | succ n ih =>
      intro hn hz
      have h3 := f_pow_of R h0 h1 (n + 1)
      rw [hz, map_zero] at h3
      refine (smul_ne_zero (neg_ne_zero.2 (mul_ne_zero ?_ ?_)) (ih (by omega))) h3.symm
      · have : ((n + 2 : ℕ) : k) ≠ 0 := fun h => by
          have := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff k p _).1 h); omega
        intro h; apply this; push_cast at h ⊢; linear_combination h
      · intro h
        have := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff k p _).1 h); omega
  let b : Fin (p - 1) ⊕ Fin (p - 1) → V := Sum.elim (fun j => (E ^ ((j : ℕ) + 1)) v) fun j => (F ^ ((j : ℕ) + 1)) v
  have w1 : ∀ t (j : ℕ), ω (tor t) ((E ^ (j + 1)) v) = ((t ^ (2 * ((j : ℤ) + 1)) : kˣ) : k) • (E ^ (j + 1)) v := fun t j => by
    have := tor_pow (T := fun t => ω (tor t)) (fun t => (rel_tor had t).1) hT (j + 1) t
    rw [show 2 * ((j : ℤ) + 1) = 2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring]; exact this
  have w2 : ∀ t (j : ℕ), ω (tor t) ((F ^ (j + 1)) v) = ((t ^ (-(2 * ((j : ℤ) + 1))) : kˣ) : k) • (F ^ (j + 1)) v := fun t j => by
    have := tor_pow (T := fun t => ω (tor t)) (fun t => (rel_tor had t).2.2) hT (j + 1) t
    rw [show -(2 * ((j : ℤ) + 1)) = -2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring]; exact this
  refine ⟨b, ?_, ?_, fun t j => by rw [pow_zero, mul_one]; exact w1 t j, fun t j => by rw [pow_zero, mul_one]; exact w2 t j, fun s j hj => ?_⟩
  · refine linearIndependent_of_weights (T := fun t => ω (tor t)) (Sum.elim (fun j => 2 * ((j : ℤ) + 1)) fun j => -(2 * ((j : ℤ) + 1))) ?_ ?_ ?_
    · rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · congr 1; ext; omega
      · omega
      · omega
      · congr 1; ext; omega
    · rintro t (j | j)
      exacts [w1 t j, w2 t j]
    · rintro (j | j)
      · exact key R₀ h0 h1 hEv j (by omega)
      · exact key (triple_symm R₀) (by rw [LinearMap.neg_apply, h0, neg_zero]) h1' hFv j (by omega)
  · have hbW : Submodule.span k (Set.range b) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨j | j, rfl⟩
      exacts [hE0 j, hF0 j]
    refine le_antisymm hbW fun x hx => ?_
    -- `W` is contained in `gen E F v`
    have hN := hs (gen E F v ⊓ W) inf_le_right fun g x hx => ⟨hgen g x hx.1, hW g x hx.2⟩
    have hEm : E v ∈ gen E F v ⊓ W := ⟨by simpa using gen_e (E := E) (F := F) (v := v) 1, G.e_mem v⟩
    have hWg : W ≤ gen E F v := by
      rcases hN with h | h
      · rw [h] at hEm; exact absurd ((Submodule.mem_bot k).1 hEm) hEv
      · exact inf_eq_right.1 h
    have hg : gen E F v ≤ Submodule.span k {v} ⊔ Submodule.span k (Set.range b) := by
      rw [gen, Submodule.span_le]
      have hp0 : ∀ {T : Module.End k V}, T ^ p = 0 → ∀ n, ¬ n < p - 1 → (T ^ (n + 1)) v = 0 := fun {T} hT n hn => by
        rw [← Nat.sub_add_cancel (show p ≤ n + 1 by omega), pow_add, hT, mul_zero]; rfl
      rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩) <;> rcases n with _ | n
      · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      · by_cases hn : n < p - 1
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨.inl ⟨n, hn⟩, rfl⟩)
        · dsimp only; rw [hp0 R.e_pow n hn]; exact Submodule.zero_mem _
      · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      · by_cases hn : n < p - 1
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨.inr ⟨n, hn⟩, rfl⟩)
        · dsimp only; rw [hp0 R.f_pow n hn]; exact Submodule.zero_mem _
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hg (hWg hx))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hc : c = 0 := by
      by_contra hc
      exact hvW ((W.smul_mem_iff hc).1 ((W.add_mem_iff_left (hbW hz)).1 hx))
    rw [hc, zero_smul, zero_add]; exact hz
  · -- the vector `E ^ (p - 1) v` is fixed
    change ω (upper s) ((E ^ ((j : ℕ) + 1)) v) = (E ^ ((j : ℕ) + 1)) v
    have hc : ∀ n : ℕ, ω (upper s) ((E ^ n) v) = (E ^ n) (ω (upper s) v) := fun n => by
      have : Commute (ω (upper s)) (E ^ n) := Commute.pow_right (rel_upper had s).1 n
      exact LinearMap.congr_fun this.eq v
    rw [hc, hU, tex_apply, map_sum, Finset.sum_eq_single 0 (fun n _ hn => ?_) (fun h => absurd (Finset.mem_range.2 hp.pos) h)]
    · simp
    · rw [map_smul, ← mul_apply_eq_comp, ← pow_add, ← Nat.sub_add_cancel (show p ≤ (j : ℕ) + 1 + n by omega), pow_add, R.e_pow, mul_zero]
      simp

/-- **Extensions of the trivial module by a simple module.** Let `W` be simple, with trivial action on `V / W`. Then every coset of `W` contains a fixed vector, or `W` is the
Frobenius twist `(L(p - 2) ⊗ L(1)^[1])^[i]` for some `i`. -/
theorem exists_fixed_or_link_poly (h2 : Odd p) {D : ℕ} : ∀ {ω : SpecialLinearGroup (Fin 2) k →* Module.End k V}, PolyLE D (fun t => ω (upper t)) →
    PolyLE D (fun t => ω (lower t)) → ∀ {W : Submodule k V}, (∀ g, ∀ v ∈ W, ω g v ∈ W) → (∀ g v, ω g v - v ∈ W) →
    (∀ N ≤ W, (∀ g, ∀ v ∈ N, ω g v ∈ N) → N = ⊥ ∨ N = W) → ∀ v₀, (∃ v, v - v₀ ∈ W ∧ ∀ g, ω g v = v) ∨ ∃ i, IsLink p i ω W := by
  have hp : p.Prime := Fact.out
  have : Infinite k := IsAlgClosed.instInfinite
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases h2 with ⟨m, hm⟩; omega
  have h2k : (2 : k) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff k p 2).1 (by exact_mod_cast h)); omega
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro ω hx hy W hW hq hs v₀
  by_cases hv₀ : v₀ ∈ W
  · exact Or.inl ⟨0, by rw [zero_sub]; exact W.neg_mem hv₀, fun g => map_zero _⟩
  obtain ⟨E, H, F, R, had, dx, dy, P, hP⟩ := exists_triple h2 hx hy
  have R₀ := R.toIsTriple
  have hE : ∀ v, E v ∈ W := PD.apply_mem_of_trivial dx fun t => hq _
  have hF : ∀ v, F v ∈ W := PD.apply_mem_of_trivial dy fun t => hq _
  have hH : ∀ v, H v ∈ W := fun v => by rw [← R.e_f]; exact W.sub_mem (hE _) (hF _)
  by_cases hn : ∃ x ∈ W, ¬ (E x = 0 ∧ F x = 0)
  · have G := good_of_simple h2 R had dx dy hW hq hs hn
    -- the Casimir operator is a scalar on `W`
    have hcas : ∀ g, ω g * cas E H F = cas E H F * ω g := fun g => by
      induction g using SL2Poly.induction with
      | hx t => obtain ⟨b1, b2, b3⟩ := rel_upper had t; exact cas_comm R₀ t b1 b2 b3
      | hy t => obtain ⟨b1, b2, b3⟩ := rel_lower had t; rw [← cas_symm R₀]; exact cas_comm (triple_symm R₀) t b1 b2 b3
      | hm g h hg hh => rw [map_mul, mul_assoc, hh, ← mul_assoc, hg, mul_assoc]
    have hcW : ∀ v, cas E H F v ∈ W := fun v => W.add_mem (W.add_mem (W.smul_mem _ (hF _)) (hH _)) (W.smul_mem _ (hH _))
    obtain ⟨c, hc⟩ : ∃ c : k, ∀ x ∈ W, cas E H F x = c • x := by
      obtain ⟨x₀, hx₀, hx₀'⟩ := hn
      have : Nontrivial W := ⟨⟨x₀, hx₀⟩, 0, fun h => hx₀' (by rw [show x₀ = 0 from congrArg Subtype.val h]; simp)⟩
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((cas E H F).restrict (p := W) (q := W) fun v _ => hcW v)
      obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
      have hyc : cas E H F y.1 = c • y.1 := congrArg Subtype.val hy.apply_eq_smul
      refine ⟨c, ?_⟩
      have hst : ∀ g, ∀ x ∈ W ⊓ LinearMap.ker (cas E H F - c • 1), ω g x ∈ W ⊓ LinearMap.ker (cas E H F - c • 1) := fun g x hx => ⟨hW g x hx.1, by
        have h3 : cas E H F x = c • x := sub_eq_zero.1 hx.2
        have h4 := LinearMap.congr_fun (hcas g) x
        rw [mul_apply_eq_comp, mul_apply_eq_comp, h3, map_smul] at h4
        change (cas E H F - c • 1) (ω g x) = 0
        rw [LinearMap.sub_apply, ← h4]; exact sub_self _⟩
      rcases hs _ inf_le_left hst with h | h
      · have : y.1 ∈ W ⊓ LinearMap.ker (cas E H F - c • 1) := ⟨y.2, by
          change (cas E H F - c • 1) y.1 = 0; rw [LinearMap.sub_apply, hyc]; exact sub_self _⟩
        rw [h] at this
        exact absurd (Subtype.ext ((Submodule.mem_bot k).1 this)) hy.2
      · intro x hx
        rw [← h] at hx
        exact sub_eq_zero.1 hx.2
    by_cases hc0 : c = 0
    · -- a vector of weight `0`
      obtain ⟨v₁, hv₁, hT₁⟩ := exists_weight_lift hP (fun t => hW _) 0 (v₀ := v₀) (fun t => by simpa using hq _ _)
      replace hT₁ : ∀ t, ω (tor t) v₁ = v₁ := fun t => by simpa using hT₁ t
      obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
      have hTH : ∀ t (n : ℕ), ω (tor t) ((H ^ n) v₁) = (H ^ n) v₁ := fun t n => by
        have : Commute (ω (tor t)) (H ^ n) := Commute.pow_right (rel_tor had t).2.1 n
        have := LinearMap.congr_fun this.eq v₁
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hT₁] at this; exact this
      set v := v₁ - (H ^ (m + 1)) v₁ with hv
      have hvW : v - v₀ ∈ W := by
        rw [hv, sub_right_comm]; exact W.sub_mem hv₁ (by rw [pow_succ', mul_apply_eq_comp]; exact hH _)
      have hT : ∀ t, ω (tor t) v = v := fun t => by rw [hv, map_sub, hT₁, hTH]
      have h0 : H v = 0 := by
        have h3 := LinearMap.congr_fun R.h_pow v₁
        rw [hm, pow_succ', mul_apply_eq_comp] at h3
        rw [hv, map_sub, h3, sub_self]
      set u := F (E v) with hu
      have hHu : H u = 0 := by rw [hu, R₀.h_f_apply, R₀.h_e_apply, h0, map_zero, zero_add, map_smul, sub_self]
      have hFEu : F (E u) = 0 := by
        have h3 := hc u (hF _)
        rw [hc0, zero_smul, cas] at h3
        simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, hHu, map_zero, smul_zero, add_zero] at h3
        exact (smul_eq_zero.1 h3).resolve_left (by rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2k h2k)
      have hEu := G.fe u (hF _) hFEu
      have hFu := G.ef u (hF _) (by rw [R₀.e_f_apply, hFEu, hHu, add_zero])
      have h1 := G.inv u (hF _) hEu hFu
      have hv' : v ∉ W := fun h => hv₀ (by have := W.sub_mem h hvW; rwa [sub_sub_cancel] at this)
      rcases core R had G hW hq hs hv' hT h0 h1 with h | h
      exacts [Or.inl ⟨v, hvW, h⟩, Or.inr ⟨0, h⟩]
    · -- the kernel of the Casimir operator
      left
      refine ⟨v₀ - c⁻¹ • cas E H F v₀, by rw [sub_sub_cancel_left]; exact W.neg_mem (W.smul_mem _ (hcW _)), fun g => ?_⟩
      set v := v₀ - c⁻¹ • cas E H F v₀ with hv
      have h3 : cas E H F v = 0 := by rw [hv, map_sub, map_smul, hc _ (hcW v₀), smul_smul, inv_mul_cancel₀ hc0, one_smul, sub_self]
      have h4 := LinearMap.congr_fun (hcas g) v
      rw [mul_apply_eq_comp, mul_apply_eq_comp, h3, map_zero] at h4
      have h5 := hc _ (hq g v)
      rw [map_sub, ← h4, h3, sub_zero] at h5
      exact sub_eq_zero.1 ((smul_eq_zero.1 h5.symm).resolve_left hc0)
  · -- the Lie algebra acts as zero
    push Not at hn
    have key : ∀ {E H F : Module.End k V}, IsTriple (k := k) E H F → (∀ v, E v ∈ W) → (∀ v, H v ∈ W) → (∀ x ∈ W, E x = 0 ∧ F x = 0) → E = 0 :=
      fun {E H F} R hE hH hn => LinearMap.ext fun v => by
        have h3 : H (E v) = 0 := by rw [← R.e_f, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, (hn _ (hE v)).1, (hn _ (hE v)).2, map_zero, map_zero, sub_zero]
        rw [R.h_e_apply, (hn _ (hH v)).1, zero_add] at h3
        exact (smul_eq_zero.1 h3).resolve_left h2k
    have hE0 : E = 0 := key R₀ hE hH hn
    have hF0 : F = 0 := key (triple_symm R₀) hF (fun v => W.neg_mem (hH v)) fun x hx => (hn x hx).symm
    rw [hE0] at dx; rw [hF0] at dy
    rcases Nat.eq_zero_or_pos D with hD | hD
    · left
      have key : ∀ {P : k → Module.End k V}, PolyLE D P → P 0 = 1 → ∀ t, P t = 1 := fun {P} h h0 t => LinearMap.ext fun v => by
        rw [← sub_eq_zero]
        refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun f => ?_
        obtain ⟨q, h3, h4⟩ := h f v
        have h5 : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero (hD ▸ h3)
        rw [← h0, map_sub, h4, h4, h5, eval_C, eval_C, sub_self]
      refine ⟨v₀, by rw [sub_self]; exact W.zero_mem, fun g => ?_⟩
      have : ω g = 1 := by
        induction g using SL2Poly.induction with
        | hx t => exact key hx (by rw [upper_zero, map_one]) t
        | hy t => exact key hy (by rw [lower_zero, map_one]) t
        | hm g h hg hh => rw [map_mul, hg, hh, one_mul]
      rw [this]; rfl
    -- the twist
    let fr : SpecialLinearGroup (Fin 2) k →* SpecialLinearGroup (Fin 2) k := SpecialLinearGroup.map (frobenius k p)
    let fi : SpecialLinearGroup (Fin 2) k →* SpecialLinearGroup (Fin 2) k := SpecialLinearGroup.map (frobeniusEquiv k p).symm.toRingHom
    have hfi : ∀ g, fi (fr g) = g := fun g => by ext i j; exact frobeniusEquiv_symm_apply_frobenius k p (g i j)
    have hfr : ∀ g, fr (fi g) = g := fun g => by ext i j; exact frobeniusEquiv_symm_pow_p k p (g i j)
    have hfu : ∀ t, fr (upper t) = upper (t ^ p) := fun t => by
      apply ext_fin
      exacts [map_one (frobenius k p), rfl, map_zero (frobenius k p), map_one (frobenius k p)]
    have hfl : ∀ t, fr (lower t) = lower (t ^ p) := fun t => by
      apply ext_fin
      exacts [map_one (frobenius k p), map_zero (frobenius k p), rfl, map_one (frobenius k p)]
    have hft : ∀ t, fr (tor t) = tor (t ^ p) := fun t => by
      apply ext_fin
      · change (t : k) ^ p = ((t ^ p : kˣ) : k); rw [Units.val_pow_eq_pow_val]
      · exact map_zero (frobenius k p)
      · exact map_zero (frobenius k p)
      · change ((t⁻¹ : kˣ) : k) ^ p = (((t ^ p)⁻¹ : kˣ) : k); rw [← inv_pow, Units.val_pow_eq_pow_val]
    have hroot : ∀ t : k, ∃ s, s ^ p = t := fun t => ⟨(frobeniusEquiv k p).symm t, frobeniusEquiv_symm_pow_p k p t⟩
    have hω : ∀ g, (ω.comp fi) (fr g) = ω g := fun g => congrArg ω (hfi g)
    have poly : ∀ {s : k → SpecialLinearGroup (Fin 2) k}, (∀ a b, s (a + b) = s a * s b) → (∀ t, fr (s t) = s (t ^ p)) → PD D (fun t => ω (s t)) 0 →
        PolyLE (D / p) fun t => (ω.comp fi) (s t) := fun {s} hs1 hs2 h f v => by
      obtain ⟨q, h3, h4⟩ := h.expand (fun a b => by rw [hs1, map_mul]) hp f v
      refine ⟨q, h3, fun t => ?_⟩
      obtain ⟨t, rfl⟩ := hroot t
      change f ((ω.comp fi) (s (t ^ p)) v) = _
      rw [← hs2, hω, h4]
    have hst : ∀ N : Submodule k V, (∀ g, ∀ v ∈ N, (ω.comp fi) g v ∈ N) → ∀ g, ∀ v ∈ N, ω g v ∈ N := fun N h g v hv => by rw [← hω]; exact h _ v hv
    rcases ih (D / p) (Nat.div_lt_self hD hp.one_lt) (poly upper_add hfu dx) (poly lower_add hfl dy) (W := W) (fun g v hv => hW _ v hv) (fun g v => hq _ v)
      (fun N hN h => hs N hN (hst N h)) v₀ with ⟨v, h3, h4⟩ | ⟨i, b, h3, h4, h5, h6, h7⟩
    · exact Or.inl ⟨v, h3, fun g => by rw [← hω]; exact h4 _⟩
    · refine Or.inr ⟨i + 1, b, h3, h4, fun t j => ?_, fun t j => ?_, fun s j hj => ?_⟩
      · rw [← hω, hft, h5, ← zpow_natCast, ← _root_.zpow_mul]; congr 3; ring
      · rw [← hω, hft, h6, ← zpow_natCast, ← _root_.zpow_mul]; congr 3; ring
      · rw [← hω, hfu, h7 _ j hj]

/-- Some composition factor `S' / S` of `W` is the module `(L(p - 2) ⊗ L(1)^[1])^[i]`: there are weight vectors `b` in `W` with the weights `± 2 j pⁱ`, `1 ≤ j ≤ p - 1`, which
give a basis of `S' / S`. -/
def HasLink (p i : ℕ) (ω : SpecialLinearGroup (Fin 2) k →* Module.End k V) (W : Submodule k V) : Prop :=
  ∃ (S S' : Submodule k V) (b : Fin (p - 1) ⊕ Fin (p - 1) → V), S ≤ S' ∧ S' ≤ W ∧ (∀ g, ∀ v ∈ S, ω g v ∈ S) ∧ (∀ g, ∀ v ∈ S', ω g v ∈ S') ∧
    LinearIndependent k (S.mkQ ∘ b) ∧ S ⊔ Submodule.span k (Set.range b) = S' ∧
    (∀ t j, ω (tor t) (b (.inl j)) = ((t ^ (2 * ((j : ℤ) + 1) * p ^ i) : kˣ) : k) • b (.inl j)) ∧
    (∀ t j, ω (tor t) (b (.inr j)) = ((t ^ (-(2 * ((j : ℤ) + 1) * p ^ i)) : kˣ) : k) • b (.inr j)) ∧
    ∀ (s : k) (j : Fin (p - 1)), (j : ℕ) + 2 = p → ω (upper s) (b (.inl j)) - b (.inl j) ∈ S

end Main

section Section
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **Extensions of the trivial module.** Let `W` be a submodule with trivial action on `V / W`. Then every coset of `W` contains a fixed vector, or some composition factor of `W`
is a Frobenius twist `(L(p - 2) ⊗ L(1)^[1])^[i]`. -/
theorem exists_fixed_or_section_poly.{v} (h2 : Odd p) {D : ℕ} (n : ℕ) : ∀ {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ω : SpecialLinearGroup (Fin 2) k →* Module.End k V}, PolyLE D (fun t => ω (upper t)) → PolyLE D (fun t => ω (lower t)) → ∀ {W : Submodule k V}, Module.finrank k W = n →
    (∀ g, ∀ v ∈ W, ω g v ∈ W) → (∀ g v, ω g v - v ∈ W) → ∀ v₀, (∃ v, v - v₀ ∈ W ∧ ∀ g, ω g v = v) ∨ ∃ i, HasLink p i ω W := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ω hx hy W hWn hW hq v₀
  by_cases hW0 : W = ⊥
  · refine Or.inl ⟨v₀, by rw [sub_self]; exact W.zero_mem, fun g => ?_⟩
    have := hq g v₀
    rw [hW0] at this; exact sub_eq_zero.1 ((Submodule.mem_bot k).1 this)
  -- a simple submodule `S` of `W`
  obtain ⟨S, ⟨hS0, hSW, hS⟩, hmin⟩ : ∃ S : Submodule k V, (S ≠ ⊥ ∧ S ≤ W ∧ ∀ g, ∀ v ∈ S, ω g v ∈ S) ∧
      ∀ N : Submodule k V, N ≠ ⊥ ∧ N ≤ W ∧ (∀ g, ∀ v ∈ N, ω g v ∈ N) → Module.finrank k S ≤ Module.finrank k N := by
    let C : Set (Submodule k V) := {S | S ≠ ⊥ ∧ S ≤ W ∧ ∀ g, ∀ v ∈ S, ω g v ∈ S}
    obtain ⟨S, hS, h⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ C) (fun S : Submodule k V => Module.finrank k S) ⟨W, hW0, le_rfl, hW⟩
    exact ⟨S, hS, fun N hN => (le_total _ _).elim id (h hN)⟩
  have hsimple : ∀ N ≤ S, (∀ g, ∀ v ∈ N, ω g v ∈ N) → N = ⊥ ∨ N = S := fun N hN hNs => by
    by_cases h : N = ⊥
    · exact Or.inl h
    · exact Or.inr (Submodule.eq_of_le_of_finrank_le hN (hmin N ⟨h, hN.trans hSW, hNs⟩))
  -- the quotient by `S`
  let ω' : SpecialLinearGroup (Fin 2) k →* Module.End k (V ⧸ S) :=
    { toFun := fun g => S.mapQ S (ω g) (hS g)
      map_one' := by ext v; exact congrArg S.mkQ (LinearMap.congr_fun (map_one ω) v)
      map_mul' := fun g h => by ext v; exact congrArg S.mkQ (LinearMap.congr_fun (map_mul ω g h) v) }
  have hω' : ∀ g v, ω' g (S.mkQ v) = S.mkQ (ω g v) := fun g v => rfl
  have hpoly : ∀ {s : k → SpecialLinearGroup (Fin 2) k}, PolyLE D (fun t => ω (s t)) → PolyLE D fun t => ω' (s t) := fun {s} h f v => by
    obtain ⟨v, rfl⟩ := S.mkQ_surjective v
    exact h (f ∘ₗ S.mkQ) v
  have hmem : ∀ v, S.mkQ v ∈ W.map S.mkQ ↔ v ∈ W := fun v => by
    refine ⟨fun ⟨w, hw, h⟩ => ?_, Submodule.mem_map_of_mem⟩
    have h3 : w - v ∈ S := (Submodule.Quotient.eq S).1 h
    have := W.sub_mem hw (hSW h3); rwa [sub_sub_cancel] at this
  have hlt : Module.finrank k (W.map S.mkQ) < n := by
    have h3 := LinearMap.finrank_range_add_finrank_ker (S.mkQ.domRestrict W)
    rw [LinearMap.range_domRestrict, hWn] at h3
    have h4 : 0 < Module.finrank k (LinearMap.ker (S.mkQ.domRestrict W)) := by
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hS0
      have : Nontrivial (LinearMap.ker (S.mkQ.domRestrict W)) := ⟨⟨⟨⟨x, hSW hx⟩, (Submodule.Quotient.mk_eq_zero S).2 hx⟩, 0, fun h => hx0 (congrArg (fun y => y.1.1) h)⟩⟩
      exact Module.finrank_pos
    omega
  have hWs : ∀ g, ∀ v ∈ W.map S.mkQ, ω' g v ∈ W.map S.mkQ := by
    rintro g _ ⟨w, hw, rfl⟩; exact ⟨_, hW g w hw, rfl⟩
  have hWq : ∀ g v, ω' g v - v ∈ W.map S.mkQ := fun g v => by
    obtain ⟨v, rfl⟩ := S.mkQ_surjective v
    rw [hω', ← map_sub]; exact (hmem _).2 (hq g v)
  rcases ih _ hlt (hpoly hx) (hpoly hy) rfl hWs hWq (S.mkQ v₀) with ⟨v₁, h3, h4⟩ | ⟨i, N, N', b, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · obtain ⟨v₁, rfl⟩ := S.mkQ_surjective v₁
    rw [← map_sub, hmem] at h3
    have h5 : ∀ g, ω g v₁ - v₁ ∈ S := fun g => (Submodule.Quotient.eq S).1 (h4 g)
    let M := S ⊔ Submodule.span k {v₁}
    have hM : ∀ {x}, x ∈ M → ∃ s ∈ S, ∃ c : k, x = s + c • v₁ := fun {x} hx => by
      obtain ⟨s, hs, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      exact ⟨s, hs, c, rfl⟩
    have hSM : S ≤ M := le_sup_left
    have hvM : v₁ ∈ M := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have hMq : ∀ g, ∀ x ∈ M, ω g x - x ∈ S := fun g x hx => by
      obtain ⟨s, hs, c, rfl⟩ := hM hx
      rw [map_add, map_smul, show ω g s + c • ω g v₁ - (s + c • v₁) = (ω g s - s) + c • (ω g v₁ - v₁) by module]
      exact S.add_mem (S.sub_mem (hS g s hs) hs) (S.smul_mem _ (h5 g))
    have hMs : ∀ g, ∀ x ∈ M, ω g x ∈ M := fun g x hx => by have := M.add_mem (hSM (hMq g x hx)) hx; rwa [sub_add_cancel] at this
    rcases exists_fixed_or_link_poly h2 (ω := res ω M hMs) (PolyLE.res hMs hx) (PolyLE.res hMs hy) (W := S.comap M.subtype) (fun g v hv => hS g _ hv) (fun g v => hMq g v.1 v.2)
      (fun N hN hNs => by
        have hNS : N.map M.subtype ≤ S := by rintro _ ⟨x, hx, rfl⟩; exact hN hx
        have hinj : ∀ x : M, x.1 ∈ N.map M.subtype → x ∈ N := by
          rintro x ⟨y, hy, hxy⟩; rwa [← Subtype.ext hxy]
        rcases hsimple _ hNS (by rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, hNs g x hx, rfl⟩) with h | h
        · left
          refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot k).2 (Subtype.ext ?_)
          have : x.1 ∈ N.map M.subtype := ⟨x, hx, rfl⟩
          rw [h] at this; exact (Submodule.mem_bot k).1 this
        · right
          refine le_antisymm hN fun x hx => hinj x ?_
          rw [h]; exact hx) ⟨v₁, hvM⟩ with ⟨v, h6, h7⟩ | ⟨i, b, h6, h7, h8, h9, h10⟩
    · refine Or.inl ⟨v.1, ?_, fun g => congrArg Subtype.val (h7 g)⟩
      have h8 : v.1 - v₁ ∈ W := hSW h6
      have := W.add_mem h8 h3
      rwa [sub_add_sub_cancel] at this
    · refine Or.inr ⟨i, ⊥, S, fun j => (b j).1, bot_le, hSW, fun g v hv => ?_, hS, ?_, ?_, fun t j => congrArg Subtype.val (h8 t j), fun t j => congrArg Subtype.val (h9 t j),
        fun s j hj => ?_⟩
      · rw [(Submodule.mem_bot k).1 hv, map_zero]; exact Submodule.zero_mem _
      · exact (h6.map' M.subtype M.ker_subtype).map' _ (Submodule.ker_mkQ _)
      · rw [bot_sup_eq, show (Set.range fun j => (b j).1) = M.subtype '' Set.range b from (Set.range_comp _ _), Submodule.span_image, h7, Submodule.map_comap_subtype]
        exact inf_eq_right.2 hSM
      · rw [show ω (upper s) (b (.inl j)).1 = (b (.inl j)).1 from congrArg Subtype.val (h10 s j hj), sub_self]; exact Submodule.zero_mem _
  · -- lift the section
    right
    have : Infinite k := IsAlgClosed.instInfinite
    obtain ⟨-, -, -, -, -, -, -, P, hP⟩ := exists_triple h2 hx hy
    have hl : ∀ j, ∃ y, S.mkQ y = b j ∧ ∀ t : kˣ, ω (tor t) y = ((t ^ (Sum.elim (fun j : Fin (p - 1) => 2 * ((j : ℤ) + 1) * p ^ i) (fun j => -(2 * ((j : ℤ) + 1) * p ^ i)) j : ℤ) : kˣ) : k) • y :=
      fun j => by
        obtain ⟨y₀, hy₀⟩ := S.mkQ_surjective (b j)
        obtain ⟨y, h12, h13⟩ := exists_weight_lift hP (fun t => hS _) (Sum.elim (fun j : Fin (p - 1) => 2 * ((j : ℤ) + 1) * p ^ i) (fun j => -(2 * ((j : ℤ) + 1) * p ^ i)) j) (v₀ := y₀)
          (fun t => by
            refine (Submodule.Quotient.eq S).1 ?_
            change S.mkQ (ω (tor t) y₀) = S.mkQ (_ • y₀)
            rw [← hω', map_smul, hy₀]
            rcases j with j | j
            exacts [h9 t j, h10 t j])
        exact ⟨y, ((Submodule.Quotient.eq S).2 h12).trans hy₀, h13⟩
    choose c hc hc' using hl
    refine ⟨i, N.comap S.mkQ, N'.comap S.mkQ, c, Submodule.comap_mono h3, fun x hx => (hmem x).1 (h4 hx), fun g v hv => h5 g _ hv, fun g v hv => h6 g _ hv, ?_, ?_,
      fun t j => hc' _ t, fun t j => hc' _ t, fun s j hj => ?_⟩
    · refine Fintype.linearIndependent_iff.2 fun a ha => ?_
      refine Fintype.linearIndependent_iff.1 h7 a ?_
      simp only [Function.comp_apply, ← map_smul, ← map_sum] at ha ⊢
      have h12 : ∑ x, a x • c x ∈ N.comap S.mkQ := (Submodule.Quotient.mk_eq_zero _).1 ha
      change S.mkQ _ ∈ N at h12
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      simpa only [map_sum, map_smul, hc] using h12
    · have h12 : Submodule.span k (Set.range b) = (Submodule.span k (Set.range c)).map S.mkQ := by
        rw [Submodule.map_span, ← Set.range_comp]; congr 2; exact (funext hc).symm
      have h13 : S ≤ N.comap S.mkQ := fun x hx => by
        have : S.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero S).2 hx
        change S.mkQ x ∈ N; rw [this]; exact N.zero_mem
      refine le_antisymm (sup_le (Submodule.comap_mono h3) ?_) fun x hx => ?_
      · rw [← Submodule.map_le_iff_le_comap, ← h12, ← h8]; exact le_sup_right
      · have h14 : S.mkQ x ∈ N' := hx
        rw [← h8, h12] at h14
        obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, h15⟩ := Submodule.mem_sup.1 h14
        refine Submodule.mem_sup.2 ⟨x - z, ?_, z, hz, sub_add_cancel _ _⟩
        change S.mkQ (x - z) ∈ N
        rw [map_sub, ← h15, add_sub_cancel_right]; exact hy
    · change S.mkQ (_ - _) ∈ N
      rw [map_sub, ← hω', hc]; exact h11 s j hj

open AlgebraicGeometry AlgebraicGeometry.GroupScheme

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {R : Representation k (WithConv (SLHopf k (Fin 2) →ₐ[k] k)) V}

variable (R) in
/-- A representation of the group of points as a representation of the group of matrices. -/
noncomputable def mat : SpecialLinearGroup (Fin 2) k →* Module.End k V := R.comp (SLHopf.pointsEquiv k k (Fin 2)).symm.toMonoidHom

omit [IsAlgClosed k] [FiniteDimensional k V] in
theorem mat_apply (g : SpecialLinearGroup (Fin 2) k) : mat R g = R (SLHopf.pt g) := rfl

omit [IsAlgClosed k] [FiniteDimensional k V] in
theorem apply_eq_mat (g : WithConv (SLHopf k (Fin 2) →ₐ[k] k)) : R g = mat R (SLHopf.pointsEquiv k k (Fin 2) g) := (congrArg R (MulEquiv.symm_apply_apply _ g)).symm

/-- Rational representations are polynomial on the root subgroups. -/
theorem exists_polyLE_mat (hR : IsRational R) : ∃ D, PolyLE D (fun t => mat R (upper t)) ∧ PolyLE D fun t => mat R (lower t) := by
  obtain ⟨σ, hσ⟩ := exists_glHopf hR (Module.finBasis k V)
  let e := (Module.finBasis k V).equivFun
  have hr : ∀ g v, mat R g v = e.symm ((stdComodule σ).slRep g (e v)) := fun g v => by
    rw [LinearEquiv.eq_symm_apply]; exact hσ _ v
  obtain ⟨D₁, h1⟩ := exists_polyLE (P := fun t => mat R (upper t)) fun f v => by
    obtain ⟨q, hq, -⟩ := exists_poly_upper (stdComodule σ) (f ∘ₗ e.symm.toLinearMap) (e v)
    exact ⟨q, fun t => by rw [← hq, hr]; rfl⟩
  obtain ⟨D₂, h2⟩ := exists_polyLE (P := fun t => mat R (lower t)) fun f v => by
    obtain ⟨q, hq, -⟩ := exists_poly_lower (stdComodule σ) (f ∘ₗ e.symm.toLinearMap) (e v)
    exact ⟨q, fun t => by rw [← hq, hr]; rfl⟩
  exact ⟨max D₁ D₂, h1.mono (le_max_left _ _), h2.mono (le_max_right _ _)⟩

/-- **First cohomology of modules for `SL₂`** in odd characteristic. Let `W` be a submodule of the rational module `V`, with trivial action on `V / W`. Then every coset of `W`
contains a fixed vector, or some composition factor of `W` is a Frobenius twist `(L(p - 2) ⊗ L(1)^[1])^[i]`. -/
theorem exists_fixed_or_section (h2 : Odd p) (hR : IsRational R) {W : Submodule k V} (hW : ∀ g, ∀ v ∈ W, R g v ∈ W) (hq : ∀ g v, R g v - v ∈ W) (v₀ : V) :
    (∃ v, v - v₀ ∈ W ∧ ∀ g, R g v = v) ∨ ∃ i, HasLink p i (mat R) W := by
  obtain ⟨D, hx, hy⟩ := exists_polyLE_mat hR
  rcases exists_fixed_or_section_poly h2 _ hx hy rfl (W := W) (fun g => hW _) (fun g => hq _) v₀ with ⟨v, h3, h4⟩ | h
  · exact Or.inl ⟨v, h3, fun g => by rw [apply_eq_mat]; exact h4 _⟩
  · exact Or.inr h

end Section

end SL2Ext

/-! ### Transport of composition factors -/

section Transport
open Matrix SL2Ext
variable {k : Type u} [Field k] {p i : ℕ} {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  {ω₁ : SpecialLinearGroup (Fin 2) k →* Module.End k V₁} {ω₂ : SpecialLinearGroup (Fin 2) k →* Module.End k V₂}

/-- Transport of a composition factor along a homomorphism which is injective on `W₁`. -/
theorem _root_.SL2Ext.HasLink.map {W₁ : Submodule k V₁} {W₂ : Submodule k V₂} (h : HasLink p i ω₁ W₁) (e : V₁ →ₗ[k] V₂) (he : ∀ v ∈ W₁, e v = 0 → v = 0)
    (h2 : ∀ v ∈ W₁, e v ∈ W₂) (hc : ∀ g, ∀ v ∈ W₁, e (ω₁ g v) = ω₂ g (e v)) : HasLink p i ω₂ W₂ := by
  obtain ⟨S, S', b, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have hb : ∀ j, b j ∈ W₁ := fun j => h4 (h8 ▸ Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
  refine ⟨S.map e, S'.map e, e ∘ b, Submodule.map_mono h3, ?_, ?_, ?_, ?_, ?_, fun t j => ?_, fun t j => ?_, fun s j hj => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; exact h2 v (h4 hv)
  · rintro g _ ⟨v, hv, rfl⟩; exact ⟨_, h5 g v hv, hc g v (h4 (h3 hv))⟩
  · rintro g _ ⟨v, hv, rfl⟩; exact ⟨_, h6 g v hv, hc g v (h4 hv)⟩
  · refine Fintype.linearIndependent_iff.2 fun a ha => Fintype.linearIndependent_iff.1 h7 a ?_
    simp only [Function.comp_apply, ← map_smul, ← map_sum] at ha ⊢
    obtain ⟨s, hs, hs'⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have h12 : s = ∑ x, a x • b x := sub_eq_zero.1 (he _ (W₁.sub_mem (h4 (h3 hs)) (Submodule.sum_mem _ fun x _ => W₁.smul_mem _ (hb x))) (by rw [map_sub, hs', sub_self]))
    rw [← h12]; exact hs
  · rw [Set.range_comp, ← Submodule.map_span, ← Submodule.map_sup, h8]
  · rw [Function.comp_apply, ← hc _ _ (hb _), h9, map_smul]
  · rw [Function.comp_apply, ← hc _ _ (hb _), h10, map_smul]
  · rw [Function.comp_apply, ← hc _ _ (hb _), ← map_sub]; exact ⟨_, h11 s j hj, rfl⟩

end Transport

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### The cocharacter of a homomorphism from `SL₂` -/

namespace DiagonalCocharacter

open CategoryTheory AlgebraicGeometry TensorProduct SL2Restricted SL2Poly Matrix
open SL2Hom (ptHom)

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- **The diagonal torus of `SL₂` acts through a cocharacter.** -/
theorem exists_cochar (τ : A →ₐc[k] SLHopf k (Fin 2)) : ∃ γ : Cocharacter k (Spec[k] A), ∀ t, ptHom τ (SL2Ext.tor t) = cocharEval (k := k) γ t := by
  obtain ⟨γ, hγ⟩ := exists_cocharacter ((SL2.diagComorph k).comp τ)
  refine ⟨γ, fun t => ?_⟩
  rw [hγ]
  have h2 : (GmHopf.evalUnit k t).comp (SL2.diagComorph k : SLHopf k (Fin 2) →ₐ[k] GmHopf k) = (SLHopf.pt (k := k) (SL2Ext.tor t)).ofConv := by
    refine SLHopf.algHom_ext fun i j => ?_
    rw [SLHopf.pt_glX]
    change GmHopf.evalUnit k t (SL2.diagComorph k (SL2.coord k i j)) = _
    rw [SL2.diagComorph_coord]
    fin_cases i <;> fin_cases j <;> simp [SL2Ext.tor, GmHopf.evalUnit_T]
  refine WithConv.ofConv_injective (AlgHom.ext fun a => ?_)
  exact (AlgHom.congr_fun h2 (τ a)).symm

end DiagonalCocharacter
end GroupScheme
end AlgebraicGeometry
