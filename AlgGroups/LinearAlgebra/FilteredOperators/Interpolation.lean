import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import AlgGroups.LinearAlgebra.FilteredOperators.Basic

/-! # Polynomial families of operators and interpolation

A polynomial family of operators whose coefficient in degree n
raises the weight filtration by at least 2n. This property is preserved
by products, and bounds the degrees of individual weight components.
-/
open Polynomial
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]

inductive RaisingCurve (F : ℤ → Submodule k W) : (k → Module.End k W) → Prop where
  | term (P : Polynomial k) (f : Module.End k W) (hf : f ∈ raises F (2 * P.natDegree)) :
      RaisingCurve F fun t => P.eval t • f
  | add {a b} (ha : RaisingCurve F a) (hb : RaisingCurve F b) : RaisingCurve F fun t => a t + b t

namespace RaisingCurve
variable {F : ℤ → Submodule k W} {a b : k → Module.End k W}

theorem const {f : Module.End k W} (hf : f ∈ raises F 0) : RaisingCurve F (fun _ => f) := by
  simpa using term (1 : Polynomial k) f (by simpa using hf : f ∈ raises F (2 * (1 : Polynomial k).natDegree))

theorem one : RaisingCurve F (fun _ => 1) := const (raises_one _)

theorem zero : RaisingCurve F (fun _ => 0) := const (zero_mem _)

theorem sum {ι : Type*} (s : Finset ι) (g : ι → k → Module.End k W)
    (hg : ∀ i ∈ s, RaisingCurve F (g i)) : RaisingCurve F fun t => ∑ i ∈ s, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (F := F))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

theorem mul (hF : Antitone F) (ha : RaisingCurve F a) (hb : RaisingCurve F b) :
    RaisingCurve F fun t => a t * b t := by
  induction ha with
  | add _ _ hx hy => simp only [add_mul]; exact hx.add hy
  | term P f hf =>
    induction hb with
    | add _ _ hx hy => simp only [mul_add]; exact hx.add hy
    | term Q g hg =>
      have hd := natDegree_mul_le (p := P) (q := Q)
      have h : (2 : ℤ) * (P * Q).natDegree ≤ 2 * P.natDegree + 2 * Q.natDegree := by omega
      simpa only [eval_mul,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (P.eval _)] using
        term (P * Q) (f * g) (raises_mono hF h (raises_mul hf hg))

theorem prod (hF : Antitone F) {ι : Type*} (s : List ι) (g : ι → k → Module.End k W)
    (hg : ∀ i, RaisingCurve F (g i)) :
    RaisingCurve F fun t => (s.map fun i => g i t).prod := by
  induction s with
  | nil => simpa using (one (F := F))
  | cons i s ih => simp only [List.map_cons,List.prod_cons]; exact mul hF (hg i) ih

/-- If terms which raise by more than 2n are invisible to a linear
functional, its restriction to the family has degree at most n. -/
theorem scalar (ha : RaisingCurve F a) (ℓ : Module.Dual k (Module.End k W)) (n : ℕ)
    (hℓ : ∀ d : ℕ, n < d → ∀ f ∈ raises F (2 * d), ℓ f = 0) :
    ∃ P : Polynomial k, P.natDegree ≤ n ∧ ∀ t, P.eval t = ℓ (a t) := by
  induction ha with
  | term P f hf =>
    by_cases h : P.natDegree ≤ n
    · refine ⟨C (ℓ f) * P,(natDegree_C_mul_le _ _).trans h,fun t => ?_⟩
      rw [eval_mul,eval_C,map_smul,smul_eq_mul,mul_comm]
    · exact ⟨0,by simp,fun t => by simp [hℓ _ (lt_of_not_ge h) f hf]⟩
  | add _ _ hx hy =>
    obtain ⟨P,hP,hx⟩ := hx
    obtain ⟨Q,hQ,hy⟩ := hy
    exact ⟨P+Q,natDegree_add_le_of_degree_le hP hQ,fun t => by rw [eval_add,hx,hy,map_add]⟩

variable {p : ℕ} [CharP k p]

theorem eq_of_nat (hp : 0 < p)
    (hF : ∀ d : ℕ, p ≤ d → ∀ f ∈ raises F (2*d), f = 0)
    (ha : RaisingCurve F a) (hb : RaisingCurve F b)
    (h : ∀ s : ℕ, s < p → a s = b s) : a = b := by
  funext t
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff k]
  intro ℓ
  have hz : ∀ d : ℕ, p-1 < d → ∀ f ∈ raises F (2*d), ℓ f = 0 :=
    fun d hd f hf => by rw [hF d (by omega) f hf,map_zero]
  obtain ⟨P,hP,ha⟩ := ha.scalar ℓ (p-1) hz
  obtain ⟨Q,hQ,hb⟩ := hb.scalar ℓ (p-1) hz
  have hi : Set.InjOn (fun i : ℕ => (i : k)) (Finset.range p) := by
    simpa using CharP.natCast_injOn_Iio k p
  have he : P = Q := by
    refine eq_of_degrees_lt_of_eval_index_eq (Finset.range p) hi ?_ ?_ (fun s hs => ?_)
    · rw [Finset.card_range]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : P.natDegree < p))
    · rw [Finset.card_range]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : Q.natDegree < p))
    · rw [ha,hb,h _ (Finset.mem_range.mp hs)]
  rw [map_sub,← ha,← hb,he,sub_self]

end RaisingCurve
end AlgebraicGeometry.GroupScheme.LowHeight
