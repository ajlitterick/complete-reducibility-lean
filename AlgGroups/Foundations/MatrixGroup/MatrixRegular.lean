import AlgGroups.Foundations.MatrixGroup.MatrixEquations
import Mathlib.Data.Matrix.Basis

/-! # Vector-valued regular functions with arbitrary coefficients -/

open Matrix AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open scoped TensorProduct

universe u v

namespace WeightedDescent

variable {n : Type} [Fintype n] [DecidableEq n]
    {F k : Type u} [Field F] [Field k] [Algebra F k]
    {R T : Type u} [CommRing R] [Algebra F R] [CommRing T] [Algebra F T]
    {w : n → ℤ}
    {I : Type v}
    {X : Type u} {M N : Type u} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] {e : X → GL n k}

/-- Regular functions with values in any vector space. The image
necessarily lies in a finite-dimensional subspace. -/
inductive CoeffRegular (e : X → GL n k) : (X → M) → Prop where
  | atom (a : GLHopf k n) (b : M) : CoeffRegular e (fun x => evaluation k (e x) a • b)
  | add {f g : X → M} (hf : CoeffRegular e f) (hg : CoeffRegular e g) :
      CoeffRegular e (f + g)

def Follows (e : X → GL n k) (S : Set X) (x : X) : Prop :=
  ∀ a, (∀ y ∈ S, evaluation k (e y) a = 0) → evaluation k (e x) a = 0

namespace CoeffRegular

variable {f g : X → M}

lemma const (b : M) : CoeffRegular e (fun _ => b) := by
  simpa only [map_one,one_smul] using atom (e := e) (1 : GLHopf k n) b

lemma sum {L : Type*} {s : Finset L} {a : L → X → M}
    (h : ∀ i ∈ s, CoeffRegular e (a i)) : CoeffRegular e (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma linear (hf : CoeffRegular e f) (p : M →ₗ[k] N) :
    CoeffRegular e (fun x => p (f x)) := by
  induction hf with
  | atom a b => simp only [map_smul]; exact atom (e := e) _ _
  | add _ _ ih jh => simp only [Pi.add_apply,map_add]; exact ih.add jh

theorem scalar_comp (hf : CoeffRegular e f) (p : M →ₗ[k] k) :
    ∃ a, ∀ x, evaluation k (e x) a = p (f x) := by
  induction hf with
  | atom a b =>
    exact ⟨a * algebraMap k _ (p b),fun x => by rw [map_mul,AlgHom.commutes,map_smul,smul_eq_mul]; rfl⟩
  | add _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨a+b,fun x => by rw [map_add,ha,hb,Pi.add_apply,map_add]⟩

theorem transfer (hf : CoeffRegular e f) {S : Set X} {x : X}
    (hx : Follows e S x) (h : ∀ y ∈ S, f y = 0) : f x = 0 := by
  let b := Module.Free.chooseBasis k M
  apply b.ext_elem
  intro i
  obtain ⟨a,ha⟩ := hf.scalar_comp (b.coord i)
  rw [← Module.Basis.coord_apply,← Module.Basis.coord_apply,← ha,map_zero]
  exact hx a fun y hy => by rw [ha,h _ hy,map_zero]

lemma value (e : X → GL n k) : CoeffRegular e (fun x => (e x).val) := by
  have h : (fun x => (e x).val) = ∑ i, ∑ j,
      fun x => evaluation k (e x) (glX k n i j) • Matrix.single i j (1 : k) := by
    funext x
    simp only [Finset.sum_apply,eval_entry,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [h]
  exact sum fun _ _ => sum fun _ _ => atom (e := e) _ _

section Algebra

variable [Algebra k T] {a b : X → T}

lemma mul_atom (ha : CoeffRegular e a) (p : GLHopf k n) (c : T) :
    CoeffRegular e (a * fun x => evaluation k (e x) p • c) := by
  induction ha with
  | atom q d =>
    have he : ((fun x => evaluation k (e x) q • d) * fun x => evaluation k (e x) p • c) =
        fun x => evaluation k (e x) (q*p) • (d*c) := by
      funext x
      rw [Pi.mul_apply,map_mul,smul_mul_assoc,mul_smul_comm,mul_smul]
    rw [he]
    exact atom (e := e) _ _
  | add _ _ ih jh => rw [add_mul]; exact ih.add jh

lemma mul (ha : CoeffRegular e a) (hb : CoeffRegular e b) : CoeffRegular e (a*b) := by
  induction hb with
  | atom p c => exact ha.mul_atom p c
  | add _ _ ih jh => rw [mul_add]; exact ih.add jh

end Algebra
end CoeffRegular

end WeightedDescent
