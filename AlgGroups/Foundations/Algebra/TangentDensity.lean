import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div

/-! # Density from polynomial curves with all prescribed tangents

At a fixed point, the lowest nonzero homogeneous term of a vanishing
polynomial would vanish on all tangent directions.  We keep this
argument independent of the characteristic by working coefficientwise.
-/

open Polynomial
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

variable {k : Type u} [Field k] [Infinite k] {κ : Type*}
local notation "P" => MvPolynomial κ k

omit [Infinite k] in
private theorem eval_path (v : κ → k[X]) (p : P) (s : k) :
    (MvPolynomial.aeval v p).eval s = MvPolynomial.aeval (fun i => (v i).eval s) p := by
  have he : (aeval s).comp (MvPolynomial.aeval v : P →ₐ[k] k[X]) =
      MvPolynomial.aeval (fun i => (v i).eval s) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl
  exact AlgHom.congr_fun he p

private theorem all_coeff_zero (q : Polynomial P)
    (h : ∀ x : κ → k, ∃ v : κ → k[X], (∀ i, (v i).coeff 0 = x i) ∧
      aevalTower (MvPolynomial.aeval v) X q = 0) : ∀ n : ℕ, q.coeff n = 0 := by
  have hz (r : Polynomial P) (hr : ∀ x : κ → k, ∃ v : κ → k[X], (∀ i, (v i).coeff 0 = x i) ∧
      aevalTower (MvPolynomial.aeval v) X r = 0) : r.coeff 0 = 0 := by
    apply MvPolynomial.funext
    intro x
    obtain ⟨v,hv,he⟩ := hr x
    have h' := congrArg (aevalTower (MvPolynomial.aeval v : P →ₐ[k] k[X]) X) (X_mul_divX_add r)
    rw [he,map_add,map_mul,aevalTower_X,aevalTower_C] at h'
    have ht := congrArg (eval 0) h'
    rw [eval_add,eval_mul,eval_X,zero_mul,zero_add,eval_path,eval_zero] at ht
    rw [map_zero (MvPolynomial.eval x)]
    simpa only [← coeff_zero_eq_eval_zero,hv,MvPolynomial.aeval_eq_eval] using ht
  intro n
  induction n generalizing q with
  | zero => exact hz q h
  | succ n ih =>
    rw [← coeff_divX]
    apply ih
    intro x
    obtain ⟨v,hv,he⟩ := h x
    have h' := congrArg (aevalTower (MvPolynomial.aeval v : P →ₐ[k] k[X]) X) (X_mul_divX_add q)
    rw [he,map_add,map_mul,aevalTower_X,aevalTower_C,hz q h,map_zero,add_zero] at h'
    exact ⟨v,hv,(mul_eq_zero.mp h').resolve_left X_ne_zero⟩

theorem eq_zero_of_curves (p : P) (d : κ → k)
    (h : ∀ x : κ → k, ∃ v : κ → k[X],
      (∀ i, (v i).coeff 0 = d i) ∧ (∀ i, (v i).coeff 1 = x i) ∧
      ∀ s : k, MvPolynomial.aeval (fun i => (v i).eval s) p = 0) :
    p = 0 := by
  let f : P →ₐ[k] Polynomial P :=
    MvPolynomial.aeval fun i => X * C (MvPolynomial.X i) + C (MvPolynomial.C (d i))
  have hz : f p = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    simp only [coeff_zero]
    apply all_coeff_zero
    intro x
    obtain ⟨v,hv,hx,hp⟩ := h x
    let w : κ → k[X] := fun i => (v i).divX
    refine ⟨w,fun i => by rw [show w i = (v i).divX from rfl,coeff_divX]; exact hx i,?_⟩
    have he : (aevalTower (MvPolynomial.aeval w) X).comp f = MvPolynomial.aeval v := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply,f,MvPolynomial.aeval_X,map_add,map_mul,aevalTower_X,
        aevalTower_C,MvPolynomial.aeval_C]
      rw [← hv]
      exact X_mul_divX_add _
    rw [← AlgHom.comp_apply,he]
    exact Polynomial.funext fun t => by rw [eval_path,hp,eval_zero]
  apply MvPolynomial.funext
  intro x
  let r : Polynomial P →ₐ[k] k := aevalTower (MvPolynomial.aeval fun i => x i - d i) 1
  have he : r.comp f = MvPolynomial.aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,f,MvPolynomial.aeval_X,map_add,map_mul,r,aevalTower_X,
      aevalTower_C,MvPolynomial.aeval_C,one_mul]
    exact sub_add_cancel _ _
  rw [map_zero]
  change MvPolynomial.aeval x p = 0
  rw [← he,AlgHom.comp_apply,hz,map_zero]

end AlgebraicGeometry.GroupScheme.StableTorus
