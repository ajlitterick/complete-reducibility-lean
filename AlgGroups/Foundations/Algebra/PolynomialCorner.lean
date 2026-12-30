import AlgGroups.Foundations.AffineActions.PolynomialTrajectory
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Separate extension for functions of finite tensor rank -/

open Polynomial

universe u v

namespace AffineDynamics

variable {k : Type u} [Field k]

/-- The two evaluations against arbitrary linear forms commute.
This holds for finite sums of products of separate functions. -/
def Exchange (f : kˣ → kˣ → k) : Prop :=
  ∀ (p q : (kˣ → k) →ₗ[k] k),
    p (fun s => q (f s)) = q (fun t => p fun s => f s t)

lemma Exchange.product (a b : kˣ → k) : Exchange (fun s t => a s * b t) := by
  intro p q
  have ha (s : kˣ) : (fun t => a s * b t) = a s • b := rfl
  have hb (t : kˣ) : (fun s => a s * b t) = b t • a := funext fun s => mul_comm _ _
  simp only [ha,hb,map_smul,smul_eq_mul]
  rw [show (fun s => a s * q b) = q b • a from funext fun s => mul_comm _ _,
    show (fun t => b t * p a) = p a • b from funext fun t => mul_comm _ _,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

lemma Exchange.add {f g : kˣ → kˣ → k} (hf : Exchange f) (hg : Exchange g) :
    Exchange (fun s t => f s t + g s t) := by
  intro p q
  have hadd (p : (kˣ → k) →ₗ[k] k) (a b : kˣ → k) :
      p (fun s => a s + b s) = p a + p b := map_add p a b
  simp only [hadd,hf p q,hg p q]

/-- Two separately extending families admit a common corner value
when the evaluations commute. No degree bounds are needed. -/
theorem Exchange.corner [Infinite k] {f : kˣ → kˣ → k} (h : Exchange f) {a b : kˣ → k}
    (ha : ∀ s, Extends (f s) (a s))
    (hb : ∀ t, Extends (fun s => f s t) (b t)) :
    ∃ z, Extends a z ∧ Extends b z := by
  let e : k[X] →ₗ[k] kˣ → k := LinearMap.pi fun t : kˣ => (aeval t.val).toLinearMap
  have he : Function.Injective e :=
    fun _ _ h => Extends.poly_eq fun t => congrFun h t
  obtain ⟨r,hr⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  let l := fun x : k => (aeval x).toLinearMap.comp r
  have hl {g : kˣ → k} {z : k} (hg : Extends g z) :
      l 0 g = z ∧ ∀ t : kˣ, l t.val g = g t := by
    obtain ⟨p,hz,hp⟩ := hg
    have hp' : e p = g := funext hp
    have hrg : r g = p := by rw [← hp']; exact LinearMap.congr_fun hr p
    simp only [l,LinearMap.comp_apply,hrg,AlgHom.toLinearMap_apply]
    exact ⟨hz,hp⟩
  have ht (s : kˣ) : l 0 (f s) = a s := (hl (ha s)).1
  have hu (t : kˣ) : l 0 (fun s => f s t) = b t := (hl (hb t)).1
  refine ⟨l 0 a,⟨r a,rfl,?_⟩,r b,?_,?_⟩
  · intro s
    have hs (t : kˣ) : l s.val (fun z => f z t) = f s t := (hl (hb t)).2 s
    have hh := h (l s.val) (l 0)
    simp only [ht,hs] at hh
    exact hh
  · have hh := h (l 0) (l 0)
    simp only [ht,hu] at hh
    exact hh.symm
  · intro t
    have hs (s : kˣ) : l t.val (f s) = f s t := (hl (ha s)).2 t
    have hh := h (l 0) (l t.val)
    simp only [hs,hu] at hh
    exact hh.symm

end AffineDynamics
