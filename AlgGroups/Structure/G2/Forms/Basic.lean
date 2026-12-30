import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-! # The split seven-dimensional forms

Coordinates are (a₀,b₁,b₂,d,a₂,a₁,b₀). This order agrees with
the torus in Appendix A, with a₀ a₁ a₂ of weights s, -t, t-s.
-/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R]

abbrev V (R : Type*) := Fin 7 → R
abbrev Space (R : Type*) [CommRing R] := Submodule R (V R)
abbrev Transform (R : Type*) [CommRing R] := V R ≃ₗ[R] V R

def q (x : V R) : R := x 3 ^ 2 + x 0 * x 6 + x 5 * x 1 + x 4 * x 2

def B (x y : V R) : R :=
  2 * x 3 * y 3 + x 0 * y 6 + x 6 * y 0 + x 5 * y 1 + x 1 * y 5 + x 4 * y 2 + x 2 * y 4

def volume (i j l : Fin 7) (x y z : V R) : R :=
  x i * (y j * z l - y l * z j) + x j * (y l * z i - y i * z l) +
    x l * (y i * z j - y j * z i)

/-- d ∧ Σ aᵢ ∧ bᵢ + det(a) − det(b). -/
def f (x y z : V R) : R :=
  volume 3 0 6 x y z + volume 3 5 1 x y z + volume 3 4 2 x y z +
    volume 0 5 4 x y z - volume 6 1 2 x y z

lemma polar (x y : V R) : B x y = q (x+y) - q x - q y := by
  simp only [B, q, Pi.add_apply]
  ring

lemma B_comm (x y : V R) : B x y = B y x := by
  rw [polar, polar y, add_comm, sub_right_comm]

lemma B_add (x y z : V R) : B x (y+z) = B x y + B x z := by
  simp only [B, Pi.add_apply]
  ring

lemma B_smul (x y : V R) (r : R) : B x (r • y) = r * B x y := by
  simp only [B, Pi.smul_apply, smul_eq_mul]
  ring

lemma q_smul (x : V R) (r : R) : q (r • x) = r ^ 2 * q x := by
  simp only [q, Pi.smul_apply, smul_eq_mul]
  ring

lemma f_cycle (x y z : V R) : f x y z = f y z x := by
  unfold f volume
  ring

lemma f_repeat (x z : V R) : f x x z = 0 := by
  unfold f volume
  ring

lemma f_add (x y z w : V R) : f x (y+z) w = f x y w + f x z w := by
  simp only [f, volume, Pi.add_apply]
  ring

lemma f_smul (x y z : V R) (r : R) : f x (r • y) z = r * f x y z := by
  simp only [f, volume, Pi.smul_apply, smul_eq_mul]
  ring

lemma f_swap (x y z : V R) : f y x z = -f x y z := by
  unfold f volume
  ring

/-- Annihilator for the polar form, also in characteristic two. -/
def perp (U : Space R) : Space R where
  carrier := {y | ∀ x ∈ U, B x y = 0}
  zero_mem' := by simp [B]
  add_mem' hx hy x h := by rw [B_add, hx x h, hy x h, add_zero]
  smul_mem' r _ hx x h := by rw [B_smul, hx x h, mul_zero]

/-- The common radical of the contractions by vectors of U. -/
def delta (U : Space R) : Space R where
  carrier := {y | ∀ x ∈ U, ∀ z, f x y z = 0}
  zero_mem' := by simp [f, volume]
  add_mem' hx hy x h z := by rw [f_add, hx x h z, hy x h z, add_zero]
  smul_mem' r _ hx x h z := by rw [f_smul, hx x h z, mul_zero]

structure Singular (U : Space R) : Prop where
  quad : ∀ x ∈ U, q x = 0
  tri : U ≤ delta U

lemma Singular.isotropic {U : Space R} (hu : Singular U) : U ≤ perp U := by
  intro y hy x hx
  rw [polar, hu.quad _ (U.add_mem hx hy), hu.quad _ hx, hu.quad _ hy, sub_zero, sub_zero]

/-- The concrete split form stabiliser. -/
structure Preserves (g : Transform R) : Prop where
  quad : ∀ x, q (g x) = q x
  tri : ∀ x y z, f (g x) (g y) (g z) = f x y z

lemma Preserves.pair {g : Transform R} (h : Preserves g) (x y : V R) :
    B (g x) (g y) = B x y := by
  rw [polar, ← map_add, h.quad, h.quad, h.quad, ← polar]

lemma Preserves.trans {g h : Transform R} (hg : Preserves g) (hh : Preserves h) :
    Preserves (g.trans h) :=
  ⟨fun x => (hh.quad _).trans (hg.quad x), fun x y z => (hh.tri _ _ _).trans (hg.tri x y z)⟩

lemma Preserves.symm {g : Transform R} (h : Preserves g) : Preserves g.symm := by
  constructor
  · intro x
    rw [← h.quad (g.symm x), g.apply_symm_apply]
  · intro x y z
    rw [← h.tri (g.symm x) (g.symm y) (g.symm z)]
    simp only [g.apply_symm_apply]

lemma preserves_refl : Preserves (LinearEquiv.refl R (V R)) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

end SplitG2
