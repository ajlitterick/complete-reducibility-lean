import Papers.OnRelativeCompleteReducibility.G2.Flags.Stabilizer
import Mathlib.Tactic.FieldSimp

/-! # The diagonal points of the split form stabiliser -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]

noncomputable def scale (d : Fin 7 → kˣ) : Transform k :=
  act (ofMatrix k (Matrix.GeneralLinearGroup.diagonal d))

lemma scale_apply (d : Fin 7 → kˣ) (x : V k) (i : Fin 7) :
    scale d x i = (d i : k) * x i := by
  rw [scale, act_matrix]
  exact Matrix.mulVec_diagonal (fun j => (d j : k)) x i

lemma scale_axis (d : Fin 7 → kˣ) (i : Fin 7) :
    scale d (axis k i) = (d i : k) • axis k i := by
  ext j
  by_cases h : j = i <;> simp [scale_apply, h]

lemma scale_volume (d : Fin 7 → kˣ) (x y z : V k) (i j l : Fin 7) :
    volume i j l (scale d x) (scale d y) (scale d z) =
      (d i * d j * d l : kˣ) * volume i j l x y z := by
  simp only [volume, scale_apply, Units.val_mul]
  ring

/-- Five integral character relations. -/
def DiagonalRelations (d : Fin 7 → kˣ) : Prop :=
  d 0 * d 6 = 1 ∧ d 5 * d 1 = 1 ∧ d 4 * d 2 = 1 ∧ d 3 = 1 ∧ d 0 * d 5 * d 4 = 1

theorem relations_of_preserves {d : Fin 7 → kˣ} (h : Preserves (scale d)) : DiagonalRelations d := by
  have h06 : d 0 * d 6 = 1 := Units.ext (by
    simpa [B, scale_apply] using h.pair (axis k 0) (axis k 6))
  have h51 : d 5 * d 1 = 1 := Units.ext (by
    simpa [B, scale_apply] using h.pair (axis k 5) (axis k 1))
  have h42 : d 4 * d 2 = 1 := Units.ext (by
    simpa [B, scale_apply] using h.pair (axis k 4) (axis k 2))
  have h306 : d 3 * d 0 * d 6 = 1 := Units.ext (by
    have ht := h.tri (axis k 3) (axis k 0) (axis k 6)
    simp only [f, scale_volume] at ht
    simpa [volume] using ht)
  have h054 : d 0 * d 5 * d 4 = 1 := Units.ext (by
    have ht := h.tri (axis k 0) (axis k 5) (axis k 4)
    simp only [f, scale_volume] at ht
    simpa [volume] using ht)
  rw [mul_assoc, h06, mul_one] at h306
  exact ⟨h06,h51,h42,h306,h054⟩

def torus (s t : kˣ) : Fin 7 → kˣ := ![s,t,s/t,1,t/s,t⁻¹,s⁻¹]

lemma DiagonalRelations.eq_torus {d : Fin 7 → kˣ} (h : DiagonalRelations d) :
    d = torus (d 0) (d 1) := by
  obtain ⟨a,b,c,e,f⟩ := h
  have h6 : d 6 = (d 0)⁻¹ := eq_inv_of_mul_eq_one_right a
  have h5 : d 5 = (d 1)⁻¹ := eq_inv_of_mul_eq_one_left b
  have h4 : d 4 = d 1 / d 0 := by
    rw [h5, ← div_eq_mul_inv] at f
    exact (eq_inv_of_mul_eq_one_right f).trans (inv_div _ _)
  have h2 : d 2 = d 0 / d 1 := by
    rw [h4] at c
    exact (eq_inv_of_mul_eq_one_right c).trans (inv_div _ _)
  funext i
  fin_cases i <;> simp [torus, e,h2,h4,h5,h6]

theorem preserves_torus (s t : kˣ) : Preserves (scale (torus s t)) := by
  constructor
  · intro x
    simp [q, scale_apply, torus, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
    field_simp
  · intro x y z
    have he (a b c : Fin 7) (h : torus s t a * torus s t b * torus s t c = 1) :
        volume a b c (scale (torus s t) x) (scale (torus s t) y) (scale (torus s t) z) =
          volume a b c x y z := by rw [scale_volume, h, Units.val_one, one_mul]
    rw [f, he 3 0 6 (by simp [torus]), he 3 5 1 (by simp [torus]), he 3 4 2 (by simp [torus]),
      he 0 5 4 (by simp [torus, div_eq_mul_inv]), he 6 1 2 (by
        change s⁻¹ * t * (s / t) = 1
        rw [div_eq_mul_inv, mul_mul_mul_comm, inv_mul_cancel, mul_inv_cancel, one_mul])]
    rfl

theorem preserves_scale_iff (d : Fin 7 → kˣ) :
    Preserves (scale d) ↔ ∃ s t : kˣ, d = torus s t := by
  exact ⟨fun h => ⟨_,_,(relations_of_preserves h).eq_torus⟩,
    fun ⟨_,_,h⟩ => h.symm ▸ preserves_torus _ _⟩

end SplitG2
