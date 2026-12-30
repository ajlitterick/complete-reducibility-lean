import Papers.OnRelativeCompleteReducibility.Examples.Diagonal.FourRows

/-! # The projected tori in Example 4.9 -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL».FourRows

open FlagParabolics

variable (k : Type u) [Field k]

lemma plane_stab : flagStab {levelGE k plane 1} = dynamicParabolic k _ (cocharOfWeights k plane) := by
  have hp := level_proper (k := k) (w := plane) (i := 0) (j := 1) (m := 1)
    (by decide) (by decide)
  have he := steps_binary (v := plane) (a := -1) (b := 1) (by decide) (by decide) hp.1 hp.2
  rw [← he, flagStab_steps_weights]

lemma line_stab : flagStab {levelGE k line 1} = dynamicParabolic k _ (cocharOfWeights k line) := by
  have hp := level_proper (k := k) (w := line) (i := 1) (j := 0) (m := 1)
    (by decide) (by decide)
  have he := steps_binary (v := line) (a := 0) (b := 1) (by decide) (by decide) hp.1 hp.2
  rw [← he, flagStab_steps_weights]

lemma plane_irred {w : Fin 4 → Fin 2 → ℤ} {a b : Fin 4} (ha : w a = 0) (hb : w b = 0)
    (h : ∀ i, plane i = plane a ∨ plane i = plane b) :
    IsRelativelyGIrreducible k _ (rowTorus k w) (flagStab {levelGE k plane 1}) := by
  rw [plane_stab]
  apply irred_of_coarsenings (rowTorus_le k w)
  intro v hv hle i j
  have he (x y) (hxy : plane x = plane y) : v x = v y :=
    le_antisymm (hle _ _ hxy.le) (hle _ _ hxy.ge)
  have hz (x) : v x = 0 := (h x).elim
    (fun hx => (he x a hx).trans (rowTorus_zero hv ha))
    (fun hx => (he x b hx).trans (rowTorus_zero hv hb))
  rw [hz i, hz j]

/-- The stabiliser of the second and fourth coordinate plane fails
the joint test while passing both projected tests. -/
theorem example_4_9_plane :
    let H := flagStab {levelGE k plane 1}
    ¬ IsRelativelyGCompletelyReducible k _ (rowTorus k paired) H ∧
    IsRelativelyGIrreducible k _ (rowTorus k left) H ∧
    IsRelativelyGIrreducible k _ (rowTorus k right) H := by
  refine ⟨?_, plane_irred k (a := 2) (b := 3) (by decide) (by decide) (by decide),
    plane_irred k (a := 0) (b := 1) (by decide) (by decide) (by decide)⟩
  rw [plane_stab]
  exact not_relativeCR_parabolic_of_weights (rowTorus_le k paired) (paired_plane k)
    (i := 0) (j := 1) (by decide)

/-- Conversely the first coordinate line gives failure for the first
projection despite relative irreducibility for the joint torus. -/
theorem example_4_9_line :
    let H := flagStab {levelGE k line 1}
    IsRelativelyGIrreducible k _ (rowTorus k paired) H ∧
    ¬ IsRelativelyGCompletelyReducible k _ (rowTorus k left) H := by
  dsimp only
  rw [line_stab]
  refine ⟨irred_of_coarsenings (rowTorus_le k paired) line ?_,
    not_relativeCR_parabolic_of_weights (rowTorus_le k left) (left_line k)
      (i := 1) (j := 0) (by decide)⟩
  intro v hv hle i j
  have hb := rowTorus_balance hv (i := 0) (j := 3) (p := 1) (q := 2) (by decide)
  have he (a : Fin 4) (ha : a ≠ 0) : v a = v 1 := by
    have he' : line a = line 1 := by fin_cases a <;> first | rfl | contradiction
    exact le_antisymm (hle _ _ he'.le) (hle _ _ he'.ge)
  have ha := he 2 (by decide)
  have hc := he 3 (by decide)
  have hall (a : Fin 4) : v a = v 1 := by
    by_cases hz : a = 0
    · subst a; omega
    · exact he a hz
  rw [hall i, hall j]

end AlgebraicGeometry.GroupScheme.«GL».FourRows
