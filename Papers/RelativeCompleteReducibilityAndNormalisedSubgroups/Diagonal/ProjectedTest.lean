import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Projection

/-! # Invariant opposite summands after Levi projection -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

variable {D : ClassicalForm k W} {ρ : Representation k Γ W}

namespace Frame

variable {hd : D.B.Nondegenerate} (F : Frame hd)

lemma null_vertical (h₂ : (2 : k) = 0) : F.form.Null (vertical k W W) := by
  constructor
  · rintro x hx y hy
    change F.form.B y x = 0
    simp [F.form_B h₂, mem_vertical.mp hx, mem_vertical.mp hy]
  · intro x hx
    rcases F.form_Q h₂ with h|h
    · exact h _
    · rw [h, mem_vertical.mp hx, map_zero, LinearMap.zero_apply]

lemma null_line (h₂ : (2 : k) = 0) (a : k) : F.form.Null (slope W a) := by
  constructor
  · intro x hx y hy
    change F.form.B y x = 0
    simp [F.form_B h₂, mem_slope.mp hx, mem_slope.mp hy, twice_zero h₂]
  · intro x hx
    rcases F.form_Q h₂ with h|h
    · exact h _
    · simp [h, mem_slope.mp hx, (alt_of_two D h₂).self_eq_zero]

lemma orthogonal_vertical (h₂ : (2 : k) = 0) :
    F.form.B.orthogonal (vertical k W W) = vertical k W W := by
  refine le_antisymm ?_ (F.null_vertical h₂).1
  intro z hz
  apply hd.2
  intro y
  simpa [F.form_B h₂] using BilinForm.mem_orthogonal_iff.mp hz (0,y) rfl

lemma orthogonal_line (h₂ : (2 : k) = 0) (a : k) :
    F.form.B.orthogonal (slope W a) = slope W a := by
  refine le_antisymm ?_ (F.null_line h₂ a).1
  intro z hz
  apply mem_slope.mpr
  have h : z.2 + a • z.1 = 0 := by
    apply hd.2
    intro y
    simpa [F.form_B h₂] using BilinForm.mem_orthogonal_iff.mp hz (y, a • y) rfl
  have hn : -(a • z.1) = a • z.1 := by
    simpa using congrArg (· • (a • z.1)) (neg_self h₂ 1)
  exact (eq_neg_of_add_eq_zero_left h).trans hn

/-- Now every invariant nonzero proper subspace is totally isotropic
and has an invariant totally isotropic complement. -/
theorem projected_test [IsAlgClosed k] [FiniteDimensional k W]
    (hr : NoSub ρ) (h₂ : (2 : k) = 0) :
    NullTest (orthSum hd hd (same D)) (F.projected ρ) := by
  have h : NullTest F.form (ρ.prod ρ) := by
    apply nullTest_of_nonzero
    intro U hu hU hne
    rcases vertical_or_slope hr hU hne (Null_ne_top hu hne) with rfl|⟨a,rfl⟩
    · exact ⟨_, F.null_line h₂ 0, stable_slope ρ _,
        by rw [F.orthogonal_vertical h₂]; exact slope_vertical _,
        by rw [F.orthogonal_line h₂]; exact (slope_vertical _).symm⟩
    · exact ⟨_, F.null_vertical h₂, stable_vertical ρ ρ,
        by rw [F.orthogonal_line h₂]; exact (slope_vertical _).symm,
        by rw [F.orthogonal_vertical h₂]; exact slope_vertical _⟩
  simpa only [form, pullback_inverse, projected] using (nullTest_transport (e := F.e)).mpr h

end Frame

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
