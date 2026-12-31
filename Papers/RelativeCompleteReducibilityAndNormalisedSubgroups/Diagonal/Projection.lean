import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Frame

/-! # The form and the Levi projection in the isotropic coordinates -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

variable {D : ClassicalForm k W} {ρ : Representation k Γ W}

lemma alt_of_two (D : ClassicalForm k W) (h₂ : (2 : k) = 0) : D.B.IsAlt := by
  rcases D.kind with h|h
  · exact h.1
  intro x
  rw [h, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul]
  exact twice_zero h₂ _

lemma symm_of_two (D : ClassicalForm k W) (h₂ : (2 : k) = 0) (x y : W) :
    D.B y x = D.B x y := by
  have h := (alt_of_two D h₂).self_eq_zero (x+y)
  rw [map_add D.B, LinearMap.add_apply, map_add, map_add, (alt_of_two D h₂).self_eq_zero,
    (alt_of_two D h₂).self_eq_zero, zero_add, add_zero] at h
  exact (eq_neg_of_add_eq_zero_right h).trans (neg_self h₂ _)

namespace Frame

variable {hd : D.B.Nondegenerate} (F : Frame hd)

/-- The form in coordinates adapted to the parabolic. -/
def form : ClassicalForm k (W × W) := pullback (orthSum hd hd (same D)) F.e

lemma left_right (h₂ : (2 : k) = 0) (x y : W) : F.form.B (x,0) (0,y) = D.B x y := by
  change pairB D D (F.e (x,0)) (F.e (0,y)) = _
  rw [F.first, pairB_apply]
  have h := congrArg (D.B x) (F.quotient (0,y))
  rw [map_sub, sub_eq_add_neg, neg_self h₂] at h
  exact h

lemma right_left (h₂ : (2 : k) = 0) (x y : W) : F.form.B (0,x) (y,0) = D.B x y := by
  rw [symm_of_two F.form h₂, F.left_right h₂, symm_of_two D h₂ y]

lemma form_B (h₂ : (2 : k) = 0) (z t : W × W) :
    F.form.B z t = D.B z.1 t.2 + D.B z.2 t.1 := by
  have he (z : W × W) : z = (z.1,0) + (0,z.2) := by simp
  have h₀ : F.form.B (z.1,0) (t.1,0) = 0 := by
    simp [form, F.first, twice_zero h₂]
  have h₁ : F.form.B (0,z.2) (0,t.2) = 0 := F.rightB _ _
  conv_lhs => rw [he z, he t]
  rw [map_add F.form.B, LinearMap.add_apply, map_add, map_add, h₀, h₁, zero_add, add_zero,
    F.left_right h₂, F.right_left h₂]

lemma form_Q (h₂ : (2 : k) = 0) :
    (∀ z, F.form.Q z = 0) ∨ ∀ z, F.form.Q z = D.B z.1 z.2 := by
  rcases F.form.kind with h|h
  · exact Or.inl fun z => by rw [h.2]; rfl
  right
  intro z
  have h₀ : F.form.Q (z.1,0) = 0 := by simp [form, F.first, twice_zero h₂]
  have h₁ : F.form.Q (0,z.2) = 0 := F.rightQ _
  have he := F.left_right h₂ z.1 z.2
  rw [h, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, h₀, h₁, sub_zero, sub_zero] at he
  simpa using he

/-- Image of the diagonal representation by taking its two diagonal
blocks in the splitting adapted to the isotropic diagonal. -/
def projected (ρ : Representation k Γ W) : Representation k Γ (W × W) :=
  transport F.e (ρ.prod ρ)

lemma projected_action (ρ : Representation k Γ W) (g : Γ) (z : W × W) :
    F.projected ρ g (F.e z) = F.e (ρ g z.1, ρ g z.2) := by simp [projected]

/-- On the invariant diagonal and on the quotient by it this is
precisely the original action. Both off-diagonal blocks are zero. -/
lemma diagonal_blocks (ρ : Representation k Γ W) (g : Γ) :
    (∀ x, (ρ.prod ρ) g (F.e (x,0)) = F.e (ρ g x,0)) ∧
    (∀ z, (F.e.symm ((ρ.prod ρ) g (F.e z))).2 = ρ g z.2) ∧
    ∀ z, F.e.symm (F.projected ρ g (F.e z)) = (ρ g z.1, ρ g z.2) := by
  refine ⟨fun x => by simp [F.first], fun z => ?_, fun z => by simp [F.projected_action]⟩
  rw [F.inverse_snd, prod_action]
  change ρ g (F.e z).1 - ρ g (F.e z).2 = _
  rw [← map_sub, F.quotient]

lemma projected_preserves (h₂ : (2 : k) = 0) (hρ : ∀ g, Preserves D (ρ g)) (g : Γ) :
    Preserves (orthSum hd hd (same D)) (F.projected ρ g) := by
  have h := hρ g
  constructor
  · intro x y
    obtain ⟨z,rfl⟩ := F.e.surjective x
    obtain ⟨t,rfl⟩ := F.e.surjective y
    rw [F.projected_action, F.projected_action]
    change F.form.B (_,_) (_,_) = F.form.B z t
    simp [F.form_B h₂, h.1]
  · intro x
    obtain ⟨z,rfl⟩ := F.e.surjective x
    rw [F.projected_action]
    change F.form.Q (_,_) = F.form.Q z
    rcases F.form_Q h₂ with hq|hq <;> simp [hq, h.1]

end Frame

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
