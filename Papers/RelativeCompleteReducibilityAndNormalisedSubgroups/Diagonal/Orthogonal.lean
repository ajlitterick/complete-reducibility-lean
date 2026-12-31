import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Centraliser

/-! # Isometries in the linear centraliser -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

variable {D : ClassicalForm k W} {E : ClassicalForm k X}
  {ρ : Representation k Γ W} {σ : Representation k Γ X}

lemma scalar_of_pair [Nontrivial W] (hd : D.B.Nondegenerate) {a b : k}
    (h : ∀ x y, a * D.B x y = b * D.B x y) : a = b := by
  obtain ⟨x,y,hxy⟩ := pair_nonzero hd
  exact mul_right_cancel₀ hxy (h x y)

lemma isometry_blocks_iff [Nontrivial W] (hd : D.B.Nondegenerate)
    {f : (W × W) ≃ₗ[k] (W × W)} {a b c d : k}
    (hf : ∀ z, f z = blocks a b c d z) :
    f ∈ isometries (orthSum hd hd (same D)) ↔
      a ^ 2 + c ^ 2 = 1 ∧ b ^ 2 + d ^ 2 = 1 ∧ a * b + c * d = 0 := by
  change Preserves (orthSum hd hd (same D)) f.toLinearMap ↔ _
  constructor
  · intro h
    refine ⟨scalar_of_pair hd ?_, scalar_of_pair hd ?_, scalar_of_pair hd ?_⟩
    · intro x y
      simpa [hf, blocks, add_mul, pow_two, mul_assoc] using h.1 (x,0) (y,0)
    · intro x y
      simpa [hf, blocks, add_mul, pow_two, mul_assoc] using h.1 (0,x) (0,y)
    · intro x y
      simpa [hf, blocks, add_mul, mul_assoc, mul_left_comm, mul_comm] using h.1 (x,0) (0,y)
  · rintro ⟨h₁, h₂, h₃⟩
    constructor
    · rintro ⟨x,y⟩ ⟨z,t⟩
      simp [hf, blocks, mul_add]
      linear_combination D.B x z * h₁ + D.B y t * h₂ + (D.B x t + D.B y z) * h₃
    · rintro ⟨x,y⟩
      rcases D.kind with ⟨_,h⟩|h
      · simp [h]
      have he (x y : W) : D.Q (x + y) = D.B x y + D.Q x + D.Q y := by
        rw [h, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
        ring
      simp [hf, blocks, he, QuadraticMap.map_smul]
      linear_combination D.Q x * h₁ + D.Q y * h₂ + D.B x y * h₃

lemma sign_blocks_of_distinct [Nontrivial W] [Nontrivial X] [FiniteDimensional k W]
    [FiniteDimensional k X] [IsAlgClosed k] (hd : D.B.Nondegenerate) (he : E.B.Nondegenerate)
    (h : SameKind D E) (hr : NoSub ρ) (hs : NoSub σ)
    (hne : ¬∃ e : W ≃ₗ[k] X, ∀ g x, e (ρ g x) = σ g (e x))
    {f : (W × X) ≃ₗ[k] (W × X)} (hf : f ∈ commutant (ρ.prod σ))
    (hg : f ∈ isometries (orthSum hd he h)) :
    ∃ a d : k, (a = 1 ∨ a = -1) ∧ (d = 1 ∨ d = -1) ∧ ∀ z, f z = (a • z.1, d • z.2) := by
  obtain ⟨a,d,hf⟩ := scalar_blocks_of_distinct hr hs hne hf
  have ha : a ^ 2 = 1 := by
    apply scalar_of_pair hd
    intro x y
    simpa [hf, pow_two, mul_assoc] using hg.1 (x,0) (y,0)
  have hd' : d ^ 2 = 1 := by
    apply scalar_of_pair he
    intro x y
    simpa [hf, pow_two, mul_assoc] using hg.1 (0,x) (0,y)
  exact ⟨a,d,sq_eq_one_iff.mp ha,sq_eq_one_iff.mp hd',hf⟩

/-- In the nonisomorphic case, the centraliser in the full isometry
group is finite. In particular so is its intersection with SO. -/
lemma finite_centraliser_distinct [Nontrivial W] [Nontrivial X] [FiniteDimensional k W]
    [FiniteDimensional k X] [IsAlgClosed k] (hd : D.B.Nondegenerate) (he : E.B.Nondegenerate)
    (h : SameKind D E) (hr : NoSub ρ) (hs : NoSub σ)
    (hne : ¬∃ e : W ≃ₗ[k] X, ∀ g x, e (ρ g x) = σ g (e x)) :
    (commutant (ρ.prod σ) ⊓ isometries (orthSum hd he h)).carrier.Finite := by
  let S : Set k := {1,-1}
  let G := commutant (ρ.prod σ) ⊓ isometries (orthSum hd he h)
  let F : G → (W × X) → (W × X) := fun g => g.1
  have hF : Function.Injective F := fun _ _ he => Subtype.ext
    (LinearEquiv.ext fun z => congrFun he z)
  apply Set.finite_coe_iff.mp
  let M : k × k → (W × X) → (W × X) := fun p z => (p.1 • z.1, p.2 • z.2)
  have hS : S.Finite := (Set.finite_singleton (-1 : k)).insert 1
  apply Finite.of_injective (fun g : G =>
    (⟨F g, show F g ∈ M '' (S ×ˢ S) from by
      obtain ⟨a,d,ha,hd',he'⟩ := sign_blocks_of_distinct hd he h hr hs hne g.2.1 g.2.2
      exact ⟨(a,d), ⟨ha,hd'⟩, (funext he').symm⟩⟩ : M '' (S ×ˢ S)))
  exact fun _ _ he => hF (congrArg Subtype.val he)

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
