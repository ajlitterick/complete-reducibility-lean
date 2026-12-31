import AlgGroups.Foundations.NormalForms
import AlgGroups.Structure.Classical.Isometries
import ReductiveReps.Weights.LinearCoordinates

/-! # Example 3.10, the orthogonal line and the obstruction to doubling odd dimensions -/

open AlgebraicGeometry
universe u v

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Boundary

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]

/-- The regular quadratic line, including in characteristic two. -/
def orthogonalLine (k : Type u) [Field k] : ClassicalForm k k where
  B := (QuadraticMap.linMulLin (LinearMap.id : k →ₗ[k] k) LinearMap.id).polarBilin
  Q := QuadraticMap.linMulLin LinearMap.id LinearMap.id
  kind := .inr rfl
  regular := fun _ hx _ => mul_self_eq_zero.mp hx

/-- In dimension one SO acts trivially, in every characteristic. -/
theorem special_orthogonal_line [IsAlgClosed k] {d : ℕ} (b : k ≃ₗ[k] (Fin d → k)) :
    classical (orthogonalLine k) b = ⊥ := by
  apply component_of_finite
  refine ((Set.finite_singleton (LinearEquiv.neg k (M := k))).insert 1).subset ?_
  intro f hf
  have h : f 1 ^ 2 = 1 ^ 2 := by
    rw [sq,sq]
    exact hf.2 1
  have he (x : k) : f x = x * f 1 := by
    simpa only [smul_eq_mul,mul_one] using f.map_smul x (1:k)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact Or.inl (LinearEquiv.ext fun x => by rw [he,h,mul_one]; rfl)
  · exact Or.inr (show f = LinearEquiv.neg k from
      LinearEquiv.ext fun x => by rw [he,h,mul_neg_one]; rfl)

/-- An odd-dimensional regular quadratic form in characteristic two has a
nonsingular radical vector r. The singular vector (r,r) in the polar radical
of the double prevents the proposed sum from being a classical form. -/
theorem odd_double_singular [FiniteDimensional k W] (D : ClassicalForm k W)
    (hq : D.B = D.Q.polarBilin) (ho : Odd (Module.finrank k W)) (h₂ : (2:k) = 0) :
    (∃ r : W, r ≠ 0 ∧ D.Q r ≠ 0 ∧ (∀ y, D.B r y = 0) ∧
      pairQ D D (r,r) = 0 ∧ ∀ y, pairB D D (r,r) y = 0) ∧
    ¬ ∃ E : ClassicalForm k (W × W), E.Q = pairQ D D ∧ E.B = pairB D D := by
  have ha : D.B.IsAlt := by
    intro x
    rw [hq, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul,
      ← two_mul,h₂,zero_mul]
  have hr : ∃ r : W, r ≠ 0 ∧ ∀ y, D.B r y = 0 := by
    by_contra h
    have hn (x : W) (hx : ∀ y, D.B x y = 0) : x = 0 := by
      by_contra he
      exact h ⟨x,he,hx⟩
    obtain ⟨m,hm,_⟩ := ClassicalForms.exists_linearEquiv_ωStd ha hn
    obtain ⟨n,hn⟩ := ho
    omega
  obtain ⟨r,hr,hb⟩ := hr
  have hq' : pairQ D D (r,r) = 0 := by rw [pairQ_apply, ← two_mul,h₂,zero_mul]
  have hb' (y) : pairB D D (r,r) y = 0 := by rw [pairB_apply,hb,hb,zero_add]
  refine ⟨⟨r,hr,fun hz => hr (D.regular _ hz hb),hb,hq',hb'⟩,?_⟩
  rintro ⟨E,he,hf⟩
  rw [← he] at hq'
  rw [← hf] at hb'
  exact hr (congrArg Prod.fst (E.regular _ hq' hb'))

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Boundary
