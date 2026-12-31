import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Components
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Reductive
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Unique

/-! # Example 3.10, complete reducibility and irreducibility -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
  {D : ClassicalForm k W} {E : ClassicalForm k X}
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
  {σ : Representation k (WithConv (A →ₐ[k] k)) X}

/-- The assumptions on the two simple nontrivial classical modules.
Nondegeneracy of the polar form matters for orthogonal sums. -/
structure SimpleAction (D : ClassicalForm k W) (ρ : Representation k (Pt A) W) : Prop where
  nd : D.B.Nondegenerate
  rational : IsRational ρ
  preserves : ∀ g, Preserves D (ρ g)
  simple : NoSub ρ
  moves : ∃ g x, ρ g x ≠ x

namespace SimpleAction

variable [Algebra.FiniteType k A] [IsDomain A]
  (s : SimpleAction D ρ) (e : (W × W) ≃ₗ[k] (Fin d → k))

abbrev sum := orthSum s.nd s.nd (same D)

lemma diagonal_le :
    (action (ρ.prod ρ)).range ≤ classical s.sum e :=
  prod_le e s.nd s.nd (same D) s.rational s.rational s.preserves s.preserves

lemma reductive : ClassicalReductive s.sum e :=
  sum_reductive e s.nd s.nd (same D) s.rational s.rational s.preserves s.preserves
    s.simple s.simple s.moves

/-- Part (3). The nonisomorphic case is irreducible in the ambient
classical group. -/
theorem distinct [Nontrivial W] [Nontrivial X] (t : SimpleAction E σ)
    (h : SameKind D E) (c : (W × X) ≃ₗ[k] (Fin d → k))
    (hne : ¬∃ a : W ≃ₗ[k] X, ∀ g x, a (ρ g x) = σ g (a x)) :
    IsGIrreducible k (classicalRing (orthSum s.nd t.nd h) c)
      (inside (orthSum s.nd t.nd h) c (action (ρ.prod σ)).range) :=
  irreducible_of_noNull _ c
    (prod_le c s.nd t.nd h s.rational t.rational s.preserves t.preserves)
    (noNull_distinct s.nd t.nd h s.simple t.simple hne)

variable [Nontrivial W] [FiniteDimensional k W]

/-- Part (1). Odd characteristic. -/
theorem odd_cr (h₂ : (2:k) ≠ 0) : ClassicalCR s.sum e (action (ρ.prod ρ)).range :=
  (classicalCR_iff_test _ _ (s.reductive e) _ (s.diagonal_le e)).mpr
    (test_of_two_ne_zero s.nd s.simple h₂)

/-- Part (2). Failure of complete reducibility in characteristic two. -/
theorem even_not_cr (h₂ : (2:k) = 0) : ¬ClassicalCR s.sum e (action (ρ.prod ρ)).range :=
  mt (classicalCR_iff_test _ _ (s.reductive e) _ (s.diagonal_le e)).mp
    (fails_test_of_two_eq_zero s.nd s.simple h₂)

omit [Algebra.FiniteType k A] [IsDomain A] in
lemma even_unique (h₂ : (2:k) = 0) :
    ∀ U, s.sum.Null U → Stable (ρ.prod ρ) U → U ≠ ⊥ → U = slope W (1:k) :=
  fun _ => unique_null s.nd s.simple h₂

/-- Part (2). The stabiliser of the isotropic diagonal is the unique
proper parabolic containing the group. -/
theorem even_parabolic (h₂ : (2:k) = 0) :
    IsRParabolic k (classicalRing s.sum e) (stabiliser s.sum e (slope W (1:k))) ∧
    stabiliser s.sum e (slope W (1:k)) ≠ ⊤ ∧
    inside s.sum e (action (ρ.prod ρ)).range ≤ stabiliser s.sum e (slope W (1:k)) ∧
    ∀ P, IsRParabolic k (classicalRing s.sum e) P →
      inside s.sum e (action (ρ.prod ρ)).range ≤ P → P ≠ ⊤ →
      P = stabiliser s.sum e (slope W (1:k)) := by
  have ho := orthogonal_slope s.nd ((null_slope s.nd _).mp (slope_one_null s.nd h₂))
  have hp := proper_stabiliser _ _ (s.diagonal_le e) ho (s.even_unique h₂) (s.even_not_cr e h₂)
  exact ⟨hp.1,hp.2,(stabiliser_iff _ _ (s.diagonal_le e)).mpr (stable_slope ρ _),
    fun _ => parabolic_unique _ _ (s.diagonal_le e) ho (s.even_unique h₂)⟩

/-- Part (2). There is no proper Levi containing the diagonal group. -/
theorem even_levi (h₂ : (2:k) = 0)
    {M : Subgroup (ClassicalPoints s.sum e)} (hm : IsRLevi k (classicalRing s.sum e) M)
    (hle : inside s.sum e (action (ρ.prod ρ)).range ≤ M) : M = ⊤ :=
  no_proper_levi _ _ (s.reductive e) (s.diagonal_le e)
    (orthogonal_slope s.nd ((null_slope s.nd _).mp (slope_one_null s.nd h₂)))
    (s.even_unique h₂) (s.even_not_cr e h₂) hm hle

omit [Nontrivial W] in
/-- Part (2). Complete reducibility is restored on passing to the
diagonal blocks in isotropic coordinates. -/
theorem projected_cr (h₂ : (2:k) = 0) (F : Frame s.nd) :
    ClassicalCR s.sum e (action (F.projected ρ)).range :=
  (classicalCR_iff_test _ _ (s.reductive e) _
    (projected_le e F h₂ s.rational s.preserves)).mpr (F.projected_test s.simple h₂)

end SimpleAction

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
