import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Diagonal.Torus
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Sp

/-! # Example 3.10(3) fails for the natural Sp₂-module and its double -/

open AlgebraicGeometry ClassicalForms
open CategoryTheory
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Boundary

open ClassicalGroups

noncomputable section

variable (k : Type u) [Field k]

/-- The two-dimensional vector space with the standard symplectic basis. -/
abbrev Plane (k : Type u) := (Fin 1 ⊕ Fin 1) → k

private lemma alt : (ωStd (Fin 1) k).IsAlt := by
  intro x
  simp [ωStd_apply_sum,mul_comm]

/-- The natural space of Sp₂. -/
def symplecticPlane : ClassicalForm k (Plane k) where
  B := ωStd (Fin 1) k
  Q := 0
  kind := .inl ⟨alt k,rfl⟩
  regular := fun _ _ => ωStd_separating 1

private lemma nd : (symplecticPlane k).B.Nondegenerate := by
  refine ⟨fun _ => ωStd_separating 1, fun x hx => ωStd_separating 1 fun y => ?_⟩
  rw [← LinearMap.IsAlt.neg (alt k) y x, show ωStd (Fin 1) k y x = 0 from hx y, neg_zero]

local notation "W" => Plane k
local notation "D" => symplecticPlane k
local notation "b" => Module.Basis.equivFun (Module.finBasis k W)
local notation "c" => Module.Basis.equivFun (Module.finBasis k (W × W))
local notation "e" => Module.Basis.equivFun (Module.finBasis k (W × W × W))

/-- The second summand is the orthogonal sum of two copies of the first. -/
abbrev repeatedPlane := orthSum (nd k) (nd k) (same D)

local notation "E" => repeatedPlane k

private lemma alt₂ : (E).B.IsAlt := by
  intro x
  change (ωStd (Fin 1) k) x.1 x.1 + (ωStd (Fin 1) k) x.2 x.2 = 0
  rw [(alt k).self_eq_zero, (alt k).self_eq_zero, add_zero]

private lemma zero₂ : (E).Q = 0 :=
  QuadraticMap.ext fun _ => zero_add _

private lemma compatible : SameKind D E := .inl ⟨alt k,rfl,alt₂ k,zero₂ k⟩

/-- The six-dimensional space of the ambient Sp₆. -/
abbrev ambientPlaneSum := orthSum (nd k) (pair_nd (nd k) (nd k)) (compatible k)

local notation "V" => ambientPlaneSum k

private lemma alt₃ : (V).B.IsAlt := by
  intro x
  change (ωStd (Fin 1) k) x.1 x.1 + (E).B x.2 x.2 = 0
  rw [(alt k).self_eq_zero, (alt₂ k).self_eq_zero, add_zero]

private lemma zero₃ : (V).Q = 0 := by
  apply QuadraticMap.ext
  intro x
  change (0:k) + (E).Q x.2 = 0
  rw [zero₂,zero_add]
  rfl

variable [IsAlgClosed k]

local notation "ρ" => natural D b
local notation "σ" => Representation.prod ρ ρ

/-- Counterexample to both conclusions of (3) under the printed assumptions.
Sp₂ acts on W₁ by its natural action and on W₂ by two copies of that action.
The representation on W₂ is rational, nontrivial and not isomorphic to W₁. -/
theorem repeated_second (h₂ : (2:k) ≠ 0) :
    SimpleAction D ρ ∧ ClassicalReductive D b ∧ ClassicalReductive E c ∧
    ClassicalReductive V e ∧ IsRational σ ∧ (∀ g, Preserves E (σ g)) ∧
    (∃ g x, σ g x ≠ x) ∧ (¬ ∃ a : W ≃ₗ[k] (W × W), ∀ g x, a (ρ g x) = σ g (a x)) ∧
    (action σ).range ≤ classical E c ∧ (action ((ρ).prod σ)).range ≤ classical V e ∧
    (∃ i : k, (E).Null (slope W i) ∧ Stable σ (slope W i) ∧ slope W i ≠ ⊥) ∧
    (¬ IsGIrreducible k (classicalRing V e) (inside V e (action ((ρ).prod σ)).range)) ∧
    component e (centraliser V e ((ρ).prod σ)) ≠ ⊥ := by
  have hs := symplectic_action («D» := D) b (alt k) rfl (nd k)
  have hr := prod_rational hs.rational hs.rational
  have hp := preserves_prod hs.nd hs.nd (same D) hs.preserves hs.preserves
  have hv := noSub_symplectic («D» := V) e (alt₃ k) (zero₃ k)
    (pair_nd (nd k) (pair_nd (nd k) (nd k)))
  refine ⟨hs, reductive_natural D b hs.simple, hs.reductive c, reductive_natural V e hv,
    hr,hp,?_,?_,hs.diagonal_le c, prod_le e (nd k) (pair_nd (nd k) (nd k)) (compatible k)
      hs.rational hr hs.preserves hp, ?_, repeated_obstruction (nd k) (compatible k) e ρ hv h₂⟩
  · obtain ⟨g,x,hx⟩ := hs.moves
    exact ⟨g,(x,0),fun h => hx (congrArg Prod.fst h)⟩
  · rintro ⟨a,_⟩
    have hn := a.finrank_eq
    rw [Module.finrank_prod] at hn
    have := Module.finrank_pos (R := k) (M := W)
    omega
  · obtain ⟨i,hi,_,_,hs',_⟩ := split (nd k) ρ h₂
    exact ⟨i,hi,hs',slope_ne_bot _⟩

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Boundary
