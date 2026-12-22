import AlgGroups.Structure.ClosedSubgroup
import CompleteReducibility.Hereditary

/-!
# Complete reducibility of closed subgroups

The notions of `CompleteReducibility.GCR` and `CompleteReducibility.Hereditary` for the bundled closed subgroups
of `AlgGroups.Structure.ClosedSubgroup`.

* `IsGCR X`: a subgroup `X` of `G(k)`, as algebra maps `A → k`, is `G`-completely reducible.
* `H.IsGCR`: a closed subgroup `H` of `G` is `G`-completely reducible.
* `H.IsGHereditary`, and `isGHereditary_iff`: `H` is `G`-hereditary iff it is reductive and every connected closed
  subgroup `X` of `H` is `H`-completely reducible exactly when it is `G`-completely reducible.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- `X ≤ G(k)` is `G`-completely reducible. This is `IsGCompletelyReducible` for `X` as a group of algebra maps
`A → k` and not of morphisms `Spec k ⟶ Spec A`. -/
def IsGCR (X : Subgroup (GPoints k A)) : Prop :=
  IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)

namespace ClosedSubgroup

/-- The closed subgroup `H` of `G` is `G`-completely reducible. -/
def IsGCR (H : ClosedSubgroup k A) : Prop := GroupScheme.IsGCR H.points

/-- The closed subgroup `H` of `G` is `G`-hereditary. -/
def IsGHereditary (H : ClosedSubgroup k A) : Prop := GroupScheme.IsGHereditary k H.ideal

/-- `H` is `G`-hereditary iff it is reductive and, for every connected closed subgroup `X` of `H`, `X` is
`H`-completely reducible iff it is `G`-completely reducible. -/
theorem isGHereditary_iff [IsAlgClosed k] [Algebra.FiniteType k A] {H : ClosedSubgroup k A} :
    H.IsGHereditary ↔ H.IsReductive ∧
      ∀ X : ClosedSubgroup k (A ⧸ H.ideal), X.IsConnected → (X.IsGCR ↔ (H.map X).IsGCR) := by
  have := finiteType_quotient (k := k) H.ideal
  refine (GroupScheme.isGHereditary_iff k H.ideal).trans (and_congr_right fun _ => ?_)
  constructor
  · intro h X hX
    have h1 := h X.points hX.isConnectedClosedPoints
    unfold IsGCR GroupScheme.IsGCR
    rw [points_map]
    exact h1
  · intro h X hX
    have h1 := h (closure X) (isConnected_closure hX)
    unfold IsGCR GroupScheme.IsGCR at h1
    rw [points_map, points_closure hX.1] at h1
    exact h1

end ClosedSubgroup

end GroupScheme
end AlgebraicGeometry
