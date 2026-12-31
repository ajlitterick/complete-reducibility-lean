import ReductiveReps.LowHeight.RankTwo
import ReductiveReps.LowHeight.TypeA
import ReductiveReps.LowHeight.TypeBCD
import ReductiveReps.LowHeight.TypeEF

/-!
# Semisimplicity of a low-height module

For a connected reductive group in characteristic `p > 0`, a rational
module all of whose weights have Serre height strictly below `p` is
semisimple. We first exclude nontrivial linkage in the simply connected
case of simple type. The exceptional cases use induction on the number
of roots, with a reduction to a proper Levi subgroup.
-/

open CategoryTheory AlgebraicGeometry
universe u v

namespace AlgebraicGeometry.GroupScheme

namespace LowHeight

private theorem simpleCase (k : Type u) [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) : SimpleCase k p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hs : Smaller k p n := by
      intro B _ _ _ _ J _ _ hr hT hn b
      exact noLinks_of_simple (ih _ hn) le_rfl
    intro B _ _ _ _ J _ _ hr hT hsc t hc ht hn
    cases t with
    | A r => exact noLinks_A p hsc hc ht
    | B r =>
      rcases (show 2 ≤ r from hc).eq_or_lt with rfl | h3
      · exact noLinks_B2 p hsc ht
      obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ r from h3)
      exact noLinks_BCD (e := 1) (.inr (.inl rfl)) p hsc ht
    | C r =>
      obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ r from hc)
      exact noLinks_BCD (e := 2) (.inr (.inr rfl)) p hsc ht
    | D r =>
      change 4 ≤ r at hc
      obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ r by omega)
      exact noLinks_BCD (e := 0) (.inl ⟨rfl,by omega⟩) p hsc ht
    | G2 => exact noLinks_G2 p hsc ht
    | F4 => exact noLinks_F4 hsc ht hs hn
    | E6 => exact noLinks_E6 hsc ht hs hn
    | E7 => exact noLinks_E7 hsc ht hs hn
    | E8 => exact noLinks_E8 hsc ht hs hn

end LowHeight

/-- The connected low-height theorem used for the absolute semisimplicity criterion. -/
theorem IsRational.semisimple_of_belowSerreBound
    {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
    [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
    {b : (reductiveRootDatum I hr hT).Base}
    {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {σ : Representation k (WithConv (A →ₐ[k] k)) W} {p : ℕ} [Fact p.Prime] [CharP k p]
    (hσ : IsRational σ) (hp : BelowSerreBound I hr hT b σ p) : σ.IsSemisimpleRepresentation :=
  LowHeight.semisimple_of_noLinks
    (LowHeight.noLinks_of_simple (LowHeight.simpleCase k p _) le_rfl) hσ hp

end AlgebraicGeometry.GroupScheme
