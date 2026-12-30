import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealExchange
import AlgGroups.Structure.Classical.Linear

/-! # A real form of GLₙ × GLₙ with exchanged factors

The identifying isomorphism on complex points carries the real
involution to complex conjugation followed by transposition of the
two factors.
-/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.WeilGL

variable {n : ℕ}

abbrev D (n : ℕ) := GLHopf ℂ (Fin n)
abbrev Coord (n : ℕ) := D n ⊗[ℂ] D n
abbrev Mat (n : ℕ) := GL (Fin n) ℂ

noncomputable def matrices (n : ℕ) : CPoint (Coord n) ≃* Mat n × Mat n :=
  (AffineProduct.points (k := ℂ) ℂ).trans
    (MulEquiv.prodCongr (GLHopf.pointsEquiv ℂ ℂ _) (GLHopf.pointsEquiv ℂ ℂ _))

noncomputable abbrev bar (X : Mat n) : Mat n :=
  GeneralLinearGroup.map (starRingEnd ℂ) X

theorem bar_bar (X : Mat n) : bar (bar X) = X := by
  ext i j
  exact star_star _

noncomputable def twist (x : CPoint (Coord n)) : CPoint (Coord n) :=
  (matrices n).symm (bar (matrices n x).2, bar (matrices n x).1)

theorem matrices_twist (x : CPoint (Coord n)) :
    matrices n (twist x) = (bar (matrices n x).2, bar (matrices n x).1) :=
  (matrices n).apply_symm_apply _

theorem reductive (n : ℕ) : IsReductive ℂ (Spec[ℂ] (Coord n)) :=
  AffineProduct.reductive (glHopf_isReductive ℂ n) (glHopf_isReductive ℂ n)

theorem domain (n : ℕ) : IsDomain (Coord n) := by
  have := isDomain_glHopf ℂ n
  exact isDomain_tensorProduct_of_isAlgClosed

noncomputable abbrev presentation (n : ℕ) : GL (Fin n ⊕ Fin n) (Coord n) :=
  blockPair (k := ℂ) (generic ℂ (Fin n)) (generic ℂ (Fin n))

theorem evaluate_presentation (x : CPoint (Coord n)) :
    evaluate (presentation n) x = blocks (matrices n x).1 (matrices n x).2 := by
  rw [presentation, evaluate_blockPair, evaluate_generic, evaluate_generic]
  rfl

theorem model (n : ℕ) : HasRealModel (twist (n := n)) := by
  have := finiteType_of_isReductive (reductive n)
  have := domain n
  apply hasRealModel_of_twist (presentation n)
    ((generates_generic ℂ (Fin n)).blockPair (generates_generic ℂ (Fin n)))
    ((represents_generic (Fin n)).blockPair (represents_generic (Fin n)))
    (basisChange (Fin n)) (exchange (Fin n)) basisChange_exchange
  intro x
  rw [evaluate_presentation, evaluate_presentation, matrices_twist, blocks_map, exchange_blocks]

end AlgebraicGeometry.GroupScheme.RealForm.WeilGL
