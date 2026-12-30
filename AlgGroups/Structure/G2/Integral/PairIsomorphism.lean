import AlgGroups.Structure.G2.Integral.PairBlock

/-! # The stabiliser of two paired null vectors is SL₂ -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R]

def pairMatrix (u : pairStabilizer R) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![u.val (unitAxis R 1) 1, u.val (unitAxis R 2) 1;
      u.val (unitAxis R 1) 2, u.val (unitAxis R 2) 2],by
    have he := FixesEnds.determinant u.property
    rw [Matrix.det_fin_two_of,mul_comm _ (u.val (unitAxis R 1) 2)]
    exact he⟩

lemma pairMatrix_block (M : SpecialLinearGroup (Fin 2) R) :
    pairMatrix (pairBlock R M) = M := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairMatrix,pairBlock,blockEquiv_apply,blockAction,unitAxis]

lemma pairBlock_matrix (u : pairStabilizer R) : pairBlock R (pairMatrix u) = u := by
  apply Subtype.ext
  apply FixesEnds.eq_of_columns (fixesEnds_block _) u.property
  · obtain ⟨h0,h3,h4,h5,h6⟩ := FixesEnds.first_block u.property (.inl rfl)
    change blockAction (pairMatrix u) (unitAxis R 1) = u.val (unitAxis R 1)
    ext i
    fin_cases i <;> simp [pairMatrix,blockAction,h0,h3,h4,h5,h6,unitAxis]
  · obtain ⟨h0,h3,h4,h5,h6⟩ := FixesEnds.first_block u.property (.inr rfl)
    change blockAction (pairMatrix u) (unitAxis R 2) = u.val (unitAxis R 2)
    ext i
    fin_cases i <;> simp [pairMatrix,blockAction,h0,h3,h4,h5,h6,unitAxis]

variable (R) in
def pairBlockIso : SpecialLinearGroup (Fin 2) R ≃* pairStabilizer R where
  toFun := pairBlock R
  invFun := pairMatrix
  left_inv := pairMatrix_block
  right_inv := pairBlock_matrix
  map_mul' := map_mul _

end SplitG2
