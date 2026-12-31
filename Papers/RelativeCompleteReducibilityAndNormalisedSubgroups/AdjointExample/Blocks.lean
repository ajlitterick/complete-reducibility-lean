import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.AdjointExample.Adjoint

/-! # The block embedding used in BMRT Example 5.7 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample

abbrev IX := Fin 3 ⊕ Fin 3

variable {k : Type u} [Field k]
local notation "G₃" => Matrix.GeneralLinearGroup (Fin 3) k
local notation "G₆" => Matrix.GeneralLinearGroup IX k

variable (k) in
/-- The ambient group is GL₆ with a pair of ordered three-dimensional
summands. -/
noncomputable def blocks : G₃ × G₃ →* G₆ :=
  unitsOfMatrices (fun g => Matrix.fromBlocks g.1.val 0 0 g.2.val)
    (by simp) (fun g h => by simp [Matrix.fromBlocks_multiply])

theorem blocks_val (g h : G₃) :
    (blocks k (g,h)).val = Matrix.fromBlocks g.val 0 0 h.val := rfl

theorem blocks_injective : Function.Injective (blocks k) := by
  rintro ⟨g,h⟩ ⟨g',h'⟩ he
  have hs := congrArg (fun x : G₆ => x.val) he
  rw [blocks_val,blocks_val] at hs
  exact Prod.ext (Units.ext (Matrix.ext fun i j =>
      congrArg (fun x : Matrix IX IX k => x (.inl i) (.inl j)) hs))
    (Units.ext (Matrix.ext fun i j =>
      congrArg (fun x : Matrix IX IX k => x (.inr i) (.inr j)) hs))

/-- The matrices diag(t,A) in a single three-dimensional summand. -/
noncomputable def scalarBlock (t : kˣ) (A : SL k) : Matrix (Fin 3) (Fin 3) k :=
  !![(t : k),0,0;
     0,A.val.val 0 0,A.val.val 0 1;
     0,A.val.val 1 0,A.val.val 1 1]

theorem scalarBlock_one : scalarBlock (1 : kˣ) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarBlock]

theorem scalarBlock_mul (t s : kˣ) (A B : SL k) :
    scalarBlock (t*s) (A*B) = scalarBlock t A * scalarBlock s B := by
  simp [scalarBlock,Matrix.mul_apply,Fin.sum_univ_two]

variable (k) in
noncomputable def singleBlock : kˣ × SL k →* G₃ :=
  unitsOfMatrices (fun x => scalarBlock x.1 x.2) scalarBlock_one
    (fun g h => scalarBlock_mul g.1 h.1 g.2 h.2)

theorem singleBlock_val (t : kˣ) (A : SL k) :
    (singleBlock k (t,A)).val = scalarBlock t A := rfl

variable (k) in
/-- After exchanging the two scalar coordinates of H₁ × H₂ and
inverting them, the condition x₁ x₂ = 1 gives these two blocks. -/
noncomputable def actorRep : kˣ × SL k × SL k →* G₆ where
  toFun x := blocks k (singleBlock k (x.1,x.2.1),singleBlock k (x.1⁻¹,x.2.2))
  map_one' := by
    change blocks k (singleBlock k (1 : kˣ × SL k),singleBlock k ((1 : kˣ)⁻¹,1)) = 1
    rw [inv_one,map_one,show ((1 : kˣ), (1 : SL k)) = 1 from rfl,map_one]
    exact map_one (blocks k)
  map_mul' x y := by
    rw [← map_mul]
    simp only [Prod.fst_mul,Prod.snd_mul,mul_inv,Prod.mk_mul_mk,← map_mul]

theorem actorRep_val (t : kˣ) (A B : SL k) :
    actorRep k (t,A,B) =
      blocks k (singleBlock k (t,A),singleBlock k (t⁻¹,B)) := rfl

variable (k) in
noncomputable def actor : Subgroup G₆ := (actorRep k).range

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample
