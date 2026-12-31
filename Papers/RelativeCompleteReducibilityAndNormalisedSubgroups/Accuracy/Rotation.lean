import AlgGroups.Structure.MatrixGroup.AdMatrix
import AlgGroups.Structure.Subgroups.ReducedNormaliser
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Blocks

/-! # A rotation of the three coordinate blocks -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

namespace ThreeBlocks
variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "n" => Fin 6
local notation "A" => GLHopf k n
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "M" => Matrix n n k
local notation "c" => «GL».cocharOfWeights k block
local notation "K" => dynamicLeviIdeal k A c
local notation "N" => normaliserPoints k K

open PointDerivation
local notation "mat" => ptMatrix (BialgHom.id k A)

def rotate : Equiv.Perm n := Equiv.addRight (2 : Fin 6)

variable (k) in
private def forward : M :=
  Matrix.of fun i j => if rotate i = j then 1 else 0

variable (k) in
private def backward : M :=
  Matrix.of fun i j => if i = rotate j then 1 else 0

omit [IsAlgClosed k] in
private theorem row (X : M) (i j : n) :
    (forward k * X) i j = X (rotate i) j := by
  simp [Matrix.mul_apply,forward]

omit [IsAlgClosed k] in
private theorem column (X : M) (i j : n) :
    (X * backward k) i j = X i (rotate j) := by
  simp [Matrix.mul_apply,backward]

omit [IsAlgClosed k] in
private theorem inverse : forward k * backward k = 1 := by
  ext i j
  rw [row]
  simp [backward,Matrix.one_apply]

/-- Simultaneous permutation of rows and columns is realised by
conjugation by an element of the normaliser. -/
theorem rotation :
    ∃ s ∈ N, ∀ (x : PointDerivation k A) (i j : n),
      glToMatrix (Ad s x) i j = glToMatrix x (rotate i) (rotate j) := by
  let g : Matrix.GeneralLinearGroup n k :=
    ⟨forward k,backward k,inverse,mul_eq_one_comm.mp inverse⟩
  let s := GLHopf.glPoint g
  have hm : mat s = forward k := pointMatrix_glPoint g
  have hi : mat s⁻¹ = backward k := by
    rw [ptMatrix_inv,hm]
    exact Matrix.inv_eq_right_inv inverse
  have hc (x : Pt) (i j : n) :
      mat (s * x * s⁻¹) i j = mat x (rotate i) (rotate j) := by
    rw [ptMatrix_mul,ptMatrix_mul,hm,hi,column,row]
  refine ⟨s,?_,fun x i j => ?_⟩
  · have := isDomain_dynamicLevi c
    rw [normaliser_points_eq,mem_normalizer_iff]
    have hr : ∀ i j, block (rotate i) ≠ block (rotate j) ↔ block i ≠ block j := by decide
    intro x
    rw [mem_blocks,mem_blocks]
    change (∀ i j, block i ≠ block j → mat x i j = 0) ↔
      ∀ i j, block i ≠ block j → mat (s * x * s⁻¹) i j = 0
    constructor
    · intro h i j hij
      rw [hc]
      exact h _ _ ((hr i j).mpr hij)
    · intro h i j hij
      obtain ⟨i,rfl⟩ := rotate.surjective i
      obtain ⟨j,rfl⟩ := rotate.surjective j
      rw [← hc]
      exact h i j ((hr i j).mp hij)
  · rw [glToMatrix_Ad,← ptMatrix_inv,hm,hi,column,row]

end ThreeBlocks

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
