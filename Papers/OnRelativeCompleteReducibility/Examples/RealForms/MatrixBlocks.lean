import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealMatrices
import AlgGroups.Structure.Products.AffineProductPoints

/-! # Block diagonal presentations of affine products -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct

namespace AlgebraicGeometry.GroupScheme.RealForm

variable {m n : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

section Blocks

variable {D E : Type} [CommRing D] [CommRing E]

def blocks (X : GL m D) (Y : GL n D) : GL (m ⊕ n) D where
  val := fromBlocks X.val 0 0 Y.val
  inv := fromBlocks X.inv 0 0 Y.inv
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

theorem blocks_mul (X X' : GL m D) (Y Y' : GL n D) :
    blocks (X * X') (Y * Y') = blocks X Y * blocks X' Y' := by
  apply Units.ext
  simp [blocks, fromBlocks_multiply]

theorem blocks_map (f : D →+* E) (X : GL m D) (Y : GL n D) :
    GeneralLinearGroup.map f (blocks X Y) =
      blocks (GeneralLinearGroup.map f X) (GeneralLinearGroup.map f Y) := by
  apply Units.ext
  change (fromBlocks X.val (0 : Matrix m n D) 0 Y.val).map f =
    fromBlocks (X.val.map f) 0 0 (Y.val.map f)
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero f), Matrix.map_zero _ (map_zero f)]

theorem blocks_one : blocks (1 : GL m D) (1 : GL n D) = 1 :=
  Units.ext fromBlocks_one

end Blocks

section Generators

variable {k D E : Type} [Field k] [CommRing D] [CommRing E] [Algebra k D] [Algebra k E]

noncomputable def blockPair (X : GL m D) (Y : GL n E) : GL (m ⊕ n) (D ⊗[k] E) :=
  blocks (GeneralLinearGroup.map (Algebra.TensorProduct.includeLeft (R := k) (S := k)).toRingHom X)
    (GeneralLinearGroup.map (Algebra.TensorProduct.includeRight (R := k)).toRingHom Y)

theorem Generates.blockPair {X : GL m D} {Y : GL n E}
    (hx : Generates k X) (hy : Generates k Y) :
    Generates k (RealForm.blockPair (k := k) X Y) := by
  intro S h h' t
  let f := Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := D) (B := E)
  let g := Algebra.TensorProduct.includeRight (R := k) (A := D) (B := E)
  have ha (x : D) : x ⊗ₜ[k] (1 : E) ∈ S :=
    hx (S.comap f) (fun i j => h (.inl i) (.inl j)) (fun i j => h' (.inl i) (.inl j)) x
  have hb (y : E) : (1 : D) ⊗ₜ[k] y ∈ S :=
    hy (S.comap g) (fun i j => h (.inr i) (.inr j)) (fun i j => h' (.inr i) (.inr j)) y
  induction t using TensorProduct.inductionOn with
  | add x y hx' hy' => exact S.add_mem hx' hy'
  | tmul x y =>
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using S.mul_mem (ha x) (hb y)

end Generators

section Complex

variable {D E : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
open AffineProduct

theorem evaluate_blockPair (X : GL m D) (Y : GL n E) (x : CPoint (D ⊗[ℂ] E)) :
    evaluate (blockPair (k := ℂ) X Y) x =
      blocks (evaluate X (points (k := ℂ) ℂ x).1) (evaluate Y (points (k := ℂ) ℂ x).2) := by
  unfold blockPair evaluate
  rw [blocks_map]
  rfl

theorem Represents.blockPair {X : GL m D} {Y : GL n E}
    (hx : Represents X) (hy : Represents Y) :
    Represents (RealForm.blockPair (k := ℂ) X Y) := by
  constructor
  · rw [evaluate_blockPair, map_one, Prod.fst_one, Prod.snd_one, hx.one, hy.one, blocks_one]
  · intro x y
    rw [evaluate_blockPair, evaluate_blockPair, evaluate_blockPair, map_mul, Prod.fst_mul,
      Prod.snd_mul, hx.mul, hy.mul, blocks_mul]

theorem evaluate_generic (x : CPoint (GLHopf ℂ n)) :
    evaluate (generic ℂ n) x = GLHopf.pointsEquiv ℂ ℂ n x := by
  ext i j
  rfl

theorem represents_generic (n : Type) [Fintype n] [DecidableEq n] :
    Represents (generic ℂ n) := by
  constructor
  · rw [evaluate_generic, map_one]
  · intro x y
    rw [evaluate_generic, evaluate_generic, evaluate_generic, map_mul]

end Complex

end AlgebraicGeometry.GroupScheme.RealForm
