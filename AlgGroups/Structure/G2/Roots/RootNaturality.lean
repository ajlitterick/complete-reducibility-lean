import AlgGroups.Structure.G2.Roots.RootOperations

/-! # Naturality of the elementary operations -/

open Matrix
namespace SplitG2

variable {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T)

lemma map_swapAB (x : V R) :
    φ ∘ swapAB x = swapAB (φ ∘ x) := by
  ext i
  fin_cases i <;> simp [swapAB_apply]

set_option maxHeartbeats 800000 in
lemma map_positive (d : Direction) (t : R) (x : V R) :
    φ ∘ positive d t x = positive d (φ t) (φ ∘ x) := by
  ext i
  cases d <;> fin_cases i <;> simp [positive,longFirst_apply,longSecond_apply,
    up_apply,shortA_apply,shortB_apply,shortC_apply]

theorem map_rootOp (d : Direction) (neg : Bool) (t : R) (x : V R) :
    φ ∘ rootOp d neg t x = rootOp d neg (φ t) (φ ∘ x) := by
  cases neg
  · exact map_positive φ d t x
  · simp only [rootOp,↓reduceIte,reverseOp_apply,map_swapAB,map_positive]

def rootMatrix (d : Direction) (neg : Bool) (t : R) : Matrix (Fin 7) (Fin 7) R :=
  Matrix.of fun i j => rootOp d neg t (Pi.single j 1) i

lemma map_rootMatrix (d : Direction) (neg : Bool) (t : R) :
    (rootMatrix d neg t).map φ = rootMatrix d neg (φ t) := by
  ext i j
  have he : φ ∘ (Pi.single j (1 : R) : V R) = Pi.single j 1 := by
    ext l
    by_cases h : l = j <;> simp [h]
  have h := map_rootOp φ d neg t (Pi.single j 1)
  rw [he] at h
  exact congrFun h i

lemma rootMatrix_zero (d : Direction) (neg : Bool) : rootMatrix d neg (0 : R) = 1 := by
  ext i j
  simp [rootMatrix,rootOp_zero,Matrix.one_apply,Pi.single_apply]

end SplitG2
