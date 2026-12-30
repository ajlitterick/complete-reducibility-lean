import AlgGroups.Structure.G2.Forms.OpenCell

/-! # The twelve elementary root operations of the seven-dimensional model -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R]

/-- Six positive directions. The other signs are obtained by reversing the basis. -/
inductive Direction
  | longA | longB | longC | short0 | short1 | short2
  deriving DecidableEq

def positive : Direction → R → Transform R
  | .longA => longFirst
  | .longB => longSecond
  | .longC => up
  | .short0 => shortA
  | .short1 => shortB
  | .short2 => shortC

def reverseOp (u : Transform R) : Transform R := swapAB * u * swapAB

lemma reverseOp_apply (u : Transform R) (v : V R) :
    reverseOp u v = swapAB (u (swapAB v)) := rfl

lemma swap_twice (v : V R) : swapAB (swapAB v) = v :=
  (swapAB (R := R)).symm_apply_apply v

lemma reverseOp_mul (u v : Transform R) : reverseOp (u * v) = reverseOp u * reverseOp v := by
  apply LinearEquiv.ext
  intro x
  simp only [mul_apply_eq_comp, reverseOp_apply,swap_twice]

lemma reverseOp_reverseOp (u : Transform R) : reverseOp (reverseOp u) = u := by
  apply LinearEquiv.ext
  intro x
  simp only [reverseOp_apply,swap_twice]

lemma reverseOp_one : reverseOp (1 : Transform R) = 1 :=
  LinearEquiv.ext swap_twice

lemma Preserves.mul {u v : Transform R} (hu : Preserves u) (hv : Preserves v) :
    Preserves (u * v) := hv.trans hu

lemma Preserves.inv {u : Transform R} (hu : Preserves u) : Preserves u⁻¹ := hu.symm

lemma Preserves.reverseOp {u : Transform R} (hu : Preserves u) :
    Preserves (reverseOp u) := (preserves_swapAB.mul hu).mul preserves_swapAB

def rootOp (d : Direction) (neg : Bool) (t : R) : Transform R :=
  if neg then reverseOp (positive d t) else positive d t

lemma preserves_positive (d : Direction) (t : R) : Preserves (positive d t) := by
  cases d
  · exact preserves_longFirst t
  · exact preserves_longSecond t
  · exact preserves_up t
  · exact preserves_shortA t
  · exact preserves_shortB t
  · exact preserves_shortC t

lemma preserves_rootOp (d : Direction) (neg : Bool) (t : R) : Preserves (rootOp d neg t) := by
  cases neg
  · exact preserves_positive d t
  · exact (preserves_positive d t).reverseOp

lemma positive_zero (d : Direction) : positive d (0 : R) = 1 := by
  apply LinearEquiv.ext
  intro v
  ext i
  cases d <;> fin_cases i <;> simp [positive,longFirst_apply,longSecond_apply,up_apply,
    shortA_apply,shortB_apply,shortC_apply]

lemma rootOp_zero (d : Direction) (neg : Bool) : rootOp d neg (0 : R) = 1 := by
  simp [rootOp,positive_zero,reverseOp_one]

set_option maxHeartbeats 900000 in
lemma positive_add (d : Direction) (s t : R) :
    positive d (s+t) = positive d s * positive d t := by
  apply LinearEquiv.ext
  intro v
  ext i
  cases d <;> fin_cases i <;> simp [positive,longFirst_apply,longSecond_apply,up_apply,
    shortA_apply,shortB_apply,shortC_apply,mul_apply_eq_comp] <;> ring

theorem rootOp_add (d : Direction) (neg : Bool) (s t : R) :
    rootOp d neg (s+t) = rootOp d neg s * rootOp d neg t := by
  cases neg <;> simp [rootOp,positive_add,reverseOp_mul]

theorem rootOp_neg (d : Direction) (neg : Bool) (t : R) :
    rootOp d neg (-t) = (rootOp d neg t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rootOp_add,neg_add_cancel,rootOp_zero]

def ContainsRoots (S : Subgroup (Transform R)) : Prop :=
  ∀ d neg (t : R), rootOp d neg t ∈ S

variable {S : Subgroup (Transform R)}

lemma ContainsRoots.both (h : ContainsRoots S) (d : Direction) (t : R) :
    positive d t ∈ S ∧ reverseOp (positive d t) ∈ S :=
  ⟨h d false t,h d true t⟩

lemma ContainsRoots.down (h : ContainsRoots S) (t : R) : SplitG2.down t ∈ S := by
  have he : reverseOp (positive .longC (-t)) = SplitG2.down t := by
    apply LinearEquiv.ext
    intro x
    ext i
    fin_cases i <;> simp [reverseOp_apply,swapAB_apply,positive,up_apply,down_apply] <;> ring
  exact he ▸ (h.both .longC (-t)).2

end SplitG2
