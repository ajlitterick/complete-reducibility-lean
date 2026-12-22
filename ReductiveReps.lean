import ReductiveReps.Projection
import ReductiveReps.TensorFactor
import ReductiveReps.Clifford

/-!
# Representation theory of reductive groups

A separate library for modules of reductive groups. It may import `AlgGroups`, but not `CompleteReducibility`.

* `ReductiveReps.Projection`: a representation is semisimple iff every invariant subspace is the image of an equivariant projection.
* `ReductiveReps.TensorFactor`: Serre's theorem that `E` is semisimple if `E ⊗ B` is and `dim B ≠ 0` in `k`.
* `ReductiveReps.Clifford`: restriction of a semisimple representation to a normal subgroup.
-/
