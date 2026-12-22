import ReductiveReps.Projection
import ReductiveReps.TensorFactor
import ReductiveReps.Clifford
import ReductiveReps.ScalarExtension
import ReductiveReps.ReductiveModule
import ReductiveReps.TensorCover
import ReductiveReps.ConnectedAction
import ReductiveReps.Isotypic
import ReductiveReps.TensorForms
import ReductiveReps.ComoduleTensor
import ReductiveReps.SL2.TensorFactor
import ReductiveReps.CommutingOperators
import ReductiveReps.ComodulePoints
import ReductiveReps.SimpleFactors

/-!
# Representation theory of reductive groups

A separate library for modules of reductive groups. It may import `AlgGroups`, but not `CompleteReducibility`.

* `ReductiveReps.Projection`: a representation is semisimple iff every invariant subspace is the image of an equivariant projection.
* `ReductiveReps.TensorFactor`: Serre's theorem that `E` is semisimple if `E ⊗ B` is and `dim B ≠ 0` in `k`.
* `ReductiveReps.Clifford`: restriction of a semisimple representation to a normal subgroup.
* `ReductiveReps.ScalarExtension`: semisimplicity for a group which acts through a subgroup and scalars.
* `ReductiveReps.ReductiveModule`: the unipotent radical acts trivially on a semisimple module, semisimplicity is
  detected by the derived subgroup, and semisimple groups have no characters.
* `ReductiveReps.TensorCover`: a connected semisimple group acting on both factors of a module on which a connected group
  acts by operators `t ⊗ s`.
* `ReductiveReps.ConnectedAction`: a connected group which permutes finitely many subspaces stabilises each.
* `ReductiveReps.Isotypic`: isotypic components `U ⊗ W` and the action of a group which normalises.
* `ReductiveReps.TensorForms`: invariant bilinear forms on `U ⊗ W`.
* `ReductiveReps.ComoduleTensor`: tensor products of comodules, and restriction along a homomorphism of groups.
* `ReductiveReps.SL2.TensorFactor`: for `p > 2` and `K` equal to `SL₂` or one of its Frobenius kernels, `E` is semisimple if `E ⊗ C` is
  semisimple and `C ≠ 0`. The other files in `ReductiveReps/SL2` contain the proof, in terms of divided power operators.
* `ReductiveReps.CommutingOperators`: a space which is semisimple for each of finitely many commuting sets of operators is semisimple for their union.
* `ReductiveReps.SimpleFactors`: a module for a connected reductive group is semisimple if it is semisimple for each simple factor.
* `ReductiveReps.ComodulePoints`: a comodule is completely reducible iff the representation of the group of `k`-points is semisimple; the theorem on
  tensor factors for `SL₂(k)`.
-/
