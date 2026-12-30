import Papers.OnRelativeCompleteReducibility.G2.Roots.Lattice
import Papers.OnRelativeCompleteReducibility.G2.Roots.RootSet
import Papers.OnRelativeCompleteReducibility.G2.Flags.Reductive
import AlgGroups.Structure.RootDatum.G2RootData

/-! # The stabiliser is simply connected of type G₂, in every characteristic -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k] [IsAlgClosed k]

attribute [scoped instance] formIdeal_isDomain

scoped instance torus_isDomain : IsDomain ((GLHopf k (Fin 7) ⧸ formIdeal k) ⧸ torusIdeal k) :=
  max_torus.isDomain

theorem reductive : IsReductive k (Spec[k] (GLHopf k (Fin 7) ⧸ formIdeal k)) :=
  splitGroup_reductive

/-- The pairing on every pair of roots. -/
theorem root_pairing (α β : rootSet (torusIdeal k) max_torus.isTorus) :
    (reductiveRootDatum (torusIdeal k) reductive max_torus).pairing α β =
      charEquiv k α ⬝ᵥ dualCoord (charEquiv k β) :=
  LatticeModel.reductiveRootDatum_pairing_eq_model (k := k) (torusIdeal k) reductive max_torus model
    (charEquiv k) root_image α β

theorem dynkin_type : IsOfDynkinType (torusIdeal k) reductive max_torus SimpleDynkinType.G2 :=
  LatticeModel.isOfDynkinType_of_model (k := k) (torusIdeal k) reductive max_torus model (charEquiv k) root_image

theorem simply_connected : IsSimplyConnected (torusIdeal k) reductive max_torus :=
  LatticeModel.isSimplyConnected_of_model (k := k) (torusIdeal k) reductive max_torus model (charEquiv k)
    root_image coroot_lattice

theorem exists_base :
    ∃ (B : (reductiveRootDatum (torusIdeal k) reductive max_torus).Base)
      (i j : rootSet (torusIdeal k) max_torus.isTorus), RootPairing.G2.IsG2Base B i j :=
  IsOfDynkinType.exists_isG2Base (k := k) (torusIdeal k) reductive max_torus dynkin_type

end SplitG2
