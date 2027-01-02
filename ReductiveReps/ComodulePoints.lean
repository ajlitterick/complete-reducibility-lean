/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.ComoduleComparison
import ReductiveReps.ReductiveModule
import ReductiveReps.SL2.TensorFactor

/-!
# Comodules and representations of the group of points

Let `A` be a reduced Hopf algebra of finite type over an algebraically closed field.

* `Comodule.isCompletelyReducible_iff_rep`: a comodule is completely reducible iff the representation of the group of `k`-points is semisimple;
* `Comodule.rep_tprod`: the representation on a tensor product of comodules;
* `Comodule.isSemisimpleRepresentation_of_tprod_sl2`: if `p` is odd and `E ⊗ C` is semisimple for `SL₂(k)`, with `C ≠ 0`, then `E` is semisimple.
-/

open TensorProduct

universe u

namespace AlgebraicGeometry
namespace GroupScheme

namespace Comodule

variable {k A V W : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable [IsAlgClosed k]

/-- **Tensor factors of semisimple modules for `SL₂(k)`**, `p` odd. -/
theorem isSemisimpleRepresentation_of_tprod_sl2 (p : ℕ) [Fact p.Prime] [CharP k p] (hp2 : p ≠ 2) [Module.Finite k V] [Module.Finite k W]
    [Nontrivial W] (ρ : Comodule k (SLHopf k (Fin 2)) V) (σ : Comodule k (SLHopf k (Fin 2)) W)
    (h : (ρ.rep.tprod σ.rep).IsSemisimpleRepresentation) : ρ.rep.IsSemisimpleRepresentation := by
  rw [← isCompletelyReducible_iff_rep]
  refine SL2.isCompletelyReducible_of_tprod p hp2 ρ σ ((isCompletelyReducible_iff_rep _).2 ?_)
  rwa [show (ρ.tprod σ).rep = ρ.rep.tprod σ.rep from MonoidHom.ext fun g => rep_tprod ρ σ g]

end Comodule

end GroupScheme
end AlgebraicGeometry
