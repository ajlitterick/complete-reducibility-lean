import AlgGroups.Structure.Lie.Fixed

/-! # Relative separability and reductive pairs

Definitions 2 and 3 in Gruchot, Litterick and Röhrle, *Relative complete
reducibility and normalized subgroups*. We view Lie K inside Lie G by
taking the point derivations annihilating its defining ideal. -/

open CategoryTheory AlgebraicGeometry WithConv
universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

local notation:max "LieG" => PointDerivation k A
local notation:max "L" I:max => pointDerivationKill (k := k) I
local notation:max "Pts" => WithConv (A →ₐ[k] k)

/-- Definition 2. The radical on the left takes the ordinary, reduced
centraliser. The right hand side is the Lie algebra centraliser. -/
def IsSeparableFor (K : Ideal A) (H : Subgroup Pts) : Prop :=
  L ((K ⊔ centraliserPtsIdeal H).radical) = L K ⊓ lieFixed H

/-- Stability under the adjoint action of H on Lie G. -/
def AdStable (H : Subgroup Pts) (W : Submodule k LieG) : Prop :=
  ∀ g ∈ H, ∀ D ∈ W, Ad g D ∈ W

/-- Definition 3. In the paper H normalises the identity component of K,
so Lie K is an H-submodule and we require an H-stable complement. -/
def IsReductivePairFor (K : Ideal A) (H : Subgroup Pts) : Prop :=
  ∃ W : Submodule k LieG, IsCompl W (L K) ∧ AdStable H W

/-- Semisimplicity of Lie K under H, expressed by the existence of a
complement inside Lie K to every H-submodule. The action on Lie K is
well-defined when H normalises the identity component of K. -/
def IsSemisimpleAd (K : Ideal A) (H : Subgroup Pts) : Prop :=
  ∀ W : Submodule k LieG, W ≤ L K → AdStable H W →
    ∃ U : Submodule k LieG, Disjoint W U ∧ W ⊔ U = L K ∧ AdStable H U

/-- Definition 2 in the absolute case. -/
theorem isSeparableFor_bot_iff (H : Subgroup Pts) :
    IsSeparableFor (⊥ : Ideal A) H ↔ IsSeparablePts H := by
  have h : L (⊥ : Ideal A) = ⊤ := by
    rw [eq_top_iff]
    intro D _ x hx
    rw [Ideal.mem_bot.mp hx, map_zero]
  rw [IsSeparableFor, IsSeparablePts, bot_sup_eq, h, top_inf_eq]

end AlgebraicGeometry.GroupScheme
