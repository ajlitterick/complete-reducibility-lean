import AlgGroups.Structure.Classical.Linear
import AlgGroups.Structure.Levi.LeviTorus
import AlgGroups.Structure.MatrixGroup.DynamicBlocks

/-! # The Levi GL₂ × GL₂ × GL₂ in GL₆ -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

namespace ThreeBlocks
variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "n" => Fin 6

/-- Three coordinate pairs, with distinct weights. -/
def block (i : n) : ℤ := (i.val / 2 : ℕ)

local notation "A" => GLHopf k n
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "M" => Matrix n n k
local notation "c" => «GL».cocharOfWeights k block
local notation "K" => dynamicLeviIdeal k A c
local notation "T" => glTorusIdeal k 6
local notation "J" => Ideal.map (Ideal.Quotient.mk K) T
local notation "L" => pointDerivationKill (k := k) K

open PointDerivation

omit [IsAlgClosed k] in
/-- The zero pattern of the three-block Levi. -/
theorem mem_blocks (x : Pt) :
    x ∈ killSubgroup (k := k) K ↔
      ∀ i j : n, block i ≠ block j → (GLHopf.pointsEquiv k k n x).val i j = 0 :=
  (mem_killSubgroup_iff _ _).trans (killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff block x)

theorem reductive : IsReductive k (Spec[k] (A ⧸ K)) :=
  (isReductive_dynamicLevi (glHopf_isReductive k 6) c).2

theorem torus_le : K ≤ T := by
  intro f hf
  apply mem_of_forall_killsIdeal (k := k) T
  intro x hx
  apply ((killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff block x).mpr _) f hf
  intro i j hij
  have ht : KillsIdeal k A T (GLHopf.glPoint (GLHopf.pointsEquiv k k n x)) := by
    rwa [glPoint_pointsEquiv]
  exact eq_zero_of_killsIdeal_wtTorusIdeal ht (fun h => hij (congrArg block h))

theorem max_torus : IsMaxTorusIdeal k (A ⧸ K) J :=
  (isMaxTorusIdeal_glTorus k 6).map_mk K torus_le

private theorem coefficient (i j : n) (m : ℤ) :
    dynCoeff k c m (glX k n i j) =
      if block i - block j = m then glX k n i j else 0 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_ofConv (k := k)
  intro g
  rw [map_sub,sub_eq_zero,← orbitHom_coeff,orbitHom_cocharOfWeights_glX,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split
  · rename_i he
    rw [ite_eq_left he.symm]
  · rename_i he
    rw [ite_eq_right (Ne.symm he),map_zero]

/-- The Lie algebra of the Levi has the same zero pattern. -/
theorem in_lie_iff (X : M) :
    InLieOf K X ↔ ∀ i j, block i ≠ block j → X i j = 0 := by
  have := isDomain_dynamicLevi c
  constructor
  · intro hx i j hij
    have hm : glX k n i j ∈ K :=
      mem_of_forall_killsIdeal K fun g hg =>
        (killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff block g).mp hg i j hij
    rw [← glToMatrix_glOfMatrix X,glToMatrix_apply]
    exact hx _ hm
  · intro hx
    change glOfMatrix X ∈ L
    rw [mem_pointDerivationKill_dynamicLevi_iff]
    intro m hm
    apply glToMatrix_injective
    rw [map_zero]
    ext i j
    rw [glToMatrix_apply,pdWeightProj_apply,coefficient]
    split
    · rename_i he
      rw [← glToMatrix_apply,glToMatrix_glOfMatrix]
      exact hx i j (fun e => hm (he.symm.trans (sub_eq_zero.mpr e)))
    · rw [map_zero]
      rfl

end ThreeBlocks

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
