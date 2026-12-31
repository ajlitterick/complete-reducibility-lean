import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.ProjectiveLine.Action
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.ProjectiveLine.Closure

/-! # The nonclosed translation orbit in the projective line

Accuracy check for the last sentence of Remark 2.3. The action is
induced by the algebraic translation representation of the additive
group. The topology is the subspace topology on the k-rational locus
of the projective scheme.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj Matrix TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy.ProjectiveLine

variable {k : Type u} [Field k]
local notation "Pt" => WithConv (GaHopf k →ₐ[k] k)

private noncomputable def move (g : Pt) (x : rationalLocus k) : rationalLocus k :=
  ⟨action g x.val, by
    obtain ⟨φ,hφ,hx⟩ := x.property
    refine ⟨φ ≫ action g,?_,?_⟩
    · rw [Category.assoc,action_over,hφ]
    · rw [← hx]; rfl⟩

/-- The induced action of the additive group on the rational locus of
the projective line. -/
noncomputable scoped instance translationAction : MulAction Pt (rationalLocus k) where
  smul := move
  one_smul x := by
    apply Subtype.ext
    change action (1 : Pt) x.val = x.val
    rw [action_one]
    rfl
  mul_smul g h x := by
    apply Subtype.ext
    change action (g * h) x.val = action g (action h x.val)
    rw [action_mul]
    rfl

variable (k) in
/-- The rational point [0:1]. -/
noncomputable def zeroPoint : rationalLocus k :=
  ⟨origin k (IsLocalRing.closedPoint k), point_rational _ _⟩

variable (k) in
/-- The rational point [1:0]. -/
noncomputable def infinityPoint : rationalLocus k :=
  ⟨infinity k, point_rational _ _⟩

private theorem translate (g : Pt) :
    (g • zeroPoint k).val = affine (g.ofConv (GaHopf.X k)) := by
  change (origin k ≫ action g) (IsLocalRing.closedPoint k) = _
  rw [origin_translate]
  rfl

variable (k) in
/-- The orbit of [0:1] is the affine chart of the projective line. -/
theorem affine_orbit :
    Subtype.val '' MulAction.orbit Pt (zeroPoint k) = Set.range (affine (k := k)) := by
  ext p
  constructor
  · rintro ⟨x,⟨g,rfl⟩,rfl⟩
    exact ⟨_,(translate g).symm⟩
  rintro ⟨t,rfl⟩
  let g := toConv (GaHopf.aeval k t)
  refine ⟨g • zeroPoint k,⟨g,rfl⟩,?_⟩
  rw [translate]
  simp [g]

variable (k) in
/-- In Remark 2.3 the closed-orbit statement for unipotent actions
needs the affine hypothesis. The orbit of [0:1] omits [1:0] but has
[1:0] in its Zariski closure inside the rational projective line. -/
theorem remark_2_3_projective [IsAlgClosed k] :
    IsUnipotent k (Ga k) ∧ infinityPoint k ∈ closure (MulAction.orbit Pt (zeroPoint k)) ∧
      infinityPoint k ∉ MulAction.orbit Pt (zeroPoint k) ∧
      ¬ IsClosed (MulAction.orbit Pt (zeroPoint k)) := by
  have hc : infinityPoint k ∈ closure (MulAction.orbit Pt (zeroPoint k)) := by
    rw [closure_subtype,affine_orbit]
    exact infinity_mem _ isClosed_closure (fun t => subset_closure ⟨t,rfl⟩)
  have hn : infinityPoint k ∉ MulAction.orbit Pt (zeroPoint k) := by
    rintro ⟨g,hg⟩
    have he := (translate g).symm.trans (congrArg Subtype.val hg)
    change affine _ = infinity k at he
    rw [affine,infinity,projPoint_base_eq_iff] at he
    obtain ⟨c,hc⟩ := he
    simpa using congrFun hc 1
  exact ⟨ga_unipotent k,hc,hn,fun h => hn (h.closure_eq ▸ hc)⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy.ProjectiveLine
