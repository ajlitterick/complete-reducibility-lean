import AlgGroups.Structure.Lie.Separability.Basic
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Rotation

/-! # The scalar line of Lie(GL₂³) does not split under the normaliser -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

namespace ThreeBlocks
variable {k : Type u} [Field k] [IsAlgClosed k]
local notation "n" => Fin 6
local notation "A" => GLHopf k n
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "M" => Matrix n n k
local notation "c" => «GL».cocharOfWeights k block
local notation "K" => dynamicLeviIdeal k A c
local notation "L" => pointDerivationKill (k := k) K
local notation "N" => normaliserPoints k K

open PointDerivation

private def first : M := Matrix.diagonal fun i => if block i = 0 then 1 else 0

omit [IsAlgClosed k] in
private theorem total (i j : n) :
    first i j + first (rotate i) (rotate j) + first (rotate (rotate i)) (rotate (rotate j))
      = (1 : M) i j := by
  have hf : ∀ x : n, (block x = 0 ∧ block (rotate x) ≠ 0 ∧ block (rotate (rotate x)) ≠ 0) ∨
      (block x ≠ 0 ∧ block (rotate x) = 0 ∧ block (rotate (rotate x)) ≠ 0) ∨
      (block x ≠ 0 ∧ block (rotate x) ≠ 0 ∧ block (rotate (rotate x)) = 0) := by decide
  by_cases he : i = j
  · subst j
    rcases hf i with ⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩ <;> simp [first,h₀,h₁,h₂]
  · simp [first,he]

/-- The identity matrix is a sum of the three translates of the first
block projector. -/
private theorem sum_of_three :
    ∃ (s : Pt) (_ : s ∈ N) (x : PointDerivation k A) (_ : x ∈ L),
      x + Ad s x + Ad s (Ad s x) = glOfMatrix (1 : M) := by
  obtain ⟨s,hs,h⟩ := rotation (k := k)
  refine ⟨s,hs,glOfMatrix first,(in_lie_iff _).mpr ?_,?_⟩
  · intro i j hij
    exact Matrix.diagonal_apply_ne _ (fun he => hij (congrArg block he))
  · apply glToMatrix_injective
    rw [map_add,map_add,glToMatrix_glOfMatrix]
    ext i j
    rw [Matrix.add_apply,Matrix.add_apply,h,h,h,glToMatrix_glOfMatrix,glToMatrix_glOfMatrix]
    exact total (k := k) i j

/-- Any N-stable complement of the scalar line in Lie K would contain
the sum of the three translates, since the characteristic is three. -/
theorem nonsplit [CharP k 3] : ¬ IsSemisimpleAd K N := by
  let z := glOfMatrix (1 : M)
  have hz : z ∈ L := (in_lie_iff _).mpr fun _ _ hij =>
    Matrix.one_apply_ne (fun e => hij (congrArg block e))
  have hn : z ≠ 0 := fun he => one_ne_zero <|
    (glToMatrix_glOfMatrix (1 : M)).symm.trans ((congrArg glToMatrix he).trans (map_zero _))
  have hf (g : Pt) (v : PointDerivation k A) (hv : v ∈ k ∙ z) : Ad g v = v := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul]
    congr 1
    apply glToMatrix_injective
    rw [glToMatrix_Ad,show glToMatrix z = _ from glToMatrix_glOfMatrix (1 : M),
      mul_one,← ptMatrix_inv,ptMatrix_mul_inv]
  intro hss
  obtain ⟨U,hd,hu,ha⟩ := hss (k ∙ z) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz))
    (fun g _ v hv => (hf g v hv).symm ▸ hv)
  obtain ⟨s,hs,x,hx,e⟩ := sum_of_three (k := k)
  obtain ⟨v,hv,u,hw,rfl⟩ := Submodule.mem_sup.mp (show x ∈ (k ∙ z) ⊔ U by rwa [hu])
  have hv₃ : v + v + v = 0 := by
    have h₃ := congrArg (fun a : k => a • v) (show (3 : k) = 0 from CharP.cast_eq_zero k 3)
    simpa [show (3 : k) = 1+1+1 by norm_num,add_smul] using h₃
  have he : z = u + Ad s u + Ad s (Ad s u) := by
    change glOfMatrix (1 : M) = _
    rw [← e,map_add,hf s v hv,map_add,hf s v hv]
    exact (show _ = v + v + v + (u + Ad s u + Ad s (Ad s u)) by abel).trans
      (by rw [hv₃,zero_add])
  apply hn
  apply Submodule.disjoint_def.mp hd z (Submodule.mem_span_singleton_self z)
  rw [he]
  exact U.add_mem (U.add_mem hw (ha s hs u hw)) (ha s hs _ (ha s hs u hw))

end ThreeBlocks

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
