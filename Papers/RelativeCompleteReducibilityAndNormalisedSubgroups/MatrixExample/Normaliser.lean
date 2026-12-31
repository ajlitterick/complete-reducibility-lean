import AlgGroups.Structure.Subgroups.IntegralComponent
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.MatrixExample.Witness

/-! # The radical and its failure to normalise the connected actor

The matrix description of the radical is intrinsic to the whole subgroup.
In particular the shear of Example 4.10 witnesses failure of normalisation.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
open «GL» Orth

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]
local notation:max "A" => GLHopf k n
local notation:max "S" I:max => ClosedSubgroupScheme.ofHopfIdeal k A I
local notation:max "X" I:max => ClosedSubgroupScheme.pointsSubgroup
  (ClosedSubgroupScheme.identityComponent k A (S I)) (baseSpec k)

/-- The unipotent radical is the group of all identity matrices modified
arbitrarily in the distinguished row off its diagonal. -/
theorem mem_radical_iff (a : n) (g : Matrix.GeneralLinearGroup n k) :
    ofMatrix k g ∈ unipotentRadicalOfPoints (stabiliser k a) ↔
      ∀ i j, i ≠ a ∨ j = a → g.val i j = if i = j then 1 else 0 := by
  rw [stabiliser,unipotentRadicalOfPoints_dynamicParabolic (isReductive_GLScheme k n),
    unipotent_iff]
  constructor
  · rintro ⟨hl,he⟩ i j h
    rcases lt_or_eq_of_le (show lineWeight a i ≤ lineWeight a j by
      unfold lineWeight;split_ifs <;> first | omega | tauto) with h'|h'
    · rw [hl i j h',ite_eq_right (show i ≠ j from fun h => by subst i;omega)]
    · exact he i j h'
  · intro h
    constructor
    · intro i j hij
      rw [h i j (by unfold lineWeight at hij;split_ifs at hij <;> first | omega | tauto),
        ite_eq_right (show i ≠ j from fun h => by subst i;omega)]
    · intro i j hij
      apply h i j
      unfold lineWeight at hij
      split_ifs at hij <;> first | omega | tauto

omit [IsAlgClosed k] in
theorem shear_point_ne_one {a b : n} (h : a ≠ b) :
    ofMatrix k (shear k a) ≠ 1 :=
  fun he => shear_ne_one h ((ofMatrix k).injective (he.trans (map_one _).symm))

theorem not_normalising (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (a : n)
    {x : Pt k n} (hx : x ∈ (S I).pointsSubgroup (baseSpec k))
    (h : ofMatrix k (shear k a) * x * (ofMatrix k (shear k a))⁻¹ ∉
      (S I).pointsSubgroup (baseSpec k)) :
    ¬ unipotentRadicalOfPoints (stabiliser k a) ≤ normalizer (X I) ∧
    ¬ stabiliser k a ≤ normalizer (X I) ∧
    ¬ unipotentRadicalOfPoints (stabiliser k a) ≤ centralizer (X I) := by
  rw [identityComponent_eq_of_domain I]
  have hn : ¬ unipotentRadicalOfPoints (stabiliser k a) ≤ normalizer
      ((S I).pointsSubgroup (baseSpec k)) := fun hh =>
    h ((mem_normalizer_iff.mp (hh (shear_mem_radical a)) x).mp hx)
  exact ⟨hn,fun hl => hn ((radical_normal a).1.trans hl),
    fun hl => hn (hl.trans (centralizer_le_normalizer _))⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
