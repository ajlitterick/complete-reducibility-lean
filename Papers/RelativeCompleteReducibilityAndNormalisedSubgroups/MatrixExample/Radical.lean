import AlgGroups.Foundations.GLReductive.Main
import AlgGroups.Structure.Dynamic.SubgroupCocharacters
import AlgGroups.Structure.MatrixGroup.DynamicBlocks
import AlgGroups.Structure.Subgroups.SubgroupClassSurjective
import CompleteReducibility.RelativeCR
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.MatrixExample.Line

/-! # The unipotent radical of the line stabiliser

The radical lies in the contracting group for the two-step flag of
Example 4.10. Its nonidentity elements cannot lie in a Levi subgroup
for that flag. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
open FlagParabolics «GL»

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]
local notation:max "A" => GLHopf k n

/-- One line of weight 1, its opposite of weight -1, and the middle
coordinates of weight 0. -/
def flagWeight (a b i : n) : ℤ := if i = a then 1 else if i = b then -1 else 0

variable (k) in
noncomputable def flagParabolic (a b : n) : Subgroup (Pt k n) :=
  dynamicParabolic k _ (cocharOfWeights k (flagWeight a b))

theorem stabiliser_connected (a : n) :
    IsConnectedClosedPoints ((stabiliser k a).comap
      (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  rw [stabiliser,comap_dynamicParabolic_eq_killSubgroup]
  have : IsDomain A := IsLocalization.Away.isDomain A (show detPoly k n ≠ 0 from by
    intro h
    let φ := (glCounit k n).comp (matToGL k n)
    exact one_ne_zero ((glCounit_detPoly k n).symm.trans
      ((congrArg φ h).trans (map_zero φ))))
  have := isDomain_dynamicParabolic (cocharOfWeights k (lineWeight a))
  exact isConnectedClosedPoints_killSubgroup _

theorem radical_normal (a : n) :
    unipotentRadicalOfPoints (stabiliser k a) ≤ stabiliser k a ∧
    ∀ g ∈ stabiliser k a, ∀ h ∈ unipotentRadicalOfPoints (stabiliser k a),
      g * h * g⁻¹ ∈ unipotentRadicalOfPoints (stabiliser k a) := by
  rw [stabiliser,unipotentRadicalOfPoints_dynamicParabolic (isReductive_GLScheme k n)]
  exact ⟨dynamicUnipotent_le_dynamicParabolic _ _ _,fun _ hg _ hh =>
    dynamicUnipotent_normal_in_parabolic _ _ _ hg hh⟩

omit [IsAlgClosed k] in
theorem unipotent_iff (w : n → ℤ) (x : Matrix.GeneralLinearGroup n k) :
    ofMatrix k x ∈ dynamicUnipotent k A (cocharOfWeights k w) ↔
      (∀ i j, w i < w j → x.val i j = 0) ∧
      (∀ i j, w i = w j → x.val i j = if i = j then 1 else 0) := by
  let y := (GLHopf.pointsEquiv k k n).symm x
  change Spec.mapMulEquiv y ∈ _ ↔ _
  rw [← killsIdeal_unipotent_iff_mem,killsIdeal_dynamicUnipotentIdeal_cocharOfWeights_iff]
  have he (i j : n) : y.ofConv (glX k n i j) = x.val i j :=
    congrArg (fun t : Matrix.GeneralLinearGroup n k => t.val i j)
      ((GLHopf.pointsEquiv k k n).apply_symm_apply x)
  simp only [he]

theorem radical_flag (a b : n) :
    unipotentRadicalOfPoints (stabiliser k a) ≤ unipotentRadicalOfPoints (flagParabolic k a b) := by
  rw [stabiliser,flagParabolic,unipotentRadicalOfPoints_dynamicParabolic (isReductive_GLScheme k n),
    unipotentRadicalOfPoints_dynamicParabolic (isReductive_GLScheme k n)]
  intro x hx
  obtain ⟨g,rfl⟩ := (ofMatrix k).surjective x
  rw [unipotent_iff] at hx ⊢
  constructor
  · intro i j hij
    by_cases h : lineWeight a i = lineWeight a j
    · rw [hx.2 i j h,ite_eq_right (show i ≠ j from fun e => by subst i; omega)]
    · apply hx.1 i j
      unfold lineWeight at *
      unfold flagWeight at hij
      split_ifs at * <;> omega
  · intro i j hij
    apply hx.2 i j
    unfold lineWeight
    unfold flagWeight at hij
    split_ifs at * <;> omega

/-- A nonidentity element in the contracting group rules out relative
complete reducibility for any actor containing the cocharacter. -/
theorem not_cr_of_contracting (K : Ideal A) [K.IsHopfIdeal k]
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough K c)
    (U : Subgroup (Pt k n)) (hu : U ≤ unipotentRadicalOfPoints (dynamicParabolic k A c))
    {x : Pt k n} (hx : x ∈ U) (hne : x ≠ 1) :
    ¬ IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.ofHopfIdeal k A K) U := by
  intro h
  have hr := isReductive_GLScheme k n
  obtain ⟨d,rfl⟩ := (ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff K c).mpr hc
  have hp := hu
  rw [unipotentRadicalOfPoints_dynamicParabolic hr] at hp
  obtain ⟨e,he,hl⟩ := h d (hp.trans (dynamicUnipotent_le_dynamicParabolic _ _ _))
  rw [he,unipotentRadicalOfPoints_dynamicParabolic hr] at hu
  exact hne (mem_bot.mp ((dynamicLevi_inf_dynamicUnipotent k A _).le
    (mem_inf.mpr ⟨hl hx,hu hx⟩)))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
