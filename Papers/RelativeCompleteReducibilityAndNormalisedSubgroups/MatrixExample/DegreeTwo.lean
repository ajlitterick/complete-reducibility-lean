import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.MatrixExample.Example

/-! # Checking the degree-two boundary in Journal Example 4.10

The printed disjunction permits n = 2 in odd characteristic. Here
the isotropic line equals its perpendicular, so the SO₂-cocharacter
already has the whole line stabiliser as its parabolic.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
open FlagParabolics «GL» Orth

variable (k : Type u) [Field k] [IsAlgClosed k]
local notation "a₀" => Sum.inl (0 : Fin 1) (β := Fin 1)
local notation "b₀" => Sum.inr (0 : Fin 1) (α := Fin 1)
local notation "K₀" => ClosedSubgroupScheme.ofHopfIdeal k _ (soD k 1)

/-- The same formula for the line stabiliser in degree two does not
give a relatively completely reducible subgroup. -/
theorem example_4_10_degree_two :
    ¬ IsRelativelyGCompletelyReducible k _ K₀ (stabiliser k a₀) := by
  have hperp : levelGE k (flagWeight a₀ b₀) 0 = line k a₀ := by
    rw [line_eq_positive _ b₀]
    ext v
    rw [mem_levelGE,mem_levelGE]
    apply forall_congr'
    rintro (i|i) <;> rw [Subsingleton.elim i 0] <;> simp [flagWeight]
  have hp : flagParabolic k a₀ b₀ = stabiliser k a₀ := by
    rw [flag_eq,hperp,line_stabiliser]
    simp
  intro h
  have hc := flag_factor_D (k := k) (r := 1)
  obtain ⟨d,hd⟩ := (ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff _ _).mpr hc
  unfold flagParabolic at hp
  rw [← hd] at hp
  obtain ⟨e,he,hl⟩ := h d hp.ge
  have hu := shear_mem_radical (k := k) a₀
  have hx := hl ((radical_normal a₀).1 hu)
  rw [← hp,he,unipotentRadicalOfPoints_dynamicParabolic (isReductive_GLScheme k _)] at hu
  exact shear_point_ne_one (k := k) (show a₀ ≠ b₀ by simp)
    (mem_bot.mp ((dynamicLevi_inf_dynamicUnipotent k _ _).le (mem_inf.mpr ⟨hx,hu⟩)))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.MatrixExample
