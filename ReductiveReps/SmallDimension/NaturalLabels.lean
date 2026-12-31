import ReductiveReps.SmallDimension.Coordinates

/-! # The simple coroot labels of the natural module are zero or one -/

open CategoryTheory AlgebraicGeometry WithConv
universe u
namespace AlgebraicGeometry.GroupScheme.BHMR

variable {k : Type u} [Field k] [IsAlgClosed k] {n p : ℕ} [Fact p.Prime] [CharP k p]
  {b : (reductiveRootDatum (glTorusIdeal k n) (glHopf_isReductive k n)
    (isMaxTorusIdeal_glTorus k n)).Base}
local notation "T" => glTorusIdeal k n
local notation "X" => CharLattice k T
local notation "σ" => natural k n
local notation "D" => weylRootDatum T (glHopf_isReductive k n) (isMaxTorusIdeal_glTorus k n)

omit [CharP k p] in
theorem natural_restricted {μ : X} (h : IsHighest b σ μ) : Restricted b p μ := by
  intro i hi
  refine ⟨h.dominant i hi, ?_⟩
  have hp := (Fact.out : p.Prime).one_lt
  have hw := wt_smul_ne_bot ((D).s i.1) h.ne_bot
  rw [(D).s_smul i.2] at hw
  let m := (D).coroot i.1 μ
  let ν := μ - m • i.val
  have he : μ - ν = m • i.val := sub_sub_cancel _ _
  change m < (p : ℤ)
  by_cases hμ : μ = ν
  · have hz := congrArg ((D).coroot i.1) he
    rw [sub_eq_zero.mpr hμ,map_zero,map_zsmul,(D).coroot_self i.2,zsmul_eq_mul] at hz
    change (0 : ℤ) = m * 2 at hz
    omega
  · have hl : m ≤ 1 := Int.le_of_dvd (by decide) (natural_difference h.ne_bot hw hμ he)
    omega

theorem natural_height {μ : X} (h : IsHighest b σ μ) (hd : n ≤ p) :
    serreHeight T (glHopf_isReductive k n) (isMaxTorusIdeal_glTorus k n) b μ < n := by
  simpa using LowHeight.restricted_height_lt_finrank (p := p) (isRational_stdRep _)
    h (natural_restricted h) (by simpa using hd)

end AlgebraicGeometry.GroupScheme.BHMR
