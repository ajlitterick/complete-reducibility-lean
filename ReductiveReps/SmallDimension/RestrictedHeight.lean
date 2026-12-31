import ReductiveReps.SmallDimension.RestrictedStrings

/-! # Restricted modules of dimension at most p have height below p

Start at the highest weight and reflect along simple roots towards the
opposite chamber. Each reflection of label m drops the height by 2m.
The whole string contributes the intermediate heights in steps of two. -/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
  {p : ℕ} [Fact p.Prime] [CharP k p]
local notation "X" => CharLattice k I
local notation "Φ" => rootSet I hT.isTorus
local notation "D" => weylRootDatum I hr hT
local notation:max "H" μ:max => serreHeight I hr hT b μ
local notation:max "M" μ:max => maxHeight I hr hT μ

private theorem intervening_heights (hρ : IsRational ρ) {μ : X} (h : IsHighest b ρ μ)
    (hres : Restricted b p μ) (hd : Module.finrank k W ≤ p) (n : ℕ)
    (w : WeylGroup k I) (hn : -M μ ≤ H (w • μ) - 2 * n) :
    ∃ ν, wt I ρ ν ≠ ⊥ ∧ H ν = H (w • μ) - 2 * n := by
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hz : n = 0
    · exact ⟨_,wt_smul_ne_bot w h.ne_bot,by simp [hz]⟩
    obtain ⟨i,hi,hpos⟩ := positive_simple (μ := w • μ) (b := b) (by
      rw [maxHeight_smul]; omega)
    by_cases hle : n ≤ (D).coroot i.1 (w • μ)
    · refine ⟨_,extremal_string hρ h hres hd w i hpos n hle,?_⟩
      rw [height_sub,← natCast_zsmul i.val n,height_zsmul,height_simple hi,mul_comm]
    let m := ((D).coroot i.1 (w • μ)).toNat
    have hm : (D).coroot i.1 (w • μ) = m := (Int.toNat_of_nonneg hpos.le).symm
    have he : H (((D).s i.val * w) • μ) - 2 * (↑(n - m) : ℤ) =
        H (w • μ) - 2 * n := by
      rw [mul_smul,(D).s_smul i.2,height_sub,height_zsmul,height_simple hi]
      omega
    rw [← he]
    exact ih _ (by omega) _ (by rwa [he])

theorem restricted_height_lt_finrank (hρ : IsRational ρ) {μ : X} (h : IsHighest b ρ μ)
    (hres : Restricted b p μ) (hd : Module.finrank k W ≤ p) :
    H μ < Module.finrank k W := by
  classical
  by_contra! hge
  have hs (n : Fin (Module.finrank k W + 1)) : ∃ ν, wt I ρ ν ≠ ⊥ ∧ H ν = H μ - 2 * n.val := by
    have hw := intervening_heights hρ h hres hd n.val 1 (by
      rw [one_smul,← height_eq h.dominant]; omega)
    rwa [one_smul] at hw
  choose ν hν he using hs
  have hi : Function.Injective ν := by
    intro i j hij
    apply Fin.ext
    have e := (he i).symm.trans ((congrArg (serreHeight I hr hT b) hij).trans (he j))
    omega
  have hh := card_le_finrank (ρ := ρ) hT (Finset.univ.image ν) (by
    intro _ hm
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    exact hν i)
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at hh
  omega

theorem restricted_bound (hρ : IsRational ρ) {μ : X} (h : IsHighest b ρ μ)
    (hres : Restricted b p μ) (hd : Module.finrank k W ≤ p) :
    BelowSerreBound I hr hT b ρ p :=
  highest_bound h ((restricted_height_lt_finrank hρ h hres hd).trans_le (by exact_mod_cast hd))

end AlgebraicGeometry.GroupScheme.LowHeight
