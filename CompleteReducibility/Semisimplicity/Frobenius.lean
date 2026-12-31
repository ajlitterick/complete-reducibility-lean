import ReductiveReps.HighestWeight.PAdic
import ReductiveReps.HighestWeight.RestrictedReduction
import ReductiveReps.SmallDimension.RestrictedHeight
import CompleteReducibility.Semisimplicity.SerreForward

/-! # Frobenius-twisted restricted factors of small dimension -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u v
namespace AlgebraicGeometry.GroupScheme.BHMR

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "X" => CharLattice k I
local notation "D" => weylRootDatum I hr hT
local notation "ev" => Spec.mapMulEquiv (R := k) (S := A) (T := k)

theorem two_le_of_label {lam : X} (h : IsHighest b ρ lam)
    (hl : ∃ i ∈ b.support, (D).coroot i.1 lam ≠ 0) : 2 ≤ Module.finrank k W := by
  classical
  obtain ⟨i,_,hi⟩ := hl
  let ν := (D).s i.1 • lam
  have hne : lam ≠ ν := by
    intro he
    have hm : (D).coroot i.1 lam • i.val = 0 := by
      unfold ν at he
      rw [(D).s_smul i.2] at he
      exact sub_eq_self.mp he.symm
    have ha := congrArg ((D).coroot i.1) hm
    rw [map_zsmul,(D).coroot_self i.2,map_zero,zsmul_eq_mul] at ha
    change (D).coroot i.1 lam * 2 = 0 at ha
    omega
  have hb := card_le_finrank (ρ := ρ) hT {lam,ν} (by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl | rfl)
    · exact h.ne_bot
    · exact wt_smul_ne_bot _ h.ne_bot)
  simpa [hne] using hb

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem twisted_restricted
    {lam : X} (hρ : IsRational ρ) (hlam : IsHighest b ρ lam) (hres : Restricted b p lam)
    (hd : Module.finrank k W ≤ p) (Y : Subgroup Pt)
    (hc : IsGCompletelyReducible k A (Y.map (ev).toMonoidHom)) (r : ℕ) :
    ((twistRep p r ρ).restrict Y).IsSemisimpleRepresentation := by
  have hs := hρ.semisimple_restrict_of_belowSerreBound (LowHeight.restricted_bound hρ hlam hres hd) hc
  exact (twistSubrepEquiv p r (ρ.restrict Y)).complementedLattice_iff.mp hs

end AlgebraicGeometry.GroupScheme.BHMR
