import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import AlgGroups.Structure.Classical.Linear
import AlgGroups.Structure.Lie.Fixed
import AlgGroups.Structure.Transporter.Cell

/-! # Separability for GL(V)

Commuting with a collection of matrices over the ground field imposes
linear equations on a matrix. A linear section of a square-zero quotient
therefore lifts a centralising matrix, which is again invertible. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  {n : Type} [Fintype n] [DecidableEq n]
local notation:max "A" => GLHopf k n
local notation:max "Pt" T:max => WithConv (A →ₐ[k] T)
local notation:max "X" => glX k n

private theorem gl_kills_iff (H : Subgroup (Pt k)) (x : Pt R) :
    KillsIdeal k A (centraliserPtsIdeal H) x ↔
      ∀ g ∈ H, ∀ i j : n,
        (∑ l : n, g.ofConv (X i l) • x.ofConv (X l j)) =
        ∑ l : n, g.ofConv (X l j) • x.ofConv (X i l) := by
  rw [killsIdeal_centraliserPtsIdeal_iff]
  refine forall_congr' fun g => forall_congr' fun _ => ?_
  rw [mul_inv_eq_iff_eq_mul, ← (GLHopf.pointsEquiv k R n).injective.eq_iff,
    map_mul, map_mul, ← Units.val_inj, Units.val_mul, Units.val_mul, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Algebra.smul_def]
  conv_lhs =>
    rhs
    arg 2
    ext
    rw [mul_comm]
  have ge (a b : n) : (GLHopf.pointsEquiv k R n (ptT R g)).val a b =
      algebraMap k R (g.ofConv (X a b)) :=
    convPost_ofConv_apply k (Algebra.ofId k R) g (X a b)
  simp only [ge]
  rfl

private theorem gl_lift (J : Ideal R) (hJ : J ^ 2 = ⊥) (z : Pt (R ⧸ J)) :
    ∃ (x : Pt R) (s : (R ⧸ J) →ₗ[k] R),
      convPost k A (Ideal.Quotient.mkₐ k J) x = z ∧
      ∀ i j : n, x.ofConv (X i j) = s (z.ofConv (X i j)) := by
  let π := Ideal.Quotient.mkₐ k J
  obtain ⟨s,hs⟩ := π.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Ideal.Quotient.mk_surjective (I := J)))
  let M := Matrix.of fun i j : n => s (z.ofConv (X i j))
  have e : (Ideal.Quotient.mk J).mapMatrix M = (GLHopf.pointsEquiv k (R ⧸ J) n z).val := by
    ext i j
    exact LinearMap.congr_fun hs (z.ofConv (X i j))
  have hdet : IsUnit M.det := by
    apply (IsNilpotent.isUnit_quotient_mk_iff (I := J) ⟨2,hJ⟩).mp
    rw [RingHom.map_det, e]
    exact Matrix.isUnit_det_of_invertible _
  let x := (GLHopf.pointsEquiv k R n).symm (Matrix.GeneralLinearGroup.mk'' M hdet)
  have hx : ∀ i j : n, x.ofConv (X i j) = s (z.ofConv (X i j)) := fun i j =>
    congrArg (fun U : GL n R => U.val i j)
      ((GLHopf.pointsEquiv k R n).apply_symm_apply (Matrix.GeneralLinearGroup.mk'' M hdet))
  refine ⟨x,s,?_,hx⟩
  apply WithConv.ofConv_injective
  apply glHopf_algHom_ext k n
  intro i j
  rw [convPost_ofConv_apply, hx]
  exact LinearMap.congr_fun hs (z.ofConv (X i j))

theorem gl_centraliser_smooth (H : Subgroup (Pt k)) :
    Algebra.FormallySmooth k (A ⧸ centraliserPtsIdeal H) := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro R _ _ J hJ f
  let I := centraliserPtsIdeal H
  let z : Pt (R ⧸ J) := toConv (f.comp (Ideal.Quotient.mkₐ k I))
  have hz : KillsIdeal k A I z := fun a ha => by
    change f (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  obtain ⟨x,s,he,hx⟩ := gl_lift J hJ z
  have hc : KillsIdeal k A I x := by
    apply (gl_kills_iff H x).mpr
    intro g hg i j
    have h := congrArg s ((gl_kills_iff H z).mp hz g hg i j)
    simp only [map_sum, map_smul] at h
    simp only [hx]
    exact h
  refine ⟨Ideal.Quotient.liftₐ I x.ofConv hc, ?_⟩
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro a
  exact (convPost_ofConv_apply k (Ideal.Quotient.mkₐ k J) x a).symm.trans
    (AlgHom.congr_fun (congrArg WithConv.ofConv he) a)

/-- Every subgroup of GL(V) is separable in GL(V). -/
theorem gl_separable [IsAlgClosed k] (H : Subgroup (Pt k)) : IsSeparablePts H := by
  have := gl_centraliser_smooth H
  have hr : (centraliserPtsIdeal H).IsRadical :=
    (Ideal.isRadical_iff_quotient_reduced _).mpr (isReduced_of_formallySmooth (k := k))
  rw [IsSeparablePts, hr.radical, pointDerivationKill_centraliserPtsIdeal]

end AlgebraicGeometry.GroupScheme
