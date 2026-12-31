import ReductiveReps.LowHeight.HeightProperties

/-!
# Evaluating the Serre height in coordinates

For a simply connected semisimple group, an additive functional on
characters is determined by its values on the simple roots.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
local notation "X" => CharLattice k I

theorem height_formula (hsc : IsSimplyConnected I hr hT) (b : (reductiveRootDatum I hr hT).Base)
    (N : ℤ) (f : CharLattice k I → ℤ) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ i ∈ b.support, f i.1 = N * 2) (μ : CharLattice k I) :
    N * serreHeight I hr hT b μ = f μ := by
  classical
  have := moduleFinite_charLattice I hT.isTorus
  let g : X →+ ℤ :=
    { toFun := fun x => N * serreHeight I hr hT b x - f x
      map_zero' := by have h := hadd 0 0; simp at h; simp [h]
      map_add' := fun x y => by simp only [height_add,hadd]; ring }
  have hz (i : b.support) : g i.1.1 = 0 :=
    sub_eq_zero.mpr (by rw [height_simple i.2,hs i.1 i.2])
  apply sub_eq_zero.mp
  change g μ = 0
  by_contra hn
  let v : Option b.support → X := fun i => i.elim μ fun j => j.1.1
  have hv : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_option] at hc
    have h0 : c none = 0 := by
      have h := congrArg g hc
      rw [map_add,map_zsmul,map_sum,Finset.sum_eq_zero fun i _ => by
        rw [map_zsmul,show g (v (some i)) = 0 from hz i,smul_zero],add_zero,map_zero,
        smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_right hn
    rw [h0,zero_smul,zero_add] at hc
    have hi : LinearIndependent ℤ (fun j : b.support => j.1.1) := b.linearIndepOn_root
    rintro (_ | i)
    · exact h0
    · exact Fintype.linearIndependent_iff.mp hi (fun j => c (some j)) hc i
  have h := hv.fintype_card_le_finrank
  rw [Fintype.card_option,Fintype.card_coe,
    finrank_charLattice_of_hasFundamental (HasFundamental.of_isSimplyConnected (b := b) hsc)
      hsc.isSemisimpleGroup] at h
  omega

end AlgebraicGeometry.GroupScheme.LowHeight
