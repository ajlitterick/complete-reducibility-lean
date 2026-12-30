import AlgGroups.Structure.FixedPoints.SteinbergTorsion

/-!
# Generating torus points by cocharacter values

Evaluation of the lattice cocharacter agrees with evaluation of
the geometric cocharacter. A dual basis suffices to generate all
points of the torus. The receiving subgroup need not be closed.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  (I : Ideal A) [I.IsHopfIdeal k] (hT : IsTorus k (Spec[k] (A ⧸ I)))

include hT

/-- Compatibility between the two models of cocharacter evaluation. -/
theorem cocharEval_eq_cocharEvalPoint (c : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough I c) (t : kˣ) :
    cocharEval (k := k) c t = cocharEvalPoint I hT (cocharLatticeOf I c hc) t := by
  let x : killSubgroup (k := k) I := ⟨cocharEval (k := k) c t,
    (mem_killSubgroup_iff I _).mpr ((cocharFactorsThrough_iff_forall_cocharEval I c).mp hc t)⟩
  let z := cocharLatticeOf I c hc
  let y : killSubgroup (k := k) I := ⟨cocharEvalPoint I hT z t,
    (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT z t)⟩
  refine congrArg Subtype.val (show x = y from killSubgroup_ext_charEval I hT ?_)
  intro α
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul α).val
  have he : torusChar I hT a = AddMonoidAlgebra.single α (1 : k) := by
    rw [torusChar_apply, ha, torusCharEquiv_groupLike]
    rfl
  dsimp only [y]
  rw [charEval_cocharEvalPoint]
  apply Units.ext
  rw [charEval_val_eq I hT α x he, Units.val_zpow_eq_zpow_val]
  change (cocharEval (k := k) c t).ofConv a = _
  rw [cocharEval_apply, ← cocharQuot_mk I c hc, ha, cocharQuot_groupLike, laurentEvalT_single]
  exact mul_one _

/-- Basis characters distinguish points of a torus. -/
theorem killSubgroup_ext_of_basis {ι' : Type*} (b : Module.Basis ι' ℤ (CharLattice k I))
    {x y : killSubgroup (k := k) I}
    (he : ∀ i, charEval I hT (b i) x = charEval I hT (b i) y) : x = y := by
  let f (z : killSubgroup (k := k) I) : CharLattice k I →+ Additive kˣ :=
    { toFun := fun α => Additive.ofMul (charEval I hT α z)
      map_zero' := by rw [charEval_zero_left]; rfl
      map_add' := fun α β => by rw [charEval_add_left]; rfl }
  have h : (f x).toIntLinearMap = (f y).toIntLinearMap :=
    b.ext fun i => congrArg Additive.ofMul (he i)
  exact killSubgroup_ext_charEval I hT fun α =>
    congrArg Additive.toMul (LinearMap.congr_fun h α)

/-- Containment of a torus in a point group can be tested on all
cocharacter evaluations, even if the point group is not closed. -/
theorem torus_points_le_iff_cocharEval
    {S : Subgroup (Points (Spec[k] A) (baseSpec k))} :
    (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) ≤ S ↔
      ∀ c : Cocharacter k (Spec[k] A), CocharFactorsThrough I c →
        ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ S := by
  classical
  constructor
  · exact fun h c hc t => h ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mpr
      ((cocharFactorsThrough_iff_forall_cocharEval I c).mp hc t))
  intro h g hg
  obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective g
  let y : killSubgroup (k := k) I := ⟨x, (mem_killSubgroup_iff I _).mpr
    ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I x).mp hg)⟩
  have := free_charLattice I hT
  have := moduleFinite_charLattice I hT
  let b := Module.Free.chooseBasis ℤ (CharLattice k I)
  have aux (s : Finset (Module.Free.ChooseBasisIndex ℤ (CharLattice k I))) :
      ∃ w : killSubgroup (k := k) I, Spec.mapMulEquiv w.val ∈ S ∧
        ∀ i, charEval I hT (b i) w = if i ∈ s then charEval I hT (b i) y else 1 := by
    induction s using Finset.induction with
    | empty =>
      refine ⟨1, by simp, fun i => ?_⟩
      simp [charEval_one_right]
    | insert i s hi ih =>
      obtain ⟨w, hw, he⟩ := ih
      let z := (b.coord i).toAddMonoidHom
      let t := charEval I hT (b i) y
      let v : killSubgroup (k := k) I := ⟨cocharEvalPoint I hT z t,
        (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT z t)⟩
      have hv : Spec.mapMulEquiv v.val ∈ S := by
        obtain ⟨c, hc, hz⟩ := exists_cocharLatticeOf_eq I hT z
        have hm := h c hc t
        rwa [cocharEval_eq_cocharEvalPoint I hT c hc, hz] at hm
      refine ⟨v * w, by rw [Subgroup.coe_mul, map_mul]; exact mul_mem hv hw, fun j => ?_⟩
      rw [charEval_mul_right, he]
      dsimp only [v]
      rw [charEval_cocharEvalPoint]
      by_cases hij : j = i
      · subst j
        simp [z, t, Module.Basis.coord_apply, hi]
      · simp [z, Module.Basis.coord_apply, hij, Ne.symm hij]
  obtain ⟨w, hw, he⟩ := aux Finset.univ
  have hw' : w = y := killSubgroup_ext_of_basis I hT b fun i => by simpa using he i
  rw [hw'] at hw
  exact hw

end AlgebraicGeometry.GroupScheme
