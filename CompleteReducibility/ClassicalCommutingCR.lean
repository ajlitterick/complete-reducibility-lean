/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.CitedCommuting
import CompleteReducibility.ClassicalFormsCR
import CompleteReducibility.CommutingReductive
import CompleteReducibility.IsogenyCommutingCR
import CompleteReducibility.SimpleFactorIrreducible
import CompleteReducibility.SpecialLinearCR
import ReductiveReps.CommutingOperators

/-!
# Products of commuting completely reducible subgroups of classical groups

* `isSemisimpleRepresentation_sup_of_commute`: if `k^n` is semisimple for two commuting subgroups of `GL_n(k)`, then it is semisimple for their product.
* `isSemisimpleGroup_of_finrank`: a connected reductive group whose root system has rank `dim T` is semisimple.
* `commutingConnectedProductGCR_sl`, `commutingConnectedProductGCR_sp`, `commutingConnectedProductGCR_so`: the product of two commuting connected completely
  reducible subgroups of `SL_n`, and of `Sp(V)` and `SO(V)` for `char k ≠ 2`, is completely reducible.
* `commutingConnectedProductGCR_of_isClassical`: the same for each semisimple group with irreducible root system of classical type, with `char k ≠ 2` in types
  `B`, `C`, `D`.
* `classicalFactorCommutingGCR`: the named proposition `ClassicalFactorCommutingGCR k` holds (M. Bate, B. Martin, G. Röhrle, *Complete reducibility and
  commuting subgroups*, J. reine angew. Math. 621 (2008), Theorem 4.6).
-/

open CategoryTheory AlgebraicGeometry WithConv ClassicalForms
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme


variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Linear algebra -/

section LinearAlgebra

variable {n : Type} [Fintype n] [DecidableEq n]

omit [IsAlgClosed k] in
theorem isSemisimpleRepresentation_iff_isSemisimpleFor (H : Subgroup (Matrix.GeneralLinearGroup n k)) :
    (GL.representation k H).IsSemisimpleRepresentation ↔
      ReductiveReps.IsSemisimpleFor {f : Module.End k (n → k) | ∃ h ∈ H, f = Matrix.mulVecLin (h : Matrix n n k)} := by
  rw [← GL.isLinearlyCompletelyReducible_iff_isSemisimpleRepresentation]
  have key : ∀ W : Submodule k (n → k), (∀ h : H, ∀ w ∈ W, ((GL.toLinearEquivHom k n).comp H.subtype) h w ∈ W) ↔
      ∀ f ∈ {f : Module.End k (n → k) | ∃ h ∈ H, f = Matrix.mulVecLin (h : Matrix n n k)}, ∀ v ∈ W, f v ∈ W := fun W =>
    ⟨by rintro h _ ⟨g, hg, rfl⟩ v hv; exact h ⟨g, hg⟩ v hv, fun h g w hw => h _ ⟨g.1, g.2, rfl⟩ w hw⟩
  unfold GL.IsLinearlyCompletelyReducible IsLinearlyCompletelyReducible ReductiveReps.IsSemisimpleFor
  simp only [key]

/-- **Two commuting subgroups of `GL_n(k)`**: if `k^n` is semisimple for each, then it is semisimple for the subgroup which they generate. -/
theorem isSemisimpleRepresentation_sup_of_commute {H₁ H₂ : Subgroup (Matrix.GeneralLinearGroup n k)} (hc : ∀ x ∈ H₁, ∀ y ∈ H₂, Commute x y)
    (h1 : (GL.representation k H₁).IsSemisimpleRepresentation) (h2 : (GL.representation k H₂).IsSemisimpleRepresentation) :
    (GL.representation k (H₁ ⊔ H₂)).IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleFor] at h1 h2 ⊢
  have h := h1.union h2 (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ v
    have h3 : (x : Matrix n n k) * y = y * x := congrArg Units.val (hc x hx y hy).eq
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, h3])
  have key : ∀ W : Submodule k (n → k),
      (∀ f ∈ {f : Module.End k (n → k) | ∃ h ∈ H₁, f = Matrix.mulVecLin (h : Matrix n n k)} ∪
        {f : Module.End k (n → k) | ∃ h ∈ H₂, f = Matrix.mulVecLin (h : Matrix n n k)}, ∀ v ∈ W, f v ∈ W) ↔
      ∀ f ∈ {f : Module.End k (n → k) | ∃ h ∈ H₁ ⊔ H₂, f = Matrix.mulVecLin (h : Matrix n n k)}, ∀ v ∈ W, f v ∈ W := by
    intro W
    constructor
    · rintro hW _ ⟨g, hg, rfl⟩
      let S : Subgroup (Matrix.GeneralLinearGroup n k) :=
        { carrier := {g | (∀ v ∈ W, Matrix.mulVecLin (g : Matrix n n k) v ∈ W) ∧ ∀ v ∈ W, Matrix.mulVecLin ((g⁻¹ : Matrix.GeneralLinearGroup n k) : Matrix n n k) v ∈ W}
          one_mem' := by simp
          mul_mem' := by
            rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
            refine ⟨fun v hv => ?_, fun v hv => ?_⟩
            · rw [Units.val_mul, Matrix.mulVecLin_mul]; exact ha _ (hb v hv)
            · rw [mul_inv_rev, Units.val_mul, Matrix.mulVecLin_mul]; exact hb' _ (ha' v hv)
          inv_mem' := by
            rintro a ⟨ha, ha'⟩
            exact ⟨ha', by rw [inv_inv]; exact ha⟩ }
      have hS : H₁ ⊔ H₂ ≤ S := sup_le
        (fun x hx => ⟨hW _ (Or.inl ⟨x, hx, rfl⟩), hW _ (Or.inl ⟨x⁻¹, inv_mem hx, rfl⟩)⟩)
        (fun x hx => ⟨hW _ (Or.inr ⟨x, hx, rfl⟩), hW _ (Or.inr ⟨x⁻¹, inv_mem hx, rfl⟩)⟩)
      exact (hS hg).1
    · rintro hW _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact hW _ ⟨x, le_sup_left (a := H₁) hx, rfl⟩
      · exact hW _ ⟨x, le_sup_right (b := H₂) hx, rfl⟩
  intro N hN
  obtain ⟨N', h4, h5⟩ := h N ((key N).2 hN)
  exact ⟨N', (key N').1 h4, h5⟩

/-- If complete reducibility in a connected closed subgroup `G` of `GL_n` is semisimplicity on `k^n`, then the product of two commuting connected
`G`-completely reducible subgroups is `G`-completely reducible. -/
theorem commutingConnectedProductGCR_of_isSemisimple_iff (I : Ideal (GLHopf k n)) [I.IsHopfIdeal k] [IsDomain (GLHopf k n ⧸ I)]
    (h : ∀ (K' : Ideal (GLHopf k n ⧸ I)) [K'.IsHopfIdeal k],
      IsCRInClosed k n I K' ↔ (GL.representation k (pullMatrixGroup k n I K')).IsSemisimpleRepresentation) :
    CommutingConnectedProductGCR k (GLHopf k n ⧸ I) := by
  intro K₁ K₂ _ _ _ _ hc h1 h2
  have hd1 : IsDomain ((GLHopf k n ⧸ I) ⧸ K₁) := Ideal.Quotient.isDomain K₁
  have hd2 : IsDomain ((GLHopf k n ⧸ I) ⧸ K₂) := Ideal.Quotient.isDomain K₂
  obtain ⟨-, hcl⟩ := isDomain_vanishingIdeal_sup (k := k) K₁ K₂
  have hK : killSubgroup (k := k) (vanishingIdeal k (GLHopf k n ⧸ I) (killSubgroup (k := k) K₁ ⊔ killSubgroup (k := k) K₂)) =
      killSubgroup (k := k) K₁ ⊔ killSubgroup (k := k) K₂ := by
    refine le_antisymm (fun x hx => hcl x ((mem_killSubgroup_iff _ _).1 hx)) fun x hx => ?_
    rw [mem_killSubgroup_iff]
    exact fun a ha => (mem_vanishingIdeal_iff k _ _ _).1 ha x hx
  have h3 := (h (vanishingIdeal k (GLHopf k n ⧸ I) (killSubgroup (k := k) K₁ ⊔ killSubgroup (k := k) K₂))).2 (by
    unfold pullMatrixGroup
    rw [hK, Subgroup.map_sup, Subgroup.map_sup]
    refine isSemisimpleRepresentation_sup_of_commute ?_ ((h K₁).1 h1) ((h K₂).1 h2)
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ((hc x hx y hy).map _).map _)
  unfold IsCRInClosed at h3
  rwa [hK] at h3

/-- `SL_n`. -/
theorem commutingConnectedProductGCR_sl (n : ℕ) : CommutingConnectedProductGCR k (GLHopf k (Fin n) ⧸ slGroupIdeal k (Fin n)) :=
  commutingConnectedProductGCR_of_isSemisimple_iff _ fun K' _ => SpecialLinear.isCRInClosed_slGroupIdeal_iff K'

/-- `Sp(V)`, `char k ≠ 2`. -/
theorem commutingConnectedProductGCR_sp (h2 : (2 : k) ≠ 0) {ω : LinearMap.BilinForm k (n → k)} (hω : ω.IsAlt) (hnd : ω.Nondegenerate) :
    CommutingConnectedProductGCR k (GLHopf k n ⧸ spIdeal k n ω) :=
  have := isDomain_sp hω hnd
  commutingConnectedProductGCR_of_isSemisimple_iff _ fun K' _ => FormsCR.isCRInClosed_spIdeal_iff h2 ω hω hnd K'

/-- `SO(V)`, `char k ≠ 2`. -/
theorem commutingConnectedProductGCR_so (h2 : (2 : k) ≠ 0) {q : QuadraticForm k (n → k)} (hnd : q.polarBilin.Nondegenerate) :
    CommutingConnectedProductGCR k (GLHopf k n ⧸ soIdeal k n q) :=
  commutingConnectedProductGCR_of_isSemisimple_iff _ fun K' _ => FormsCR.isCRInClosed_soIdeal_iff h2 q hnd K'

end LinearAlgebra

/-! ### Semisimplicity from the rank -/

section Rank

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- A group of Dynkin type `t` with `X(T) ≃ ℤ^r`, `r = rank t`, is semisimple. -/
theorem isSemisimpleGroup_of_finrank {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)}
    {hT : IsMaxTorusIdeal k A I} {t : SimpleDynkinType} (ht : IsOfDynkinType I hred hT t) (φ : CharLattice k I ≃+ (Fin t.rank → ℤ)) :
    IsSemisimpleGroup I hred hT := by
  classical
  obtain ⟨b, e, -⟩ := ht
  have hli : LinearIndependent ℤ fun i : Fin t.rank => (reductiveRootDatum I hred hT).coroot (e i) :=
    b.linearIndepOn_coroot.linearIndependent.comp e e.injective
  let c : Fin t.rank → CocharLattice k I := fun i => (reductiveRootDatum I hred hT).coroot (e i)
  let M : Matrix (Fin t.rank) (Fin t.rank) ℤ := fun i j => c i (φ.symm (Pi.single j 1))
  have hexp : ∀ x : CharLattice k I, x = ∑ j, φ x j • φ.symm (Pi.single j 1) := fun x => by
    apply φ.injective
    rw [map_sum]
    simp only [map_zsmul, AddEquiv.apply_symm_apply]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hval : ∀ (y : CocharLattice k I) x, y x = ∑ j, y (φ.symm (Pi.single j 1)) * φ x j := fun y x => by
    conv_lhs => rw [hexp x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, smul_eq_mul, mul_comm]
  intro x hx
  by_contra hne
  have h1 : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨φ x, fun h => hne (φ.map_eq_zero_iff.1 h), by
    ext i
    exact (hval (c i) x).symm.trans (hx _)⟩
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h1
  have h3 : (∑ i, v i • c i) = 0 := AddMonoidHom.ext fun y => by
    rw [hval]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h2 : (∑ i, v i • c i) (φ.symm (Pi.single j 1)) = 0 := by
      have := congrFun hv0 j
      simpa [Matrix.vecMul, dotProduct, M] using this
    rw [h2, zero_mul]
  exact hv (funext fun i => Fintype.linearIndependent_iff.1 hli v h3 i)

end Rank

/-! ### Semisimple groups of classical type -/

section Classical

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

omit [IsAlgClosed k] in
theorem polarBilin_nondegenerate_of_isNonsingular {V : Type*} [AddCommGroup V] [Module k V] (h2 : (2 : k) ≠ 0) {q : QuadraticForm k V}
    (hq : q.IsNonsingular) : q.polarBilin.Nondegenerate := by
  have h : ∀ v, q.polarBilin v = 0 → v = 0 := fun v hv => hq v (by
    have h1 := LinearMap.congr_fun hv v
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat, LinearMap.zero_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_left h2) hv
  refine ⟨fun x hx => h x (LinearMap.ext hx), fun x hx => h x (LinearMap.ext fun y => ?_)⟩
  rw [LinearMap.zero_apply, ← hx y]
  exact QuadraticMap.polar_comm q x y

section Models

variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  (hss : IsSemisimpleGroup I hred hT) {n : ℕ}

include hss

/-- Type `A_n`, in every characteristic. -/
theorem commutingConnectedProductGCR_of_typeA (ht : IsOfDynkinType I hred hT (.A n)) : CommutingConnectedProductGCR k A := by
  obtain ⟨J, hJ⟩ := exists_isMaxTorusIdeal (k := k) (GLHopf k (Fin (n + 1)) ⧸ slGroupIdeal k (Fin (n + 1)))
  have := hJ.isHopfIdeal
  have := hJ.isDomain
  have hs : IsSemisimpleGroup J (isReductive_sl k (n + 1)) hJ :=
    eq_zero_of_coroot_eq_zero_of_isSimplyConnected J _ hJ (isSimplyConnected_sl_of_isMaxTorus n hJ)
  exact commutingConnectedProductGCR_of_sameType hs (isOfDynkinType_sl_of_isMaxTorus n hJ) hss ht (commutingConnectedProductGCR_sl (n + 1))

/-- Type `B_n`, `char k ≠ 2`. -/
theorem commutingConnectedProductGCR_of_typeB (h2 : (2 : k) ≠ 0) (hn : 1 ≤ n) (ht : IsOfDynkinType I hred hT (.B n)) :
    CommutingConnectedProductGCR k A := by
  have hq := qB_nonsingular (Fin n) k
  have hc : Fintype.card (Option (Fin n ⊕ Fin n)) = 2 * n + 1 := by simp; omega
  obtain ⟨J, hJ⟩ := exists_isMaxTorusIdeal (k := k) (GLHopf k _ ⧸ soIdeal k _ (qB (Fin n) k))
  have := hJ.isHopfIdeal
  have := hJ.isDomain
  obtain ⟨φ, -⟩ := exists_charLattice_equiv_so_odd hq hc hJ
  have h3 := isOfDynkinType_so_odd hq hc hn hJ
  exact commutingConnectedProductGCR_of_sameType (isSemisimpleGroup_of_finrank h3 φ) h3 hss ht
    (commutingConnectedProductGCR_so h2 (polarBilin_nondegenerate_of_isNonsingular h2 hq))

/-- Type `C_n`, `char k ≠ 2`. -/
theorem commutingConnectedProductGCR_of_typeC (h2 : (2 : k) ≠ 0) (hn : 1 ≤ n) (ht : IsOfDynkinType I hred hT (.C n)) :
    CommutingConnectedProductGCR k A := by
  have hω : (ωStd (Fin n) k).IsAlt := ωStd_isAlt n
  have hnd : (ωStd (Fin n) k).Nondegenerate := ⟨fun x hx => ωStd_separating n hx, fun x hx => ωStd_separating n fun y => by
    exact neg_eq_zero.1 ((LinearMap.BilinForm.IsAlt.neg_eq hω x y).trans (hx y))⟩
  have hc : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; omega
  have := isDomain_sp hω hnd
  obtain ⟨J, hJ⟩ := exists_isMaxTorusIdeal (k := k) (GLHopf k _ ⧸ spIdeal k _ (ωStd (Fin n) k))
  have := hJ.isHopfIdeal
  have := hJ.isDomain
  have hs : IsSemisimpleGroup J (isReductive_sp hω hnd) hJ :=
    eq_zero_of_coroot_eq_zero_of_isSimplyConnected J _ hJ (isSimplyConnected_sp_of_card hω hnd hc hn hJ)
  exact commutingConnectedProductGCR_of_sameType hs (isOfDynkinType_sp_of_card hω hnd hc hn hJ) hss ht (commutingConnectedProductGCR_sp h2 hω hnd)

/-- Type `D_n`, `char k ≠ 2`. -/
theorem commutingConnectedProductGCR_of_typeD (h2 : (2 : k) ≠ 0) (hn : 2 ≤ n) (ht : IsOfDynkinType I hred hT (.D n)) :
    CommutingConnectedProductGCR k A := by
  have hq := qD_nonsingular (Fin n) k
  have hc : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; omega
  obtain ⟨J, hJ⟩ := exists_isMaxTorusIdeal (k := k) (GLHopf k _ ⧸ soIdeal k _ (qD (Fin n) k))
  have := hJ.isHopfIdeal
  have := hJ.isDomain
  obtain ⟨φ, -⟩ := exists_charLattice_equiv_so_even hq hc hJ
  have h3 := isOfDynkinType_so_even hq hc hn hJ
  exact commutingConnectedProductGCR_of_sameType (isSemisimpleGroup_of_finrank h3 φ) h3 hss ht
    (commutingConnectedProductGCR_so h2 (polarBilin_nondegenerate_of_isNonsingular h2 hq))

/-- **Commuting products in semisimple groups of classical type** (Bate–Martin–Röhrle 2008, Theorem 4.6). -/
theorem commutingConnectedProductGCR_of_isClassical {t : SimpleDynkinType} (ht : IsOfDynkinType I hred hT t) (hcan : t.IsCanonical)
    (hcl : t.IsClassical) (hp : t.IsGoodChar (ringChar k) ∨ 3 < ringChar k) : CommutingConnectedProductGCR k A := by
  have two : t.IsBadPrime 2 → (2 : k) ≠ 0 := fun hb => FormsCR.two_ne_zero_of_ringChar fun h => by
    rcases hp with hp | hp
    · exact hp (by rw [h]; exact hb)
    · omega
  cases t with
  | A n => exact commutingConnectedProductGCR_of_typeA hss ht
  | B n => exact commutingConnectedProductGCR_of_typeB hss (two rfl) (le_trans (by norm_num) (show 2 ≤ n from hcan)) ht
  | C n => exact commutingConnectedProductGCR_of_typeC hss (two rfl) (le_trans (by norm_num) (show 3 ≤ n from hcan)) ht
  | D n => exact commutingConnectedProductGCR_of_typeD hss (two rfl) (le_trans (by norm_num) (show 4 ≤ n from hcan)) ht
  | G2 | F4 | E6 | E7 | E8 => exact hcl.elim

end Models

/-- The named proposition `ClassicalFactorCommutingGCR k` holds, so it can always be discharged. -/
theorem classicalFactorCommutingGCR (k : Type u) [Field k] [IsAlgClosed k] : ClassicalFactorCommutingGCR k := by
  intro B _ _ _ _ hred I _ _ hT b C hcl hp
  obtain ⟨hKred, TK, _, _, hTK, hss, hcan, hty⟩ := exists_isSemisimpleGroup_simpleFactor I hred hT b C
  exact commutingConnectedProductGCR_of_isClassical hss hty hcan hcl hp

end Classical

end GroupScheme
end AlgebraicGeometry
