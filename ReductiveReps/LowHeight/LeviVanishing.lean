import ReductiveReps.LowHeight.SimpleReduction
import ReductiveReps.SmallModules.Preliminaries

/-!
# Restriction of a translated pair to a proper Levi subgroup

A translation by a multiple of a fundamental weight has zero labels
on the complementary Levi. When the difference has no coefficient at
the corresponding simple root, the pair restricts to this Levi. Its
height bound there uses the original lower weight.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
local notation "X" => CharLattice k I
local notation "Φ" => rootSet I hT.isTorus
local notation "D" => weylRootDatum I hr hT
local notation:max "H" μ:max => serreHeight I hr hT b μ

open Classical in
theorem height_zero_of_labels {μ : X}
    (h : ∀ i ∈ b.support, (D).coroot i.1 μ = 0) : H μ = 0 := by
  unfold serreHeight
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨c,_,hc⟩ := exists_coroot_eq_sum (hred := hr) (Finset.mem_filter.mp hi).2
  rw [hc]
  exact Finset.sum_eq_zero fun j _ => by rw [h _ j.2,mul_zero]

set_option maxHeartbeats 800000 in
theorem eq_of_vanishing {p n : ℕ} (ih : Smaller k p n) (hn : Nat.card (rootSet I hT.isTorus) ≤ n)
    {a : Φ} (ha : a ∈ b.support) {μ η ν : X} (hμ : Dominant b μ)
    (hη : ∀ i ∈ b.support, i ≠ a → (D).coroot i.1 η = 0)
    (h : Linked b (μ + η) ν) (hb : H μ + H (ν - (μ + η)) < p)
    (hz : ∀ y : CocharLattice k I, (∀ i ∈ b.support, i ≠ a → y i.1 = 0) →
      y (ν - (μ + η)) = 0) : μ + η = ν := by
  classical
  obtain ⟨c,hc,hS⟩ := exists_cochar_vanishing_on I hr hT b {j | j.1 ≠ a}
  have hc0 : ∀ i ∈ b.support, 0 ≤ cocharLatticeOf I c hc i.1 := fun i hi => (hS ⟨i,hi⟩).1
  obtain ⟨hdL,hrL⟩ := isReductive_dynamicLevi hr c
  let L := dynamicLeviIdeal k A c
  have hLI : L ≤ I := (dynamicLeviIdeal_le_iff_cocharFactorsThrough c hT).2 hc
  have : Algebra.FiniteType k (A ⧸ L) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hTL := hT.map_mk L hLI
  have := hTL.isHopfIdeal
  have := hTL.isDomain
  obtain ⟨b',hb'⟩ := exists_leviBase (b := b) hrL hTL hc rfl hLI hc0
  let E := subquotCharEquiv (k := k) L I hLI
  have hcm := hz (cocharLatticeOf I c hc) (fun i hi => (hS ⟨i,hi⟩).2.mpr)
  rw [map_sub,sub_eq_zero] at hcm
  have hL := h.levi (hredC := hrL) (hTC := hTL) hc rfl hLI hc0 (b' := b')
    (fun i hi => by
      obtain ⟨j,hj,_,he⟩ := (hb' i).mp hi
      rw [he]
      exact mem_posCone_of_simple hj) hcm.symm
  obtain ⟨hle,hiso⟩ := isRootIso_levi I hr hT c hc L rfl hLI hrL hTL
  have hlt : Nat.card (rootSet _ hTL.isTorus) < n := by
    have := finite_rootSet_subtype I hT
    apply lt_of_lt_of_le _ hn
    rw [← Nat.card_congr (hiso.1.equiv _),Nat.card_coe_set_eq,← Set.ncard_univ]
    exact Set.ncard_lt_ncard ⟨Set.subset_univ _,fun he =>
      (hS ⟨a,ha⟩).2.mp (he (Set.mem_univ a)) rfl⟩
  let H' := serreHeight _ hrL hTL b'
  have hH : H' (E.symm μ) ≤ H μ := by
    have he : E.symm μ = charLatticeRes (Bialgebra.Quotient.mkBialgHom (R := k) L)
        I _ hle μ := E.injective ((E.apply_symm_apply μ).trans
      (subquotCharEquiv_charLatticeRes (hT := hT) hLI hle μ).symm)
    rw [he,height_eq hμ]
    exact (height_le _).trans (maxHeight_pull hiso _)
  have h0 : H' (E.symm η) = 0 := by
    apply height_zero_of_labels
    intro i hi
    obtain ⟨j,hj,hc',he⟩ := (hb' i).mp hi
    rw [coroot_subquot (hred := hr) (hT := hT) hLI i.2,he]
    change (D).coroot j.1 (E (E.symm η)) = 0
    rw [E.apply_symm_apply]
    exact hη j hj ((hS ⟨j,hj⟩).2.mp hc')
  have heq : ∀ x ∈ posCone b', H' x = H (E x) := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      obtain ⟨j,hj,_,he⟩ := (hb' i).mp hi
      rw [show E i.1 = _ from he,height_simple hj]
      exact height_simple hi
    | zero => simp [H']
    | add x y _ _ hx hy =>
      unfold H' at *
      rw [map_add,height_add,height_add,hx,hy]
  apply E.symm.injective
  apply ih hlt b' hL
  change H' (E.symm ν) < p
  have he := heq _ hL.sub_mem
  change H' (E.symm ν - E.symm (μ + η)) = H (E (E.symm ν - E.symm (μ + η))) at he
  unfold H' at *
  rw [height_sub,map_sub,E.apply_symm_apply,E.apply_symm_apply,map_add,height_add,h0] at he
  omega

end AlgebraicGeometry.GroupScheme.LowHeight
