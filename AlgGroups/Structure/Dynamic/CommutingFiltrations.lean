import AlgGroups.Structure.Dynamic.WeightFiltration
import AlgGroups.Structure.Dynamic.ParabolicsInParabolic
import AlgGroups.Structure.Kempf.StateFunction
import AlgGroups.Structure.Roots

/-!
# Weight filtrations of commuting cocharacters

Let `G = Spec A` be an affine algebraic group over an algebraically closed field `k`.

* `mem_parSubgroup_iff_wtFil`: `P_c(k)` is the stabiliser of the weight filtration `wtFil c` of `k[G]` under right translation.
* `IsJoint`, `joint_induction`: simultaneous weight vectors for a commuting family of cocharacters.
* `exists_sum_cocharacter`: let `ν p`, `p` in a finite nonempty set, be cocharacters of a torus `T` of the connected group `G` with the same parabolic subgroup `P`.
  Their sum `μ` has parabolic subgroup `P`, and `wtFil μ n` is spanned by the intersections `⋂ wtFil (ν p) (m p)` with `n ≤ ∑ m p`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped TensorProduct MonObj MonoidalCategory

universe u

namespace AlgebraicGeometry.GroupScheme

namespace WeightFiltration

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]

section Stabiliser

variable [_root_.IsReduced A] [Algebra.FiniteType k A] {c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}

omit [IsAlgClosed k] [_root_.IsReduced A] [Algebra.FiniteType k A] in
private lemma linearMap_ext_wt' {M : Type*} [AddCommGroup M] [Module k M] {f g : A →ₗ[k] M} (h : ∀ i x, IsWt c i x → f x = g x) : f = g := by
  ext x
  rw [← sum_wtProj c x subset_rfl, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => h n _ (isWt_wtProj n x)

/-- `P_c(k)` is the stabiliser of the weight filtration of `c`. -/
theorem mem_parSubgroup_iff_wtFil (g : WithConv (A →ₐ[k] k)) :
    g ∈ parSubgroup k k c ↔ ∀ i, ∀ x ∈ wtFil c i, rightTransAlgHom g x ∈ wtFil c i := by
  constructor
  · intro hg i x hx
    have := rightConv_mem_wtFil (f := g.ofConv.toLinearMap) ((killsIdeal_parabolic_iff k g).2 hg) hx
    rwa [rightConv_point] at this
  · intro h
    rw [mem_parSubgroup_iff]
    intro a m hm
    have h1 : g.ofConv.toLinearMap ∘ₗ dynCoeffLin c m = 0 := by
      refine linearMap_ext_wt' (c := c) fun i x hx => ?_
      have h2 := wtProj_rightConv g.ofConv.toLinearMap hx m
      rw [rightConv_point] at h2
      have h3 : wtProj c (i + m) (rightTransAlgHom g x) = 0 := mem_wtFil.1 (h i x (hx.mem_wtFil le_rfl)) _ (by omega)
      rw [← counit_rightConv, ← h2]
      change Coalgebra.counit (R := k) (wtProj c (i + m) (rightTransAlgHom g x)) = _
      rw [h3, map_zero]; rfl
    exact LinearMap.congr_fun h1 a

/-- The parabolic subgroup is determined by the weight filtration. -/
theorem parSubgroup_eq_of_wtFil (h : ∀ i, wtFil c i = wtFil d i) : parSubgroup k k c = parSubgroup k k d := by
  ext g
  rw [mem_parSubgroup_iff_wtFil, mem_parSubgroup_iff_wtFil]
  simp only [h]

/-- The ideal of `P_c` is determined by its points. -/
theorem dynamicParabolicIdeal_eq_of_parSubgroup (h : parSubgroup k k c = parSubgroup k k d) : dynamicParabolicIdeal k A c = dynamicParabolicIdeal k A d := by
  have h1 := isReduced_dynamicParabolic (A := A) c
  have h2 := isReduced_dynamicParabolic (A := A) d
  exact le_antisymm (le_of_forall_killsIdeal (k := k) _ _ fun g hg => (killsIdeal_parabolic_iff k g).2 (h ▸ (killsIdeal_parabolic_iff k g).1 hg))
    (le_of_forall_killsIdeal (k := k) _ _ fun g hg => (killsIdeal_parabolic_iff k g).2 (h ▸ (killsIdeal_parabolic_iff k g).1 hg))

end Stabiliser

section Joint

/-- The weight projections of `d` preserve the weight spaces of `c` if `c` and `d` commute. -/
theorem IsWt.wtProj_commute {c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t = cocharEval (k := k) d t * cocharEval (k := k) c s)
    {i : ℤ} {x : A} (hx : IsWt c i x) (n : ℤ) : IsWt c i (wtProj d n x) := by
  refine isWt_of_forall fun t => ?_
  have h1 : cocharConj (cocharEval (k := k) c t) d = d := cocharacter_ext_cocharEval fun s => by
    rw [cocharEval_cocharConj, hcd t s, mul_inv_cancel_right]
  have h2 := wtProj_cocharConj (c := d) (cocharEval (k := k) c t) n (rightTransAlgHom (cocharEval (k := k) c t) x)
  have h3 : rightTransAlgHom (cocharEval (k := k) c t)⁻¹ (rightTransAlgHom (cocharEval (k := k) c t) x) = x := by
    rw [← AlgHom.comp_apply, ← rightTransAlgHom_mul, inv_mul_cancel, rightTransAlgHom_one]; rfl
  rw [h1, h3, hx.rightTrans t, map_smul] at h2
  exact h2.symm

variable {κ : Type*} (ν : κ → Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

/-- The cocharacters `ν p` commute pairwise. -/
def CommuteFamily : Prop :=
  ∀ p q, ∀ s t : kˣ, cocharEval (k := k) (ν p) s * cocharEval (k := k) (ν q) t = cocharEval (k := k) (ν q) t * cocharEval (k := k) (ν p) s

variable {ν}

/-- A subspace stable under the weight projections of a finite commuting family is spanned by its simultaneous weight vectors. -/
theorem joint_induction (hν : CommuteFamily ν) (s : Finset κ) {U : Submodule k A} (hU : ∀ p n, ∀ x ∈ U, wtProj (ν p) n x ∈ U) {x : A} (hx : x ∈ U) :
    x ∈ Submodule.span k {z | z ∈ U ∧ ∀ p ∈ s, ∃ n, IsWt (ν p) n z} := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Submodule.subset_span ⟨hx, by simp⟩
  | insert q s hq ih =>
    refine Submodule.span_le.2 ?_ ih
    rintro z ⟨hzU, hz⟩
    rw [← sum_wtProj (ν q) z subset_rfl]
    refine Submodule.sum_mem _ fun n _ => Submodule.subset_span ⟨hU q n z hzU, fun p hp => ?_⟩
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨n, isWt_wtProj n z⟩
    · obtain ⟨i, hi⟩ := hz p hp
      exact ⟨i, hi.wtProj_commute (hν p q) n⟩

lemma wtProj_mem_wtFil_commute {c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t = cocharEval (k := k) d t * cocharEval (k := k) c s)
    {i : ℤ} {x : A} (hx : x ∈ wtFil c i) (n : ℤ) : wtProj d n x ∈ wtFil c i :=
  wtFil_induction (p := fun x => wtProj d n x ∈ wtFil c i) (by simp) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun j x hj hx => (hx.wtProj_commute hcd n).mem_wtFil hj) hx

end Joint

section Sum

variable [Algebra.FiniteType k A] [IsDomain A] (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
include hT

omit [IsDomain A] in
/-- Cocharacters of a torus commute. -/
theorem commute_of_factorsThrough {c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hc : CocharFactorsThrough I c) (hd : CocharFactorsThrough I d) (s t : kˣ) :
    cocharEval (k := k) c s * cocharEval (k := k) d t = cocharEval (k := k) d t * cocharEval (k := k) c s := by
  have h1 := dynamicLeviIdeal_le_of_cocharFactorsThrough ⟨inferInstance, inferInstance, hT⟩ hc
  exact (killsIdeal_dynamicLeviIdeal_iff_commute c _).1 (fun a ha => (cocharFactorsThrough_iff_forall_cocharEval I d).1 hd t a (h1 ha)) s

variable {κ : Type*} {ν : κ → Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}

private lemma exists_partial_sum (hν : ∀ p, CocharFactorsThrough I (ν p)) {P : Ideal A} (hP : ∀ p, dynamicParabolicIdeal k A (ν p) = P)
    {s : Finset κ} (hs : s.Nonempty) :
    ∃ τ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), CocharFactorsThrough I τ ∧ dynamicParabolicIdeal k A τ = P ∧
      ∀ (z : A) (n : κ → ℤ), (∀ p ∈ s, IsWt (ν p) (n p) z) → IsWt τ (∑ p ∈ s, n p) z := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton q => exact ⟨ν q, hν q, hP q, fun z n h => by simpa using h q (by simp)⟩
  | cons q s hq hs ih =>
    obtain ⟨τ, hτI, hτP, hτ⟩ := ih
    obtain ⟨σ, hσ, -⟩ := BMR.exists_cocharacter_mem_dynamicUnipotent_inf_iff τ (ν q) (commute_of_factorsThrough I hT hτI (hν q))
    have hσI : CocharFactorsThrough I σ := (cocharFactorsThrough_iff_forall_cocharEval I σ).2 fun t => by
      rw [hσ]
      exact (mem_killSubgroup_iff I _).1 (mul_mem ((mem_killSubgroup_iff I _).2 ((cocharFactorsThrough_iff_forall_cocharEval I τ).1 hτI t))
        ((mem_killSubgroup_iff I _).2 ((cocharFactorsThrough_iff_forall_cocharEval I _).1 (hν q) t)))
    refine ⟨σ, hσI, ?_, fun z n h => isWt_of_forall fun t => ?_⟩
    · obtain ⟨_, hl⟩ := BMR.cocharFactorsThrough_and_cocharLatticeOf_of_cocharEval I τ (ν q) σ hτI (hν q) 1 fun t => by rw [hσ, pow_one]
      rw [← hτP]
      refine (dynamicParabolicIdeal_eq_dynamicParabolicIdeal_iff I hT σ τ hσI hτI).2 fun α hα => ?_
      have h1 := (dynamicParabolicIdeal_eq_dynamicParabolicIdeal_iff I hT (ν q) τ (hν q) hτI).1 ((hP q).trans hτP.symm) α hα
      rw [hl, one_smul, AddMonoidHom.add_apply]
      omega
    · rw [hσ, rightTransAlgHom_mul, AlgHom.comp_apply, (h q (by simp)).rightTrans t, map_smul,
        (hτ z n fun p hp => h p (by simp [hp])).rightTrans t, smul_smul, Finset.sum_cons, zpow_add₀ t.ne_zero]

/-- **The sum of cocharacters of a torus with the same parabolic subgroup.** -/
theorem exists_sum_cocharacter [Fintype κ] [Nonempty κ] (hν : ∀ p, CocharFactorsThrough I (ν p)) {P : Ideal A} (hP : ∀ p, dynamicParabolicIdeal k A (ν p) = P) :
    ∃ τ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), dynamicParabolicIdeal k A τ = P ∧
      ∀ n, wtFil τ n = Submodule.span k {y | ∃ m : κ → ℤ, n ≤ ∑ p, m p ∧ ∀ p, y ∈ wtFil (ν p) (m p)} := by
  obtain ⟨τ, hτI, hτP, hτ⟩ := exists_partial_sum I hT hν hP (Finset.univ_nonempty (α := κ))
  have hc : CommuteFamily ν := fun p q => commute_of_factorsThrough I hT (hν p) (hν q)
  refine ⟨τ, hτP, fun n => le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)⟩
  · refine Submodule.span_le.2 ?_ (joint_induction hc Finset.univ (fun p j x hx => wtProj_mem_wtFil_commute (commute_of_factorsThrough I hT hτI (hν p)) hx j) hx)
    rintro z ⟨hz, h⟩
    choose m hm using fun p => h p (Finset.mem_univ p)
    have h1 := hτ z m fun p _ => hm p
    by_cases hn : n ≤ ∑ p, m p
    · exact Submodule.subset_span ⟨m, hn, fun p => (hm p).mem_wtFil le_rfl⟩
    · have h2 : z = 0 := by rw [← h1]; exact mem_wtFil.1 hz _ (not_le.1 hn)
      rw [h2]; exact Submodule.zero_mem _
  · rintro y ⟨m, hm, hy⟩
    have hy' : y ∈ ⨅ p, wtFil (ν p) (m p) := (Submodule.mem_iInf _).2 hy
    refine Submodule.span_le.2 ?_ (joint_induction hc Finset.univ (U := ⨅ p, wtFil (ν p) (m p)) (fun p j x hx => (Submodule.mem_iInf _).2 fun q =>
      wtProj_mem_wtFil_commute (hc q p) ((Submodule.mem_iInf _).1 hx q) j) hy')
    rintro z ⟨hz, h⟩
    choose l hl using fun p => h p (Finset.mem_univ p)
    by_cases h0 : z = 0
    · rw [h0]; exact Submodule.zero_mem _
    · refine (hτ z l fun p _ => hl p).mem_wtFil (hm.trans (Finset.sum_le_sum fun p _ => ?_))
      by_contra hlt
      exact h0 ((hl p).symm.trans (mem_wtFil.1 ((Submodule.mem_iInf _).1 hz p) _ (not_le.1 hlt)))

end Sum

end WeightFiltration

end AlgebraicGeometry.GroupScheme
