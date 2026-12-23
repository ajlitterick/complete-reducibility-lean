/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.RootOperators
import AlgGroups.Structure.Dynamic.OpenCell

/-!
# Highest weights

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)`, let `y` be a cocharacter of `T` which is not zero on any root, and
let `ρ` be a rational representation. The weight `μ` is a highest weight for `y` (`IsTop`) if `⟨μ, y⟩ > ⟨ν, y⟩` for all other weights `ν`.

* `exists_isTop`: there are regular `y` which separate the weights of `ρ`, and then there is a highest weight.
* `exists_stable_of_isTop`: a vector `v` of highest weight `μ` lies in a submodule whose weight space for `μ` is spanned by `v`.
* `finrank_wt_eq_one_of_isTop`: the highest weight space of a simple module has dimension one.
* `exists_isCompl_of_isTop`: an extension of two simple modules with the same highest weight splits.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- `μ` is the highest weight of `ρ` with respect to `y`. -/
structure IsTop (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (y : CocharLattice k I) (μ : CharLattice k I) : Prop where
  ne_bot : wt I ρ μ ≠ ⊥
  lt : ∀ ν, wt I ρ ν ≠ ⊥ → ν ≠ μ → y ν < y μ

omit [IsDomain (A ⧸ I)] in
omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
theorem IsTop.eq_bot {y : CocharLattice k I} {μ ν : CharLattice k I} (h : IsTop ρ y μ) (h1 : y μ ≤ y ν) (h2 : ν ≠ μ) : wt I ρ ν = ⊥ := by
  by_contra h0
  exact absurd (h.lt ν h0 h2) (not_lt.2 h1)

include hT in
theorem finite_weights [FiniteDimensional k V] (ρ : Representation k (WithConv (A →ₐ[k] k)) V) : {μ | wt I ρ μ ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_wt hT.isTorus (ρ := ρ))

/-- `y` is not zero on the roots and separates the weights of `ρ`. -/
def Separates (hT : IsMaxTorusIdeal k A I) (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (y : CocharLattice k I) : Prop :=
  IsRegularCochar I hT.isTorus y ∧ ∀ μ ν, wt I ρ μ ≠ ⊥ → wt I ρ ν ≠ ⊥ → y μ = y ν → μ = ν

theorem exists_separates [FiniteDimensional k V] (ρ : Representation k (WithConv (A →ₐ[k] k)) V) : ∃ y, Separates hT ρ y := by
  classical
  have hf := finite_weights hT ρ
  let F : Finset (CharLattice k I) := ((finite_rootSet I hT.isTorus).toFinset ∪ (hf.toFinset ×ˢ hf.toFinset).image fun x => x.1 - x.2).erase 0
  obtain ⟨y, hy⟩ := exists_cocharLattice_forall_ne_zero I hT.isTorus F fun α hα => (Finset.mem_erase.1 hα).1
  refine ⟨y, fun α hα => hy α (Finset.mem_erase.2 ⟨hα.1, Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hα)⟩), fun μ ν hμ hν h => ?_⟩
  by_contra hne
  refine hy (μ - ν) (Finset.mem_erase.2 ⟨sub_ne_zero.2 hne, Finset.mem_union_right _ (Finset.mem_image.2 ⟨(μ, ν), ?_, rfl⟩)⟩) ?_
  · exact Finset.mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 hμ, (Set.Finite.mem_toFinset _).2 hν⟩
  · rw [map_sub, h, sub_self]

include hT in
theorem exists_isTop [FiniteDimensional k V] [Nontrivial V] (hρ : IsRational ρ) {y : CocharLattice k I} (hy : Separates hT ρ y) : ∃ μ, IsTop ρ y μ := by
  have hf := finite_weights hT ρ
  have hne : {μ | wt I ρ μ ≠ ⊥}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := iSup_wt_eq_top hT.isTorus hρ
    have h2 : ∀ μ, wt I ρ μ = ⊥ := fun μ => by
      by_contra h3
      have : μ ∈ ({μ | wt I ρ μ ≠ ⊥} : Set _) := h3
      rw [h] at this; exact this
    simp only [h2, iSup_bot] at h1
    exact bot_ne_top h1
  obtain ⟨μ, hμ, hmax⟩ := hf.exists_maximalFor (fun μ => y μ) _ hne
  refine ⟨μ, hμ, fun ν hν hne => lt_of_le_of_ne ?_ fun h => hne (hy.2 ν μ hν hμ h)⟩
  by_contra h
  exact h (hmax hν (not_le.1 h).le)

omit [IsDomain (A ⧸ I)] in
/-- Root elements for roots which are positive on `y` fix the vectors of highest weight. -/
theorem IsTop.rootPt_apply [FiniteDimensional k V] (hρ : IsRational ρ) {y : CocharLattice k I} {μ : CharLattice k I} (h : IsTop ρ y μ) {α : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus) (hpos : 0 < y α) {v : V} (hv : v ∈ wt I ρ μ) (a : k) : ρ (rootPt I hred hT hα a) v = v := by
  obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hα
  rw [(hX.mono (Nat.le_succ N)).rep_apply, Finset.sum_range_succ', Finset.sum_eq_zero (fun n _ => ?_), hX.zero]
  · simp
  · have h1 := hX.mem_wt hv (n + 1)
    have h2 : y μ < y (μ + (n + 1) • α) := by
      rw [map_add, map_nsmul, nsmul_eq_mul]; have : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) * y α := by positivity
      omega
    rw [h.eq_bot h2.le (fun h0 => by rw [h0] at h2; exact lt_irrefl _ h2), Submodule.mem_bot] at h1
    rw [h1, smul_zero]

include hred in
/-- The key computation: a linear form which vanishes at `v`, of highest weight, and at the other weight spaces, vanishes on `G v`. -/
theorem IsTop.apply_eq_zero [FiniteDimensional k V] (hρ : IsRational ρ) {y : CocharLattice k I} (hy : IsRegularCochar I hT.isTorus y) {μ : CharLattice k I}
    (h : IsTop ρ y μ) {v : V} (hv : v ∈ wt I ρ μ) (f : Module.Dual k V) (hf : f v = 0) (hf' : ∀ ν ≠ μ, ∀ w ∈ wt I ρ ν, f w = 0)
    (g : WithConv (A →ₐ[k] k)) : f (ρ g v) = 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  obtain ⟨F, hF⟩ := hρ f v
  suffices F = 0 by rw [hF, this, map_zero]
  refine eq_zero_of_forall_cell c fun u p hu hp => ?_
  rw [← hF]
  -- `p = l * x` with `l ∈ T(k)` and `x` a product of positive root elements
  obtain ⟨l, x, hl, hx, rfl⟩ := exists_levi_mul_unipotent c hp
  rw [dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hy] at hl
  have hxv : ρ x v = v := by
    obtain ⟨N, αs, hαs, hinj, hall⟩ := exists_posRootFamily I hT c hc
    obtain ⟨a, ha, -⟩ := existsUnique_prodPt_eq I hred hT c hc αs hαs hinj hall x hx
    rw [← ha]
    refine List.prod_induction (fun g => ρ g v = v) (fun a b ha hb => ?_) (by rw [map_one]; rfl) (fun z hz => ?_)
    · rw [map_mul, mul_apply_eq_comp, hb, ha]
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact h.rootPt_apply hred hT hρ _ (hαs i).2 hv _
  have hfu : ∀ w, f (ρ u w) = f w := by
    have hc' := CocharFactorsThrough.neg I hc
    obtain ⟨N, αs, hαs, hinj, hall⟩ := exists_posRootFamily I hT c.neg hc'
    obtain ⟨a, ha, -⟩ := existsUnique_prodPt_eq I hred hT c.neg hc' αs hαs hinj hall u hu
    rw [← ha]
    refine List.prod_induction (fun g => ∀ w, f (ρ g w) = f w) (fun a b ha hb w => ?_) (fun w => by rw [map_one]; rfl) (fun z hz => ?_)
    · rw [map_mul, mul_apply_eq_comp, ha, hb]
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      have hneg := (hαs i).2
      rw [cocharLatticeOf_neg I c hc] at hneg
      obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ (hαs i).1
      have key : ∀ n, 1 ≤ n → ∀ w, f (X n w) = 0 := fun n hn w => by
        have hw : w ∈ ⨆ ν, wt I ρ ν := by rw [iSup_wt_eq_top hT.isTorus hρ]; trivial
        induction hw using Submodule.iSup_induction' with
        | mem ν w hw =>
          by_cases hν : ν + n • αs i = μ
          · have h1 : cocharLatticeOf I c hc μ < cocharLatticeOf I c hc ν := by
              rw [← hν, map_add, map_nsmul, nsmul_eq_mul]
              have : (0 : ℤ) < (n : ℤ) * -(cocharLatticeOf I c hc (αs i)) := mul_pos (by omega) hneg
              linarith
            rw [h.eq_bot h1.le (fun h0 => by rw [h0] at h1; exact lt_irrefl _ h1), Submodule.mem_bot] at hw
            rw [hw, map_zero, map_zero]
          · exact hf' _ hν _ (hX.mem_wt hw n)
        | zero => rw [map_zero, map_zero]
        | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
      intro w
      rw [(hX.mono (Nat.le_succ N)).rep_apply, Finset.sum_range_succ', map_add, map_sum,
        Finset.sum_eq_zero (fun n _ => by rw [map_smul, key _ (by omega), smul_zero]), hX.zero]
      simp
  rw [map_mul, mul_apply_eq_comp, hfu, map_mul, mul_apply_eq_comp, hxv, hv l hl, map_smul, hf, smul_zero]

include hred hT in
/-- A vector `v` of highest weight `μ` lies in a submodule whose weight space for `μ` is spanned by `v`. -/
theorem exists_stable_of_isTop [FiniteDimensional k V] (hρ : IsRational ρ) {y : CocharLattice k I} (hy : IsRegularCochar I hT.isTorus y)
    {μ : CharLattice k I} (h : IsTop ρ y μ) {v : V} (hv : v ∈ wt I ρ μ) :
    ∃ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) ∧ v ∈ N ∧ N ⊓ wt I ρ μ ≤ k ∙ v := by
  refine ⟨Submodule.span k (Set.range fun g => ρ g v), fun g w hw => ?_, Submodule.subset_span ⟨1, by simp⟩, fun w hw => ?_⟩
  · have : Submodule.span k (Set.range fun g => ρ g v) ≤ (Submodule.span k (Set.range fun g => ρ g v)).comap (ρ g) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨g * x, by simp only [map_mul]; rfl⟩
    exact this hw
  · by_contra hne
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
    obtain ⟨π, -, hπ1, hπ2⟩ := exists_wtProj hT hρ μ
    have hfv : f v = 0 := by
      have := Submodule.mem_map_of_mem (f := f) (Submodule.mem_span_singleton_self v)
      rwa [hf2, Submodule.mem_bot] at this
    have h1 : Submodule.span k (Set.range fun g => ρ g v) ≤ LinearMap.ker (f ∘ₗ π) := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      exact h.apply_eq_zero hred hT hρ hy hv (f ∘ₗ π) (by rw [LinearMap.comp_apply, hπ1 v hv, hfv])
        (fun ν hν w hw => by rw [LinearMap.comp_apply, hπ2 ν hν w hw, map_zero]) g
    have h2 := h1 hw.1
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hπ1 w hw.2] at h2
    exact hf1 h2

include hred hT in
/-- The highest weight space of a simple module has dimension one. -/
theorem finrank_wt_eq_one_of_isTop [FiniteDimensional k V] (hρ : IsRational ρ)
    (hs : ∀ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) → N = ⊥ ∨ N = ⊤) {y : CocharLattice k I} (hy : IsRegularCochar I hT.isTorus y)
    {μ : CharLattice k I} (h : IsTop ρ y μ) : Module.finrank k (wt I ρ μ) = 1 := by
  obtain ⟨v, hv, hv0⟩ := (wt I ρ μ).ne_bot_iff.1 h.ne_bot
  obtain ⟨N, hN, hvN, hle⟩ := exists_stable_of_isTop hred hT hρ hy h hv
  have hN' : N = ⊤ := (hs N hN).resolve_left fun h0 => hv0 (by rwa [h0, Submodule.mem_bot] at hvN)
  rw [hN', top_inf_eq] at hle
  rw [le_antisymm hle ((Submodule.span_singleton_le_iff_mem _ _).2 hv), finrank_span_singleton hv0]

include hred hT in
/-- **An extension of simple modules with the same highest weight splits.** Here `S` is a simple submodule of `V` with `V ⧸ S` simple, and `μ` is a
weight of both. -/
theorem exists_isCompl_of_isTop [FiniteDimensional k V] (hρ : IsRational ρ) {y : CocharLattice k I} (hy : IsRegularCochar I hT.isTorus y)
    {μ : CharLattice k I} (h : IsTop ρ y μ) {S : Submodule k V} (hS : ∀ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) → N ≤ S → N = ⊥ ∨ N = S)
    (hSst : ∀ g, ∀ w ∈ S, ρ g w ∈ S)
    (hQ : ∀ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) → S ≤ N → N = S ∨ N = ⊤) (h1 : S ⊓ wt I ρ μ ≠ ⊥) (h2 : ¬ wt I ρ μ ≤ S) :
    ∃ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) ∧ IsCompl S N := by
  obtain ⟨v, hv, hvS⟩ := Set.not_subset.1 h2
  obtain ⟨N, hN, hvN, hle⟩ := exists_stable_of_isTop hred hT hρ hy h hv
  refine ⟨N, hN, ?_, ?_⟩
  · rw [disjoint_iff]
    refine (hS (S ⊓ N) (fun g w hw => ⟨hSst g w hw.1, hN g w hw.2⟩) inf_le_left).resolve_right fun h0 => ?_
    obtain ⟨s, hs, hs0⟩ := (S ⊓ wt I ρ μ).ne_bot_iff.1 h1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hle ⟨(h0.ge.trans inf_le_right) hs.1, hs.2⟩)
    have ha : a ≠ 0 := fun h => hs0 (by rw [h, zero_smul])
    exact hvS ((Submodule.smul_mem_iff S ha).1 hs.1)
  · rw [codisjoint_iff]
    refine (hQ (S ⊔ N) (fun g w hw => ?_) le_sup_left).resolve_left fun h0 => hvS (h0 ▸ (le_sup_right : N ≤ S ⊔ N) hvN)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add]; exact Submodule.add_mem_sup (hSst g a ha) (hN g b hb)

end GroupScheme
end AlgebraicGeometry
