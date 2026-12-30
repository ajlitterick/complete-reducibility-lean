import AlgGroups.RootData.DominantBase

/-!
# Separating a maximal parabolic in a fixed chamber

In a finite root datum, compare cocharacters by inclusion of the
sets of roots on which they are nonnegative. In a common closed
chamber this is inclusion of the sets of simple roots they kill.
All subsets occur, possibly after scaling the fundamental coweights.

For f ≤ g with g proper we obtain a proper d ≥ g and an r outside d
such that every h ≥ f lies below d or above r. In the application to
parabolics d omits one simple root and r adjoins just that root.
-/

open AlgebraicGeometry.GroupScheme RootPairing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}

namespace RootPairing.Base

/-- The indices of the simple roots killed by an integral covector. -/
def simpleZeros (b : P.Base) (f : X →+ ℤ) : Set b.support :=
  {j | f (P.root j) = 0}

/-- A positive integral multiple of the fundamental coweight at j
extended to the whole character lattice. -/
theorem exists_covector_at_simple [Module.Finite ℤ X] (b : P.Base) (j : b.support) :
    ∃ f : X →+ ℤ, 0 < f (P.root j) ∧ ∀ i : b.support, i ≠ j → f (P.root i) = 0 := by
  let v : b.support → X := fun i => P.root i
  have hv : LinearIndependent ℤ v := b.linearIndepOn_root
  let N := Submodule.span ℤ (v '' (Set.univ \ {j}))
  obtain ⟨f, hN, hf⟩ := exists_addMonoidHom_apply_ne_zero_of_forall_smul_not_mem N (v j)
    fun m hm h => hm (hv.eq_zero_of_smul_mem_span j m h)
  have he (i : b.support) (hi : i ≠ j) : f (P.root i) = 0 :=
    hN _ (Submodule.subset_span ⟨i, ⟨Set.mem_univ _, hi⟩, rfl⟩)
  rcases lt_or_gt_of_ne hf with h | h
  · exact ⟨-f, neg_pos.mpr h, fun i hi => by rw [AddMonoidHom.neg_apply, he i hi, neg_zero]⟩
  · exact ⟨f, h, he⟩

theorem exists_dominant_simpleZeros [Module.Finite ℤ X] (b : P.Base) (s : Set b.support) :
    ∃ f : X →+ ℤ, (∀ i ∈ b.support, 0 ≤ f (P.root i)) ∧ b.simpleZeros f = s := by
  classical
  choose g hg hzero using b.exists_covector_at_simple
  let f : X →+ ℤ := ∑ i : b.support, if i ∈ s then 0 else g i
  have hv (i : b.support) : f (P.root i) = if i ∈ s then 0 else g i (P.root i) := by
    dsimp only [f]
    rw [AddMonoidHom.finsetSum_apply, Finset.sum_eq_single i]
    · split <;> simp
    · intro j _ hji
      split
      · rfl
      · exact hzero j i hji.symm
    · simp
  refine ⟨f, fun i hi => ?_, ?_⟩
  · rw [hv ⟨i, hi⟩]
    split
    · exact le_rfl
    · exact (hg _).le
  · ext i
    change f (P.root i) = 0 ↔ i ∈ s
    rw [hv]
    simp [(hg i).ne']

variable [Finite ι]

theorem nonneg_of_isPos_of_dominant (b : P.Base) {f : X →+ ℤ}
    (hf : ∀ i ∈ b.support, 0 ≤ f (P.root i)) {i : ι} (hi : b.IsPos i) :
    0 ≤ f (P.root i) := by
  rw [root_eq_sum_rootCoeff b i, map_sum]
  exact Finset.sum_nonneg fun j _ => by
    rw [map_zsmul, smul_eq_mul]
    exact mul_nonneg (rootCoeff_nonneg_of_isPos b hi j) (hf j j.2)

/-- For a dominant f, the implication between root inequalities forces
g to be dominant, and the remaining test uses only simple roots. -/
theorem nonneg_imp_iff_simpleZeros (b : P.Base) {f g : X →+ ℤ}
    (hf : ∀ i ∈ b.support, 0 ≤ f (P.root i)) :
    (∀ i, 0 ≤ f (P.root i) → 0 ≤ g (P.root i)) ↔
      (∀ i ∈ b.support, 0 ≤ g (P.root i)) ∧ b.simpleZeros f ⊆ b.simpleZeros g := by
  classical
  constructor
  · intro h
    refine ⟨fun i hi => h i (hf i hi), fun j hj => ?_⟩
    change f (P.root j) = 0 at hj
    change g (P.root j) = 0
    refine le_antisymm ?_ (h j hj.ge)
    have ht := h (P.reflectionPerm j j)
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, map_neg, map_neg, hj] at ht
    omega
  · rintro ⟨hg, hs⟩ i hi
    let := P.indexNeg
    rcases RootPairing.Base.IsPos.or_neg b i with hpos | hneg
    · exact b.nonneg_of_isPos_of_dominant hg hpos
    · have he := b.nonneg_of_isPos_of_dominant hf hneg
      change 0 ≤ f (P.root (P.reflectionPerm i i)) at he
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, map_neg] at he
      have hz : f (P.root i) = 0 := by omega
      rw [b.root_eq_sum_of_dominant_vanishing f hf hz, map_sum]
      refine le_of_eq (Finset.sum_eq_zero fun j hj => ?_).symm
      have h0 : g (P.root j) = 0 := hs (Finset.mem_filter.mp hj).2
      rw [map_zsmul, h0, smul_zero]

end RootPairing.Base

/-- Given f ≤ g in the order defined by nonnegative roots, with g proper,
choose a simple root j on which g is positive. The d-face omits j,
while r kills just j. Every overgroup of f lies below d or above r. -/
theorem RootDatum.exists_separating_covectors [Finite ι] [Module.Finite ℤ X]
    (P : RootDatum ι X Y) [P.IsReduced] (f g : X →+ ℤ)
    (hfg : ∀ i, 0 ≤ f (P.root i) → 0 ≤ g (P.root i))
    (hg : ¬ ∀ i, 0 ≤ g (P.root i)) :
    ∃ d r : X →+ ℤ, (∀ i, 0 ≤ g (P.root i) → 0 ≤ d (P.root i)) ∧
      ¬ (∀ i, 0 ≤ r (P.root i) → 0 ≤ d (P.root i)) ∧
      ∀ h : X →+ ℤ, (∀ i, 0 ≤ f (P.root i) → 0 ≤ h (P.root i)) →
        (∀ i, 0 ≤ h (P.root i) → 0 ≤ d (P.root i)) ∨
        (∀ i, 0 ≤ r (P.root i) → 0 ≤ h (P.root i)) := by
  classical
  obtain ⟨b, hf⟩ := P.exists_base_dominant f
  have hg' := ((b.nonneg_imp_iff_simpleZeros hf).mp hfg).1
  obtain ⟨j, hj⟩ : ∃ j : b.support, j ∉ b.simpleZeros g := by
    by_contra! hz
    apply hg
    intro i
    rw [root_eq_sum_rootCoeff b i, map_sum]
    refine le_of_eq (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [map_zsmul, show g (P.root l) = 0 from hz l, smul_zero]
  obtain ⟨d, hd, hdz⟩ := b.exists_dominant_simpleZeros {j}ᶜ
  obtain ⟨r, hr, hrz⟩ := b.exists_dominant_simpleZeros {j}
  refine ⟨d, r, (b.nonneg_imp_iff_simpleZeros hg').mpr ⟨hd, ?_⟩, ?_, ?_⟩
  · rw [hdz]
    exact fun i hi he => hj ((show i = j from he) ▸ hi)
  · rw [b.nonneg_imp_iff_simpleZeros hr, hrz, hdz]
    simp
  · intro h hfh
    have hh := ((b.nonneg_imp_iff_simpleZeros hf).mp hfh).1
    by_cases h0 : j ∈ b.simpleZeros h
    · right
      exact (b.nonneg_imp_iff_simpleZeros hr).mpr ⟨hh, by rwa [hrz, Set.singleton_subset_iff]⟩
    · left
      refine (b.nonneg_imp_iff_simpleZeros hh).mpr ⟨hd, ?_⟩
      rw [hdz]
      exact fun i hi he => h0 ((show i = j from he) ▸ hi)
