import AlgGroups.RootData.HighestRoots

/-!
# The highest root and the height of the adjoint representation

Pairing a root with the sum of the positive coroots gives twice its
height. The highest root in each irreducible component has positive
coefficient on each simple root in the component.
-/

open Classical

namespace AlgebraicGeometry.GroupScheme

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} (b : P.Base) [P.IsReduced]

private theorem sum_positive_pairing_simple [Fintype ι] (i : b.support) :
    ∑ j : ι with b.IsPos j, P.pairing i.val j = 2 := by
  let S := Finset.univ.filter b.IsPos
  let T := S.erase i.val
  have hi : i.val ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.isPos_of_mem_support i.2⟩
  have hσ (j : ι) (hj : j ∈ T) : P.reflectionPerm i.val j ∈ T := by
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    have hpos := (Finset.mem_filter.mp hj).2
    refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hpos.reflectionPerm i.2 hne⟩⟩
    let := P.indexNeg
    have h' : j = -i.val := (P.reflectionPerm_self _ _).symm.trans
      (congrArg (P.reflectionPerm i.val) h)
    rw [RootPairing.Base.isPos_iff,h',b.height_reflectionPerm_self,
      b.height_one_of_mem_support i.2] at hpos
    omega
  have he : ∑ j ∈ T, P.pairing i.val j = - ∑ j ∈ T, P.pairing i.val j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ => P.reflectionPerm i.val j) hσ
      (fun _ _ _ _ h => (P.reflectionPerm i.val).injective h)
      (fun j hj => ⟨_,hσ j hj,P.reflectionPerm_self _ _⟩) ?_
    intro j _
    rw [P.pairing_reflectionPerm,P.pairing_reflectionPerm_self_left,neg_neg]
  change ∑ j ∈ S, P.pairing i.val j = 2
  rw [← Finset.sum_erase_add _ _ hi,P.pairing_same]
  change (∑ j ∈ T, P.pairing i.val j) + 2 = 2
  omega

theorem sum_positive_pairing [Fintype ι] (i : ι) :
    ∑ j : ι with b.IsPos j, P.pairing i j = 2 * b.height i := by
  have hi (j : ι) : P.pairing i j =
      ∑ l : b.support, rootCoeff b i l * P.pairing l.val j := by
    rw [← RootPairing.root_coroot_eq_pairing,root_eq_sum_rootCoeff b i,map_sum,
      LinearMap.sum_apply]
    simp only [map_zsmul,LinearMap.smul_apply,smul_eq_mul,RootPairing.root_coroot_eq_pairing]
  simp_rw [hi]
  rw [Finset.sum_comm,height_eq_sum_rootCoeff,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [← Finset.mul_sum,sum_positive_pairing_simple b l,mul_comm]

theorem rank_le_highest_height [Finite ι] (C : Component b) :
    (compDynkinType b C).rank ≤ b.height (highestRootOfComp b C) := by
  let t := compDynkinType b C
  let e := compEquiv b C
  let θ := highestRootOfComp b C
  let S := Finset.univ.filter fun l : b.support => Quotient.mk (cartanSetoid b) l = C
  have he : ∑ l ∈ S, rootCoeff b θ l = ∑ i : Fin t.rank, rootCoeff b θ (e i).val := by
    symm
    exact Finset.sum_bij (fun i _ => (e i).val)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(e i).2⟩)
      (fun i₁ _ i₂ _ h => e.injective (Subtype.ext h))
      (fun l hl => ⟨e.symm ⟨l,(Finset.mem_filter.mp hl).2⟩,Finset.mem_univ _,by simp⟩)
      (fun _ _ => rfl)
  rw [height_eq_sum_rootCoeff,← Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => by
    refine rootCoeff_eq_zero_of_comp_ne b ?_
    rw [highestRootOfComp_mem b C]
    exact fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)),he]
  have h : (t.rank : ℤ) = ∑ _ : Fin t.rank, (1 : ℤ) := by simp
  rw [h]
  refine Finset.sum_le_sum fun i _ => ?_
  exact rootCoeff_pos_of_dominant b (highestRootOfComp_mem b C)
    (isPos_highestRootOfComp b C) (pairing_highestRootOfComp_nonneg b C) (e i)

end AlgebraicGeometry.GroupScheme
