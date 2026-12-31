import ReductiveReps.LowHeight.HeightFormula
import ReductiveReps.LowHeight.LinkageCriterion
import ReductiveReps.SmallModules.TypeB2
import ReductiveReps.SmallModules.TypeG2

/-! # Low-height linkage for B₂ and G₂ -/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
local notation "X" => CharLattice k I

open IntVector

theorem noLinks_B2 (p : ℕ) [hp : Fact p.Prime] [CharP k p] (hsc : IsSimplyConnected I hr hT)
    (ht : IsOfDynkinType I hr hT (.B 2)) :
    ∃ b' : (reductiveRootDatum I hr hT).Base, NoLinks b' p := by
  obtain ⟨b',a,ha,hf⟩ := exists_c2Base hsc ht
  let f := fun x : X => 3 * c2A hr hT a x + c2B hr hT a x
  have h₀ := height_formula hsc b' 1 f (fun x y => by simp only [f,map_add]; ring)
    (fun i hi => by
      obtain ⟨e₁,e₂,e₃,e₄⟩ := c2_simple ha
      rcases (c2_support ha _).mp hi with rfl | rfl <;> unfold f <;> omega)
  refine ⟨b',fun {μ ν} h hlt => ?_⟩
  by_contra hne
  obtain ⟨hv,hv'⟩ := (c2_dominant ha).mp h.dominant_right
  obtain ⟨hu,hu'⟩ := (c2_dominant ha).mp h.dominant_left
  obtain ⟨m,n,hm,hn,_,h₁,h₂⟩ := c2_posCone ha h.sub_mem
  rw [map_sub] at h₁ h₂
  have hv0 : 1 ≤ c2A hr hT a ν := by
    by_contra! h'
    exact hne (c2_ext ha (by omega) (by omega))
  have he := h₀ ν
  unfold f at he
  have hp2 : p ≠ 2 := by omega
  have ht' := (linkageC2 ha hf p hp2).lt_of_ne hp.out hp2
    ⟨μ,ν,h,⟨rfl,rfl⟩,rfl,rfl⟩ fun h' => hne (c2_ext ha (by omega) (by omega))
  omega

theorem noLinks_G2 (p : ℕ) [hp : Fact p.Prime] [CharP k p] (hsc : IsSimplyConnected I hr hT)
    (ht : IsOfDynkinType I hr hT .G2) :
    ∃ b' : (reductiveRootDatum I hr hT).Base, NoLinks b' p := by
  obtain ⟨b',i,j,ha⟩ := ht.exists_isG2
  let f := fun x : X => 6 * cor hr hT i.1 x + 10 * cor hr hT j.1 x
  have h₀ := height_formula hsc b' 1 f (fun x y => by simp only [f,map_add]; ring)
    (fun a h => by
      obtain ⟨e₁,e₂,e₃,e₄⟩ := g2_cor ha
      rcases (g2_support ha _).mp h with rfl | rfl <;> unfold f <;> omega)
  refine ⟨b',fun {μ ν} h hlt => ?_⟩
  by_contra hne
  have he := h₀ ν
  unfold f at he
  have hss := hsc.isSemisimpleGroup
  obtain ⟨hv,hv'⟩ := (g2_dominant ha).mp h.dominant_right
  obtain ⟨hu,hu'⟩ := (g2_dominant ha).mp h.dominant_left
  obtain ⟨m,n,hm,hn,_,h₁,h₂⟩ := g2_posCone ha h.sub_mem
  rw [map_sub] at h₁ h₂
  have hne' : cor hr hT i.1 μ ≠ cor hr hT i.1 ν ∨
      cor hr hT j.1 μ ≠ cor hr hT j.1 ν := by
    by_contra! heq
    exact hne (g2_ext ha hss heq.1 heq.2)
  have h5 : 5 ≤ p := by omega
  let l := g2T hr hT i.1 j.1
  have hR : LinkedG2 hr hT b' i.1 j.1 (l μ) (l ν) := ⟨μ,ν,h,rfl,rfl⟩
  have hL := linkageG2 ha hss p h5
  have hl₀ (x : X) : l x 0 = 2 * cor hr hT i.1 x + 3 * cor hr hT j.1 x + 5 := rfl
  have hlt' : l μ 0 + 1 < p := by rw [hl₀]; omega
  rcases hL.exists_perm h5 hR with hd | ⟨s,hs,τ,hperm⟩
  · have hpos : 0 < l μ 0 + 1 := by rw [hl₀]; omega
    exact (not_le.mpr hlt') (Int.le_of_dvd hpos hd)
  have hn' : l μ ≠ l ν := fun h' => by
    have hh := congrFun h' 0
    have hl₁ (x : X) : l x 1 = -cor hr hT i.1 x - 1 := rfl
    have hh' := congrFun h' 1
    rw [hl₀,hl₀] at hh
    rw [hl₁,hl₁] at hh'
    omega
  have hi := two_mul_le_of_perm hp.out h5 (hL.sum_left hR) (hL.sum_right hR)
    (hL.three_dvd_left hR) (hL.three_dvd_right hR) (hL.dom_left hR) (hL.dom_right hR)
    hn' hs hperm
  rw [hl₀,hl₀] at hi
  omega

end AlgebraicGeometry.GroupScheme.LowHeight
