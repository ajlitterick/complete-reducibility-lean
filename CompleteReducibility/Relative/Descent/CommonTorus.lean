import AlgGroups.Structure.Rationality.Apartment
import CompleteReducibility.Relative.Descent.Alignment

/-! # A regular E-rational cocharacter and common torus coordinates -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

section Geometric

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {c d : Cocharacter k (Spec[k] A)}

theorem conj_le_levi (x : WithConv (A →ₐ[k] k)) (h : dynamicLevi k A c ≤ dynamicLevi k A d) :
    dynamicLevi k A (cocharConj x c) ≤ dynamicLevi k A (cocharConj x d) := by
  intro y hy
  exact (mem_dynamicLevi_conj_iff k A _ _ _).mpr
    (h ((mem_dynamicLevi_conj_iff k A _ _ _).mp hy))

theorem conj_commuting [IsAlgClosed k] (x : WithConv (A →ₐ[k] k))
    (h : CocharFactorsThrough (dynamicLeviIdeal k A c) d) :
    CocharFactorsThrough (dynamicLeviIdeal k A (cocharConj x c)) (cocharConj x d) := by
  simp only [cocharFactorsThrough_iff_forall_cocharEval, killsIdeal_dynamicLeviIdeal_iff_commute,
    cocharEval_cocharConj] at *
  intro s t
  exact (Commute.map (show Commute _ _ from h s t) (MulAut.conj x)).eq

end Geometric

variable {F E k A B : Type u} [Field F] [Field E] [Field k]
  [Algebra F E] [Algebra F k] [Algebra E k] [IsScalarTower F E k]
  [CommRing A] [HopfAlgebra F A] [CommRing B] [HopfAlgebra k B]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {f : (k ⊗[F] A) →ₐc[k] B} [IsAlgClosed k]
  {r : Cocharacter k (Spec[k] B)} {T : Ideal B}
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

/-- The chosen cocharacter has minimal Levi among commuting rational
cocharacters of K. -/
structure RegularOver (E : Type u) [Field E] [Algebra E k]
    (K : ClosedSubgroupScheme (Spec[k] Gr)) (f : Gr →ₐc[k] B)
    (r : Cocharacter k (Spec[k] B)) (T : Ideal B) : Prop where
  rat : YIn E K (cocharPush f r)
  minimal : ∀ d : Cocharacter k (Spec[k] Gr), YIn E K d →
    CocharFactorsThrough (dynamicLeviIdeal k Gr (cocharPush f r)) d →
    dynamicLevi k Gr (cocharPush f r) ≤ dynamicLevi k Gr d
  torus : IsMaxTorusIdeal k B T
  mem : CocharFactorsThrough T r

variable [Algebra.FiniteType F A]

variable (E) in
theorem ConnectedActor.regular [IsDomain B] [Algebra.FiniteType k B] (ha : ConnectedActor K f) :
    ∃ r T, RegularOver E K f r T := by
  obtain ⟨c,hc,hm⟩ := exists_minimal_yIn E K
  obtain ⟨r,rfl⟩ := ha.full c hc.2
  obtain ⟨T,hT,ht⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le r
  exact ⟨r,T,hc,hm,hT,cocharFactorsThrough_of_dynamicLeviIdeal_le r hT ht⟩

theorem YIn.move_to (hG : IsReductive k (Spec[k] Gr)) (hK : K.IsReductive k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (ha : ConnectedActor K f)
    {c d : Cocharacter k (Spec[k] Gr)} (hc : YIn E K c) (hd : YIn E K d) :
    ∃ i : actorPoints E K f,
      CocharFactorsThrough (dynamicLeviIdeal k Gr (cocharConj (pull f i.val) c)) d := by
  obtain ⟨x,hx,hxu,y,hy,hyu,h⟩ := hc.align hG hK hf hd
  have hx' := ha.adjust _ hc.2 x hxu hx.1
  have hy' := ha.adjust _ hd.2 y hyu hy.1
  obtain ⟨u,hu⟩ := (pull f).range.mul_mem ((pull f).range.inv_mem hy') hx'
  have hi : u ∈ actorPoints E K f := by
    change pull f u ∈ pointsOver E K
    rw [hu]
    exact mul_mem (inv_mem hy) hx
  refine ⟨⟨u,hi⟩,?_⟩
  have hcj := conj_commuting y⁻¹ h
  rw [cocharConj_cocharConj,cocharConj_cocharConj,inv_mul_cancel,cocharConj_one,← hu] at hcj
  exact hcj

variable [IsDomain B] [Algebra.FiniteType k B]

omit [Algebra.FiniteType F A] [Algebra F E] [IsScalarTower F E k] in
theorem RegularOver.mem_of_commute (hr : RegularOver E K f r T) (ha : ConnectedActor K f)
    {d : Cocharacter k (Spec[k] B)} (hd : YIn E K (cocharPush f d))
    (h : CocharFactorsThrough (dynamicLeviIdeal k Gr (cocharPush f d)) (cocharPush f r)) :
    CocharFactorsThrough T d := by
  have := hr.torus.isDomain
  have hl := hr.minimal _ hd h.levi_symm
  apply cocharFactorsThrough_of_dynamicLeviIdeal_le d hr.torus
  apply le_of_forall_killsIdeal (k := k)
  intro x hx
  have hx' := (killsIdeal_levi_iff k _).mp
    (show KillsIdeal k B (dynamicLeviIdeal k B r) x from fun a ha =>
      hx _ (dynamicLeviIdeal_le_of_cocharFactorsThrough hr.torus.toIsTorusIdeal hr.mem ha))
  have hp := kPointsPullHom_mem_leviSubgroup_cocharPush f r hx'
  have hq := hl ((mem_dynamicLevi_mapMulEquiv_iff k Gr _ _).mpr hp)
  exact (killsIdeal_levi_iff k _).mpr
    ((kPointsPullHom_mem_leviSubgroup_cocharPush_iff f ha.surj d x).mp
      ((mem_dynamicLevi_mapMulEquiv_iff k Gr _ _).mp hq))

variable [T.IsHopfIdeal k] {L : Submodule ℤ (CocharLattice k T)}

omit [Algebra.FiniteType F A] in
theorem RegularOver.torus_of_commute (hr : RegularOver E K f r T) (ha : ConnectedActor K f)
    (hL : IsRationalLattice E K f hr.torus.isTorus L)
    {d : Cocharacter k (Spec[k] Gr)} (hd : YIn E K d)
    (h : CocharFactorsThrough (dynamicLeviIdeal k Gr d) (cocharPush f r)) :
    ∃ y : L, cocharPush f (torusCochar T hr.torus.isTorus y) = d := by
  obtain ⟨c,rfl⟩ := ha.full _ hd.2
  have hc := hr.mem_of_commute ha hd h
  have he := torusCochar_of_mem T hr.torus.isTorus c hc
  exact ⟨⟨cocharLatticeOf T c hc,(hL (cocharLatticeOf T c hc)).mpr (by rw [he];exact hd)⟩,congrArg (cocharPush f) he⟩

omit [Algebra.FiniteType F A] in
private theorem RegularOver.chart_of_le (hr : RegularOver E K f r T) (ha : ConnectedActor K f)
    (hL : IsRationalLattice E K f hr.torus.isTorus L) (i : actorPoints E K f)
    {a d : Cocharacter k (Spec[k] Gr)} (hd : YIn E K d)
    (h : CocharFactorsThrough (dynamicLeviIdeal k Gr (cocharConj (pull f i.val) a))
      (cocharPush f r))
    (hl : dynamicLevi k Gr a ≤ dynamicLevi k Gr d) :
    ∃ y : L, (hL.chart i⁻¹ y).val = d := by
  obtain ⟨y,hy⟩ := hr.torus_of_commute ha hL (hd.conj i.property)
    (cocharFactorsThrough_dynamicLevi_of_le (conj_le_levi _ hl) h)
  refine ⟨y,?_⟩
  change cocharConj (pull f i.val⁻¹) _ = _
  rw [hy,map_inv,cocharConj_cocharConj,inv_mul_cancel,cocharConj_one]

/-- Every pair of commuting E-cocharacters of K has a common chart.
Use a positive combination whose Levi is the intersection. -/
theorem RegularOver.common_chart (hr : RegularOver E K f r T)
    (hG : IsReductive k (Spec[k] Gr)) (hK : K.IsReductive k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (ha : ConnectedActor K f)
    (hL : IsRationalLattice E K f hr.torus.isTorus L)
    {c d : Cocharacter k (Spec[k] Gr)} (hc : YIn E K c) (hd : YIn E K d)
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k Gr c) d) :
    ∃ (i : actorPoints E K f) (x y : L), (hL.chart i x).val = c ∧ (hL.chart i y).val = d := by
  obtain ⟨a,hy,hl⟩ := hc.inf hd hcd
  obtain ⟨i,hi⟩ := hy.move_to hG hK hf ha hr.rat
  obtain ⟨x,hx⟩ := hr.chart_of_le ha hL i hc hi (hl.le.trans inf_le_left)
  obtain ⟨y,hy⟩ := hr.chart_of_le ha hL i hd hi (hl.le.trans inf_le_right)
  exact ⟨i⁻¹,x,y,hx,hy⟩

end AlgebraicGeometry.GroupScheme
