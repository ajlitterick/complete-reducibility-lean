import AlgGroups.Structure.Disconnected.ConnectedActor
import AlgGroups.Structure.Rationality.FiltrationRestriction
import ReductiveReps.GIT.ParabolicDetector
import CompleteReducibility.LinearlyReductiveSubgroupCR
import CompleteReducibility.Relative.Descent.Instability

/-! # Two finite state functions for the relative problem

One state function detects the parabolics containing H. The other
detects limits in the boundary, using the rules for vector orbits.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme

open WeightFiltration VectorOrbit

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [IsAlgClosed k]
  {H : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {K : ClosedSubgroupScheme (Spec[k] A)} {f : A →ₐc[k] B}
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

private theorem witness_of_adjusted (ha : ConnectedActor K f)
    (c : Cocharacter k (Spec[k] B)) {p : Pt B} (hp : p ∈ uniSubgroup k k c)
    (hl : H ≤ dynamicLevi k A (cocharPush f (cocharConj p c))) :
    HasRelativeLeviContaining k A K (dynamicParabolic k A (cocharPush f c)) H := by
  obtain ⟨d,hd⟩ := (K.exists_cocharacter_iff_hom_mem _).mpr (ha.mem (cocharConj p c))
  refine ⟨d,?_,by rw [hd]; exact hl⟩
  rw [hd,cocharPush_cocharConj]
  exact (dynamicParabolic_conj_of_mem k A _ (dynamicUnipotent_le_dynamicParabolic _ _ _
    ((mem_dynamicUnipotent_mapMulEquiv_iff _ _ _ _).mpr
      (kPointsPullHom_mem_uniSubgroup_cocharPush f c hp)))).symm

variable [Algebra.FiniteType k A]

omit [Algebra.FiniteType k A] in
private theorem adjusted_of_witness (hG : IsReductive k (Spec[k] A))
    (ha : ConnectedActor K f) (c : Cocharacter k (Spec[k] B))
    (hw : HasRelativeLeviContaining k A K (dynamicParabolic k A (cocharPush f c)) H) :
    ∃ p ∈ uniSubgroup k k c, H ≤ dynamicLevi k A (cocharPush f (cocharConj p c)) := by
  obtain ⟨b,hb⟩ := (K.exists_cocharacter_iff_hom_mem _).mpr (ha.mem c)
  rw [← hb] at hw
  obtain ⟨g,hg,hu,hl⟩ := hw.exists_conjugator hG
  obtain ⟨x,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective g
  rw [hb,mem_dynamicUnipotent_mapMulEquiv_iff] at hu
  obtain ⟨p,rfl⟩ := ha.adjust _ (ha.mem c) _ hu hg
  refine ⟨p,(kPointsPullHom_mem_uniSubgroup_cocharPush_iff ha.surj c p).mp hu,?_⟩
  rw [cocharPush_cocharConj,← hb]
  exact fun y hy => (mem_dynamicLevi_conj_iff k A _ _ y).mpr (hl y hy)

variable [Algebra.FiniteType k B] [IsDomain B] {V : Type u} [AddCommGroup V]
  [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (B →ₐ[k] k)) V}
  {v : V}

omit [Algebra.FiniteType k A] in
private theorem nonnegative_iff (hρ : IsRational ρ) (hv : v ≠ 0)
    (c : Cocharacter k (Spec[k] B)) :
    0 ≤ leastWeight ρ c v ↔ WeightGE ρ c 0 v := by
  let T := cocharImageIdeal k c
  have hT := isTorusIdeal_cocharImageIdeal (k := k) c
  have := hT.isHopfIdeal
  have := hT.isDomain
  have hs := weightGE_leastWeightSet_iff T hT.isTorus hρ
    (Y := {v}) ⟨v,rfl,hv⟩ c (cocharFactorsThrough_cocharImageIdeal c) 0
  simp only [leastWeightSet, Set.forall_mem_singleton] at hs
  exact hs

theorem exists_proper_states (hG : IsReductive k (Spec[k] A)) (ha : ConnectedActor K f)
    (T : Ideal B) [T.IsHopfIdeal k] [IsDomain (B ⧸ T)] (hT : IsTorus k (Spec[k] (B ⧸ T)))
    {a : Cocharacter k (Spec[k] B)} (hp : ProperTest K H (cocharPush f a)) :
    ∃ m n : Cocharacter k (Spec[k] B) → ℤ, IsStateFunction T m ∧ IsStateFunction T n ∧
      ∀ c, ProperTest K H (cocharPush f c) ↔ 0 < m c ∧ 0 ≤ n c := by
  obtain ⟨V,_,_,_,ρ,v,hρ,hv⟩ := exists_detects_parabolics f H
  have hv0 : v ≠ 0 := by
    intro he
    apply hp.2
    apply witness_of_adjusted ha a (one_mem _)
    apply (hv.fixed_iff _).mp
    intro t
    rw [he,map_zero]
  obtain ⟨W,_,_,_,σ,ev,hσ,he,hr,hw,hb,_⟩ := boundary_rep hρ v
  refine ⟨_,_,isStateFunction_leastWeight T hT hσ hw,isStateFunction_leastWeight T hT hρ hv0,
    fun c => ?_⟩
  rw [nonnegative_iff hρ hv0]
  constructor
  · intro hc
    have hg := (hv c).mpr hc.1
    obtain ⟨x,hx⟩ := exists_limit hg
    refine ⟨boundary_positive hσ ev he hr hw (hb x ⟨hx.inClosure,?_⟩) hx,hg⟩
    intro ho
    obtain ⟨p,hu,hp⟩ := correction c hρ hg hx ho
    exact hc.2 (witness_of_adjusted ha c hu ((hv.fixed_iff _).mp hp))
  · rintro ⟨hm,hg⟩
    refine ⟨(hv c).mp hg,fun h => ?_⟩
    obtain ⟨p,hu,hp⟩ := adjusted_of_witness hG ha c h
    have ht := (hv.fixed_iff _).mpr hp
    have hz := leastWeight_eq_zero_of_fixed σ (γ := cocharConj p c) hw fun t => by
      rw [he,ht]
    have hpar := (mem_parSubgroup_iff k k c p).mpr ((mem_uniSubgroup_iff k k c p).mp hu).1
    exact hm.ne' (((isStateFunction_leastWeight T hT hσ hw).eq_cocharConj hpar).symm.trans hz)

end AlgebraicGeometry.GroupScheme
