import AlgGroups.Structure.Kempf.TorusStates
import CompleteReducibility.Relative.Descent.ReturnMaps

/-! # Aligning the Galois-conjugate weight tests -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

open RationalKempf WeightFiltration

variable {F E k A B : Type u} [Field F] [Field E] [Field k]
  [Algebra F E] [Algebra F k] [Algebra E k] [IsScalarTower F E k]
  [CommRing A] [HopfAlgebra F A] [CommRing B] [HopfAlgebra k B]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {f : (k ⊗[F] A) →ₐc[k] B} [IsAlgClosed k] [Algebra.FiniteType F A]
  [Normal F E] [Normal F k]
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

private theorem lift_adjustment (hG : IsReductive k (Spec[k] Gr))
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (ha : ConnectedActor K f)
    (hs : ∀ (γ : k ≃ₐ[F] k) (u : Pt B), twist γ (pull f u) ∈ (pull f).range)
    {a b : YOver E K} {x : Pt Gr} (hx : x ∈ pointsOver E K)
    (hu : x ∈ uniSubgroup k k a.val) (he : b.val = cocharConj x a.val) (σ : E ≃ₐ[F] E) :
    ∃ v ∈ parSubgroup k k (ha.lift (actOver hf σ a)),
      ha.lift (actOver hf σ b) = cocharConj v (ha.lift (actOver hf σ a)) := by
  have := isReduced_of_isReductive hG
  obtain ⟨u,rfl⟩ := ha.adjust _ a.2.2 _ hu hx.1
  obtain ⟨v,hv⟩ := hs (σ.liftNormal k) u
  have hp := (mem_parSubgroup_iff k k _ _).mpr ((mem_uniSubgroup_iff k k _ _).mp hu).1
  refine ⟨v,?_,?_⟩
  · rw [← kPointsPullHom_mem_parSubgroup_cocharPush_iff f ha.surj, ha.lift_eq, hv]
    exact twist_mem_par _ _ hp
  · apply ha.push_inj
    rw [cocharPush_cocharConj,ha.lift_eq,ha.lift_eq,hv]
    change twistCochar (σ.liftNormal k) b.val = cocharConj (twist (σ.liftNormal k) (pull f u)) (twistCochar (σ.liftNormal k) a.val)
    rw [he,twistCochar_conj]

variable [IsDomain B] [Algebra.FiniteType k B]
  {r : Cocharacter k (Spec[k] B)} {T : Ideal B} [T.IsHopfIdeal k] [IsDomain (B ⧸ T)]
  {L : Submodule ℤ (CocharLattice k T)}
  {m n : Cocharacter k (Spec[k] B) → ℤ} [Fintype (E ≃ₐ[F] E)]

theorem RegularOver.aligns (hr : RegularOver E K f r T)
    (hG : IsReductive k (Spec[k] Gr)) (hK : K.IsReductive k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (ha : ConnectedActor K f)
    (hs : ∀ (γ : k ≃ₐ[F] k) (u : Pt B), twist γ (pull f u) ∈ (pull f).range)
    (hL : IsRationalLattice E K f hr.torus.isTorus L)
    (hm : IsStateFunction T m) (hn : IsStateFunction T n) :
    Aligns hL.chart (fun a t => ∀ σ : E ≃ₐ[F] E, 0 < t ∧
        t ≤ m (ha.lift (actOver hf σ a)) ∧ 0 ≤ n (ha.lift (actOver hf σ a)))
      (fun a => ∑ σ : E ≃ₐ[F] E, ⌊weylLength hr.torus (ha.lift (actOver hf σ a)) ^ 2⌋)
      (fun a => dynamicParabolic k Gr a.val) := by
  intro a b t ha' hb'
  obtain ⟨u,hu,hua,v,hv,hvb,h⟩ := a.2.align hG hK hf b.2
  obtain ⟨i,x,y,hx,hy⟩ := hr.common_chart hG hK hf ha hL (a.2.conj hu) (b.2.conj hv) h
  have ht {a b : YOver E K} {p : Pt Gr} (hp : p ∈ pointsOver E K)
      (hu : p ∈ uniSubgroup k k a.val) (he : b.val = cocharConj p a.val)
      (σ : E ≃ₐ[F] E) :
      m (ha.lift (actOver hf σ b)) = m (ha.lift (actOver hf σ a)) ∧
      n (ha.lift (actOver hf σ b)) = n (ha.lift (actOver hf σ a)) ∧
      weylLength hr.torus (ha.lift (actOver hf σ b)) =
        weylLength hr.torus (ha.lift (actOver hf σ a)) := by
    obtain ⟨w,hw,hew⟩ := lift_adjustment hG hf ha hs hp hu he σ
    rw [hew, hm.eq_cocharConj hw, hn.eq_cocharConj hw, weylLength_cocharConj]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨i,x,y,fun σ => ?_,fun σ => ?_,Finset.sum_congr rfl fun σ _ => ?_,
    Finset.sum_congr rfl fun σ _ => ?_,?_,?_⟩
  · obtain ⟨h₁,h₂,_⟩ := ht hu hua hx σ
    rw [h₁,h₂]
    exact ha' σ
  · obtain ⟨h₁,h₂,_⟩ := ht hv hvb hy σ
    rw [h₁,h₂]
    exact hb' σ
  · rw [(ht hu hua hx σ).2.2]
  · rw [(ht hv hvb hy σ).2.2]
  · dsimp only
    rw [hx]
    exact dynamicParabolic_conj_of_mem k Gr _ (dynamicUnipotent_le_dynamicParabolic _ _ _
      ((mem_dynamicUnipotent_mapMulEquiv_iff _ _ _ _).mpr hua))
  · dsimp only
    rw [hy]
    exact dynamicParabolic_conj_of_mem k Gr _ (dynamicUnipotent_le_dynamicParabolic _ _ _
      ((mem_dynamicUnipotent_mapMulEquiv_iff _ _ _ _).mpr hvb))

end AlgebraicGeometry.GroupScheme
