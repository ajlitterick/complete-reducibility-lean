import AlgGroups.Structure.Disconnected.RootDatum
import AlgGroups.Structure.RootSubgroups.Coordinate
import ReductiveReps.LowHeight.Definition

/-! # Weights of Lie K restricted to the identity component of K -/

open CategoryTheory AlgebraicGeometry WithConv
universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] (K : Ideal A) [K.IsHopfIdeal k] [_root_.IsReduced (A ⧸ K)]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (mkH I)
local notation:max "L" I:max => pointDerivationKill (k := k) I
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "K₀" => (A ⧸ K) ⧸ D₀

theorem lie_component_weight
    (ρ : Representation k (Pt K₀) (L K))
    (hρ : ∀ g (x : L K), (ρ g x).val = Ad (inc K (inc D₀ g)) x.val)
    (T : Ideal K₀) [T.IsHopfIdeal k] [IsDomain (K₀ ⧸ T)] (hT : IsMaxTorusIdeal k K₀ T)
    (μ : CharLattice k T) (hμ : wt T ρ μ ≠ ⊥) :
    μ = 0 ∨ μ ∈ rootSet T hT.isTorus := by
  by_cases hz : μ = 0
  · exact Or.inl hz
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  have hxK := (range_subgroupLieMap (k := k) K).ge x.prop
  obtain ⟨y,hy⟩ := hxK
  obtain ⟨z,rfl⟩ := (bijective_subgroupLieMap_identityComponentIdeal k (A ⧸ K)).surjective y
  have hz' : z ≠ 0 := by
    intro h
    rw [h,map_zero,map_zero] at hy
    exact hne (Subtype.ext hy.symm)
  obtain ⟨S,hS⟩ := exists_finset_torusWeightProj_eq_zero T hT.isTorus
  have hex : ∃ β, torusWeightProj T hT.isTorus β z ≠ 0 := by
    by_contra! h
    exact hz' ((torusWeightProj_sum T hT.isTorus hS z).symm.trans
      (Finset.sum_eq_zero fun β _ => h β))
  obtain ⟨β,hβ⟩ := hex
  have hm := torusWeightProj_mem_pdWeightSpace T hT.isTorus β z
  have hEq : μ = β := by
    apply torusVal_injective hT.isTorus
    apply MonoidHom.ext
    intro t
    have ht := kills_torusPts t
    have ha : Ad t.1 z = torusVal μ t • z := by
      apply subgroupLieMap_injective D₀
      apply subgroupLieMap_injective K
      rw [subgroupLieMap_Ad,subgroupLieMap_Ad,map_smul,map_smul,hy]
      exact (hρ t.1 x).symm.trans (congrArg Subtype.val ((mem_wt.mp hx) t.1 ht))
    have hc : KillsIdeal k K₀ (centraliserIdeal k K₀ T) t.1 :=
      (killsIdeal_centraliserIdeal_kPoints_iff k K₀ T _).mpr fun g hg =>
        mul_inv_eq_iff_eq_mul.mpr (mul_comm_of_killsIdeal_isTorus T hT.isTorus ht hg)
    have he := torusWeightProj_Ad T hT.isTorus hc β z
    rw [ha,map_smul,Ad_of_mem_pdWeightSpace T hT.isTorus t.1 ht hm] at he
    exact smul_left_injective k hβ he
  refine Or.inr ⟨hz,fun h => hβ ?_⟩
  rw [hEq] at h
  rwa [h,Submodule.mem_bot] at hm

theorem lie_below_serre_bound
    (hK : IsReductive k (Spec[k] (A ⧸ K)))
    (ρ : Representation k (Pt K₀) (L K))
    (hρ : ∀ g (x : L K), (ρ g x).val = Ad (inc K (inc D₀ g)) x.val)
    (T : Ideal K₀) [T.IsHopfIdeal k] [IsDomain (K₀ ⧸ T)] (hT : IsMaxTorusIdeal k K₀ T)
    (b : (reductiveRootDatum T (isReductive_quotient_identityComponentIdeal hK) hT).Base)
    {p : ℕ} (hp : 0 < p)
    (hb : AboveTwiceCoxeter T (isReductive_quotient_identityComponentIdeal hK) hT b p) :
    BelowSerreBound T (isReductive_quotient_identityComponentIdeal hK) hT b ρ p := by
  intro μ hμ
  rcases lie_component_weight K ρ hρ T hT μ hμ with h|h
  · rw [h,serreHeight_zero]
    exact Int.natCast_pos.mpr hp
  · exact hb ⟨μ,h⟩

end AlgebraicGeometry.GroupScheme
