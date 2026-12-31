import AlgGroups.RootData.DominantBase
import AlgGroups.Structure.Dynamic.Pushforward
import ReductiveReps.HighestWeight.LinkedLevi
import ReductiveReps.LowHeight.RootRestriction

/-! # Low height on restriction

Every cocharacter gives a unipotent subgroup that acts by filtration
steps on a module of low height. For a subgroup admitting polynomial
power curves we can therefore apply the root string argument to its
own positive root subgroups.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic WithConv
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W} {p : ℕ} [Fact p.Prime] [CharP k p]
local notation "Φ" => rootSet I hT.isTorus
local notation "G" => WithConv (A →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

theorem filtration_for (hρ : IsRational ρ) (hb : BelowSerreBound I hr hT b ρ p)
    (c : Cocharacter k (Spec[k] A)) :
    ∃ F : ℕ → Submodule k W, Antitone F ∧ F 0 = ⊤ ∧ F p = ⊥ ∧
      ∀ u ∈ uniSubgroup k k c, ∀ j, ∀ v ∈ F j, ρ u v - v ∈ F (j+1) := by
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hr hT
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨g,hg⟩ := exists_cocharFactorsThrough_cocharConj c hT
  obtain ⟨d,hd⟩ := (reductiveRootDatum I hr hT).exists_base_dominant (cocharLatticeOf I _ hg)
  have hpos : ∀ i : Φ, 0 < cocharLatticeOf I _ hg i.1 → d.IsPos i :=
    fun _ he => isPos_of_cochar_pos (b := d) hd he
  have hbd := change_base hb d
  let F (j : ℕ) := (layer d ρ (1 - p + 2 * (j : ℤ))).comap (ρ g)
  refine ⟨F,fun i j hij => ?_,?_,?_,?_⟩
  · exact fun _ h => layer_antitone
      (show (1 : ℤ) - p + 2*i ≤ 1 - p + 2*j by omega) h
  · simp [F,layer_top hρ hbd]
  · apply bot_unique
    intro v hv
    have hl : ρ g v ∈ layer d ρ p := layer_antitone
      (show (p : ℤ) ≤ 1 - p + 2*p by omega) hv
    rw [layer_bot hbd,Submodule.mem_bot] at hl
    have he := congrArg (ρ g⁻¹) hl
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at he
    exact he
  · intro u hu j v hv
    have hu' : g * u * g⁻¹ ∈ uniSubgroup k k (cocharConj g c) := by
      rw [mem_uniSubgroup_conj_iff,mul_assoc,mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left]
      exact hu
    have hf := (power_curve_mem_uni hρ hbd _ hg hpos hu').1
    have hx := raises_apply hf (1 - p + 2 * j) (v := ρ g v) hv
    rw [LinearMap.sub_apply,one_apply_eq_self,← mul_apply_eq_comp,← map_mul,
      inv_mul_cancel_right,map_mul,mul_apply_eq_comp,← map_sub] at hx
    rw [show (1 : ℤ) - p + 2*j + 2 = 1 - p + 2*(↑(j+1 : ℕ) : ℤ) by omega] at hx
    exact hx

theorem below_on_subgroup (hρ : IsRational ρ) (hb : BelowSerreBound I hr hT b ρ p)
    {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B]
    (q : A →ₐc[k] B) (hp : HasPowerCurves (ρ.comp (pull q)) p)
    (T : Ideal B) [T.IsHopfIdeal k] [IsDomain (B ⧸ T)] (hB : IsReductive k (Spec[k] B))
    (h : IsMaxTorusIdeal k B T) (d : (reductiveRootDatum T hB h).Base) :
    BelowSerreBound T hB h d (ρ.comp (pull q)) p := by
  have hσ : IsRational (ρ.comp (pull q)) := by
    intro ℓ v
    obtain ⟨a,ha⟩ := hρ ℓ v
    exact ⟨q a,fun g => ha (pull q g)⟩
  obtain ⟨y,hy⟩ := exists_posOn d
  obtain ⟨c,hc,rfl⟩ := exists_cocharLatticeOf_eq T h.isTorus y
  obtain ⟨F,ha,h₀,hend,hs⟩ := filtration_for hρ hb (cocharPush q c)
  exact below_of_power_steps hσ hp c hc hy F ha h₀ hend
    fun u hu => hs _ (kPointsPullHom_mem_uniSubgroup_cocharPush q c hu)

end AlgebraicGeometry.GroupScheme.LowHeight
