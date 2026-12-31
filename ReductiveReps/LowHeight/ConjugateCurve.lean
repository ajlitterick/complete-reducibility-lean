import AlgGroups.Structure.Borel.UnipotentCocharacter
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic
import ReductiveReps.LowHeight.PowerCurve

/-! # Power curves for arbitrary unipotent elements -/

open CategoryTheory AlgebraicGeometry ReflectionParabolic WithConv
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {W : Type v} [AddCommGroup W] [Module k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
local notation "G" => WithConv (A →ₐ[k] k)
local notation "C" => WithConv (A →ₐ[k] Polynomial k)

theorem pointAt_conjugate (g : G) (ψ : C) (t : k) :
    pointAt (convPost k A (Algebra.ofId k (Polynomial k)) g * ψ *
      (convPost k A (Algebra.ofId k (Polynomial k)) g)⁻¹) t =
      g * pointAt ψ t * g⁻¹ := by
  have he : pointAt (convPost k A (Algebra.ofId k (Polynomial k)) g) t = g := by
    apply WithConv.ofConv_injective
    ext x
    rw [pointAt_apply,convPost_ofConv_apply]
    exact Polynomial.eval_C
  unfold pointAt at he ⊢
  rw [map_mul,map_mul,map_inv,he]

theorem powerAt_conj (p : ℕ) (ρ : Representation k G W) (g x : G) (t : k) :
    powerAt p (ρ (g * x * g⁻¹)) t = ρ g * powerAt p (ρ x) t * ρ g⁻¹ := by
  have hp (n : ℕ) : (ρ (g*x*g⁻¹) - 1) ^ n = ρ g * (ρ x - 1) ^ n * ρ g⁻¹ := by
    induction n with
    | zero => rw [pow_zero,pow_zero,mul_one,← map_mul,mul_inv_cancel,map_one]
    | succ n ih =>
      rw [pow_succ,ih,map_mul,map_mul,mul_sub,mul_one,pow_succ,mul_sub,mul_one,mul_sub,sub_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (ρ g⁻¹) (ρ g),← map_mul,inv_mul_cancel,map_one,one_mul]
  unfold powerAt
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by rw [hp,mul_smul_comm,smul_mul_assoc]

variable [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  [FiniteDimensional k W] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem power_curve (hρ : IsRational ρ) (hb : BelowSerreBound I hr hT b ρ p)
    {u : G} (hu : IsUnipotentPoint u) :
    ∃ ψ : C, pointAt ψ 0 = 1 ∧ pointAt ψ 1 = u ∧
      (∀ t, ρ (pointAt ψ t) = powerAt p (ρ u) t) ∧
      (∀ s t, ρ (pointAt ψ (s+t)) = ρ (pointAt ψ s) * ρ (pointAt ψ t)) := by
  obtain ⟨y,hy⟩ := exists_posOn b
  obtain ⟨c,hc,rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  have hB := isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar I hr hT c hc hy.isRegularCochar
  obtain ⟨g,hg⟩ := exists_conj_mem_borel _ hB u
  obtain ⟨d,hd,hud⟩ := exists_cochar_borel_unipotent hr hB
  have hv : g⁻¹ * u * g ∈ uniSubgroup k k c := by
    have he : dynamicUnipotentIdeal k A c = dynamicUnipotentIdeal k A d := by
      rw [← unipotentRadicalIdealOf_dynamicParabolicIdeal hr c,
        ← unipotentRadicalIdealOf_dynamicParabolicIdeal hr d]
      congr 1
      exact hd.symm
    rw [← killsIdeal_unipotent_iff,he,killsIdeal_unipotent_iff]
    apply hud
    · rw [← killsIdeal_parabolic_iff,hd]; exact hg
    · simpa using isUnipotentPoint_conj g⁻¹ hu
  obtain ⟨_,ψ,h₀,h₁,hψ,hadd⟩ := power_curve_mem_uni hρ hb c hc
    (fun i => (hy.isPos_iff i).mpr) hv
  let g' := convPost k A (Algebra.ofId k (Polynomial k)) g
  refine ⟨g' * ψ * g'⁻¹,?_,?_,fun t => ?_,fun s t => ?_⟩
  · rw [pointAt_conjugate,h₀,mul_one,mul_inv_cancel]
  · rw [pointAt_conjugate,h₁]; group
  · rw [pointAt_conjugate,map_mul,map_mul,hψ,← powerAt_conj,mul_assoc g (g⁻¹*u*g),
      mul_inv_cancel_right,mul_inv_cancel_left]
  · dsimp only [g']
    rw [pointAt_conjugate,pointAt_conjugate,pointAt_conjugate]
    simp only [map_mul,hadd,mul_assoc]
    rw [← mul_assoc (ρ g⁻¹) (ρ g),← map_mul ρ g⁻¹ g,inv_mul_cancel,map_one,one_mul]

end AlgebraicGeometry.GroupScheme.LowHeight
