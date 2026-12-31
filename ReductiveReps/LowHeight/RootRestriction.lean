import ReductiveReps.LowHeight.DividedPowers

/-! # Root subgroups and the filtration on restriction

A positive root subgroup raising a filtration by one step acts by divided
powers raising it by the full degree, provided that the subgroup admits
a polynomial power curve. -/
open CategoryTheory AlgebraicGeometry ReflectionParabolic WithConv
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
local notation "Φ" => rootSet I hT.isTorus
local notation "G" => WithConv (A →ₐ[k] k)
local notation "C" => WithConv (A →ₐ[k] Polynomial k)

omit [Algebra.FiniteType k A] [IsDomain A] [IsAlgClosed k] [FiniteDimensional k W] in
def HasPowerCurves (ρ : Representation k (WithConv (A →ₐ[k] k)) W) (p : ℕ) : Prop :=
  ∀ u : G, IsUnipotentPoint u →
    ∃ ψ : C, pointAt ψ 0 = 1 ∧ pointAt ψ 1 = u ∧
      (∀ t, ρ (pointAt ψ t) = powerAt p (ρ u) t) ∧
      (∀ s t, ρ (pointAt ψ (s+t)) = ρ (pointAt ψ s) * ρ (pointAt ψ t))

omit [Ideal.IsHopfIdeal k I] [IsDomain (A ⧸ I)] [FiniteDimensional k W] in
theorem linear_mem (α : Φ) {N : ℕ} {U : ℕ → Module.End k W}
    (hu : IsRootOps hr hT ρ α.2 N U) (M : Submodule k W) (v : W)
    (h : ∀ t, ρ (rootPt I hr hT α.2 t) v - v ∈ M) : U 1 v ∈ M := by
  have := hT.isHopfIdeal
  have := IsAlgClosed.instInfinite (K := k)
  let f (n : ℕ) : W ⧸ M := M.mkQ (U n v - if n = 0 then v else 0)
  have he (a : k) : ∑ n ∈ Finset.range (N+2), a ^ n • f n = 0 := by
    have hv := (Submodule.Quotient.mk_eq_zero M).mpr (h a)
    rw [← Submodule.mkQ_apply,map_sub,(hu.mono (Nat.le_add_right N 2)).rep_apply,
      map_sum] at hv
    simp only [f,map_sub,smul_sub,Finset.sum_sub_distrib]
    convert hv using 2
    · exact Finset.sum_congr rfl fun _ _ => (map_smul _ _ _).symm
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro n _ hn; simp [hn]
      · simp
  have hh := coeff_eq_zero_of_forall_sum_pow (v := f) he (by omega : 1 < N+2)
  simpa [f,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] using hh

theorem positive_root_unipotent (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
    (hy : PosOn b (cocharLatticeOf I c hc)) (i : Φ) (hi : b.IsPos i) (t : k) :
    rootPt I hr hT i.2 t ∈ uniSubgroup k k c := by
  rw [← killsIdeal_unipotent_iff]
  intro a ha
  exact killsIdeal_rootPt I hr hT i.2 t a
    (dynamicUnipotentIdeal_le_rootSubgroupIdeal I hr hT i.2 c hc (hy.pos_of_isPos hi) ha)

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem below_of_power_steps (hρ : IsRational ρ) (hp : HasPowerCurves ρ p)
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
    (hy : PosOn b (cocharLatticeOf I c hc))
    (F : ℕ → Submodule k W) (ha : Antitone F) (h₀ : F 0 = ⊤) (hend : F p = ⊥)
    (h : ∀ u ∈ uniSubgroup k k c, ∀ j, ∀ v ∈ F j, ρ u v - v ∈ F (j+1)) :
    BelowSerreBound I hr hT b ρ p := by
  refine below_of_filtration F ha h₀ hρ ?_ hend
  intro i hi N U hu j n v hv
  have hpos := b.isPos_of_mem_support hi
  have hr' := positive_root_unipotent c hc hy i hpos
  obtain ⟨ψ,hzero,hone,hpow,hadd⟩ := hp _ (isUnipotentPoint_of_mem_uniSubgroup c (hr' 1))
  by_cases hn : p ≤ n
  · rw [no_high_powers hρ hpos hu ψ hzero hone hpow hadd n hn,LinearMap.zero_apply]
    exact zero_mem _
  have hstep (m : ℕ) : ((U 1)^m) v ∈ F (j+m) := by
    induction m with
    | zero => simpa using hv
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp,← Nat.add_assoc]
      exact linear_mem i hu _ _ (fun t => h _ (hr' t) _ _ ih)
  rw [← inv_smul_smul₀ (factorial_unit (k := k) (not_le.mp hn)) (U n v),← hu.pow_one]
  exact Submodule.smul_mem _ _ (hstep n)

end AlgebraicGeometry.GroupScheme.LowHeight
