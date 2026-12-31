import Mathlib.Data.Nat.Choose.Dvd
import ReductiveReps.LowHeight.TangentWeight

/-! # Vanishing of high divided powers on a power curve

If n is the least degree ≥ p with a nonzero divided power then all
intermediate binomial coefficients of n vanish in the field. The nth
power therefore acts as the identity on the prime field. Interpolation
makes the corresponding matrix coefficient of the power curve linear,
contradicting its zero derivative.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic WithConv
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
    {p : ℕ} [Fact p.Prime] [CharP k p]

private theorem power_degree (x : Module.End k W) (v : W) (ℓ : Module.Dual k W) (p : ℕ)
    (hp : 0 < p) :
    ∃ P : Polynomial k, P.natDegree < p ∧ ∀ t, P.eval t = ℓ (powerAt p x t v) := by
  let f (n : ℕ) := Polynomial.C (ℓ (((x - 1) ^ n) v) / (n.factorial : k)) * descPochhammer k n
  refine ⟨∑ n ∈ Finset.range p, f n,?_,fun t => ?_⟩
  · apply lt_of_le_of_lt _ (show p-1 < p by omega)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun n hn => ?_)
    have := Finset.mem_range.mp hn
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((descPochhammer_natDegree k n).le.trans (by omega))
  · rw [Polynomial.eval_finsetSum,powerAt,LinearMap.sum_apply,map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold f
    rw [Polynomial.eval_mul,Polynomial.eval_C,LinearMap.smul_apply,map_smul,smul_eq_mul]
    ring

private theorem cast_pow_of_middle {n : ℕ} (hn : 0 < n)
    (h : ∀ j : ℕ, 0 < j → j < n → (n.choose j : k) = 0) (s : ℕ) : (s : k) ^ n = s := by
  induction s with
  | zero => rw [Nat.cast_zero,zero_pow hn.ne']
  | succ s ih =>
    rw [Nat.cast_succ,add_pow,Finset.sum_range_succ]
    have he : ∑ m ∈ Finset.range n, (s : k) ^ m * 1 ^ (n-m) * n.choose m = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j hj hj0
        rw [h j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj),mul_zero]
      · exact fun h0 => (h0 (Finset.mem_range.mpr hn)).elim
    rw [he,ih]
    simp [add_comm]

variable {A : Type u} [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
local notation "X" => CharLattice k I
local notation "Φ" => rootSet I hT.isTorus
local notation "H" => serreHeight I hr hT b
local notation "C" => WithConv (A →ₐ[k] Polynomial k)
variable {i : rootSet I hT.isTorus} {N : ℕ} {U : ℕ → Module.End k W}

omit [Ideal.IsHopfIdeal k I] [IsDomain (A ⧸ I)] in
private theorem binomial_vanish (hu : IsRootOps hr hT ρ i.2 N U) {n : ℕ}
    (hn : p ≤ n) (hne : U n ≠ 0) (hmin : ∀ j < n, p ≤ j → U j = 0)
    (j : ℕ) (hj : 0 < j) (hjn : j < n) : (n.choose j : k) = 0 := by
  have := hT.isHopfIdeal
  by_cases h : j < p ∧ n - j < p
  · exact (CharP.cast_eq_zero_iff k p _).mpr ((Fact.out : p.Prime).dvd_choose h.1 h.2 hn)
  by_contra h0
  refine hne (LinearMap.ext fun v => ?_)
  change U n v = 0
  have he := hu.mul j (n-j) v
  rw [Nat.add_sub_of_le hjn.le] at he
  rw [← inv_smul_smul₀ h0 (U n v),← he]
  by_cases h' : p ≤ j
  · rw [hmin j hjn h',LinearMap.zero_apply,smul_zero]
  · rw [hmin (n-j) (by omega) (by omega),LinearMap.zero_apply,map_zero,smul_zero]

variable [FiniteDimensional k W]

private theorem nonzero_component (hρ : IsRational ρ)
    (hi : b.IsPos i) (hu : IsRootOps hr hT ρ i.2 N U) {n : ℕ} (hne : U n ≠ 0) :
    ∃ (μ : X) (v : W) (ℓ : Module.Dual k W), v ∈ wt I ρ μ ∧
      (∀ ν ≠ μ+n • i.1, ∀ w ∈ wt I ρ ν, ℓ w = 0) ∧
      ∀ a : k, ℓ (ρ (rootPt I hr hT i.2 a) v) = a ^ n := by
  obtain ⟨μ,v,hv,hnv⟩ := detect_weight hρ hne hT
  obtain ⟨π,_,hπ,hπ'⟩ := exists_wtProj hT hρ (μ + n • i.1)
  obtain ⟨ℓ,hℓ⟩ : ∃ ℓ : Module.Dual k W, ℓ (U n v) = 1 := by
    obtain ⟨f,hf⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff k _).mp hnv)
    exact ⟨(f (U n v))⁻¹ • f,by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hf]⟩
  refine ⟨μ,v,ℓ ∘ₗ π,hv,fun ν hν w hw => ?_,fun a => ?_⟩
  · rw [LinearMap.comp_apply,hπ' _ hν w hw,map_zero]
  rw [LinearMap.comp_apply,hu.rep_apply,map_sum,Finset.sum_eq_single n]
  · rw [map_smul,hπ _ (hu.mem_wt hv n),map_smul,hℓ,smul_eq_mul,mul_one]
  · intro j _ hj
    rw [map_smul,hπ' _ _ _ (hu.mem_wt hv j),smul_zero]
    intro he
    have he' := congrArg (serreHeight I hr hT b) (add_left_cancel he)
    rw [height_nsmul,height_nsmul] at he'
    exact hj (Nat.cast_injective (R := ℤ) (mul_right_cancel₀
      (show H i.1 ≠ 0 by have := height_pos_root hi; omega) he'))
  · intro h
    exact (hne (hu.eq_zero n (by simpa using h))).elim

omit [Ideal.IsHopfIdeal k I] [IsDomain (A ⧸ I)] [FiniteDimensional k W] in
private theorem power_identity (hρ : IsRational ρ) (v : W) (ℓ : Module.Dual k W)
    (ψ : C) (h₀ : pointAt ψ 0 = 1) (h₁ : pointAt ψ 1 = rootPt I hr hT i.2 1)
    (hpow : ∀ t, ρ (pointAt ψ t) = powerAt p (ρ (rootPt I hr hT i.2 1)) t)
    (hadd : ∀ s t, ρ (pointAt ψ (s+t)) = ρ (pointAt ψ s) * ρ (pointAt ψ t))
    (he : ∀ s : ℕ, ℓ (ρ (rootPt I hr hT i.2 (s : k)) v) = s) :
    ψ.ofConv (hρ.mcoeff ℓ v) = Polynomial.X := by
  have := hT.isHopfIdeal
  have hp := (Fact.out : p.Prime).one_lt
  have hnat (s : ℕ) : ρ (pointAt ψ (s : k)) = ρ (rootPt I hr hT i.2 (s : k)) := by
    induction s with
    | zero => rw [Nat.cast_zero,h₀,rootPt_zero]
    | succ s ih => rw [Nat.cast_succ,hadd,ih,h₁,rootPt_add,map_mul]
  obtain ⟨P,hdeg,hP⟩ := power_degree (ρ (rootPt I hr hT i.2 1)) v ℓ p (by omega)
  have hP' : ψ.ofConv (hρ.mcoeff ℓ v) = P := by
    have := IsAlgClosed.instInfinite (K := k)
    apply Polynomial.funext
    intro t
    rw [← pointAt_apply,hρ.mcoeff_apply,hpow,hP]
  have hin : Set.InjOn (fun s : ℕ => (s : k)) (Finset.range p) := by
    simpa using CharP.natCast_injOn_Iio k p
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.range p) hin ?_ ?_ (fun s _ => ?_)
  · rw [hP',Finset.card_range]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
  · rw [Polynomial.degree_X,Finset.card_range]
    exact_mod_cast hp
  · rw [Polynomial.eval_X,← pointAt_apply,hρ.mcoeff_apply,hnat,he]

/-- A root subgroup admitting a power curve has no divided powers
of degree p or above in the representation. -/
theorem no_high_powers (hρ : IsRational ρ) (hi : b.IsPos i)
    (hu : IsRootOps hr hT ρ i.2 N U)
    (ψ : C) (h₀ : pointAt ψ 0 = 1) (h₁ : pointAt ψ 1 = rootPt I hr hT i.2 1)
    (hpow : ∀ t, ρ (pointAt ψ t) = powerAt p (ρ (rootPt I hr hT i.2 1)) t)
    (hadd : ∀ s t, ρ (pointAt ψ (s+t)) = ρ (pointAt ψ s) * ρ (pointAt ψ t))
    (n : ℕ) (hn : p ≤ n) : U n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hne
    have hp := (Fact.out : p.Prime).one_lt
    obtain ⟨μ,v,ℓ,hv,hℓ,he⟩ := nonzero_component hρ hi hu hne
    have hcast := cast_pow_of_middle (by omega : 0 < n)
      (binomial_vanish (i := i) hu hn hne ih)
    have h := power_identity (i := i) hρ v ℓ ψ h₀ h₁ hpow hadd (fun s => (he s).trans (hcast s))
    have hz := coeff_one_zero hρ hv hi (by omega : 2 ≤ n) ℓ hℓ ψ h₀
    rw [h,Polynomial.coeff_X_one] at hz
    exact one_ne_zero hz

end AlgebraicGeometry.GroupScheme.LowHeight
