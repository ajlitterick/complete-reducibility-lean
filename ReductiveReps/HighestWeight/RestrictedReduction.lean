/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.HighestWeight.Premet
import ReductiveReps.HighestWeight.PAdic
import ReductiveReps.Weights.SmallModules

/-!
# Extensions of simple modules and their restricted parts

Let `G = Spec A` be connected reductive over an algebraically closed field of characteristic `p`, with maximal torus `T = Spec (A ⧸ I)`. The operators
`rootOp g` on a rational module are the coefficients of `t` in `ρ (x_g(t))`, for the roots `g`.

* `rootOp_natural`: the operators commute with maps of modules.
* `infInv`: the vectors killed by all operators `rootOp g`; `infInv_stable`: they form a submodule.
* `dvd_coroot_of_infTriv`: if all operators are zero on a module, then `p` divides `⟨ν, α^∨⟩` for its weights `ν` and the roots `α`.
* `InfTriv.exists_untwist`: if all operators are zero and all weights are divisible by `p`, then the module is the Frobenius twist of a rational module.
* `exists_infHom_lift`, `IsExt.lift_or_weight`: the maps which commute with the operators `rootOp g` lift through an extension, or a weight condition holds.
* `IsExt.splits_of_lift`: if all these maps lift, the extension splits.
* `IsExt.exists_isExt_infHom`, `IsExt.exists_untwist`: an extension of `L ⊗ R` by `L ⊗ R₁`, with `L` restricted, comes from an extension of the untwisted modules.
* `le_add_of_wt_eq`: the bound for the labels which follows from the weight condition.
* `exists_long_root`, `card_support_lt_finrank`, `eq_of_infHom_ne_zero`: auxiliary results on roots, dimensions and restricted weights.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {σ : Representation k (WithConv (A →ₐ[k] k)) W}

/-! ### Vectors killed by the operators of the roots -/

omit [IsDomain (A ⧸ I)] in
/-- The operators for the roots commute with maps of modules. -/
theorem rootOp_natural (hρ : IsRational ρ) (hσ : IsRational σ) (φ : V →ₗ[k] W) (hφ : ∀ g v, φ (ρ g v) = σ g (φ v)) (g : CharLattice k I) (v : V) :
    φ (rootOp hred hT ρ g v) = rootOp hred hT σ g (φ v) := by
  by_cases hg : g ∈ rootSet I hT.isTorus
  · obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hg
    obtain ⟨M, Y, hY⟩ := exists_rootOps hred hT hσ hg
    rw [rootOp_eq hred hT hX, rootOp_eq hred hT hY, hY.eq_of_forall (w := fun n => φ (X n v)) (M := N) (fun a => by
      rw [← hφ, hX.rep_apply, map_sum]; simp only [map_smul]) 1]
    split_ifs with h
    · rfl
    · rw [hX.eq_zero 1 (by omega)]; simp
  · rw [rootOp_of_notMem hred hT hg, rootOp_of_notMem hred hT hg]; simp

variable (ρ) in
/-- The vectors which are killed by the operators for all roots. -/
noncomputable def infInv : Submodule k V := ⨅ g, LinearMap.ker (rootOp hred hT ρ g)

variable (ρ) in
/-- All operators for the roots are zero. This holds for Frobenius twists. -/
def InfTriv : Prop := ∀ g, rootOp hred hT ρ g = 0

omit [IsDomain (A ⧸ I)] [FiniteDimensional k V] in
theorem mem_infInv {v : V} : v ∈ infInv hred hT ρ ↔ ∀ g, rootOp hred hT ρ g v = 0 := by simp [infInv, Submodule.mem_iInf]

omit [IsDomain (A ⧸ I)] in
/-- The operators for the roots are nilpotent. -/
theorem exists_rootOp_pow_eq_zero (hρ : IsRational ρ) (g : CharLattice k I) : ∃ n : ℕ, rootOp hred hT ρ g ^ n = 0 := by
  by_cases hg : g ∈ rootSet I hT.isTorus
  · obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hg
    refine ⟨N, LinearMap.ext fun v => ?_⟩
    rw [rootOp_eq hred hT hX, hX.pow_one, hX.eq_zero N le_rfl]; simp
  · exact ⟨1, by rw [rootOp_of_notMem hred hT hg, pow_one]⟩

/-- The vectors killed by the operators for all roots form a submodule. -/
theorem infInv_stable (hρ : IsRational ρ) (x : WithConv (A →ₐ[k] k)) : ∀ v ∈ infInv hred hT ρ, ρ x v ∈ infInv hred hT ρ := fun v hv => by
  have key : ∀ d ∈ Algebra.adjoin k (Set.range (rootOp hred hT ρ)), ∃ c : k, ∀ v ∈ infInv hred hT ρ, d v = c • v := fun d hd => by
    induction hd using Algebra.adjoin_induction with
    | mem d hd => obtain ⟨g, rfl⟩ := hd; exact ⟨0, fun v hv => by rw [(mem_infInv hred hT).1 hv g, zero_smul]⟩
    | algebraMap r => exact ⟨r, fun v _ => rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, fun v hv => by rw [LinearMap.add_apply, ha v hv, hb v hv, add_smul]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, fun v hv => by rw [mul_apply_eq_comp, hb v hv, map_smul, ha v hv, smul_smul, mul_comm]⟩
  refine (mem_infInv hred hT).2 fun g => ?_
  obtain ⟨c, hc⟩ := key _ (conj_mem_adjoin_rootOp hred hT hρ x⁻¹ (Algebra.subset_adjoin ⟨g, rfl⟩))
  rw [inv_inv] at hc
  have h1 : ∀ v ∈ infInv hred hT ρ, rootOp hred hT ρ g (ρ x v) = c • ρ x v := fun v hv => by
    have h2 := congrArg (ρ x) (hc v hv)
    rw [map_smul, mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp (ρ x), rep_mul_inv_self] at h2
    exact h2
  have h2 : ∀ n : ℕ, (rootOp hred hT ρ g ^ n) (ρ x v) = c ^ n • ρ x v := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h1 v hv, smul_smul, pow_succ]
  obtain ⟨n, hn⟩ := exists_rootOp_pow_eq_zero hred hT hρ g
  have h3 := h2 n
  rw [hn, LinearMap.zero_apply] at h3
  rw [h1 v hv]
  rcases smul_eq_zero.1 h3.symm with h | h
  · rw [eq_zero_of_pow_eq_zero h, zero_smul]
  · rw [h, smul_zero]

omit [IsDomain (A ⧸ I)] in
theorem InfTriv.of_injective (h : InfTriv hred hT σ) (hρ : IsRational ρ) (hσ : IsRational σ) (φ : V →ₗ[k] W) (hφ : Function.Injective φ)
    (hc : ∀ g v, φ (ρ g v) = σ g (φ v)) : InfTriv hred hT ρ := fun g => LinearMap.ext fun v => hφ (by
  rw [rootOp_natural hred hT hρ hσ φ hc, h g]; simp)

omit [IsDomain (A ⧸ I)] in
theorem InfTriv.of_surjective (h : InfTriv hred hT ρ) (hρ : IsRational ρ) (hσ : IsRational σ) (φ : V →ₗ[k] W) (hφ : Function.Surjective φ)
    (hc : ∀ g v, φ (ρ g v) = σ g (φ v)) : InfTriv hred hT σ := fun g => LinearMap.ext fun w => by
  obtain ⟨v, rfl⟩ := hφ w
  rw [← rootOp_natural hred hT hρ hσ φ hc, h g]; simp

/-! ### Modules on which the operators are zero -/

section Char

variable (p : ℕ) [Fact p.Prime] [CharP k p] {hred hT}

omit [IsDomain (A ⧸ I)] [FiniteDimensional k V] [Fact p.Prime] in
/-- If `X 1 = 0` then `X n = 0` unless `p` divides `n`. -/
theorem IsRootOps.eq_zero_of_not_dvd {α : CharLattice k I} {hα : α ∈ rootSet I hT.isTorus} {N : ℕ} {X : ℕ → Module.End k V}
    (h : IsRootOps hred hT ρ hα N X) (h1 : X 1 = 0) {n : ℕ} (hn : ¬ p ∣ n) : X n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by have : n ≠ 0 := fun h0 => hn (h0 ▸ dvd_zero p); omega⟩
  refine LinearMap.ext fun v => ?_
  have h2 := h.mul 1 m v
  rw [h1, LinearMap.zero_apply, Nat.choose_one_right] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_left fun h0 => hn ((CharP.cast_eq_zero_iff k p _).1 h0)

omit [IsDomain (A ⧸ I)] [FiniteDimensional k V] [Fact p.Prime] in
theorem InfTriv.op_eq_zero (h : InfTriv hred hT ρ) {α : CharLattice k I} {hα : α ∈ rootSet I hT.isTorus} {N : ℕ} {X : ℕ → Module.End k V}
    (hX : IsRootOps hred hT ρ hα N X) {n : ℕ} (hn : ¬ p ∣ n) : X n = 0 :=
  hX.eq_zero_of_not_dvd p (by rw [← rootOp_eq hred hT hX, h α]) hn

omit [Fact p.Prime] in
/-- If the operators for the roots are zero, then `p` divides `⟨ν, α^∨⟩` for all weights `ν` and all roots `α`. -/
theorem dvd_coroot_of_infTriv (hρ : IsRational ρ) (h : InfTriv hred hT ρ) {ν : CharLattice k I} (hν : wt I ρ ν ≠ ⊥) {α : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus) : (p : ℤ) ∣ (weylRootDatum I hred hT).coroot α ν := by
  -- the case of a nonnegative label
  have key : ∀ ν : CharLattice k I, wt I ρ ν ≠ ⊥ → 0 ≤ (weylRootDatum I hred hT).coroot α ν → (p : ℤ) ∣ (weylRootDatum I hred hT).coroot α ν :=
      fun ν hν h0 => by
    classical
    obtain ⟨v, hv, hv0⟩ := (wt I ρ ν).ne_bot_iff.1 hν
    obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hα
    obtain ⟨M, Y, hY⟩ := exists_rootOps hred hT hρ (neg_mem_rootSet I hred hT hα)
    obtain ⟨c, -, hc⟩ := exists_string (hred := hred) (hT := hT) hρ hα hX hY
    let P : ℕ → Prop := fun n => X n v ≠ 0
    have hP0 : P 0 := by change X 0 v ≠ 0; rw [hX.zero]; exact hv0
    have hPN : ∀ n, P n → n ≤ N := fun n hn => by
      by_contra h2
      exact hn (by rw [hX.eq_zero n (by omega)]; rfl)
    let n := Nat.findGreatest P N
    have hn : P n := Nat.findGreatest_spec (Nat.zero_le N) hP0
    have hmax : ∀ j, 1 ≤ j → X j (X n v) = 0 := fun j hj => by
      rw [hX.mul]
      have : X (j + n) v = 0 := by
        by_contra h2
        have h3 := Nat.le_findGreatest (P := P) (hPN _ h2) h2
        change j + n ≤ n at h3
        omega
      rw [this, smul_zero]
    have hpn : p ∣ n := by
      by_contra h2
      exact hn (by rw [h.op_eq_zero p hX h2]; rfl)
    have hw := hX.mem_wt hv n
    have hlab : (weylRootDatum I hred hT).coroot α (ν + n • α) = (weylRootDatum I hred hT).coroot α ν + 2 * n := by
      rw [map_add, map_nsmul, (weylRootDatum I hred hT).coroot_self hα, nsmul_eq_mul]; ring
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (weylRootDatum I hred hT).coroot α (ν + n • α) = m := ⟨_, (Int.toNat_of_nonneg (by rw [hlab]; positivity)).symm⟩
    have h2 := hc hw hmax hm 1
    have hY1 : Y 1 = 0 := by rw [← rootOp_eq hred hT hY, h (-α)]
    rw [hY1, LinearMap.zero_apply, map_zero, smul_zero, Nat.choose_one_right] at h2
    have h3 : p ∣ m := (CharP.cast_eq_zero_iff k p _).1 ((smul_eq_zero.1 h2.symm).resolve_right hn)
    have h4 : (weylRootDatum I hred hT).coroot α ν = m - 2 * n := by rw [← hm, hlab]; ring
    rw [h4]
    exact dvd_sub (Int.natCast_dvd_natCast.2 h3) (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 hpn) 2)
  rcases le_total 0 ((weylRootDatum I hred hT).coroot α ν) with h0 | h0
  · exact key ν hν h0
  · have h1 : (weylRootDatum I hred hT).coroot α ((weylRootDatum I hred hT).s α • ν) = -(weylRootDatum I hred hT).coroot α ν := by
      rw [(weylRootDatum I hred hT).s_smul hα, map_sub, map_zsmul, (weylRootDatum I hred hT).coroot_self hα, smul_eq_mul]; ring
    have h2 := key _ (wt_smul_ne_bot ((weylRootDatum I hred hT).s α) hν) (by rw [h1]; omega)
    rwa [h1, dvd_neg] at h2

/-- In a semisimple group with fundamental weights, a weight with labels divisible by `N` is divisible by `N`. -/
theorem HasFundamental.exists_nsmul_eq {b : (reductiveRootDatum I hred hT).Base} (hf : HasFundamental b) (hss : IsSemisimpleGroup I hred hT) {N : ℕ}
    {ν : CharLattice k I} (h : ∀ i ∈ b.support, (N : ℤ) ∣ (weylRootDatum I hred hT).coroot i.1 ν) : ∃ μ, ν = N • μ := by
  obtain ⟨μ, hμ⟩ := hf fun i => (weylRootDatum I hred hT).coroot i.1.1 ν / N
  refine ⟨μ, sub_eq_zero.1 (eq_zero_of_labels_of_isSemisimple (b := b) hss fun i hi => ?_)⟩
  rw [map_sub, map_nsmul, hμ ⟨i, hi⟩, nsmul_eq_mul, Int.mul_ediv_cancel' (h i hi), sub_self]

end Char

/-! ### Untwisting -/

section Cell

variable (c : Cocharacter k (Spec[k] A))

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- For `q ∈ P_c(k)` with limit `m`, the function `q ↦ e(m⁻¹ q)` is regular. -/
theorem exists_eq_limit_inv_mul (e : A) : ∃ E : A, ∀ q m : WithConv (A →ₐ[k] k), (∀ a, m.ofConv a = q.ofConv (dynCoeff k c 0 a)) →
    q.ofConv E = (m⁻¹ * q).ofConv e := by
  let Θ : A ⊗[k] A →ₗ[k] A := TensorProduct.lift ((LinearMap.mul k A) ∘ₗ dynCoeffLin c 0 ∘ₗ HopfAlgebra.antipode k)
  refine ⟨Θ (Coalgebra.comul (R := k) e), fun q m hm => ?_⟩
  rw [AlgHom.convMul_apply]
  generalize Coalgebra.comul (R := k) e = t
  induction t with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul x y =>
    have h1 : m⁻¹.ofConv x = m.ofConv (HopfAlgebra.antipode k x) := rfl
    simp only [Θ, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.mul_apply', dynCoeffLin_apply, map_mul]
    rw [← hm, ← h1]
    simp

/-- The function `φ` on the open cell `U_{-c} P_c` is rational. -/
def CellRat (φ : WithConv (A →ₐ[k] k) → WithConv (A →ₐ[k] k) → k) : Prop :=
  ∃ s b : A, s ≠ 0 ∧ ∀ u p : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) u →
      KillsIdeal k A (dynamicParabolicIdeal k A c) p → (u * p).ofConv b = (u * p).ofConv s * φ u p

variable {c}

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
theorem CellRat.mul {φ ψ : WithConv (A →ₐ[k] k) → WithConv (A →ₐ[k] k) → k} (h : CellRat c φ) (h' : CellRat c ψ) :
    CellRat c fun u p => φ u p * ψ u p := by
  obtain ⟨s, b, hs, hb⟩ := h
  obtain ⟨s', b', hs', hb'⟩ := h'
  exact ⟨s * s', b * b', mul_ne_zero hs hs', fun u p hu hp => by rw [map_mul, map_mul, hb u p hu hp, hb' u p hu hp]; ring⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
theorem CellRat.sum {ι : Type*} (S : Finset ι) {φ : ι → WithConv (A →ₐ[k] k) → WithConv (A →ₐ[k] k) → k} (h : ∀ i ∈ S, CellRat c (φ i)) :
    CellRat c fun u p => ∑ i ∈ S, φ i u p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 0, one_ne_zero, fun u p _ _ => by simp⟩
  | insert i S hi ih =>
    obtain ⟨s, b, hs, hb⟩ := h i (Finset.mem_insert_self i S)
    obtain ⟨s', b', hs', hb'⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨s * s', s' * b + s * b', mul_ne_zero hs hs', fun u p hu hp => ?_⟩
    simp only [Finset.sum_insert hi]
    rw [map_add, map_mul, map_mul, map_mul, hb u p hu hp, hb' u p hu hp]; ring

theorem cellRat_right (E : A) : CellRat c fun _ p => p.ofConv E := exists_mul_eq_on_cell c E

theorem cellRat_left (e : A) : CellRat c fun u _ => u.ofConv e := by
  obtain ⟨E, hE⟩ := exists_eq_limit_inv_mul c.neg (HopfAlgebra.antipode k e)
  obtain ⟨s, b, hs, hb⟩ := exists_mul_eq_on_cell c.neg E
  have hS : ∀ (g : WithConv (A →ₐ[k] k)) (a : A), g⁻¹.ofConv a = g.ofConv (HopfAlgebra.antipode k a) := fun g a => rfl
  refine ⟨HopfAlgebra.antipode k s, HopfAlgebra.antipode k b, fun h0 => hs ?_, fun u p hu hp => ?_⟩
  · refine eq_zero_of_forall_cell c fun u p _ _ => ?_
    rw [← inv_inv (u * p), hS, h0, map_zero]
  · obtain ⟨l, h1, h2, h3⟩ := BMR.exists_limit c hp
    rw [← hS, ← hS]
    have hp' : (u * p)⁻¹ = (l⁻¹ * p)⁻¹ * (l⁻¹ * u⁻¹) := by group
    have hu' := (killsIdeal_unipotent_iff k _).1 hu
    have hl' : l ∈ leviSubgroup k k c.neg := by rw [leviSubgroup_neg]; exact (killsIdeal_levi_iff k _).1 h2
    have hlP : l⁻¹ ∈ parSubgroup k k c.neg :=
      (killsIdeal_parabolic_iff k _).1 fun a ha => (killsIdeal_levi_iff k _).2 (inv_mem hl') a (dynamicParabolicIdeal_le_dynamicLeviIdeal k A _ ha)
    have huP : u⁻¹ ∈ parSubgroup k k c.neg := inv_mem ((killsIdeal_parabolic_iff k _).1 fun a ha =>
      hu a (dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A _ ha))
    rw [hp', hb _ _ (by rw [Cocharacter.neg_neg_eq]; exact (killsIdeal_unipotent_iff k _).2 (inv_mem ((killsIdeal_unipotent_iff k _).1 h3)))
      ((killsIdeal_parabolic_iff k _).2 (mul_mem hlP huP))]
    congr 1
    obtain ⟨m, h4, h5, h6⟩ := BMR.exists_limit c.neg ((killsIdeal_parabolic_iff k _).2 (mul_mem hlP huP))
    have h7 : m⁻¹ * l⁻¹ = 1 := by
      refine eq_one_of_mem_uniSubgroup_neg_inf_parSubgroup c ?_ ?_
      · have h8 := mul_mem ((killsIdeal_unipotent_iff k _).1 h6) hu'
        rwa [mul_assoc, mul_assoc, inv_mul_cancel, mul_one] at h8
      · have h8 := (killsIdeal_levi_iff k _).1 h5
        rw [leviSubgroup_neg] at h8
        exact (killsIdeal_parabolic_iff k _).1 fun a ha => (killsIdeal_levi_iff k _).2 (mul_mem (inv_mem h8) (inv_mem ((killsIdeal_levi_iff k _).1 h2))) a
          (dynamicParabolicIdeal_le_dynamicLeviIdeal k A _ ha)
    rw [hE _ m h4, ← mul_assoc, h7, one_mul, ← hS, inv_inv]

end Cell

section Untwist

variable (p : ℕ) [Fact p.Prime] [CharP k p] {hred hT}

omit [IsDomain (A ⧸ I)] in
/-- The matrix coefficients on a unipotent radical `U_c(k)` are `p`-th powers of regular functions, if the operators for the roots are zero. -/
theorem InfTriv.exists_pow_unipotent (hρ : IsRational ρ) (h : InfTriv hred hT ρ) {c : Cocharacter k (Spec[k] A)}
    (hc : CocharFactorsThrough I c) (f : Module.Dual k V) (v : V) :
    ∃ e : A, ∀ x, KillsIdeal k A (dynamicUnipotentIdeal k A c) x → f (ρ x v) = x.ofConv e ^ p := by
  have := IsAlgClosed.instInfinite (K := k)
  obtain ⟨N, αs, hαs, hinj, hall⟩ := exists_posRootFamily I hT c hc
  have key : ∀ (L : List (Fin N)) (f : Module.Dual k V) (v : V), ∃ P : MvPolynomial (Fin N) k, ∀ a : Fin N → k,
      f (ρ (L.map fun i => rootPt I hred hT (hαs i).1 (a i)).prod v) = MvPolynomial.aeval a P ^ p := fun L => by
    induction L with
    | nil =>
      intro f v
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (f v) (Fact.out : p.Prime).pos
      exact ⟨MvPolynomial.C d, fun a => by simp [hd]⟩
    | cons i L ih =>
      intro f v
      let B := Module.finBasis k V
      obtain ⟨M, X, hX⟩ := exists_rootOps hred hT hρ (hαs i).1
      choose P hP using fun j => ih (B.coord j) v
      choose d hd using fun (j) (n : ℕ) => IsAlgClosed.exists_pow_nat_eq (f (X n (B j))) (Fact.out : p.Prime).pos
      have h1 : ∀ j (a : Fin N → k), f (ρ (rootPt I hred hT (hαs i).1 (a i)) (B j)) =
          MvPolynomial.aeval a (∑ n ∈ Finset.range M, if p ∣ n then MvPolynomial.C (d j n) * MvPolynomial.X i ^ (n / p) else 0) ^ p := fun j a => by
        rw [hX.rep_apply, map_sum, map_sum, sum_pow_char]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs with hn
        · rw [map_smul, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, mul_pow, ← pow_mul, Nat.div_mul_cancel hn, smul_eq_mul, mul_comm]
          congr 1; exact (hd j n).symm
        · rw [h.op_eq_zero p hX hn]; simp [(Fact.out : p.Prime).ne_zero]
      refine ⟨∑ j, (∑ n ∈ Finset.range M, if p ∣ n then MvPolynomial.C (d j n) * MvPolynomial.X i ^ (n / p) else 0) * P j, fun a => ?_⟩
      rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ← B.sum_repr (ρ (L.map fun i => rootPt I hred hT (hαs i).1 (a i)).prod v), map_sum,
        map_sum, map_sum, sum_pow_char]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, map_mul, mul_pow, ← h1, ← hP, smul_eq_mul, mul_comm]; rfl
  obtain ⟨P, hP⟩ := key (List.finRange N) f v
  obtain ⟨y, hy⟩ := (prodComorph_bijective I hred hT c hc αs hαs hinj hall).2 P
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [prodComorph_mk] at hy
  refine ⟨e, fun x hx => ?_⟩
  obtain ⟨a, ha, -⟩ := existsUnique_prodPt_eq I hred hT c hc αs hαs hinj hall x hx
  have h2 := hP a
  rw [← List.ofFn_eq_map] at h2
  rw [← ha, h2, ← hy, list_prod_rootPt_eq_convPost, convPost_ofConv_apply]

include hT in
/-- The matrix coefficients on `T(k)` are `p`-th powers of regular functions, if all weights are divisible by `p`. -/
theorem exists_pow_torus (hρ : IsRational ρ) (h : ∀ ν, wt I ρ ν ≠ ⊥ → ∃ μ, ν = p • μ) (f : Module.Dual k V) (v : V) :
    ∃ e : A, ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I t → f (ρ t v) = t.ofConv e ^ p := by
  classical
  obtain ⟨S, w, hw, rfl⟩ := exists_wt_decomp hT.isTorus hρ v
  have h1 : ∀ ν, ∃ e : A, ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I t → f (ρ t (w ν)) = t.ofConv e ^ p := fun ν => by
    by_cases h0 : wt I ρ ν = ⊥
    · have h2 := hw ν
      rw [h0, Submodule.mem_bot] at h2
      exact ⟨0, fun t _ => by rw [h2]; simp [(Fact.out : p.Prime).ne_zero]⟩
    · obtain ⟨μ, rfl⟩ := h ν h0
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul μ).val
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (f (w (p • μ))) (Fact.out : p.Prime).pos
      refine ⟨d • a, fun t ht => ?_⟩
      have ht' : ∀ a ∈ I, t.ofConv a = 0 := ht
      have h2 : torusPtChar I t ht' (Multiplicative.ofAdd μ) = t.ofConv a := by rw [torusPtChar_ofAdd, ← ha]; rfl
      rw [hw _ t ht', map_smul, ofAdd_nsmul, map_pow, h2, map_smul, smul_eq_mul, smul_eq_mul, mul_pow, hd, mul_comm]
  choose e he using h1
  refine ⟨∑ ν ∈ S, e ν, fun t ht => ?_⟩
  rw [map_sum, map_sum, map_sum, sum_pow_char]
  exact Finset.sum_congr rfl fun ν _ => he ν t ht

/-- **The matrix coefficients are `p`-th powers**, if the operators for the roots are zero and all weights are divisible by `p`. -/
theorem InfTriv.exists_pow (b : (reductiveRootDatum I hred hT).Base) (hρ : IsRational ρ) (h : InfTriv hred hT ρ) (hw : ∀ ν, wt I ρ ν ≠ ⊥ → ∃ μ, ν = p • μ) (f : Module.Dual k V) (v : V) :
    ∃ e : A, ∀ g : WithConv (A →ₐ[k] k), f (ρ g v) = g.ofConv e ^ p := by
  obtain ⟨y, hy⟩ := exists_posOn b
  obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  have hLT : dynamicLeviIdeal k A c = I := dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hy.isRegularCochar
  let B := Module.finBasis k V
  choose eU hU using fun i => h.exists_pow_unipotent p hρ (cocharFactorsThrough_neg I hc) f (B i)
  choose eT hT' using fun i j => exists_pow_torus (hT := hT) p hρ hw (B.coord i) (B j)
  choose eX hX using fun j => h.exists_pow_unipotent p hρ hc (B.coord j) v
  choose EX hEX using fun j => exists_eq_limit_inv_mul c (eX j)
  obtain ⟨F, hF⟩ := hρ f v
  let ψ : WithConv (A →ₐ[k] k) → WithConv (A →ₐ[k] k) → k := fun u q =>
    ∑ i, ∑ j, u.ofConv (eU i) * (q.ofConv (dynCoeff k c 0 (eT i j)) * q.ofConv (EX j))
  obtain ⟨s, d, hs, hd⟩ : CellRat c ψ := CellRat.sum _ fun i _ => CellRat.sum _ fun j _ =>
    (cellRat_left _).mul ((cellRat_right _).mul (cellRat_right _))
  have hcell : ∀ u q, KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) u → KillsIdeal k A (dynamicParabolicIdeal k A c) q →
      (u * q).ofConv F = ψ u q ^ p := fun u q hu hq => by
    obtain ⟨l, h1, h2, h3⟩ := BMR.exists_limit c hq
    rw [hLT] at h2
    have h4 : u * q = u * (l * (l⁻¹ * q)) := by group
    rw [← hF, h4, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← B.sum_repr (ρ (l⁻¹ * q) v), map_sum]
    simp only [ψ]
    rw [Finset.sum_comm, sum_pow_char, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, map_smul, ← B.sum_repr (ρ l (B j)), map_sum, map_sum, smul_eq_mul, Finset.mul_sum, sum_pow_char]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_pow, mul_pow, ← hU i u hu, ← h1, ← hT' i j l h2, hEX j q l h1, ← hX j _ h3]
    simp only [Module.Basis.coord_apply]; ring
  have hBF : d ^ p = s ^ p * F := by
    refine sub_eq_zero.1 (eq_zero_of_forall_cell c fun u q hu hq => ?_)
    rw [map_sub, map_mul, map_pow, map_pow, hd u q hu hq, hcell u q hu hq, mul_pow, sub_self]
  have := isIntegrallyClosed_hopf (k := k) (A := A)
  let K := FractionRing A
  have hsK : algebraMap A K s ≠ 0 := fun h => hs (IsFractionRing.injective A K (h.trans (map_zero _).symm))
  obtain ⟨φ, hφ⟩ : ∃ φ : A, algebraMap A K φ = algebraMap A K d / algebraMap A K s := by
    refine IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (Fact.out : p.Prime).pos ?_
    have h1 : (algebraMap A K d / algebraMap A K s) ^ p = algebraMap A K F := by
      rw [div_pow, div_eq_iff (pow_ne_zero p hsK), ← map_pow, hBF, map_mul, map_pow, mul_comm]
    rw [h1]; exact isIntegral_algebraMap
  have hφB : d = s * φ := IsFractionRing.injective A K (by rw [map_mul, hφ, mul_div_cancel₀ _ hsK])
  have hφF : φ ^ p = F := by
    rw [hφB, mul_pow] at hBF
    exact mul_left_cancel₀ (pow_ne_zero p hs) hBF
  exact ⟨φ, fun g => by rw [hF, ← hφF, map_pow]⟩

/-- **Untwisting.** Let the operators for the roots be zero on a rational module and let all weights be divisible by `p`. Then the module is the Frobenius
twist of a rational module. -/
theorem InfTriv.exists_untwist (b : (reductiveRootDatum I hred hT).Base) (hρ : IsRational ρ) (h : InfTriv hred hT ρ) (hw : ∀ ν, wt I ρ ν ≠ ⊥ → ∃ μ, ν = p • μ) :
    ∃ (n : ℕ) (σ : Representation k (WithConv (A →ₐ[k] k)) (Fin n → k)) (e : V ≃ₗ[k] FrobTwist k p 1 (Fin n → k)), IsRational σ ∧
      ∀ g v, e (ρ g v) = twistRep p 1 σ g (e v) := by
  let B := Module.finBasis k V
  let n := Module.finrank k V
  choose φ hφ using fun i j => h.exists_pow p b hρ hw (B.coord i) (B j)
  have hp := (Fact.out : p.Prime)
  have hinj : ∀ {x y : k}, x ^ p = y ^ p → x = y := fun {x y} h => frobenius_inj k p h
  let r : k → k := (iterateFrobeniusEquiv k p 1).symm
  have hr : ∀ x, r x ^ p = x := fun x => by
    have := (iterateFrobeniusEquiv k p 1).apply_symm_apply x
    rwa [iterateFrobeniusEquiv_apply, iterateFrobenius_def, pow_one] at this
  let σ : Representation k (WithConv (A →ₐ[k] k)) (Fin n → k) :=
    { toFun := fun g => Matrix.mulVecLin (Matrix.of fun i j => g.ofConv (φ i j))
      map_one' := by
        change _ = LinearMap.id
        rw [← Matrix.mulVecLin_one]
        congr 1; ext i j
        refine hinj ?_
        rw [Matrix.of_apply, ← hφ, map_one, one_apply_eq_self, Module.Basis.coord_apply, B.repr_self, Matrix.one_apply, Finsupp.single_apply]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, hp.ne_zero]
      map_mul' := fun g h => by
        change _ = Matrix.mulVecLin _ ∘ₗ Matrix.mulVecLin _
        rw [← Matrix.mulVecLin_mul]
        congr 1; ext i j
        refine hinj ?_
        rw [Matrix.of_apply, ← hφ, Matrix.mul_apply, sum_pow_char, map_mul, mul_apply_eq_comp, ← B.sum_repr (ρ h (B j)), map_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.of_apply, Matrix.of_apply, mul_pow, ← hφ, ← hφ, map_smul, map_smul, smul_eq_mul, mul_comm]; rfl }
  have hσ : ∀ g (x : Fin n → k) i, σ g x i = ∑ j, g.ofConv (φ i j) * x j := fun g x i => rfl
  let e : V →ₗ[k] FrobTwist k p 1 (Fin n → k) :=
    { toFun := fun v => toTwist k p 1 fun i => r (B.repr v i)
      map_add' := fun v w => by
        rw [← map_add]; congr 1; ext i; exact (congrArg r (by simp)).trans (map_add _ _ _)
      map_smul' := fun c v => by
        have : (fun i => r (B.repr (c • v) i)) = r c • fun i => r (B.repr v i) := by
          ext i; exact (congrArg r (by simp)).trans (map_mul _ _ _)
        rw [this, toTwist_smul, pow_one, hr]; rfl }
  have he : Function.Injective e := (injective_iff_map_eq_zero e).2 fun v hv => by
    refine B.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_)
    have h1 : r (B.repr v i) = 0 := congrFun hv i
    rw [← hr (B.repr v i), h1, zero_pow hp.ne_zero]; rfl
  refine ⟨n, σ, LinearEquiv.ofInjectiveOfFinrankEq e he (by rw [finrank_twist, Module.finrank_fin_fun]), fun f v => ?_, fun g v => ?_⟩
  · refine ⟨∑ i, ∑ j, (f (Pi.single i 1) * v j) • φ i j, fun g => ?_⟩
    rw [map_sum, LinearMap.pi_apply_eq_sum_univ f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hσ, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, smul_eq_mul]
    have : (fun l => if i = l then (1 : k) else 0) = Pi.single i 1 := by ext l; simp [Pi.single_apply, eq_comm]
    rw [this]; ring
  · refine congrArg (toTwist k p 1) (funext fun i => hinj (?_ : r (B.repr (ρ g v) i) ^ p = σ g (fun i => r (B.repr v i)) i ^ p))
    rw [hr, hσ, sum_pow_char]
    change B.coord i (ρ g v) = _
    conv_lhs => rw [← B.sum_repr v, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, hr, ← hφ, map_smul, map_smul, smul_eq_mul, mul_comm]

end Untwist

/-! ### Duals, tensor products and spaces of homomorphisms -/

omit [IsDomain (A ⧸ I)] in
/-- The operators for the roots on the dual module. -/
theorem rootOp_dual (hρ : IsRational ρ) (g : CharLattice k I) (f : Module.Dual k V) (v : V) :
    rootOp hred hT ρ.dual g f v = -f (rootOp hred hT ρ g v) := by
  by_cases hg : g ∈ rootSet I hT.isTorus
  swap; · rw [rootOp_of_notMem hred hT hg, rootOp_of_notMem hred hT hg]; simp
  obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hg
  have h : IsRootOps hred hT ρ.dual hg N fun n => (-1 : k) ^ n • Module.Dual.transpose (R := k) (X n) :=
    ⟨fun n hn => by rw [hX.eq_zero n hn, map_zero, smul_zero], fun a => LinearMap.ext fun f => LinearMap.ext fun v => by
      rw [Representation.dual_apply, ← rootPt_neg]
      change f (ρ (rootPt I hred hT hg (-a)) v) = _
      rw [hX.rep_apply, map_sum]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_smul, ← mul_pow]
      exact Finset.sum_congr rfl fun n _ => by rw [mul_neg_one]; rfl⟩
  rw [rootOp_eq hred hT h, rootOp_eq hred hT hX, pow_one]
  exact neg_one_smul k (f (X 1 v))

omit [IsDomain (A ⧸ I)] in
/-- The operators for the roots on a tensor product. -/
theorem rootOp_tprod (hρ : IsRational ρ) (hσ : IsRational σ) (g : CharLattice k I) (v : V) (w : W) :
    rootOp hred hT (ρ.tprod σ) g (v ⊗ₜ w) = rootOp hred hT ρ g v ⊗ₜ w + v ⊗ₜ rootOp hred hT σ g w := by
  by_cases hg : g ∈ rootSet I hT.isTorus
  swap; · simp [rootOp_of_notMem hred hT hg]
  obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hg
  obtain ⟨M, Y, hY⟩ := exists_rootOps hred hT hσ hg
  rw [rootOp_eq hred hT (hX.tprod hY), rootOp_eq hred hT hX, rootOp_eq hred hT hY]
  rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
  simp [hX.zero, hY.zero, add_comm]

omit [IsDomain (A ⧸ I)] in
/-- The operators for the roots on the space of linear maps. -/
theorem rootOp_linHom_apply (hρ : IsRational ρ) (hσ : IsRational σ) (g : CharLattice k I) (φ : V →ₗ[k] W) (v : V) :
    rootOp hred hT (ρ.linHom σ) g φ v = rootOp hred hT σ g (φ v) - φ (rootOp hred hT ρ g v) := by
  obtain ⟨t, rfl⟩ := (dualTensorHomEquiv k V W).surjective φ
  change rootOp hred hT (ρ.linHom σ) g (dualTensorHom k V W t) v = rootOp hred hT σ g (dualTensorHom k V W t v) - dualTensorHom k V W t (rootOp hred hT ρ g v)
  rw [← rootOp_natural hred hT (hρ.dual.tprod hσ) (hρ.linHom hσ) (dualTensorHom k V W) fun g v => LinearMap.congr_fun (Representation.dualTensorHom_comm ρ σ g) v]
  induction t with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]; abel
  | tmul f w =>
    rw [rootOp_tprod hred hT hρ.dual hσ, map_add, LinearMap.add_apply]
    simp only [dualTensorHom_apply, rootOp_dual hred hT hρ, map_smul, neg_smul]
    abel

variable (ρ σ) in
/-- The linear maps which commute with the operators for the roots. -/
noncomputable def infHom : Submodule k (V →ₗ[k] W) := infInv hred hT (ρ.linHom σ)

omit [IsDomain (A ⧸ I)] in
theorem mem_infHom (hρ : IsRational ρ) (hσ : IsRational σ) {φ : V →ₗ[k] W} :
    φ ∈ infHom hred hT ρ σ ↔ ∀ g v, φ (rootOp hred hT ρ g v) = rootOp hred hT σ g (φ v) := by
  rw [infHom, mem_infInv]
  refine forall_congr' fun g => ⟨fun h v => ?_, fun h => LinearMap.ext fun v => ?_⟩
  · have := LinearMap.congr_fun h v
    rw [rootOp_linHom_apply hred hT hρ hσ, LinearMap.zero_apply, sub_eq_zero] at this
    exact this.symm
  · rw [rootOp_linHom_apply hred hT hρ hσ, h v, sub_self]; rfl

theorem infHom_stable (hρ : IsRational ρ) (hσ : IsRational σ) (x : WithConv (A →ₐ[k] k)) :
    infHom hred hT ρ σ ≤ (infHom hred hT ρ σ).comap ((ρ.linHom σ) x) := infInv_stable hred hT (hρ.linHom hσ) x

/-- The representation of `G(k)` on `infHom`. -/
noncomputable def infHomRep (hρ : IsRational ρ) (hσ : IsRational σ) : Representation k (WithConv (A →ₐ[k] k)) (infHom hred hT ρ σ) :=
  (ρ.linHom σ).subrepresentation (infHom hred hT ρ σ) (infHom_stable hred hT hρ hσ)

theorem infHomRep_apply (hρ : IsRational ρ) (hσ : IsRational σ) (x : WithConv (A →ₐ[k] k)) (φ : infHom hred hT ρ σ) (v : V) :
    (infHomRep hred hT hρ hσ x φ).1 v = σ x (φ.1 (ρ x⁻¹ v)) := rfl

theorem isRational_infHomRep (hρ : IsRational ρ) (hσ : IsRational σ) : IsRational (infHomRep hred hT hρ hσ) := (hρ.linHom hσ).sub _ _

theorem infTriv_infHomRep (hρ : IsRational ρ) (hσ : IsRational σ) : InfTriv hred hT (infHomRep hred hT hρ hσ) := fun g => LinearMap.ext fun φ =>
  Subtype.ext (by
    have h1 := rootOp_natural hred hT (isRational_infHomRep hred hT hρ hσ) (hρ.linHom hσ) (infHom hred hT ρ σ).subtype (fun _ _ => rfl) g φ
    exact h1.trans ((mem_infInv hred hT).1 φ.2 g))

variable (ρ) in
/-- The free algebra on the roots acts through the operators `rootOp`. -/
noncomputable def infAct : FreeAlgebra k (CharLattice k I) →ₐ[k] Module.End k V := FreeAlgebra.lift k (rootOp hred hT ρ)

omit [IsDomain (A ⧸ I)] [FiniteDimensional k V] in
theorem infAct_ι (g : CharLattice k I) : infAct hred hT ρ (FreeAlgebra.ι k g) = rootOp hred hT ρ g := FreeAlgebra.lift_ι_apply _ _

omit [IsDomain (A ⧸ I)] [FiniteDimensional k V] in
theorem infAct_surjective (h : Algebra.adjoin k (Set.range (rootOp hred hT ρ)) = ⊤) : Function.Surjective (infAct hred hT ρ) := by
  rw [← AlgHom.range_eq_top, ← h]
  exact (Algebra.adjoin_range_eq_range_freeAlgebra_lift k _ (rootOp hred hT ρ)).symm

omit [IsDomain (A ⧸ I)] in
theorem map_infAct (hρ : IsRational ρ) (hσ : IsRational σ) {φ : V →ₗ[k] W} (hφ : φ ∈ infHom hred hT ρ σ) (a : FreeAlgebra k (CharLattice k I)) (v : V) :
    φ (infAct hred hT ρ a v) = infAct hred hT σ a (φ v) := by
  induction a using FreeAlgebra.induction generalizing v with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; exact map_smul φ r v
  | grade1 g => rw [infAct_ι, infAct_ι]; exact (mem_infHom hred hT hρ hσ).1 hφ g v
  | mul x y hx hy => rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hx, hy]
  | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]

omit [IsDomain (A ⧸ I)] in
theorem mem_infHom_of_equivariant (hρ : IsRational ρ) (hσ : IsRational σ) (φ : V →ₗ[k] W) (hφ : ∀ g v, φ (ρ g v) = σ g (φ v)) : φ ∈ infHom hred hT ρ σ :=
  (mem_infHom hred hT hρ hσ).2 fun g v => rootOp_natural hred hT hρ hσ φ hφ g v

section Eval

variable {hred hT}

omit [IsDomain (A ⧸ I)] in
/-- **Evaluation is injective.** Let the operators for the roots generate `End L`, and let `θ` be an injective linear map from `U` to the maps `L → W` which
commute with the operators. Then `L ⊗ U → W`, `l ⊗ u ↦ θ u l` is injective. -/
theorem eval_injective (hρ : IsRational ρ) (hσ : IsRational σ) (hs : Function.Surjective (infAct hred hT ρ)) {U : Type*} [AddCommGroup U] [Module k U]
    (θ : U →ₗ[k] V →ₗ[k] W) (hθ : ∀ u, θ u ∈ infHom hred hT ρ σ) (hinj : Function.Injective θ) :
    Function.Injective (TensorProduct.lift θ.flip) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let B := Module.finBasis k V
  -- `t = ∑ B i ⊗ u i`
  obtain ⟨u, rfl⟩ : ∃ u : Fin (Module.finrank k V) → U, t = ∑ i, B i ⊗ₜ u i := by
    clear ht
    induction t with
    | tmul v w =>
      refine ⟨fun i => B.repr v i • w, ?_⟩
      conv_lhs => rw [← B.sum_repr v, sum_tmul]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_tmul]
    | add x y hx hy =>
      obtain ⟨u, rfl⟩ := hx; obtain ⟨u', rfl⟩ := hy
      exact ⟨fun i => u i + u' i, by simp only [tmul_add, Finset.sum_add_distrib]⟩
  rw [map_sum] at ht
  simp only [TensorProduct.lift.tmul, LinearMap.flip_apply] at ht
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : θ (u j) = 0 := LinearMap.ext fun v => by
    obtain ⟨a, ha⟩ := hs ((B.coord j).smulRight v)
    have h2 := congrArg (infAct hred hT σ a) ht
    rw [map_sum, map_zero, Finset.sum_eq_single j (fun i _ hij => ?_) (fun h => absurd (Finset.mem_univ j) h), ← map_infAct hred hT hρ hσ (hθ _), ha] at h2
    · simpa using h2
    · rw [← map_infAct hred hT hρ hσ (hθ _), ha]; simp [hij]
  rw [hinj (h1.trans (map_zero θ).symm), tmul_zero]

end Eval

/-! ### Extensions -/

section Ext

variable {G N E Q : Type*} [Group G] [AddCommGroup N] [Module k N] [AddCommGroup E] [Module k E] [AddCommGroup Q] [Module k Q]

/-- `0 → N → E → Q → 0` is an exact sequence of representations. -/
structure IsExt (τ : Representation k G N) (ε : Representation k G E) (χ : Representation k G Q) (i : N →ₗ[k] E) (π : E →ₗ[k] Q) : Prop where
  inj : Function.Injective i
  surj : Function.Surjective π
  ker : LinearMap.ker π = LinearMap.range i
  comm_i : ∀ g v, i (τ g v) = ε g (i v)
  comm_π : ∀ g v, π (ε g v) = χ g (π v)

/-- The surjection `π` of representations has a section. -/
def Splits (ε : Representation k G E) (χ : Representation k G Q) (π : E →ₗ[k] Q) : Prop :=
  ∃ s : Q →ₗ[k] E, (∀ g q, s (χ g q) = ε g (s q)) ∧ ∀ q, π (s q) = q

variable {τ : Representation k G N} {ε : Representation k G E} {χ : Representation k G Q} {i : N →ₗ[k] E} {π : E →ₗ[k] Q}

omit [IsAlgClosed k] in
theorem IsExt.comp_eq_zero (h : IsExt τ ε χ i π) (x : N) : π (i x) = 0 := by
  rw [← LinearMap.mem_ker, h.ker]; exact ⟨x, rfl⟩

omit [IsAlgClosed k] in
theorem IsExt.exists_eq (h : IsExt τ ε χ i π) {e : E} (he : π e = 0) : ∃ x, i x = e := by
  rwa [← LinearMap.mem_ker, h.ker] at he

omit [IsAlgClosed k] in
theorem IsExt.finrank_eq [FiniteDimensional k E] (h : IsExt τ ε χ i π) : Module.finrank k E = Module.finrank k N + Module.finrank k Q := by
  rw [← LinearMap.finrank_range_add_finrank_ker π, h.ker, LinearMap.finrank_range_of_inj h.inj, LinearMap.range_eq_top.2 h.surj, finrank_top, add_comm]

omit [IsAlgClosed k] in
/-- A complement of the submodule gives a section. -/
theorem IsExt.splits_of_map (h : IsExt τ ε χ i π) {U : Type*} [AddCommGroup U] [Module k U] {ψ : Representation k G U} (f : U →ₗ[k] E)
    (hf : ∀ g u, f (ψ g u) = ε g (f u)) (hinj : ∀ u, π (f u) = 0 → u = 0) (hsurj : ∀ q, ∃ u, π (f u) = q) : Splits ε χ π := by
  let e : U ≃ₗ[k] Q := LinearEquiv.ofBijective (π ∘ₗ f) ⟨(injective_iff_map_eq_zero _).2 hinj, hsurj⟩
  have he : ∀ q, π (f (e.symm q)) = q := e.apply_symm_apply
  refine ⟨f ∘ₗ e.symm.toLinearMap, fun g q => ?_, he⟩
  have h1 : e.symm (χ g q) = ψ g (e.symm q) := by
    rw [LinearEquiv.symm_apply_eq]
    change _ = π (f (ψ g (e.symm q)))
    rw [hf, h.comm_π, he]
  change f (e.symm (χ g q)) = ε g (f (e.symm q))
  rw [h1, hf]

omit [IsAlgClosed k] in
/-- The dual exact sequence. -/
theorem IsExt.dual (h : IsExt τ ε χ i π) : IsExt χ.dual ε.dual τ.dual π.dualMap i.dualMap where
  inj := LinearMap.dualMap_injective_of_surjective h.surj
  surj := LinearMap.dualMap_surjective_of_injective h.inj
  ker := by rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range, LinearMap.range_dualMap_eq_dualAnnihilator_ker, h.ker]
  comm_i g f := LinearMap.ext fun v => by
    change f (χ g⁻¹ (π v)) = f (π (ε g⁻¹ v)); rw [h.comm_π]
  comm_π g f := LinearMap.ext fun v => by
    change f (ε g⁻¹ (i v)) = f (i (τ g⁻¹ v)); rw [h.comm_i]

omit [IsAlgClosed k] in
/-- If the dual sequence splits, then so does the sequence. -/
theorem IsExt.splits_of_dual [FiniteDimensional k N] (h : IsExt τ ε χ i π) (hs : Splits ε.dual τ.dual i.dualMap) : Splits ε χ π := by
  obtain ⟨s, hs1, hs2⟩ := hs
  let r : E →ₗ[k] N := (Module.evalEquiv k N).symm.toLinearMap ∘ₗ s.dualMap ∘ₗ Module.Dual.eval k E
  have hr : ∀ e (f : Module.Dual k N), f (r e) = s f e := fun e f => Module.apply_evalEquiv_symm_apply k N f _
  have hr1 : ∀ x, r (i x) = x := fun x => (Module.forall_dual_apply_eq_zero_iff k _).1 (fun f => by
    rw [map_sub, hr, sub_eq_zero]; exact LinearMap.congr_fun (hs2 f) x) |> sub_eq_zero.1
  have hr2 : ∀ g e, r (ε g e) = τ g (r e) := fun g e => (Module.forall_dual_apply_eq_zero_iff k _).1 (fun f => by
    rw [map_sub, hr, sub_eq_zero]
    have h1 := LinearMap.congr_fun (hs1 g⁻¹ f) e
    rw [Representation.dual_apply, Representation.dual_apply, inv_inv] at h1
    exact h1.symm.trans (hr e _).symm) |> sub_eq_zero.1
  let K : Submodule k E := LinearMap.ker r
  refine h.splits_of_map (ψ := ε.subrepresentation K fun g e he => ?_) K.subtype (fun g u => rfl) (fun u hu => ?_) fun q => ?_
  · change r (ε g e) = 0
    rw [hr2, show r e = 0 from he, map_zero]
  · obtain ⟨x, hx⟩ := h.exists_eq hu
    have h1 : r (i x) = 0 := by rw [hx]; exact u.2
    rw [hr1] at h1
    exact Subtype.ext (by rw [← show i x = u.1 from hx, h1, map_zero]; rfl)
  · obtain ⟨e, rfl⟩ := h.surj q
    refine ⟨⟨e - i (r e), ?_⟩, ?_⟩
    · change r (e - i (r e)) = 0
      rw [map_sub, hr1, sub_self]
    · change π (e - i (r e)) = π e
      rw [map_sub, h.comp_eq_zero, sub_zero]

omit [IsAlgClosed k] in
/-- An isomorphism transports `NoSub`. -/
theorem noSub_of_equiv (h : NoSub τ) (e : N ≃ₗ[k] Q) (he : ∀ g v, e (τ g v) = χ g (e v)) : NoSub χ := fun U hU => by
  rcases h (U.comap e.toLinearMap) (fun g v hv => by change e (τ g v) ∈ U; rw [he]; exact hU g _ hv) with h1 | h1
  · left; refine eq_bot_iff.2 fun u hu => ?_
    have : e.symm u ∈ U.comap e.toLinearMap := by change e (e.symm u) ∈ U; rwa [e.apply_symm_apply]
    rw [h1, Submodule.mem_bot] at this
    rw [Submodule.mem_bot, ← e.apply_symm_apply u, this, map_zero]
  · right; refine eq_top_iff.2 fun u _ => ?_
    have : e.symm u ∈ U.comap e.toLinearMap := h1 ▸ trivial
    change e (e.symm u) ∈ U at this
    rwa [e.apply_symm_apply] at this

end Ext

omit [IsAlgClosed k] in
/-- `v ⊗ r = 0` and `v ≠ 0` imply `r = 0`. -/
theorem eq_zero_of_tmul_eq_zero {M R : Type*} [AddCommGroup M] [Module k M] [AddCommGroup R] [Module k R] {v : M} (hv : v ≠ 0) {r : R}
    (h : v ⊗ₜ[k] r = 0) : r = 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hv
  have h1 := congrArg ((TensorProduct.lid k R).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id) h
  simpa [hf] using h1

/-! ### Lifting along an extension -/

section Lift

variable {hred hT}

include hT in
/-- Weight vectors lift to weight vectors. -/
theorem exists_wt_lift (hρ : IsRational ρ) (hσ : IsRational σ) (φ : V →ₗ[k] W) (hφ : Function.Surjective φ) (hc : ∀ g v, φ (ρ g v) = σ g (φ v))
    {η : CharLattice k I} {w : W} (hw : w ∈ wt I σ η) : ∃ v ∈ wt I ρ η, φ v = w := by
  classical
  obtain ⟨v, rfl⟩ := hφ w
  obtain ⟨S, x, hx, rfl⟩ := exists_wt_decomp hT.isTorus hρ v
  obtain ⟨P, -, hP1, hP2⟩ := exists_wtProj hT hσ η
  have hx' : ∀ μ, φ (x μ) ∈ wt I σ μ := fun μ t ht => by rw [← hc, hx μ t ht, map_smul]
  refine ⟨if η ∈ S then x η else 0, ?_, ?_⟩
  · split_ifs
    · exact hx η
    · exact zero_mem _
  · rw [← hP1 _ hw, map_sum, map_sum]
    by_cases h : η ∈ S
    · rw [ite_eq_left h, Finset.sum_eq_single η (fun μ _ hμ => hP2 μ hμ _ (hx' μ)) fun h' => absurd h h', hP1 _ (hx' η)]
    · rw [ite_eq_right h, map_zero]
      exact (Finset.sum_eq_zero fun μ hμ => hP2 μ (fun h0 => h (h0 ▸ hμ)) _ (hx' μ)).symm

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] [FiniteDimensional k V] [FiniteDimensional k W] in
/-- A linear map of weight `η` maps the weight space of `ν` to that of `ν + η`. -/
theorem apply_mem_wt_of_linHom {η ν : CharLattice k I} {φ : V →ₗ[k] W} (hφ : φ ∈ wt I (ρ.linHom σ) η) {v : V} (hv : v ∈ wt I ρ ν) :
    φ v ∈ wt I σ (ν + η) := fun t ht => by
  have h2 := LinearMap.congr_fun (hφ t ht) (ρ t v)
  rw [Representation.linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← mul_apply_eq_comp (ρ t⁻¹), rep_inv_mul_self] at h2
  refine h2.trans ?_
  change torusPtChar I t ht (Multiplicative.ofAdd η) • φ (ρ t v) = _
  rw [hv t ht, map_smul, smul_smul, ofAdd_add, map_mul, mul_comm]

variable {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E] {ε : Representation k (WithConv (A →ₐ[k] k)) E}

/-- **Lifting of maps which commute with the operators for the roots.** Let `π : E → Q` be a surjection of modules and `ψ : L → Q` a map of weight `η`
which commutes with the operators. It lifts to such a map `L → E`, if `ν + η + g` is not a weight of the kernel of `π` for the weights `ν` of `L` and the
roots `g`. -/
theorem exists_infHom_lift (hρ : IsRational ρ) (hσ : IsRational σ) (hε : IsRational ε) (π : E →ₗ[k] W) (hπ : Function.Surjective π)
    (hc : ∀ g v, π (ε g v) = σ g (π v)) {η : CharLattice k I} {ψ : V →ₗ[k] W} (hψ : ψ ∈ infHom hred hT ρ σ) (hη : ψ ∈ wt I (ρ.linHom σ) η)
    (h : ∀ ν, wt I ρ ν ≠ ⊥ → ∀ g ∈ rootSet I hT.isTorus, ∀ e ∈ wt I ε (ν + η + g), π e = 0 → e = 0) :
    ∃ φ ∈ infHom hred hT ρ ε, π ∘ₗ φ = ψ := by
  obtain ⟨φ, hφ, hφψ⟩ := exists_wt_lift (hT := hT) (hρ.linHom hε) (hρ.linHom hσ) (LinearMap.llcomp k V E W π : (V →ₗ[k] E) →ₗ[k] V →ₗ[k] W) (fun ψ => by
      obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.2 hπ)
      exact ⟨s ∘ₗ ψ, LinearMap.ext fun v => LinearMap.congr_fun hs (ψ v)⟩) (fun g φ => LinearMap.ext fun v => hc g _) hη
  change π ∘ₗ φ = ψ at hφψ
  refine ⟨φ, (mem_infHom hred hT hρ hε).2 fun g v => ?_, hφψ⟩
  by_cases hg : g ∈ rootSet I hT.isTorus
  swap; · rw [rootOp_of_notMem hred hT hg, rootOp_of_notMem hred hT hg]; simp
  obtain ⟨S, x, hx, rfl⟩ := exists_wt_decomp hT.isTorus hρ v
  simp only [map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases h0 : wt I ρ ν = ⊥
  · have h1 := hx ν
    rw [h0, Submodule.mem_bot] at h1
    rw [h1]; simp
  · refine sub_eq_zero.1 (h ν h0 g hg _ (sub_mem ?_ ?_) ?_)
    · have h1 := apply_mem_wt_of_linHom hφ (rootOp_mem_wt hred hT hρ (hx ν) g)
      rwa [show ν + g + η = ν + η + g by abel] at h1
    · exact rootOp_mem_wt hred hT hε (apply_mem_wt_of_linHom hφ (hx ν)) g
    · have h1 : ∀ v, π (φ v) = ψ v := fun v => LinearMap.congr_fun hφψ v
      rw [map_sub, h1, rootOp_natural hred hT hε hσ π hc, h1, (mem_infHom hred hT hρ hσ).1 hψ, sub_self]

end Lift

/-! ### Modules `L ⊗ R` where the operators are zero on `R` -/

section Digits

variable {hred hT}
variable {R R₁ E N : Type*} [AddCommGroup R] [Module k R] [FiniteDimensional k R] [AddCommGroup R₁] [Module k R₁] [FiniteDimensional k R₁]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E] [AddCommGroup N] [Module k N] [FiniteDimensional k N]
  {χ : Representation k (WithConv (A →ₐ[k] k)) R} {χ₁ : Representation k (WithConv (A →ₐ[k] k)) R₁}
  {ε : Representation k (WithConv (A →ₐ[k] k)) E} {τ : Representation k (WithConv (A →ₐ[k] k)) N}

omit [IsDomain (A ⧸ I)] in
theorem tmul_mem_infHom (hρ : IsRational ρ) (hχ : IsRational χ) (h : InfTriv hred hT χ) (r : R) :
    (TensorProduct.mk k V R).flip r ∈ infHom hred hT ρ (ρ.tprod χ) := (mem_infHom hred hT hρ (hρ.tprod hχ)).2 fun g v => by
  change rootOp hred hT ρ g v ⊗ₜ r = rootOp hred hT (ρ.tprod χ) g (v ⊗ₜ r)
  rw [rootOp_tprod hred hT hρ hχ, h g]; simp

/-- The evaluation map `L ⊗ infHom(L, E) → E`. -/
noncomputable def evalMap (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (ε : Representation k (WithConv (A →ₐ[k] k)) E) : V ⊗[k] infHom hred hT ρ ε →ₗ[k] E :=
  TensorProduct.lift (infHom hred hT ρ ε).subtype.flip

omit [IsDomain (A ⧸ I)] [FiniteDimensional k V] [FiniteDimensional k E] in
theorem evalMap_tmul (v : V) (φ : infHom hred hT ρ ε) : evalMap hred hT ρ ε (v ⊗ₜ φ) = φ.1 v := rfl

theorem evalMap_comm (hρ : IsRational ρ) (hε : IsRational ε) (g : WithConv (A →ₐ[k] k)) (t : V ⊗[k] infHom hred hT ρ ε) :
    evalMap hred hT ρ ε (ρ.tprod (infHomRep hred hT hρ hε) g t) = ε g (evalMap hred hT ρ ε t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v φ =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul, evalMap_tmul, evalMap_tmul, infHomRep_apply, ← mul_apply_eq_comp (ρ g⁻¹), rep_inv_mul_self]; rfl

omit [IsDomain (A ⧸ I)] in
theorem evalMap_injective (hρ : IsRational ρ) (hε : IsRational ε) (hs : Function.Surjective (infAct hred hT ρ)) :
    Function.Injective (evalMap hred hT ρ ε) :=
  eval_injective hρ hε hs (infHom hred hT ρ ε).subtype (fun u => u.2) Subtype.val_injective

omit [IsDomain (A ⧸ I)] in
theorem finrank_infHom_le (hρ : IsRational ρ) (hε : IsRational ε) (hs : Function.Surjective (infAct hred hT ρ)) :
    Module.finrank k V * Module.finrank k (infHom hred hT ρ ε) ≤ Module.finrank k E := by
  have : Module.Free k (infHom hred hT ρ ε) := Module.Free.of_divisionRing k _
  rw [← Module.finrank_tensorProduct]
  exact LinearMap.finrank_le_finrank_of_injective (evalMap_injective hρ hε hs)

omit [IsDomain (A ⧸ I)] [FiniteDimensional k R] in
theorem exists_eq_of_mem_infHom [Nontrivial V] (hρ : IsRational ρ) (hε : IsRational ε) (hs : Function.Surjective (infAct hred hT ρ))
    (j : R →ₗ[k] V →ₗ[k] E) (hj : ∀ r, j r ∈ infHom hred hT ρ ε) (hinj : Function.Injective j)
    (hd : Module.finrank k E = Module.finrank k V * Module.finrank k R) {φ : V →ₗ[k] E} (hφ : φ ∈ infHom hred hT ρ ε) : ∃ r, j r = φ := by
  have h1 := finrank_infHom_le hρ hε hs
  rw [hd] at h1
  have h2 := Nat.le_of_mul_le_mul_left h1 Module.finrank_pos
  have h3 : LinearMap.range j ≤ infHom hred hT ρ ε := by rintro _ ⟨r, rfl⟩; exact hj r
  have h4 := Submodule.eq_of_le_of_finrank_le h3 (by rwa [LinearMap.finrank_range_of_inj hinj])
  rw [← h4] at hφ
  exact hφ

omit [IsDomain (A ⧸ I)] in
/-- Every map `L → L ⊗ R` which commutes with the operators is `l ↦ l ⊗ r`. -/
theorem exists_tmul_of_mem_infHom [Nontrivial V] (hρ : IsRational ρ) (hχ : IsRational χ) (h : InfTriv hred hT χ) (hs : Function.Surjective (infAct hred hT ρ))
    {φ : V →ₗ[k] V ⊗[k] R} (hφ : φ ∈ infHom hred hT ρ (ρ.tprod χ)) : ∃ r, ∀ v, φ v = v ⊗ₜ r := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨r, hr⟩ := exists_eq_of_mem_infHom hρ (hρ.tprod hχ) hs (TensorProduct.mk k V R).flip (tmul_mem_infHom hρ hχ h)
    ((injective_iff_map_eq_zero _).2 fun r hr => eq_zero_of_tmul_eq_zero hv (LinearMap.congr_fun hr v)) (Module.finrank_tensorProduct ..) hφ
  exact ⟨r, fun v => by rw [← hr]; rfl⟩

variable {i : N →ₗ[k] E} {π : E →ₗ[k] V ⊗[k] R}

omit [FiniteDimensional k N] in
/-- **Lift or weights.** Let `E` be an extension of `L ⊗ R` by `N`, where the operators for the roots are zero on `R`, and let `ξ` be a weight of `R`. Either
there is a map `L → E` which commutes with the operators and is not a map to `N`, or `ν + ξ + g` is a weight of `N` for some weight `ν` of `L` and some root `g`. -/
theorem IsExt.lift_or_weight [Nontrivial V] (h : IsExt τ ε (ρ.tprod χ) i π) (hρ : IsRational ρ) (hχ : IsRational χ) (hε : IsRational ε)
    (hR : InfTriv hred hT χ) {ξ : CharLattice k I} (hξ : wt I χ ξ ≠ ⊥) :
    (∃ φ ∈ infHom hred hT ρ ε, ∃ v, π (φ v) ≠ 0) ∨ ∃ ν, wt I ρ ν ≠ ⊥ ∧ ∃ g ∈ rootSet I hT.isTorus, wt I τ (ν + ξ + g) ≠ ⊥ := by
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2⟩ := hne
  obtain ⟨r, hr, hr0⟩ := (wt I χ ξ).ne_bot_iff.1 hξ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨φ, hφ, hφ'⟩ := exists_infHom_lift hρ (hρ.tprod hχ) hε π h.surj h.comm_π (tmul_mem_infHom hρ hχ hR r) (η := ξ) (fun t ht => by
      refine LinearMap.ext fun v => ?_
      change ρ t (ρ t⁻¹ v) ⊗ₜ χ t r = torusPtChar I t ht (Multiplicative.ofAdd ξ) • (v ⊗ₜ[k] r)
      rw [hr t ht, ← mul_apply_eq_comp (ρ t), rep_mul_inv_self, tmul_smul]; rfl) (fun ν hν g hg e he h0 => by
      obtain ⟨x, rfl⟩ := h.exists_eq h0
      have h3 : x ∈ wt I τ (ν + ξ + g) := fun t ht => h.inj (by rw [h.comm_i, he t ht, map_smul])
      rw [h2 ν hν g hg, Submodule.mem_bot] at h3
      rw [h3, map_zero])
  have h3 := h1 φ hφ v
  rw [← LinearMap.comp_apply, hφ'] at h3
  exact hr0 (eq_zero_of_tmul_eq_zero hv h3)

omit [FiniteDimensional k R] [FiniteDimensional k N] in
/-- If a map `L → E` commutes with the operators and is not a map to `N`, then the submodule generated by such maps covers the quotient. -/
theorem IsExt.eval_surjective (h : IsExt τ ε (ρ.tprod χ) i π) (hρ : IsRational ρ) (hε : IsRational ε) (hQ : NoSub (ρ.tprod χ))
    {φ : V →ₗ[k] E} (hφ : φ ∈ infHom hred hT ρ ε) {v : V} (hv : π (φ v) ≠ 0) (q : V ⊗[k] R) : ∃ t, π (evalMap hred hT ρ ε t) = q := by
  have h1 := (hQ (LinearMap.range (π ∘ₗ evalMap hred hT ρ ε)) fun g q hq => by
    obtain ⟨t, rfl⟩ := hq
    refine ⟨ρ.tprod (infHomRep hred hT hρ hε) g t, ?_⟩
    rw [LinearMap.comp_apply, evalMap_comm, h.comm_π]; rfl).resolve_left fun h0 => hv (by
      have : π (φ v) ∈ LinearMap.range (π ∘ₗ evalMap hred hT ρ ε) := ⟨v ⊗ₜ ⟨φ, hφ⟩, rfl⟩
      rwa [h0, Submodule.mem_bot] at this)
  exact (h1 ▸ trivial : q ∈ LinearMap.range (π ∘ₗ evalMap hred hT ρ ε))

/-- **Different types.** If moreover no nonzero map `L → N` commutes with the operators, then the extension splits. -/
theorem IsExt.splits_of_lift (h : IsExt τ ε (ρ.tprod χ) i π) (hρ : IsRational ρ) (hχ : IsRational χ) (hτ : IsRational τ) (hε : IsRational ε)
    (hs : Function.Surjective (infAct hred hT ρ)) (hQ : NoSub (ρ.tprod χ)) (h0 : ∀ φ ∈ infHom hred hT ρ τ, φ = 0) {φ : V →ₗ[k] E}
    (hφ : φ ∈ infHom hred hT ρ ε) {v : V} (hv : π (φ v) ≠ 0) : Splits ε (ρ.tprod χ) π := by
  refine h.splits_of_map (evalMap hred hT ρ ε) (evalMap_comm hρ hε) (fun u hu => ?_) (h.eval_surjective hρ hε hQ hφ hv)
  let θ : infHom hred hT ρ ε →ₗ[k] V →ₗ[k] V ⊗[k] R := (LinearMap.llcomp k V E _ π) ∘ₗ (infHom hred hT ρ ε).subtype
  have hθ : ∀ ψ v, θ ψ v = π (ψ.1 v) := fun _ _ => rfl
  have h1 := eval_injective hρ (hρ.tprod hχ) hs θ (fun ψ => (mem_infHom hred hT hρ (hρ.tprod hχ)).2 fun g v => by
    rw [hθ, hθ, (mem_infHom hred hT hρ hε).1 ψ.2, rootOp_natural hred hT hε (hρ.tprod hχ) π h.comm_π]) ((injective_iff_map_eq_zero θ).2 fun ψ hψ => ?_)
  · refine (injective_iff_map_eq_zero _).1 h1 u ?_
    rw [← hu]
    clear hu
    induction u with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul v ψ => rfl
  · choose x hx' using fun v => h.exists_eq (LinearMap.congr_fun hψ v : π (ψ.1 v) = 0)
    have hx : ∀ v, i (x v) = ψ.1 v := hx'
    let ψ' : V →ₗ[k] N :=
      { toFun := x
        map_add' := fun v w => h.inj (by rw [map_add, hx, hx, hx, map_add])
        map_smul' := fun c v => h.inj (by rw [RingHom.id_apply, map_smul, hx, hx, map_smul]) }
    have h2 := h0 ψ' ((mem_infHom hred hT hρ hτ).2 fun g v => h.inj (by
      rw [rootOp_natural hred hT hτ hε i h.comm_i]
      change i (x _) = rootOp hred hT ε g (i (x v))
      rw [hx, hx, (mem_infHom hred hT hρ hε).1 ψ.2]))
    refine Subtype.ext (LinearMap.ext fun v => ?_)
    rw [← hx v, show x v = 0 from LinearMap.congr_fun h2 v, map_zero]; rfl

variable {i : V ⊗[k] R₁ →ₗ[k] E}

/-- **Equal types.** Let `E` be an extension of `L ⊗ R` by `L ⊗ R₁`, and suppose that a map `L → E` commutes with the operators and is not a map to `L ⊗ R₁`.
Then `H = infHom(L, E)` is an extension of `R` by `R₁`, and `E ≅ L ⊗ H`; if `H` splits then so does `E`. -/
theorem IsExt.exists_isExt_infHom [Nontrivial V] (h : IsExt (ρ.tprod χ₁) ε (ρ.tprod χ) i π) (hρ : IsRational ρ) (hχ : IsRational χ) (hχ₁ : IsRational χ₁)
    (hε : IsRational ε) (hs : Function.Surjective (infAct hred hT ρ)) (hQ : NoSub (ρ.tprod χ)) (hR : InfTriv hred hT χ) (hR₁ : InfTriv hred hT χ₁)
    {φ : V →ₗ[k] E} (hφ : φ ∈ infHom hred hT ρ ε) {v : V} (hv : π (φ v) ≠ 0) :
    ∃ (j : R₁ →ₗ[k] infHom hred hT ρ ε) (q : infHom hred hT ρ ε →ₗ[k] R), IsExt χ₁ (infHomRep hred hT hρ hε) χ j q ∧
      Module.finrank k E = Module.finrank k V * Module.finrank k (infHom hred hT ρ ε) ∧
      (Splits (infHomRep hred hT hρ hε) χ q → Splits ε (ρ.tprod χ) π) := by
  obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
  have hz : ∀ {x y : R}, v0 ⊗ₜ[k] x = v0 ⊗ₜ[k] y → x = y := fun {x y} hxy => by
    rw [← sub_eq_zero, ← tmul_sub] at hxy
    exact sub_eq_zero.1 (eq_zero_of_tmul_eq_zero hv0 hxy)
  have hz₁ : ∀ {x y : R₁}, v0 ⊗ₜ[k] x = v0 ⊗ₜ[k] y → x = y := fun {x y} hxy => by
    rw [← sub_eq_zero, ← tmul_sub] at hxy
    exact sub_eq_zero.1 (eq_zero_of_tmul_eq_zero hv0 hxy)
  let H := infHom hred hT ρ ε
  let j : R₁ →ₗ[k] H := LinearMap.codRestrict H ((LinearMap.llcomp k V _ E i) ∘ₗ (TensorProduct.mk k V R₁).flip) fun r =>
    (mem_infHom hred hT hρ hε).2 fun g v => by
      change i ((TensorProduct.mk k V R₁).flip r _) = rootOp hred hT ε g (i ((TensorProduct.mk k V R₁).flip r v))
      rw [(mem_infHom hred hT hρ (hρ.tprod hχ₁)).1 (tmul_mem_infHom hρ hχ₁ hR₁ r), rootOp_natural hred hT (hρ.tprod hχ₁) hε i h.comm_i]
  have hj : ∀ r v, (j r).1 v = i (v ⊗ₜ r) := fun _ _ => rfl
  have hex : ∀ ψ : H, ∃ r, ∀ v, π (ψ.1 v) = v ⊗ₜ r := fun ψ => exists_tmul_of_mem_infHom hρ hχ hR hs (φ := π ∘ₗ ψ.1) ((mem_infHom hred hT hρ (hρ.tprod hχ)).2
    fun g v => by rw [LinearMap.comp_apply, LinearMap.comp_apply, (mem_infHom hred hT hρ hε).1 ψ.2, rootOp_natural hred hT hε (hρ.tprod hχ) π h.comm_π])
  choose q0 hq0 using hex
  let q : H →ₗ[k] R :=
    { toFun := q0
      map_add' := fun ψ ψ' => hz (by rw [← hq0, tmul_add, ← hq0, ← hq0, ← map_add]; rfl)
      map_smul' := fun c ψ => hz (by rw [← hq0, RingHom.id_apply, tmul_smul, ← hq0, ← map_smul]; rfl) }
  have hq : ∀ (ψ : H) v, π (ψ.1 v) = v ⊗ₜ q ψ := hq0
  have hker : LinearMap.ker q = LinearMap.range j := by
    refine le_antisymm (fun ψ hψ => ?_) ?_
    · rw [LinearMap.mem_ker] at hψ
      have h1 : ∀ v, π (ψ.1 v) = 0 := fun v => by rw [hq, hψ, tmul_zero]
      choose x hx using fun v => h.exists_eq (h1 v)
      let ψ' : V →ₗ[k] V ⊗[k] R₁ :=
        { toFun := x
          map_add' := fun v w => h.inj (by rw [map_add, hx, hx, hx, map_add])
          map_smul' := fun c v => h.inj (by rw [RingHom.id_apply, map_smul, hx, hx, map_smul]) }
      obtain ⟨r, hr⟩ := exists_tmul_of_mem_infHom hρ hχ₁ hR₁ hs (φ := ψ') ((mem_infHom hred hT hρ (hρ.tprod hχ₁)).2 fun g v => h.inj (by
        rw [rootOp_natural hred hT (hρ.tprod hχ₁) hε i h.comm_i]
        change i (x _) = rootOp hred hT ε g (i (x v))
        rw [hx, hx, (mem_infHom hred hT hρ hε).1 ψ.2]))
      exact ⟨r, Subtype.ext (LinearMap.ext fun v => by rw [hj, ← hr v]; exact hx v)⟩
    · rintro _ ⟨r, rfl⟩
      exact hz (by rw [← hq, hj, h.comp_eq_zero, tmul_zero])
  have hjinj : Function.Injective j := fun r r' hrr => hz₁ (h.inj (by rw [← hj, ← hj, hrr]))
  -- the evaluation map is bijective
  have hsurj : Function.Surjective (evalMap hred hT ρ ε) := fun e => by
    obtain ⟨t, ht⟩ := h.eval_surjective hρ hε hQ hφ hv (π e)
    obtain ⟨x, hx⟩ := h.exists_eq (e := e - evalMap hred hT ρ ε t) (by rw [map_sub, ht, sub_self])
    have h1 : ∀ x, ∃ t', evalMap hred hT ρ ε t' = i x := fun x => by
      induction x with
      | tmul v r => exact ⟨v ⊗ₜ j r, by rw [evalMap_tmul, hj]⟩
      | add x y hx hy => obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    obtain ⟨t', ht'⟩ := h1 x
    exact ⟨t' + t, by rw [map_add, ht', hx, sub_add_cancel]⟩
  have : Module.Free k H := Module.Free.of_divisionRing k H
  have hdim : Module.finrank k E = Module.finrank k V * Module.finrank k H := by
    rw [← (LinearEquiv.ofBijective _ ⟨evalMap_injective hρ hε hs, hsurj⟩).finrank_eq, Module.finrank_tensorProduct]
  have hqs : Function.Surjective q := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker q
    rw [hker, LinearMap.finrank_range_of_inj hjinj] at h1
    have h2 := h.finrank_eq
    rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, ← mul_add, hdim] at h2
    have h3 := Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := k) (M := V)) h2
    omega
  refine ⟨j, q, ⟨hjinj, hqs, hker, fun g r => Subtype.ext (LinearMap.ext fun v => ?_), fun g ψ => hz ?_⟩, hdim, fun ⟨s, hs1, hs2⟩ => ?_⟩
  · rw [infHomRep_apply, hj, hj, ← h.comm_i, Representation.tprod_apply, TensorProduct.map_tmul, ← mul_apply_eq_comp (ρ g), rep_mul_inv_self]; rfl
  · rw [← hq, infHomRep_apply, h.comm_π, hq, Representation.tprod_apply, TensorProduct.map_tmul, ← mul_apply_eq_comp (ρ g), rep_mul_inv_self]; rfl
  · refine ⟨evalMap hred hT ρ ε ∘ₗ TensorProduct.map LinearMap.id s, fun g t => ?_, fun t => ?_⟩
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← evalMap_comm hρ hε]
      congr 1
      induction t with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul v r => simp only [Representation.tprod_apply, TensorProduct.map_tmul, LinearMap.id_apply, hs1]
    · induction t with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul v r => rw [LinearMap.comp_apply, TensorProduct.map_tmul, evalMap_tmul, hq, hs2]; rfl

end Digits

/-! ### Roots and orbits in an irreducible root system -/

section Irreducible

variable {hred hT}

/-- A property of roots which passes to nonorthogonal roots holds for all roots, if the root system is irreducible. -/
theorem forall_root_of_irreducible (hirr : ∀ i j, rootComp (reductiveRootDatum I hred hT) i = rootComp (reductiveRootDatum I hred hT) j)
    {P : CharLattice k I → Prop} (h : ∀ β ∈ rootSet I hT.isTorus, ∀ δ ∈ rootSet I hT.isTorus, (weylRootDatum I hred hT).coroot δ β ≠ 0 →
      (weylRootDatum I hred hT).coroot β δ ≠ 0 → (P β → P δ)) {γ : CharLattice k I} (hγ : γ ∈ rootSet I hT.isTorus) (h0 : P γ) :
    ∀ β ∈ rootSet I hT.isTorus, P β := fun β hβ => by
  have := finite_rootSet_subtype I hT
  have := free_charLattice I hT.isTorus
  have h1 := rootComp_eq_iff.1 (hirr ⟨γ, hγ⟩ ⟨β, hβ⟩)
  have h2 : ∀ i j : rootSet I hT.isTorus, Relation.EqvGen (RootNonorth (reductiveRootDatum I hred hT)) i j → (P i.1 ↔ P j.1) := fun i j hij => by
    induction hij with
    | rel i j hij =>
      have h3 : (weylRootDatum I hred hT).coroot j.1 i.1 ≠ 0 := hij
      have h4 : (weylRootDatum I hred hT).coroot i.1 j.1 ≠ 0 := fun h0 => hij ((RootPairing.pairing_eq_zero_iff (P := reductiveRootDatum I hred hT)).2 h0)
      exact ⟨h _ i.2 _ j.2 h3 h4, h _ j.2 _ i.2 h4 h3⟩
    | refl i => exact Iff.rfl
    | symm i j _ ih => exact ih.symm
    | trans i j l _ _ ih ih' => exact ih.trans ih'
  exact (h2 _ _ h1).1 h0

/-- A nonzero character of a semisimple group with irreducible root system has a positive label `⟨x, γ^∨⟩` for a root `γ` of maximal length. For these roots
`⟨g, γ^∨⟩ ≤ 2` for all roots `g`. -/
theorem exists_long_root (hss : IsSemisimpleGroup I hred hT) (hirr : ∀ i j, rootComp (reductiveRootDatum I hred hT) i = rootComp (reductiveRootDatum I hred hT) j)
    (b : (reductiveRootDatum I hred hT).Base) {x : CharLattice k I} (hx : x ≠ 0) :
    ∃ γ ∈ rootSet I hT.isTorus, 0 < (weylRootDatum I hred hT).coroot γ x ∧ ∀ g ∈ rootSet I hT.isTorus, (weylRootDatum I hred hT).coroot γ g ≤ 2 := by
  have : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  have := Fintype.ofFinite (WeylGroup k I)
  have := finite_rootSet_subtype I hT
  obtain ⟨y, hy⟩ := exists_posOn b
  have hy0 : ∀ α ∈ rootSet I hT.isTorus, y α ≠ 0 := hy.isRegularCochar
  let F : CharLattice k I → CharLattice k I → ℤ := LatticeReflectionDatum.form (W := WeylGroup k I) y
  have hF0 : ∀ α ∈ rootSet I hT.isTorus, 0 < F α α := fun α hα => LatticeReflectionDatum.form_self_pos (hy0 α hα)
  have hFc : ∀ α ∈ rootSet I hT.isTorus, ∀ z, (weylRootDatum I hred hT).coroot α z * F α α = 2 * F z α := fun α hα z => LatticeReflectionDatum.coroot_mul_form hα z
  obtain ⟨α0, hα0⟩ : (rootSet I hT.isTorus).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hx (hss x fun i => absurd (h ▸ i.2 : i.1 ∈ (∅ : Set _)) (Set.notMem_empty _))
  have : Nonempty (rootSet I hT.isTorus) := ⟨⟨α0, hα0⟩⟩
  obtain ⟨γ0, hγ0⟩ := Finite.exists_max fun i : rootSet I hT.isTorus => F i.1 i.1
  let Long : CharLattice k I → Prop := fun γ => γ ∈ rootSet I hT.isTorus ∧ F γ γ = F γ0.1 γ0.1
  have hlong : ∀ γ, Long γ → ∀ g ∈ rootSet I hT.isTorus, (weylRootDatum I hred hT).coroot γ g ≤ 2 := fun γ hγ g hg => by
    have h1 := hFc γ hγ.1 g
    have h2 : F g γ ^ 2 ≤ F g g * F γ γ := LatticeReflectionDatum.form_sq_le g γ
    have h3 : F g g ≤ F γ γ := by rw [hγ.2]; exact hγ0 ⟨g, hg⟩
    have h4 := hF0 γ hγ.1
    have h5 : F g γ ≤ F γ γ := abs_le_of_sq_le_sq' (by nlinarith) h4.le |>.2
    by_contra h6
    nlinarith
  suffices h : ∃ γ, Long γ ∧ F x γ ≠ 0 by
    obtain ⟨γ, hγ, h0⟩ := h
    have h1 := hFc γ hγ.1 x
    have h2 := hF0 γ hγ.1
    rcases lt_trichotomy ((weylRootDatum I hred hT).coroot γ x) 0 with h3 | h3 | h3
    · have hneg : Long (-γ) := ⟨neg_mem_rootSet I hred hT hγ.1, by
        rw [← hγ.2]; simp only [F, LatticeReflectionDatum.form, smul_neg, map_neg, neg_mul_neg]⟩
      exact ⟨-γ, hneg.1, by rw [coroot_neg_apply hγ.1]; omega, hlong _ hneg⟩
    · rw [h3, zero_mul] at h1; omega
    · exact ⟨γ, hγ.1, h3, hlong γ hγ⟩
  by_contra! hno
  refine hx (hss x fun i => ?_)
  have key := forall_root_of_irreducible hirr (P := fun β => ∀ z, (∀ γ, Long γ → F z γ = 0) → F z β = 0) (fun β hβ δ hδ h1 h2 hP z hz => ?_) γ0.2
    (fun z hz => hz _ ⟨γ0.2, rfl⟩) i.1 i.2 x hno
  · have h1 := hFc i.1 i.2 x
    rw [key, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right (hF0 i.1 i.2).ne'
  · obtain ⟨γ, hγ, hγ'⟩ : ∃ γ, Long γ ∧ F δ γ ≠ 0 := by
      by_contra! h3
      have h4 := hFc β hβ δ
      rw [hP δ h3, mul_zero] at h4
      exact h2 ((mul_eq_zero.1 h4).resolve_right (hF0 β hβ).ne')
    have hs : Long ((weylRootDatum I hred hT).s δ • γ) := ⟨(weylRootDatum I hred hT).smul_mem _ hγ.1, by
      rw [← hγ.2]; exact LatticeReflectionDatum.form_smul_smul _ _ _⟩
    have h5 := hz _ hs
    have h6 : F z ((weylRootDatum I hred hT).s δ • γ) = F z γ - (weylRootDatum I hred hT).coroot δ γ * F z δ := by
      rw [(weylRootDatum I hred hT).s_smul hδ, sub_eq_add_neg, ← neg_smul]
      simp only [F]
      rw [LatticeReflectionDatum.form_add_right, LatticeReflectionDatum.form_zsmul_right]; ring
    rw [h6, hz γ hγ, zero_sub, neg_eq_zero] at h5
    refine (mul_eq_zero.1 h5).resolve_left fun h7 => hγ' ?_
    have h8 := hFc δ hδ γ
    rw [h7, zero_mul] at h8
    have h9 : F δ γ = F γ δ := LatticeReflectionDatum.form_comm _ _
    omega

/-- **Orbits.** A module with a nonzero weight has dimension at least `r + 1`, where `r` is the rank. -/
theorem card_support_lt_finrank (hss : IsSemisimpleGroup I hred hT)
    (hirr : ∀ i j, rootComp (reductiveRootDatum I hred hT) i = rootComp (reductiveRootDatum I hred hT) j) (b : (reductiveRootDatum I hred hT).Base)
    {ν : CharLattice k I} (hν : wt I ρ ν ≠ ⊥) (hν0 : ν ≠ 0) : b.support.card < Module.finrank k V := by
  classical
  have : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  have := Fintype.ofFinite (WeylGroup k I)
  have := finite_rootSet_subtype I hT
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  let O : Finset (CharLattice k I) := Finset.univ.image fun w : WeylGroup k I => w • ν
  have hOs : ∀ (w : WeylGroup k I), ∀ x ∈ O, w • x ∈ O := fun w x hx => by
    obtain ⟨w', -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image.2 ⟨w * w', Finset.mem_univ _, mul_smul _ _ _⟩
  have hνO : ν ∈ O := Finset.mem_image.2 ⟨1, Finset.mem_univ _, one_smul _ _⟩
  have hcard : O.card ≤ Module.finrank k V := card_le_finrank hT O fun x hx => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hx
    exact wt_smul_ne_bot w hν
  -- the sum of the orbit is zero
  have hsum : ∑ x ∈ O, x = 0 := hss _ fun i => by
    have h1 : (weylRootDatum I hred hT).s i.1 • ∑ x ∈ O, x = ∑ x ∈ O, x := by
      rw [Finset.smul_sum]
      refine Finset.sum_bij (fun x _ => (weylRootDatum I hred hT).s i.1 • x) (fun x hx => hOs _ x hx) (fun x _ y _ h => smul_left_cancel _ h) (fun x hx => ?_)
        fun _ _ => rfl
      exact ⟨((weylRootDatum I hred hT).s i.1)⁻¹ • x, hOs _ x hx, smul_inv_smul _ _⟩
    rw [(weylRootDatum I hred hT).s_smul i.2, sub_eq_self] at h1
    have h2 := congrArg ((weylRootDatum I hred hT).coroot i.1) h1
    rw [map_zsmul, map_zero, (weylRootDatum I hred hT).coroot_self i.2, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_right two_ne_zero
  let M : Submodule ℤ (CharLattice k I) := Submodule.span ℤ ((O.erase ν : Finset (CharLattice k I)) : Set (CharLattice k I))
  have hOM : ∀ x ∈ O, x ∈ M := fun x hx => by
    by_cases h : x = ν
    · rw [← Finset.add_sum_erase O _ hνO] at hsum
      rw [h, eq_neg_of_add_eq_zero_left hsum]
      exact M.neg_mem (Submodule.sum_mem _ fun y hy => Submodule.subset_span hy)
    · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h, hx⟩))
  have hr1 : Module.finrank ℤ M ≤ O.card - 1 := by
    rw [← Finset.card_erase_of_mem hνO]
    exact finrank_span_finset_le_card _
  -- `M` contains multiples of all roots
  have hstep : ∀ δ ∈ rootSet I hT.isTorus, ∀ x ∈ O, (weylRootDatum I hred hT).coroot δ x • δ ∈ M := fun δ hδ x hx => by
    have h1 := M.sub_mem (hOM x hx) (hOM _ (hOs ((weylRootDatum I hred hT).s δ) x hx))
    rwa [(weylRootDatum I hred hT).s_smul hδ, sub_sub_cancel] at h1
  obtain ⟨δ0, hδ0⟩ : ∃ δ0 : rootSet I hT.isTorus, (weylRootDatum I hred hT).coroot δ0.1 ν ≠ 0 := by
    by_contra! h; exact hν0 (hss ν fun i => h i)
  have hall := forall_root_of_irreducible hirr (P := fun β => ∃ n : ℤ, n ≠ 0 ∧ n • β ∈ M ∧ ∃ x ∈ O, (weylRootDatum I hred hT).coroot β x ≠ 0)
    (fun β hβ δ hδ h1 h2 ⟨n, hn, hnM, x, hx, hx0⟩ => by
      -- one of `x`, `s_β x` is not orthogonal to `δ`
      obtain ⟨z, hz, hz0⟩ : ∃ z ∈ O, (weylRootDatum I hred hT).coroot δ z ≠ 0 := by
        by_contra! h3
        have h4 := h3 _ (hOs ((weylRootDatum I hred hT).s β) x hx)
        rw [(weylRootDatum I hred hT).s_smul hβ, map_sub, h3 x hx, map_zsmul, zero_sub, neg_eq_zero, smul_eq_mul] at h4
        exact (mul_eq_zero.1 h4).elim hx0 h1
      exact ⟨_, hz0, hstep δ hδ z hz, z, hz, hz0⟩) δ0.2 ⟨_, hδ0, hstep _ δ0.2 ν hνO, ν, hνO, hδ0⟩
  choose n hn hnM _ using fun i : b.support => hall i.1.1 i.1.2
  have hli : LinearIndependent ℤ fun i : b.support => n i • i.1.1 := by
    have h1 : LinearIndependent ℤ fun i : b.support => i.1.1 := b.linearIndepOn_root
    rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro c hc i
    have h2 := h1 (fun i => c i * n i) (by simpa only [mul_smul] using hc) i
    exact (mul_eq_zero.1 h2).resolve_right (hn i)
  have hli' : LinearIndependent ℤ fun i : b.support => (⟨n i • i.1.1, hnM i⟩ : M) := LinearIndependent.of_comp M.subtype hli
  have h3 := hli'.fintype_card_le_finrank
  rw [Fintype.card_coe] at h3
  have h4 : 0 < O.card := Finset.card_pos.2 ⟨ν, hνO⟩
  omega

end Irreducible

/-! ### Modules with different restricted highest weights -/

section Types

variable {hred hT}

omit [IsDomain (A ⧸ I)] in
/-- If the operators for the roots generate `End L`, then they generate `End L^*`. -/
theorem infAct_dual_surjective (hρ : IsRational ρ) (hs : Function.Surjective (infAct hred hT ρ)) : Function.Surjective (infAct hred hT ρ.dual) := by
  have key : ∀ a, ∃ a', ∀ (f : Module.Dual k V) v, infAct hred hT ρ.dual a' f v = f (infAct hred hT ρ a v) := fun a => by
    induction a using FreeAlgebra.induction with
    | grade0 r => exact ⟨algebraMap k _ r, fun f v => by rw [AlgHom.commutes, AlgHom.commutes]; exact (map_smul f r v).symm⟩
    | grade1 g => exact ⟨-FreeAlgebra.ι k g, fun f v => by rw [map_neg, infAct_ι, infAct_ι, LinearMap.neg_apply, LinearMap.neg_apply, rootOp_dual hred hT hρ, neg_neg]⟩
    | mul x y hx hy =>
      obtain ⟨x', hx⟩ := hx; obtain ⟨y', hy⟩ := hy
      exact ⟨y' * x', fun f v => by rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hy, hx]⟩
    | add x y hx hy =>
      obtain ⟨x', hx⟩ := hx; obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', fun f v => by rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, map_add, hy, hx]⟩
  intro D
  obtain ⟨a, ha⟩ := hs ((Module.evalEquiv k V).symm.toLinearMap ∘ₗ D.dualMap ∘ₗ Module.Dual.eval k V)
  obtain ⟨a', ha'⟩ := key a
  refine ⟨a', LinearMap.ext fun f => LinearMap.ext fun v => ?_⟩
  rw [ha', ha]
  exact Module.apply_evalEquiv_symm_apply k V f _

/-- **Restricted highest weights are determined by the operators for the roots.** Let `L` and `L'` be simple with restricted highest weights `lam` and `mu`. If a
nonzero map `L → L'` commutes with the operators, then `lam = mu`. -/
theorem eq_of_infHom_ne_zero (p : ℕ) [Fact p.Prime] [CharP k p] (hss : IsSemisimpleGroup I hred hT) {b : (reductiveRootDatum I hred hT).Base}
    (hρ : IsRational ρ) (hσ : IsRational σ) (h1 : NoSub ρ) (h2 : NoSub σ) {lam mu : CharLattice k I} (hlam : IsHighest b ρ lam) (hmu : IsHighest b σ mu)
    (hr : Restricted b p lam) (hr' : Restricted b p mu) {φ : V →ₗ[k] W} (hφ : φ ∈ infHom hred hT ρ σ) (h0 : φ ≠ 0) : lam = mu := by
  obtain ⟨y, hy⟩ := exists_posOn b
  -- a nonzero weight vector
  obtain ⟨η, ψ, hψη, hψ0⟩ : ∃ η, ∃ ψ : infHom hred hT ρ σ, ψ ∈ wt I (infHomRep hred hT hρ hσ) η ∧ ψ ≠ 0 := by
    obtain ⟨S, w, hw, hS⟩ := exists_wt_decomp hT.isTorus (isRational_infHomRep hred hT hρ hσ) ⟨φ, hφ⟩
    by_contra! h3
    refine h0 (congrArg Subtype.val (hS.trans (Finset.sum_eq_zero fun η _ => h3 η _ (hw η))))
  have hη : ∀ i ∈ b.support, (p : ℤ) ∣ (weylRootDatum I hred hT).coroot i.1 η := fun i _ =>
    dvd_coroot_of_infTriv p (isRational_infHomRep hred hT hρ hσ) (infTriv_infHomRep hred hT hρ hσ) ((Submodule.ne_bot_iff _).2 ⟨ψ, hψη, hψ0⟩) i.2
  have hψ : ψ.1 ∈ wt I (ρ.linHom σ) η := fun t ht => congrArg Subtype.val (hψη t ht)
  obtain ⟨v, hv, hv0⟩ := (wt I ρ lam).ne_bot_iff.1 hlam.ne_bot
  have hψv : ψ.1 v ≠ 0 := fun h3 => hψ0 (Subtype.ext (LinearMap.ext fun w => by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hv0
    obtain ⟨a, ha⟩ := infAct_surjective hred hT (adjoin_rootOp_eq_top p hρ h1 hlam hr) (f.smulRight w)
    have h4 := map_infAct hred hT hρ hσ ψ.2 a v
    rw [h3, map_zero, ha, LinearMap.smulRight_apply, hf, one_smul] at h4
    exact h4))
  have hw := apply_mem_wt_of_linHom hψ hv
  have hkill : ∀ g ∈ rootSet I hT.isTorus, (-y) g < 0 → rootOp hred hT σ g (ψ.1 v) = 0 := fun g _ hlt => by
    rw [← (mem_infHom hred hT hρ hσ).1 ψ.2]
    have h3 := rootOp_mem_wt hred hT hρ hv g
    have h4 : wt I ρ (lam + g) = ⊥ := by
      by_contra h5
      have h6 := (hy.nonneg (hlam.sub_mem _ h5)).1
      rw [sub_add_cancel_left, map_neg] at h6
      rw [AddMonoidHom.neg_apply] at hlt
      omega
    rw [h4, Submodule.mem_bot] at h3
    rw [h3, map_zero]
  have h3 := le_of_rootOp_eq_zero hσ (adjoin_rootOp_eq_top p hσ h2 hmu hr') (-y) hw hψv hkill hmu.ne_bot
  rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply] at h3
  have h4 := hy.nonneg (hmu.sub_mem _ ((Submodule.ne_bot_iff _).2 ⟨_, hw, hψv⟩))
  rw [map_sub] at h4
  have h5 : mu = lam + η := sub_eq_zero.1 (h4.2 (by omega))
  have h6 : η = 0 := eq_zero_of_labels_of_isSemisimple (b := b) hss fun i hi => by
    have h7 := hr i hi
    have h8 := hr' i hi
    rw [h5, map_add] at h8
    obtain ⟨c, hc⟩ := hη i hi
    rw [hc] at h8 ⊢
    have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have : c = 0 := by
      have h9 : c < 1 := by by_contra h; nlinarith
      have h10 : -1 < c := by by_contra h; nlinarith
      omega
    rw [this, mul_zero]
  rw [h5, h6, add_zero]

variable {R E N Q N' Q' : Type*} [AddCommGroup R] [Module k R] [FiniteDimensional k R] [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup N] [Module k N] [FiniteDimensional k N] [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q]
  [AddCommGroup N'] [Module k N'] [AddCommGroup Q'] [Module k Q']
  {χ : Representation k (WithConv (A →ₐ[k] k)) R} {ε : Representation k (WithConv (A →ₐ[k] k)) E} {τ : Representation k (WithConv (A →ₐ[k] k)) N}
  {κ : Representation k (WithConv (A →ₐ[k] k)) Q} {τ' : Representation k (WithConv (A →ₐ[k] k)) N'} {κ' : Representation k (WithConv (A →ₐ[k] k)) Q'}

omit [IsDomain (A ⧸ I)] in
/-- If no nonzero map `L → L'` commutes with the operators, then no nonzero map `L → L' ⊗ R` does, where the operators are zero on `R`. -/
theorem infHom_tprod_eq_zero (hρ : IsRational ρ) (hσ : IsRational σ) (hχ : IsRational χ) (hR : InfTriv hred hT χ) (h : ∀ φ ∈ infHom hred hT ρ σ, φ = 0)
    {φ : V →ₗ[k] W ⊗[k] R} (hφ : φ ∈ infHom hred hT ρ (σ.tprod χ)) : φ = 0 := by
  let B := Module.finBasis k R
  let c : Fin (Module.finrank k R) → W ⊗[k] R →ₗ[k] W := fun i => (TensorProduct.rid k W).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (B.coord i)
  have hc : ∀ i g t, c i (rootOp hred hT (σ.tprod χ) g t) = rootOp hred hT σ g (c i t) := fun i g t => by
    induction t with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w r => rw [rootOp_tprod hred hT hσ hχ, hR g]; simp [c]
  have h1 : ∀ i, c i ∘ₗ φ = 0 := fun i => h _ ((mem_infHom hred hT hρ hσ).2 fun g v => by
    change c i (φ (rootOp hred hT ρ g v)) = rootOp hred hT σ g (c i (φ v))
    rw [(mem_infHom hred hT hρ (hσ.tprod hχ)).1 hφ, hc])
  have h2 : ∀ t : W ⊗[k] R, t = ∑ i, c i t ⊗ₜ B i := fun t => by
    induction t with
    | add x y hx hy => simp only [map_add, add_tmul, Finset.sum_add_distrib]; rw [← hx, ← hy]
    | tmul w r =>
      conv_lhs => rw [← B.sum_repr r, tmul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [c, smul_tmul]
  refine LinearMap.ext fun v => ?_
  rw [h2 (φ v)]
  exact Finset.sum_eq_zero fun i _ => by rw [show c i (φ v) = 0 from LinearMap.congr_fun (h1 i) v, zero_tmul]

omit [IsDomain (A ⧸ I)] in
theorem infHom_dual_eq_zero (hρ : IsRational ρ) (hσ : IsRational σ) (h : ∀ φ ∈ infHom hred hT ρ σ, φ = 0) :
    ∀ φ ∈ infHom hred hT σ.dual ρ.dual, φ = 0 := fun φ hφ => by
  let ψ : V →ₗ[k] W := (Module.evalEquiv k W).symm.toLinearMap ∘ₗ φ.dualMap ∘ₗ Module.Dual.eval k V
  have hψ : ∀ v (f : Module.Dual k W), f (ψ v) = φ f v := fun v f => Module.apply_evalEquiv_symm_apply k W f _
  have h1 := h ψ ((mem_infHom hred hT hρ hσ).2 fun g v => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun f => by
    have h2 := LinearMap.congr_fun ((mem_infHom hred hT hσ.dual hρ.dual).1 hφ g f) v
    rw [rootOp_dual hred hT hρ, ← hψ, rootOp_dual hred hT hσ, ← hψ, neg_inj] at h2
    rw [map_sub, h2, sub_self]))
  exact LinearMap.ext fun f => LinearMap.ext fun v => by rw [← hψ, h1]; simp

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [FiniteDimensional k N] [FiniteDimensional k E] [FiniteDimensional k Q] in
/-- Replace the submodule by an isomorphic module. -/
theorem IsExt.congr_left {i : N →ₗ[k] E} {π : E →ₗ[k] Q} (h : IsExt τ ε κ i π) (e : N' ≃ₗ[k] N) (he : ∀ g v, e (τ' g v) = τ g (e v)) :
    IsExt τ' ε κ (i ∘ₗ e.toLinearMap) π where
  inj := h.inj.comp e.injective
  surj := h.surj
  ker := by rw [h.ker, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  comm_i g v := by change i (e _) = ε g (i (e v)); rw [he, h.comm_i]
  comm_π := h.comm_π

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [FiniteDimensional k Q] [FiniteDimensional k E] [FiniteDimensional k N] in
/-- Replace the quotient by an isomorphic module. -/
theorem IsExt.congr_right {i : N →ₗ[k] E} {π : E →ₗ[k] Q} (h : IsExt τ ε κ i π) (e : Q ≃ₗ[k] Q') (he : ∀ g v, e (κ g v) = κ' g (e v)) :
    IsExt τ ε κ' i (e.toLinearMap ∘ₗ π) where
  inj := h.inj
  surj := e.surjective.comp h.surj
  ker := by rw [LinearMap.ker_comp, LinearEquiv.ker, ← h.ker]; rfl
  comm_i := h.comm_i
  comm_π g v := by change e (π _) = κ' g (e (π v)); rw [h.comm_π, he]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [FiniteDimensional k Q] [FiniteDimensional k E] in
theorem Splits.of_congr_right {π : E →ₗ[k] Q} (e : Q ≃ₗ[k] Q') (he : ∀ g v, e (κ g v) = κ' g (e v)) (h : Splits ε κ' (e.toLinearMap ∘ₗ π)) :
    Splits ε κ π := by
  obtain ⟨s, h1, h2⟩ := h
  exact ⟨s ∘ₗ e.toLinearMap, fun g q => by change s (e _) = ε g (s (e q)); rw [he, h1], fun q => e.injective (h2 (e q))⟩

/-! ### The inequality for the difference of two weights -/

variable (hred hT) in
/-- `⟨ν, β^∨⟩ ≤ x` for all weights `ν` of `ρ` and all roots `β`. -/
def LabelBound (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (x : ℤ) : Prop :=
  ∀ ν, wt I ρ ν ≠ ⊥ → ∀ β ∈ rootSet I hT.isTorus, (weylRootDatum I hred hT).coroot β ν ≤ x

theorem LabelBound.dual (hρ : IsRational ρ) {x : ℤ} (h : LabelBound hred hT ρ x) : LabelBound hred hT ρ.dual x := fun ν hν β hβ => by
  have h1 := h _ (wt_dual hT hρ hν) _ (neg_mem_rootSet I hred hT hβ)
  rwa [coroot_neg_apply hβ, map_neg, neg_neg] at h1

omit [FiniteDimensional k V] [FiniteDimensional k W] in
/-- **The inequality.** If `ν + ξ + g = ν' + ξ'` for weights `ν` of `L` and `ν'` of `L'`, a root `g`, and `ξ ≠ ξ'` such that the labels of `ξ` and `ξ'` are divisible
by `p`, then `p ≤ x + x' + 2`, where `x` and `x'` bound the labels of the weights of `L` and `L'`. -/
theorem le_add_of_wt_eq (hss : IsSemisimpleGroup I hred hT) (hirr : ∀ i j, rootComp (reductiveRootDatum I hred hT) i = rootComp (reductiveRootDatum I hred hT) j)
    (b : (reductiveRootDatum I hred hT).Base) {p : ℕ} {x x' : ℤ} (h : LabelBound hred hT ρ x) (h' : LabelBound hred hT σ x') {ν ν' ξ ξ' g : CharLattice k I}
    (hν : wt I ρ ν ≠ ⊥) (hν' : wt I σ ν' ≠ ⊥) (hg : g ∈ rootSet I hT.isTorus) (he : ν + ξ + g = ν' + ξ') (hne : ξ ≠ ξ')
    (hd : ∀ β ∈ rootSet I hT.isTorus, (p : ℤ) ∣ (weylRootDatum I hred hT).coroot β ξ) (hd' : ∀ β ∈ rootSet I hT.isTorus, (p : ℤ) ∣ (weylRootDatum I hred hT).coroot β ξ') :
    (p : ℤ) ≤ x + x' + 2 := by
  obtain ⟨γ, hγ, hpos, h2⟩ := exists_long_root hss hirr b (sub_ne_zero.2 (Ne.symm hne))
  have h3 : (p : ℤ) ≤ (weylRootDatum I hred hT).coroot γ (ξ' - ξ) := Int.le_of_dvd hpos (by rw [map_sub]; exact dvd_sub (hd' γ hγ) (hd γ hγ))
  have h4 := congrArg ((weylRootDatum I hred hT).coroot γ) he
  simp only [map_add] at h4
  rw [map_sub] at h3
  have h5 := h ν hν γ hγ
  have h6 := h' ν' hν' _ (neg_mem_rootSet I hred hT hγ)
  rw [coroot_neg_apply hγ] at h6
  have h7 := h2 g hg
  omega

end Types

/-! ### Untwisting an extension -/

section Lattice

variable {G N E Q : Type*} [Group G] [AddCommGroup N] [Module k N] [AddCommGroup E] [Module k E] [AddCommGroup Q] [Module k Q]
  {τ : Representation k G N} {ε : Representation k G E} {χ : Representation k G Q} {i : N →ₗ[k] E} {π : E →ₗ[k] Q}

/-- The image of the submodule of an extension. -/
def IsExt.sub (h : IsExt τ ε χ i π) : Subrepresentation ε :=
  ⟨LinearMap.range i, fun g => by rintro _ ⟨v, rfl⟩; exact ⟨τ g v, h.comm_i g v⟩⟩

omit [IsAlgClosed k] in
theorem IsExt.mem_sub (h : IsExt τ ε χ i π) {e : E} : e ∈ h.sub.toSubmodule ↔ π e = 0 := by
  change e ∈ LinearMap.range i ↔ _
  rw [← h.ker, LinearMap.mem_ker]

omit [IsAlgClosed k] in
theorem IsExt.bot_covBy [Nontrivial N] (h : IsExt τ ε χ i π) (hN : NoSub τ) : ⊥ ⋖ h.sub := by
  refine ⟨bot_lt_iff_ne_bot.2 fun h0 => ?_, fun X h1 h2 => ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : N)
    have h3 : i x ∈ h.sub.toSubmodule := ⟨x, rfl⟩
    rw [h0] at h3
    exact hx (h.inj (((Submodule.mem_bot k).1 h3).trans (map_zero i).symm))
  · rcases hN (X.toSubmodule.comap i) (fun g v hv => by
      rw [Submodule.mem_comap, h.comm_i]; exact X.apply_mem_toSubmodule g hv) with h3 | h3
    · refine h1.ne' (Subrepresentation.toSubmodule_injective (eq_bot_iff.2 fun e he => ?_))
      obtain ⟨x, rfl⟩ := h2.le he
      have h4 : x ∈ X.toSubmodule.comap i := he
      rw [h3, Submodule.mem_bot] at h4
      rw [h4, map_zero]; exact zero_mem _
    · refine h2.not_ge ?_
      rintro _ ⟨x, rfl⟩
      exact (h3 ▸ trivial : x ∈ X.toSubmodule.comap i)

omit [IsAlgClosed k] in
theorem IsExt.covBy_top [Nontrivial Q] (h : IsExt τ ε χ i π) (hQ : NoSub χ) : h.sub ⋖ ⊤ := by
  refine ⟨lt_top_iff_ne_top.2 fun h0 => ?_, fun X h1 h2 => ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : Q)
    obtain ⟨e, rfl⟩ := h.surj x
    exact hx (h.mem_sub.1 (by rw [h0]; trivial))
  · rcases hQ (X.toSubmodule.map π) (fun g v hv => by
      obtain ⟨e, he, rfl⟩ := hv
      exact ⟨ε g e, X.apply_mem_toSubmodule g he, h.comm_π g e⟩) with h3 | h3
    · refine h1.not_ge fun e he => h.mem_sub.2 ?_
      have h4 : π e ∈ X.toSubmodule.map π := ⟨e, he, rfl⟩
      rwa [h3, Submodule.mem_bot] at h4
    · refine h2.ne (Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun e _ => ?_))
      obtain ⟨e', he', h4⟩ := (h3 ▸ trivial : π e ∈ X.toSubmodule.map π)
      have h5 : e - e' ∈ X.toSubmodule := h1.le (h.mem_sub.2 (by rw [map_sub, h4, sub_self]))
      have h6 := X.toSubmodule.add_mem h5 he'
      rwa [sub_add_cancel] at h6

omit [IsAlgClosed k] in
theorem IsExt.splits_of_isCompl (h : IsExt τ ε χ i π) {C : Subrepresentation ε} (hC : IsCompl h.sub C) : Splits ε χ π := by
  refine h.splits_of_map (ψ := subRepOf C) C.toSubmodule.subtype (fun _ _ => rfl) (fun u hu => ?_) fun q => ?_
  · have h1 : u.1 ∈ (h.sub ⊓ C).toSubmodule := ⟨h.mem_sub.2 hu, u.2⟩
    rw [hC.inf_eq_bot] at h1
    exact Subtype.ext ((Submodule.mem_bot k).1 h1)
  · obtain ⟨e, rfl⟩ := h.surj q
    have h1 : e ∈ (h.sub ⊔ C).toSubmodule := by rw [hC.sup_eq_top]; trivial
    rw [Subrepresentation.toSubmodule_sup] at h1
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 h1
    exact ⟨⟨c, hc⟩, by rw [map_add, h.mem_sub.1 ha, zero_add]; rfl⟩

omit [IsAlgClosed k] in
theorem IsExt.isCompl_of_splits (h : IsExt τ ε χ i π) (hs : Splits ε χ π) : ∃ C, IsCompl h.sub C := by
  obtain ⟨s, h1, h2⟩ := hs
  refine ⟨⟨LinearMap.range s, fun g => by rintro _ ⟨q, rfl⟩; exact ⟨χ g q, h1 g q⟩⟩, disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
  · refine Subrepresentation.toSubmodule_injective (eq_bot_iff.2 ?_)
    rintro _ ⟨h3, q, rfl⟩
    have h4 := h.mem_sub.1 h3
    rw [h2] at h4
    rw [h4, map_zero]; exact zero_mem _
  · refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun e _ => ?_)
    rw [Subrepresentation.toSubmodule_sup]
    exact Submodule.mem_sup.2 ⟨e - s (π e), h.mem_sub.2 (by rw [map_sub, h2, sub_self]), s (π e), ⟨π e, rfl⟩, sub_add_cancel _ _⟩

omit [IsAlgClosed k] in
/-- The canonical extension for a submodule. -/
theorem isExt_of_sub (S : Subrepresentation ε) : IsExt (subRepOf S) ε (ε.quotient S.toSubmodule fun g => S.apply_mem_toSubmodule g) S.toSubmodule.subtype
    (Submodule.mkQ S.toSubmodule) where
  inj := Subtype.val_injective
  surj := Submodule.mkQ_surjective _
  ker := by rw [Submodule.ker_mkQ, Submodule.range_subtype]
  comm_i _ _ := rfl
  comm_π _ _ := rfl

/-- Isomorphic modules have the same lattice of submodules. -/
def subrepEquiv (e : N ≃ₗ[k] E) (he : ∀ g v, e (τ g v) = ε g (e v)) : Subrepresentation τ ≃o Subrepresentation ε where
  toFun X := ⟨X.toSubmodule.comap e.symm.toLinearMap, fun g v hv => by
    change e.symm (ε g v) ∈ X.toSubmodule
    rw [show e.symm (ε g v) = τ g (e.symm v) from by rw [LinearEquiv.symm_apply_eq, he, e.apply_symm_apply]]
    exact X.apply_mem_toSubmodule g hv⟩
  invFun Y := ⟨Y.toSubmodule.comap e.toLinearMap, fun g v hv => by
    change e (τ g v) ∈ Y.toSubmodule
    rw [he]; exact Y.apply_mem_toSubmodule g hv⟩
  left_inv X := Subrepresentation.toSubmodule_injective (Submodule.ext fun v => by change e.symm (e v) ∈ X.toSubmodule ↔ _; rw [e.symm_apply_apply])
  right_inv Y := Subrepresentation.toSubmodule_injective (Submodule.ext fun v => by change e (e.symm v) ∈ Y.toSubmodule ↔ _; rw [e.apply_symm_apply])
  map_rel_iff' {X X'} := by
    refine ⟨fun h v hv => ?_, fun h v hv => h hv⟩
    have h1 : e v ∈ X.toSubmodule.comap e.symm.toLinearMap := by change e.symm (e v) ∈ X.toSubmodule; rwa [e.symm_apply_apply]
    have h2 : e.symm (e v) ∈ X'.toSubmodule := h h1
    rwa [e.symm_apply_apply] at h2

/-- A module and its Frobenius twist have the same lattice of submodules. -/
noncomputable def twistSubrepEquiv (p : ℕ) [ExpChar k p] (r : ℕ) (τ : Representation k G N) : Subrepresentation τ ≃o Subrepresentation (twistRep p r τ) where
  toFun X := ⟨{ carrier := {v | (show N from v) ∈ X.toSubmodule}
                add_mem' := fun ha hb => X.toSubmodule.add_mem ha hb
                zero_mem' := X.toSubmodule.zero_mem
                smul_mem' := fun c _ hv => X.toSubmodule.smul_mem ((iterateFrobeniusEquiv k p r).symm c) hv }, fun g _ hv => X.apply_mem_toSubmodule g hv⟩
  invFun Y := ⟨Y.toSubmodule.comap (toTwist k p r), fun g _ hv => Y.apply_mem_toSubmodule g hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Lattice

section UntwistExt

variable {hred hT}
variable {R R₁ E : Type*} [AddCommGroup R] [Module k R] [FiniteDimensional k R] [AddCommGroup R₁] [Module k R₁] [FiniteDimensional k R₁]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  {χ : Representation k (WithConv (A →ₐ[k] k)) R} {χ₁ : Representation k (WithConv (A →ₐ[k] k)) R₁} {ε : Representation k (WithConv (A →ₐ[k] k)) E}

omit [IsDomain (A ⧸ I)] in
theorem infHom_apply_ne_zero (hρ : IsRational ρ) (hσ : IsRational σ) (hs : Function.Surjective (infAct hred hT ρ)) {φ : V →ₗ[k] W}
    (hφ : φ ∈ infHom hred hT ρ σ) (h0 : φ ≠ 0) {v : V} (hv : v ≠ 0) : φ v ≠ 0 := fun h3 => h0 (LinearMap.ext fun w => by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hv
  obtain ⟨a, ha⟩ := hs (f.smulRight w)
  have h4 := map_infAct hred hT hρ hσ hφ a v
  rw [h3, map_zero, ha, LinearMap.smulRight_apply, hf, one_smul] at h4
  exact h4)

/-- **Extensions with equal restricted parts.** Let `E` be an extension of `L ⊗ R` by `L ⊗ R₁` (both simple), where the operators for the roots generate `End L`
and are zero on `R` and `R₁`. Suppose that a map `L → E` commutes with the operators and is not a map to `L ⊗ R₁`. Then there is a rational module `E'` with
`dim E = dim L ⬝ dim E'`, with a simple submodule `S'` such that `E' / S'` is simple, and `E` splits if `S'` has a complement. If `ξ` is a weight of `E'` and `ν` is
a weight of `L`, then `ν + p ξ` is a weight of `E`. -/
theorem IsExt.exists_untwist (p : ℕ) [Fact p.Prime] [CharP k p] {b : (reductiveRootDatum I hred hT).Base} (hf : HasFundamental b)
    (hss : IsSemisimpleGroup I hred hT) [Nontrivial V] [Nontrivial R] [Nontrivial R₁] {i : V ⊗[k] R₁ →ₗ[k] E} {π : E →ₗ[k] V ⊗[k] R}
    (h : IsExt (ρ.tprod χ₁) ε (ρ.tprod χ) i π) (hρ : IsRational ρ) (hχ : IsRational χ) (hχ₁ : IsRational χ₁)
    (hε : IsRational ε) (hs : Function.Surjective (infAct hred hT ρ)) (hQ : NoSub (ρ.tprod χ)) (hN : NoSub (ρ.tprod χ₁)) (hR : InfTriv hred hT χ)
    (hR₁ : InfTriv hred hT χ₁) {φ : V →ₗ[k] E} (hφ : φ ∈ infHom hred hT ρ ε) {v : V} (hv : π (φ v) ≠ 0) :
    ∃ (n : ℕ) (ε' : Representation k (WithConv (A →ₐ[k] k)) (Fin n → k)) (S' : Subrepresentation ε'), IsRational ε' ∧ ⊥ ⋖ S' ∧ S' ⋖ ⊤ ∧
      Module.finrank k E = Module.finrank k V * n ∧ (∀ ξ ν, wt I ε' ξ ≠ ⊥ → wt I ρ ν ≠ ⊥ → wt I ε (ν + p • ξ) ≠ ⊥) ∧
      ((∃ C, IsCompl S' C) → Splits ε (ρ.tprod χ) π) := by
  obtain ⟨j, q, hH, hdim, hsp⟩ := h.exists_isExt_infHom hρ hχ hχ₁ hε hs hQ hR hR₁ hφ hv
  have hHr := isRational_infHomRep hred hT hρ hε
  have hHt := infTriv_infHomRep hred hT hρ hε
  obtain ⟨n, ε', e, hε', he⟩ := hHt.exists_untwist p b hHr fun ν hν => hf.exists_nsmul_eq hss fun i _ => dvd_coroot_of_infTriv p hHr hHt hν i.2
  let Φ : Subrepresentation (infHomRep hred hT hρ hε) ≃o Subrepresentation ε' := (subrepEquiv e he).trans (twistSubrepEquiv p 1 ε').symm
  refine ⟨n, ε', Φ hH.sub, hε', ?_, ?_, ?_, fun ξ ν hξ hν => ?_, fun ⟨C, hC⟩ => hsp (hH.splits_of_isCompl (C := Φ.symm C) ?_)⟩
  · rw [← Φ.map_bot]; exact (apply_covBy_apply_iff Φ).2 (hH.bot_covBy (noSub_of_noSub_tprod_right hN))
  · rw [← Φ.map_top]; exact (apply_covBy_apply_iff Φ).2 (hH.covBy_top (noSub_of_noSub_tprod_right hQ))
  · rw [hdim, e.finrank_eq, finrank_twist, Module.finrank_fin_fun]
  · obtain ⟨x, hx, hx0⟩ := (wt I ε' ξ).ne_bot_iff.1 hξ
    obtain ⟨v, hv, hv0⟩ := (wt I ρ ν).ne_bot_iff.1 hν
    let ψ := e.symm (toTwist k p 1 x)
    have hψ0 : ψ.1 ≠ 0 := fun h0 => hx0 (by
      have h1 : ψ = 0 := Subtype.ext h0
      have h2 : toTwist k p 1 x = 0 := by rw [← e.apply_symm_apply (toTwist k p 1 x)]; change e ψ = 0; rw [h1, map_zero]
      exact h2)
    have hψ : ψ.1 ∈ wt I (ρ.linHom ε) (p • ξ) := fun t ht => by
      have h1 := toTwist_mem_wt (p := p) (r := 1) hx t ht
      have h2 : infHomRep hred hT hρ hε t ψ = torusPtChar I t ht (Multiplicative.ofAdd (p ^ 1 • ξ)) • ψ := e.injective (by
        rw [he, map_smul, e.apply_symm_apply]; exact h1)
      rw [pow_one] at h2
      exact congrArg Subtype.val h2
    exact (Submodule.ne_bot_iff _).2 ⟨_, apply_mem_wt_of_linHom hψ hv, infHom_apply_ne_zero hρ hε hs ψ.2 hψ0 hv0⟩
  · rw [← Φ.symm_apply_apply hH.sub]
    exact (OrderIso.isCompl_iff Φ.symm).1 hC

end UntwistExt

end GroupScheme
end AlgebraicGeometry
