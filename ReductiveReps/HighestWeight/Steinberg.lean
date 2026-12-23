/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.HighestWeight.Restricted
import ReductiveReps.HighestWeight.Twist

/-!
# Steinberg's tensor product theorem

Let `G = Spec A` be connected reductive over an algebraically closed field of characteristic `p`, with maximal torus `T = Spec (A ⧸ I)` and a base `b` of
its roots.

* `noSub_tprod`: if `V` is simple with restricted highest weight, `W` is simple and the operators `X 1` for the root subgroups vanish on `W`, then `V ⊗ W` is
  simple.
* `noSub_tprod_twist`: hence `V ⊗ W^[r]` is simple for `V` as above, `W` simple and `r ≠ 0`.
* `steinberg_tensor_product`: if `L` is simple of highest weight `lam₀ + p ^ r • lam₁` and `lam₀` is restricted, then `L ≅ V ⊗ W^[r]`, where `V` and `W` are
  simple of highest weights `lam₀` and `lam₁`.

Source of the statement: Steinberg, *Representations of algebraic groups*, Nagoya Math. J. 22 (1963). In the proof, Curtis's theorem (`infAlg_eq_top`) shows
that a submodule of `V ⊗ W^[r]` is stable under `End V ⊗ 1`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {σ : Representation k (WithConv (A →ₐ[k] k)) W}

omit [IsDomain (A ⧸ I)] in
/-- The root operators on a tensor product. -/
theorem IsRootOps.tprod {α : CharLattice k I} {hα : α ∈ rootSet I hT.isTorus} {N M : ℕ} {X : ℕ → Module.End k V} {Y : ℕ → Module.End k W}
    (hX : IsRootOps hred hT ρ hα N X) (hY : IsRootOps hred hT σ hα M Y) :
    IsRootOps hred hT (ρ.tprod σ) hα (N + M) fun n => ∑ x ∈ Finset.antidiagonal n, TensorProduct.map (X x.1) (Y x.2) where
  eq_zero n hn := Finset.sum_eq_zero fun x hx => by
    rw [Finset.mem_antidiagonal] at hx
    rcases (by omega : N ≤ x.1 ∨ M ≤ x.2) with h | h
    · rw [hX.eq_zero _ h, TensorProduct.map_zero_left]
    · rw [hY.eq_zero _ h, TensorProduct.map_zero_right]
  rep a := by
    refine TensorProduct.ext' fun v w => ?_
    rw [Representation.tprod_apply, TensorProduct.map_tmul, hX.rep_apply, hY.rep_apply, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, TensorProduct.map_tmul, Finset.smul_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
    rw [← Finset.sum_product', Finset.sum_sigma']
    refine Finset.sum_bij_ne_zero (fun x _ _ => ⟨x.2 + x.1, (x.2, x.1)⟩) (fun x hx _ => ?_) (fun x _ _ y _ _ h => ?_) (fun y hy hne => ?_) (fun x _ _ => ?_)
    · simp only [Finset.mem_product, Finset.mem_range] at hx
      exact Finset.mem_sigma.2 ⟨Finset.mem_range.2 (show x.2 + x.1 < N + M by omega), Finset.mem_antidiagonal.2 rfl⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
      exact Prod.ext h.2.2 h.2.1
    · obtain ⟨n, i, j⟩ := y
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hy
      obtain ⟨-, rfl⟩ := hy
      refine ⟨(j, i), ?_, ?_, rfl⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        by_contra h
        rcases (by omega : M ≤ j ∨ N ≤ i) with h | h
        · exact hne (by simp only [hY.eq_zero _ h, LinearMap.zero_apply, tmul_zero, smul_zero])
        · exact hne (by simp only [hX.eq_zero _ h, LinearMap.zero_apply, zero_tmul, smul_zero])
      · rw [smul_tmul_smul, ← pow_add]; exact hne
    · rw [smul_tmul_smul, ← pow_add]

/-- The highest weight of a tensor product. -/
theorem IsHighest.tprod {b : (reductiveRootDatum I hred hT).Base} [FiniteDimensional k V] [FiniteDimensional k W] (hρ : IsRational ρ) (hσ : IsRational σ)
    {lam mu : CharLattice k I} (h : IsHighest b ρ lam) (h' : IsHighest b σ mu) : IsHighest b (ρ.tprod σ) (lam + mu) := by
  obtain ⟨v, hv, hv0⟩ := (wt I ρ lam).ne_bot_iff.1 h.ne_bot
  obtain ⟨w, hw, hw0⟩ := (wt I σ mu).ne_bot_iff.1 h'.ne_bot
  refine ⟨(Submodule.ne_bot_iff _).2 ⟨v ⊗ₜ w, tmul_mem_wt hv hw, ?_⟩, fun ν hν => ?_⟩
  · intro h0
    have h1 : ¬ ∀ f : Module.Dual k V, f v = 0 := fun h => hv0 ((Module.forall_dual_apply_eq_zero_iff k v).1 h)
    push Not at h1
    obtain ⟨f, hf⟩ := h1
    have h2 := congrArg ((TensorProduct.lid k W).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id) h0
    rw [map_zero, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, LinearMap.id_apply] at h2
    exact (smul_ne_zero hf hw0) h2
  · obtain ⟨α, β, hα, hβ, rfl⟩ := exists_wt_of_tprod hT hρ hσ hν
    rw [show lam + mu - (α + β) = (lam - α) + (mu - β) by abel]
    exact add_mem (h.sub_mem α hα) (h'.sub_mem β hβ)

variable (p : ℕ) [Fact p.Prime] [CharP k p] {b : (reductiveRootDatum I hred hT).Base}

/-- If `V` is simple with restricted highest weight, `W` is simple and the operators `X 1` vanish on `W`, then `V ⊗ W` is simple. -/
theorem noSub_tprod [FiniteDimensional k V] [FiniteDimensional k W] (hρ : IsRational ρ) (hσ : IsRational σ) (h1 : NoSub ρ) (h2 : NoSub σ)
    {lam : CharLattice k I} (h : IsHighest b ρ lam) (hr : Restricted b p lam)
    (h0 : ∀ (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus) (N : ℕ) (Y : ℕ → Module.End k W), IsRootOps hred hT σ hα N Y → Y 1 = 0) :
    NoSub (ρ.tprod σ) := fun M hM => by
  classical
  -- `M` is stable under `End V ⊗ 1`
  have key : ∀ (d : Module.End k V), ∀ m ∈ M, TensorProduct.map d LinearMap.id m ∈ M := fun d => by
    have hd : d ∈ infAlg hred hT ρ := by rw [infAlg_eq_top p hρ h1 h hr]; trivial
    induction hd using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨α, hα, N, X, g, hX, rfl⟩ := hx
      obtain ⟨N', Y, hY⟩ := exists_rootOps hred hT hσ hα
      intro m hm
      have h3 := (hX.tprod hY).mem_of_stable (fun a u hu => hM _ u hu) (hM g⁻¹ m hm) 1
      have h4 : ∑ x ∈ Finset.antidiagonal 1, TensorProduct.map (X x.1) (Y x.2) = TensorProduct.map (X 1) LinearMap.id := by
        rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_zero]
        simp [h0 α hα N' Y hY, hY.zero]; rfl
      rw [h4] at h3
      have h5 := hM g _ h3
      have h6 : TensorProduct.map (ρ g * X 1 * ρ g⁻¹) LinearMap.id = ρ.tprod σ g * TensorProduct.map (X 1) LinearMap.id * ρ.tprod σ g⁻¹ := by
        refine TensorProduct.ext' fun v w => ?_
        simp only [mul_apply_eq_comp, Representation.tprod_apply, TensorProduct.map_tmul, LinearMap.id_apply]
        rw [← mul_apply_eq_comp (σ g), rep_mul_inv_self]; rfl
      rw [h6]; exact h5
    | algebraMap r =>
      intro m hm
      rw [show TensorProduct.map (algebraMap k (Module.End k V) r) (LinearMap.id : W →ₗ[k] W) = r • LinearMap.id from
        TensorProduct.ext' fun v w => by simp [smul_tmul']]
      exact M.smul_mem r hm
    | add x y _ _ hx hy => intro m hm; rw [TensorProduct.map_add_left]; exact M.add_mem (hx m hm) (hy m hm)
    | mul x y _ _ hx hy =>
      intro m hm
      rw [show TensorProduct.map (x * y) (LinearMap.id : W →ₗ[k] W) = TensorProduct.map x LinearMap.id ∘ₗ TensorProduct.map y LinearMap.id from
        TensorProduct.ext' fun v w => rfl]
      exact hx _ (hy m hm)
  let W' : Submodule k W := ⨅ v : V, M.comap (TensorProduct.mk k V W v)
  have hW' : ∀ w, w ∈ W' ↔ ∀ v : V, v ⊗ₜ[k] w ∈ M := fun w => by simp [W', Submodule.mem_iInf]
  have hst : ∀ g, ∀ w ∈ W', σ g w ∈ W' := fun g w hw => (hW' _).2 fun v => by
    have h3 := hM g _ ((hW' w).1 hw (ρ g⁻¹ v))
    rwa [Representation.tprod_apply, TensorProduct.map_tmul, ← mul_apply_eq_comp, rep_mul_inv_self] at h3
  rcases h2 W' hst with h3 | h3
  · left
    let e := Module.finBasis k V
    refine eq_bot_iff.2 fun m hm => ?_
    -- the coordinates of `m` lie in `W'`
    let c : Fin (Module.finrank k V) → V ⊗[k] W →ₗ[k] W := fun i => TensorProduct.lid k W ∘ₗ TensorProduct.map (e.coord i) LinearMap.id
    have h4 : ∀ (i) (v : V) (m : V ⊗[k] W), TensorProduct.map ((e.coord i).smulRight v) LinearMap.id m = v ⊗ₜ c i m := fun i v m => by
      induction m with
      | add x y hx hy => rw [map_add, map_add, tmul_add, hx, hy]
      | tmul x y => simp [c, smul_tmul]
    have h5 : ∀ i, c i m = 0 := fun i => by
      have : c i m ∈ W' := (hW' _).2 fun v => by rw [← h4]; exact key _ m hm
      rwa [h3, Submodule.mem_bot] at this
    have h6 : ∀ m : V ⊗[k] W, m = ∑ i, e i ⊗ₜ c i m := fun m => by
      induction m with
      | add x y hx hy => simp only [map_add, tmul_add, Finset.sum_add_distrib]; rw [← hx, ← hy]
      | tmul x y =>
        conv_lhs => rw [← e.sum_repr x, sum_tmul]
        exact Finset.sum_congr rfl fun i _ => by simp [c, smul_tmul]
    rw [Submodule.mem_bot, h6 m]
    exact Finset.sum_eq_zero fun i _ => by rw [h5, tmul_zero]
  · right
    refine eq_top_iff.2 fun m _ => ?_
    induction m with
    | add x y hx hy => exact M.add_mem (hx trivial) (hy trivial)
    | tmul v w => exact (hW' w).1 (h3 ▸ trivial) v

/-- `V ⊗ W^[r]` is simple if `V` is simple with restricted highest weight, `W` is simple and `r ≠ 0`. -/
theorem noSub_tprod_twist [FiniteDimensional k V] [FiniteDimensional k W] (hρ : IsRational ρ) (hσ : IsRational σ) (h1 : NoSub ρ) (h2 : NoSub σ)
    {lam : CharLattice k I} (h : IsHighest b ρ lam) (hr : Restricted b p lam) {r : ℕ} (hr0 : r ≠ 0) : NoSub (ρ.tprod (twistRep p r σ)) :=
  noSub_tprod p hρ hσ.twist h1 h2.twist h hr fun _ _ _ _ hY => hY.twist_one hσ (Nat.one_lt_pow hr0 (Fact.out : p.Prime).one_lt)

/-- **Steinberg's tensor product theorem.** Let `V`, `W` and `L` be simple modules of highest weights `lam₀`, `lam₁` and `lam₀ + p ^ r • lam₁`, where `lam₀` is
restricted and `r ≠ 0`. Then `L ≅ V ⊗ W^[r]`. -/
theorem steinberg_tensor_product [FiniteDimensional k V] [FiniteDimensional k W] {L : Type*} [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    {π : Representation k (WithConv (A →ₐ[k] k)) L} (hρ : IsRational ρ) (hσ : IsRational σ) (hπ : IsRational π) (h1 : NoSub ρ) (h2 : NoSub σ)
    (h3 : NoSub π) {lam₀ lam₁ : CharLattice k I} (hlam₀ : IsHighest b ρ lam₀) (hlam₁ : IsHighest b σ lam₁) (hr : Restricted b p lam₀) {r : ℕ} (hr0 : r ≠ 0)
    (hL : IsHighest b π (lam₀ + p ^ r • lam₁)) :
    ∃ e : L ≃ₗ[k] V ⊗[k] FrobTwist k p r W, ∀ g x, e (π g x) = ρ.tprod (twistRep p r σ) g (e x) :=
  exists_equiv_of_isHighest hπ (hρ.tprod hσ.twist) h3 (noSub_tprod_twist p hρ hσ h1 h2 hlam₀ hr hr0) hL (hlam₀.tprod hρ hσ.twist (hlam₁.twist hσ))

end GroupScheme
end AlgebraicGeometry
