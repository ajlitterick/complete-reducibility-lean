/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.Subquotients

/-!
# Equivariant maps, highest weights and tensor products

* `exists_equiv_of_isTop`: two simple rational modules with the same highest weight are isomorphic.
* `wt_ne_bot_of_surjective`, `exists_wt_of_tprod`: the weights of quotients and of tensor products.
* `not_summand_of_finrank_eq_zero`: if `B` is simple and `dim B = 0` in `k`, but `dim P ≠ 0` in `k`, then `P` is not a direct summand of `P ⊗ B`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct LatticeIntervals

namespace AlgebraicGeometry
namespace GroupScheme

/-- There are no stable subspaces apart from `⊥` and `⊤`. -/
def NoSub {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] (ρ : Representation k G V) : Prop :=
  ∀ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) → N = ⊥ ∨ N = ⊤

section Trace

variable {k G P B : Type*} [Field k] [Group G] [AddCommGroup P] [Module k P] [FiniteDimensional k P] [AddCommGroup B] [Module k B] [FiniteDimensional k B]

/-- The partial trace over the first factor. -/
noncomputable def partialTrace : Module.End k (P ⊗[k] B) →ₗ[k] Module.End k B :=
  (TensorProduct.lid k (Module.End k B)).toLinearMap ∘ₗ TensorProduct.map (LinearMap.trace k P) LinearMap.id ∘ₗ (homTensorHomEquiv k P B P B).symm.toLinearMap

theorem partialTrace_map (a : Module.End k P) (c : Module.End k B) : partialTrace (TensorProduct.map a c) = LinearMap.trace k P a • c := by
  have h : (homTensorHomEquiv k P B P B).symm (TensorProduct.map a c) = a ⊗ₜ c := by
    rw [LinearEquiv.symm_apply_eq, homTensorHomEquiv_apply]; rfl
  simp only [partialTrace, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h, TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply]

theorem end_induction {p : Module.End k (P ⊗[k] B) → Prop} (h1 : ∀ a c, p (TensorProduct.map a c)) (h2 : ∀ x y, p x → p y → p (x + y)) (x) : p x := by
  obtain ⟨t, rfl⟩ := (homTensorHomEquiv k P B P B).surjective x
  induction t using TensorProduct.inductionOn with
  | tmul a c => rw [homTensorHomEquiv_apply]; exact h1 a c
  | add x y hx hy => rw [map_add]; exact h2 _ _ hx hy

theorem trace_partialTrace (x : Module.End k (P ⊗[k] B)) : LinearMap.trace k B (partialTrace x) = LinearMap.trace k _ x := by
  induction x using end_induction with
  | h1 a c => rw [partialTrace_map, map_smul, LinearMap.trace_tensorProduct', smul_eq_mul]
  | h2 x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem partialTrace_conj (ρ : Representation k G P) (σ : Representation k G B) (g : G) (x : Module.End k (P ⊗[k] B)) :
    partialTrace (ρ.tprod σ g * x * ρ.tprod σ g⁻¹) = σ g * partialTrace x * σ g⁻¹ := by
  induction x using end_induction with
  | h1 a c =>
    have h : ρ.tprod σ g * TensorProduct.map a c * ρ.tprod σ g⁻¹ = TensorProduct.map (ρ g * a * ρ g⁻¹) (σ g * c * σ g⁻¹) := by
      refine TensorProduct.ext' fun x y => rfl
    have h' : LinearMap.trace k P (ρ g * a * ρ g⁻¹) = LinearMap.trace k P a := by
      rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rw [h, partialTrace_map, partialTrace_map, h', mul_smul_comm, smul_mul_assoc]
  | h2 x y hx hy => rw [mul_add, add_mul, map_add, map_add, hx, hy, mul_add, add_mul]

/-- **Schur's lemma.** -/
theorem exists_scalar [IsAlgClosed k] {σ : Representation k G B} (hσ : NoSub σ) {x : Module.End k B} (hx : ∀ g, σ g * x * σ g⁻¹ = x) :
    ∃ c : k, x = c • LinearMap.id := by
  rcases subsingleton_or_nontrivial B with h | h
  · exact ⟨0, LinearMap.ext fun b => Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue x
  refine ⟨c, ?_⟩
  have h1 : LinearMap.ker (x - c • LinearMap.id) = ⊤ := by
    refine (hσ _ fun g w hw => ?_).resolve_left fun h0 => ?_
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hw ⊢
      have h2 : x * σ g = σ g * x := by
        conv_lhs => rw [← hx g]
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      have h3 := LinearMap.congr_fun h2 w
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hw, map_smul] at h3
      exact h3
    · obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
      have h3 : v ∈ LinearMap.ker (x - c • LinearMap.id) := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hv.apply_eq_smul, sub_self]
      rw [h0] at h3
      exact hv.2 ((Submodule.mem_bot k).1 h3)
  exact sub_eq_zero.1 (LinearMap.ker_eq_top.1 h1)

/-- `P` is not a direct summand of `P ⊗ B` if `B` is simple, `dim B = 0` in `k` and `dim P ≠ 0` in `k`. -/
theorem not_summand_of_finrank_eq_zero [IsAlgClosed k] {ρ : Representation k G P} {σ : Representation k G B} (hσ : NoSub σ) (hB : (Module.finrank k B : k) = 0)
    (hP : (Module.finrank k P : k) ≠ 0) (i : P →ₗ[k] P ⊗[k] B) (π : P ⊗[k] B →ₗ[k] P) (hi : ∀ g v, i (ρ g v) = ρ.tprod σ g (i v))
    (hπ : ∀ g v, π (ρ.tprod σ g v) = ρ g (π v)) (h : π ∘ₗ i = LinearMap.id) : False := by
  obtain ⟨c, hc⟩ := exists_scalar hσ (x := partialTrace (i ∘ₗ π)) fun g => by
    rw [← partialTrace_conj ρ σ]
    congr 1
    refine LinearMap.ext fun v => ?_
    change ρ.tprod σ g (i (π (ρ.tprod σ g⁻¹ v))) = i (π v)
    rw [hπ, hi, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  have h1 := trace_partialTrace (i ∘ₗ π)
  rw [hc, map_smul, LinearMap.trace_id, hB, smul_zero, LinearMap.trace_comp_comm', h, LinearMap.trace_id] at h1
  exact hP h1.symm

end Trace

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) V} {σ : Representation k (WithConv (A →ₐ[k] k)) W}

include hT in
/-- The weights of a quotient are weights. -/
theorem wt_ne_bot_of_surjective (hρ : IsRational ρ) (φ : V →ₗ[k] W) (hφ : Function.Surjective φ) (hc : ∀ g v, φ (ρ g v) = σ g (φ v)) {μ : CharLattice k I}
    (h : wt I σ μ ≠ ⊥) : wt I ρ μ ≠ ⊥ := fun h0 => by
  obtain ⟨w, hw, hw0⟩ := (wt I σ μ).ne_bot_iff.1 h
  obtain ⟨π, h1, h2, h3⟩ := exists_wtProj hT (hρ.of_surjective φ hφ hc) μ
  have key : ∀ v, π (φ v) = 0 := fun v => by
    have h6 : v ∈ ⨆ ν, wt I ρ ν := by rw [iSup_wt_eq_top hT.isTorus hρ]; trivial
    induction h6 using Submodule.iSup_induction' with
    | mem ν v hv =>
      by_cases hν : ν = μ
      · subst hν; rw [h0, Submodule.mem_bot] at hv; rw [hv, map_zero, map_zero]
      · exact h3 ν hν _ fun t ht => by rw [← hc, hv t ht, map_smul]
    | zero => rw [map_zero, map_zero]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  obtain ⟨v, rfl⟩ := hφ w
  exact hw0 ((h2 _ hw).symm.trans (key v))

omit [FiniteDimensional k V] [FiniteDimensional k W] [IsDomain (A ⧸ I)] [IsDomain A] [Algebra.FiniteType k A] in
omit [IsAlgClosed k] in
theorem tmul_mem_wt {μ ν : CharLattice k I} {v : V} {w : W} (hv : v ∈ wt I ρ μ) (hw : w ∈ wt I σ ν) : v ⊗ₜ[k] w ∈ wt I (ρ.tprod σ) (μ + ν) := fun t ht => by
  change ρ t v ⊗ₜ[k] σ t w = _
  rw [hv t ht, hw t ht, TensorProduct.smul_tmul_smul, ofAdd_add, map_mul]

include hT in
/-- The weights of a tensor product are sums of weights. -/
theorem exists_wt_of_tprod (hρ : IsRational ρ) (hσ : IsRational σ) {μ : CharLattice k I} (h : wt I (ρ.tprod σ) μ ≠ ⊥) :
    ∃ α β, wt I ρ α ≠ ⊥ ∧ wt I σ β ≠ ⊥ ∧ α + β = μ := by
  by_contra! h0
  obtain ⟨w, hw, hw0⟩ := (wt I (ρ.tprod σ) μ).ne_bot_iff.1 h
  obtain ⟨π, h1, h2, h3⟩ := exists_wtProj hT (hρ.tprod hσ) μ
  have key : ∀ (v : V) (w : W), π (v ⊗ₜ w) = 0 := fun v w => by
    have h6 : v ∈ ⨆ ν, wt I ρ ν := by rw [iSup_wt_eq_top hT.isTorus hρ]; trivial
    have h7 : w ∈ ⨆ ν, wt I σ ν := by rw [iSup_wt_eq_top hT.isTorus hσ]; trivial
    induction h6 using Submodule.iSup_induction' with
    | mem α v hv =>
      induction h7 using Submodule.iSup_induction' with
      | mem β w hw =>
        by_cases hv0 : v = 0
        · rw [hv0, TensorProduct.zero_tmul, map_zero]
        by_cases hw0 : w = 0
        · rw [hw0, TensorProduct.tmul_zero, map_zero]
        exact h3 _ (h0 α β ((Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩) ((Submodule.ne_bot_iff _).2 ⟨w, hw, hw0⟩)) _ (tmul_mem_wt hv hw)
      | zero => rw [TensorProduct.tmul_zero, map_zero]
      | add a b _ _ ha hb => rw [TensorProduct.tmul_add, map_add, ha, hb, add_zero]
    | zero => rw [TensorProduct.zero_tmul, map_zero]
    | add a b _ _ ha hb => rw [TensorProduct.add_tmul, map_add, ha, hb, add_zero]
  have h4 : π = 0 := TensorProduct.ext' fun v w => key v w
  rw [← h2 w hw, h4] at hw0
  exact hw0 rfl

include hred hT in
/-- **Two simple modules with the same highest weight are isomorphic.** -/
theorem exists_equiv_of_isTop (hρ : IsRational ρ) (hσ : IsRational σ) (h1 : NoSub ρ) (h2 : NoSub σ) {y : CocharLattice k I} (hy : IsRegularCochar I hT.isTorus y)
    {μ : CharLattice k I} (hμ : IsTop ρ y μ) (hμ' : IsTop σ y μ) : ∃ e : V ≃ₗ[k] W, ∀ g v, e (ρ g v) = σ g (e v) := by
  -- the direct sum
  let τ : Representation k (WithConv (A →ₐ[k] k)) (V × W) :=
    { toFun := fun g => (ρ g).prodMap (σ g)
      map_one' := by rw [map_one, map_one]; rfl
      map_mul' := fun g h => by rw [map_mul, map_mul]; rfl }
  have hτ : ∀ g v w, τ g (v, w) = (ρ g v, σ g w) := fun _ _ _ => rfl
  have hτr : IsRational τ := fun f x => by
    obtain ⟨F1, hF1⟩ := hρ (f ∘ₗ LinearMap.inl k V W) x.1
    obtain ⟨F2, hF2⟩ := hσ (f ∘ₗ LinearMap.inr k V W) x.2
    refine ⟨F1 + F2, fun g => ?_⟩
    rw [map_add, ← hF1, ← hF2, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
    congr 1
    change (ρ g x.1, σ g x.2) = _
    simp
  have hwt : ∀ {ν : CharLattice k I} {x : V × W}, x ∈ wt I τ ν ↔ x.1 ∈ wt I ρ ν ∧ x.2 ∈ wt I σ ν := fun {ν x} =>
    ⟨fun h => ⟨fun t ht => congrArg Prod.fst (h t ht), fun t ht => congrArg Prod.snd (h t ht)⟩, fun h t ht => Prod.ext (h.1 t ht) (h.2 t ht)⟩
  obtain ⟨v, hv, hv0⟩ := (wt I ρ μ).ne_bot_iff.1 hμ.ne_bot
  obtain ⟨w, hw, hw0⟩ := (wt I σ μ).ne_bot_iff.1 hμ'.ne_bot
  have htop : IsTop τ y μ := ⟨(Submodule.ne_bot_iff _).2 ⟨(v, w), hwt.2 ⟨hv, hw⟩, fun h => hv0 (congrArg Prod.fst h)⟩, fun ν hν hne => by
    obtain ⟨x, hx, hx0⟩ := (wt I τ ν).ne_bot_iff.1 hν
    by_cases h : x.1 = 0
    · refine hμ'.lt ν ((Submodule.ne_bot_iff _).2 ⟨x.2, (hwt.1 hx).2, fun h' => hx0 (Prod.ext h h')⟩) hne
    · exact hμ.lt ν ((Submodule.ne_bot_iff _).2 ⟨x.1, (hwt.1 hx).1, h⟩) hne⟩
  obtain ⟨N, hN, hvN, hle⟩ := exists_stable_of_isTop hred hT hτr hy htop (v := (v, w)) (hwt.2 ⟨hv, hw⟩)
  have hinl : N.comap (LinearMap.inl k V W) = ⊥ := by
    refine (h1 _ fun g x hx => ?_).resolve_right fun h => ?_
    · have := hN g _ hx; rw [LinearMap.inl_apply, hτ, map_zero] at this; exact this
    · have h3 : (v, (0 : W)) ∈ N := by have : v ∈ N.comap (LinearMap.inl k V W) := h ▸ trivial
                                       exact this
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle ⟨h3, hwt.2 ⟨hv, zero_mem _⟩⟩)
      have hc0 : c = 0 := (smul_eq_zero.1 (congrArg Prod.snd hc)).resolve_right hw0
      rw [hc0, zero_smul] at hc
      exact hv0 (congrArg Prod.fst hc).symm
  have hinr : N.comap (LinearMap.inr k V W) = ⊥ := by
    refine (h2 _ fun g x hx => ?_).resolve_right fun h => ?_
    · have := hN g _ hx; rw [LinearMap.inr_apply, hτ, map_zero] at this; exact this
    · have h3 : ((0 : V), w) ∈ N := by have : w ∈ N.comap (LinearMap.inr k V W) := h ▸ trivial
                                       exact this
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle ⟨h3, hwt.2 ⟨zero_mem _, hw⟩⟩)
      have hc0 : c = 0 := (smul_eq_zero.1 (congrArg Prod.fst hc)).resolve_right hv0
      rw [hc0, zero_smul] at hc
      exact hw0 (congrArg Prod.snd hc).symm
  let p : N →ₗ[k] V := LinearMap.fst k V W ∘ₗ N.subtype
  let q : N →ₗ[k] W := LinearMap.snd k V W ∘ₗ N.subtype
  have hp : Function.Bijective p := by
    refine ⟨(injective_iff_map_eq_zero p).2 fun x hx => ?_, LinearMap.range_eq_top.1 ((h1 _ ?_).resolve_left fun h => ?_)⟩
    · have hx' : x.1.1 = 0 := hx
      have h3 : x.1.2 ∈ N.comap (LinearMap.inr k V W) := by
        change (0, x.1.2) ∈ N; rw [← hx']; exact x.2
      rw [hinr, Submodule.mem_bot] at h3
      exact Subtype.ext (Prod.ext hx' h3)
    · rintro g _ ⟨x, rfl⟩; exact ⟨⟨_, hN g _ x.2⟩, rfl⟩
    · have h3 : v ∈ LinearMap.range p := ⟨⟨_, hvN⟩, rfl⟩
      rw [h, Submodule.mem_bot] at h3; exact hv0 h3
  have hq : Function.Bijective q := by
    refine ⟨(injective_iff_map_eq_zero q).2 fun x hx => ?_, LinearMap.range_eq_top.1 ((h2 _ ?_).resolve_left fun h => ?_)⟩
    · have hx' : x.1.2 = 0 := hx
      have h3 : x.1.1 ∈ N.comap (LinearMap.inl k V W) := by
        change (x.1.1, 0) ∈ N; rw [← hx']; exact x.2
      rw [hinl, Submodule.mem_bot] at h3
      exact Subtype.ext (Prod.ext h3 hx')
    · rintro g _ ⟨x, rfl⟩; exact ⟨⟨_, hN g _ x.2⟩, rfl⟩
    · have h3 : w ∈ LinearMap.range q := ⟨⟨_, hvN⟩, rfl⟩
      rw [h, Submodule.mem_bot] at h3; exact hw0 h3
  refine ⟨(LinearEquiv.ofBijective p hp).symm.trans (LinearEquiv.ofBijective q hq), fun g x => ?_⟩
  obtain ⟨x, rfl⟩ := (LinearEquiv.ofBijective p hp).surjective x
  have h3 : ρ g (LinearEquiv.ofBijective p hp x) = LinearEquiv.ofBijective p hp ⟨_, hN g _ x.2⟩ := rfl
  rw [h3, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rfl

end GroupScheme
end AlgebraicGeometry
