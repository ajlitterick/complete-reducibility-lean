/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Weights.Equivariant
import ReductiveReps.Weights.Symplectic

/-!
# Dual modules, submodules and quotients: weights and semisimplicity

* `wt_dual`: the weights of the dual module are the negatives of the weights of the module.
* `noSub_dual`: the dual of a simple module is simple.
* `exists_form_of_equiv`: an isomorphism of a module with its dual gives an invariant form.
* `isSemisimple_of_surjective`: a quotient of a semisimple representation is semisimple.
* `subquot_tprod_isSemisimple`: if `V ⊗ B` is semisimple, so is `(Y / X) ⊗ B` for submodules `X ≤ Y` of `V`.
* `compl_of_inf_sup`: a splitting criterion for an extension in a chain of submodules.
* `forall_wt_mem`: a set of weights which is closed under adding multiples of roots contains all weights of a simple module.
-/

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct LatticeIntervals

namespace AlgebraicGeometry
namespace GroupScheme

section Semisimple

variable {k G V W B : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B]
  {ρ : Representation k G V} {τ : Representation k G W} {σ : Representation k G B}

/-- The action on a submodule. -/
noncomputable abbrev subRepOf (X : Subrepresentation ρ) : Representation k G X.toSubmodule :=
  ρ.subrepresentation X.toSubmodule fun g _ hw => X.apply_mem_toSubmodule g hw

/-- A quotient of a semisimple representation is semisimple. -/
theorem isSemisimple_of_surjective (h : ρ.IsSemisimpleRepresentation) (φ : V →ₗ[k] W) (hφ : Function.Surjective φ) (hc : ∀ g v, φ (ρ g v) = τ g (φ v)) :
    τ.IsSemisimpleRepresentation := by
  let K : Subrepresentation ρ := ⟨LinearMap.ker φ, fun g v hv => by rw [LinearMap.mem_ker, hc, LinearMap.mem_ker.1 hv, map_zero]⟩
  obtain ⟨N, hN⟩ := h.exists_isCompl K
  have hN' : (subRepOf N).IsSemisimpleRepresentation := h.of_injective N.toSubmodule.subtype N.toSubmodule.injective_subtype fun _ _ => rfl
  let ψ : N.toSubmodule →ₗ[k] W := φ ∘ₗ N.toSubmodule.subtype
  have hψ : Function.Bijective ψ := by
    refine ⟨(injective_iff_map_eq_zero ψ).2 fun x hx => ?_, fun p => ?_⟩
    · have h3 : (x : V) ∈ K ⊓ N := ⟨LinearMap.mem_ker.2 hx, x.2⟩
      rw [hN.inf_eq_bot] at h3
      exact Subtype.ext ((Submodule.mem_bot k).1 h3)
    · obtain ⟨v, rfl⟩ := hφ p
      have h3 : v ∈ K ⊔ N := by rw [hN.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h3
      exact ⟨⟨b, hb⟩, by rw [map_add, LinearMap.mem_ker.1 ha, zero_add]; rfl⟩
  let e := LinearEquiv.ofBijective ψ hψ
  refine hN'.of_injective e.symm.toLinearMap e.symm.injective fun g w => ?_
  obtain ⟨x, rfl⟩ := e.surjective w
  have h1 : τ g (e x) = e (subRepOf N g x) := (hc g x).symm
  rw [h1]
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- If `V ⊗ B` is semisimple, then so is `(Y / X) ⊗ B`. -/
theorem subquot_tprod_isSemisimple (h : (ρ.tprod σ).IsSemisimpleRepresentation) (X Y : Subrepresentation ρ) : ((subquotRep X Y).tprod σ).IsSemisimpleRepresentation := by
  have h1 : ((subRepOf Y).tprod σ).IsSemisimpleRepresentation := h.of_injective (Y.toSubmodule.subtype.rTensor B)
    (Module.Flat.rTensor_preserves_injective_linearMap _ Y.toSubmodule.injective_subtype) fun g v => by
      induction v using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add a b ha hb => simp only [map_add, ha, hb]
  refine isSemisimple_of_surjective h1 ((Submodule.mkQ (X.toSubmodule.comap Y.toSubmodule.subtype)).rTensor B)
    (LinearMap.rTensor_surjective _ (Submodule.mkQ_surjective _)) fun g v => ?_
  induction v using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

variable [FiniteDimensional k V] in
/-- A complement of `Y / X` in `Z / X` splits the extension. -/
theorem compl_of_inf_sup {X Y Z P : Subrepresentation ρ} (hXY : X ⋖ Y) (hYZ : Y ⋖ Z) (h1 : Y ⊓ P = X) (h2 : Y ⊔ P = Z) : Compl X Z := by
  have h6 : X ⋖ P := by
    rw [← h1]; refine inf_covBy_of_covBy_sup_left ?_; rw [h2]; exact hYZ
  rw [← h2]
  exact (compl_of_covBy hXY).sup hXY.le h6.le (compl_of_covBy h6)

end Semisimple

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

section Dual

include hT in
/-- The weights of the dual module. -/
theorem wt_dual (hρ : IsRational ρ) {μ : CharLattice k I} (hμ : wt I ρ.dual μ ≠ ⊥) : wt I ρ (-μ) ≠ ⊥ := by
  obtain ⟨φ, hφ, hφ0⟩ := (wt I ρ.dual μ).ne_bot_iff.1 hμ
  obtain ⟨ν, v, hv, hv0⟩ : ∃ ν, ∃ v ∈ wt I ρ ν, φ v ≠ 0 := by
    by_contra! h0
    refine hφ0 (LinearMap.ext fun v => ?_)
    have h7 : v ∈ ⨆ ν, wt I ρ ν := by rw [iSup_wt_eq_top hT.isTorus hρ]; trivial
    induction h7 using Submodule.iSup_induction' with
    | mem β w hw => exact h0 β w hw
    | zero => rw [map_zero, map_zero]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  have h1 : μ + ν = 0 := by
    refine torusVal_injective hT.isTorus (MonoidHom.ext fun t => ?_)
    have h2 := LinearMap.congr_fun (hφ t.1 (kills_torusPts t)) (ρ t.1 v)
    have h3 : ρ.dual t.1 φ (ρ t.1 v) = φ v := by
      change φ (ρ t.1⁻¹ (ρ t.1 v)) = φ v
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [h3, hv t.1 (kills_torusPts t), map_smul, LinearMap.smul_apply, ← torusVal_apply, ← torusVal_apply, smul_smul, smul_eq_mul, mul_comm (torusVal ν t),
      ← torusVal_add] at h2
    have h4 : torusVal (0 : CharLattice k I) t = 1 := by rw [torusVal_apply, ofAdd_zero, map_one]
    rw [h4]
    exact mul_right_cancel₀ hv0 (h2.symm.trans (one_mul _).symm)
  rw [neg_eq_of_add_eq_zero_right h1]
  exact (Submodule.ne_bot_iff _).2 ⟨v, hv, fun h => hv0 (by rw [h, map_zero])⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
theorem noSub_dual (h : NoSub ρ) : NoSub ρ.dual := fun N hN => by
  rcases h N.dualCoannihilator (fun g w hw => (Submodule.mem_dualCoannihilator _).2 fun φ hφ => by
    have h1 := (Submodule.mem_dualCoannihilator _).1 hw _ (hN g⁻¹ φ hφ)
    change φ (ρ g⁻¹⁻¹ w) = 0 at h1
    rwa [inv_inv] at h1) with h1 | h1
  · right; rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := N), h1, Submodule.dualAnnihilator_bot]
  · left; rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := N), h1, Submodule.dualAnnihilator_top]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] in
/-- An isomorphism with the dual module gives a form. -/
theorem exists_form_of_equiv (e : V ≃ₗ[k] Module.Dual k V) (he : ∀ g v, e (ρ g v) = ρ.dual g (e v)) :
    ∃ g : LinearMap.BilinForm k V, (∀ x v w, g (ρ x v) (ρ x w) = g v w) ∧ g.Nondegenerate := by
  refine ⟨e.toLinearMap, fun x v w => ?_, fun v hv => ?_, fun w hw => ?_⟩
  · change e (ρ x v) (ρ x w) = e v w
    rw [he]
    change e v (ρ x⁻¹ (ρ x w)) = e v w
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  · exact e.injective ((LinearMap.ext hv : e v = 0).trans (map_zero e).symm)
  · refine (Module.forall_dual_apply_eq_zero_iff k w).1 fun φ => ?_
    obtain ⟨v, rfl⟩ := e.surjective φ
    exact hw v

end Dual

section Simple

variable (hρ : IsRational ρ) (hs : ∀ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) → N = ⊥ ∨ N = ⊤)
include hred hT hρ hs

omit hs in
/-- A set `S` of weights gives a submodule if it contains all `μ + n β` with `μ ∈ S` and `β` a root for which `μ + j β` is a weight whenever `C(n, j)` is
not zero in `k`. -/
theorem stable_of_chain (S : Set (CharLattice k I)) (hS : ∀ μ ∈ S, ∀ β ∈ rootSet I hT.isTorus, ∀ n : ℕ, (∀ j, j ≤ n → (n.choose j : k) ≠ 0 → wt I ρ (μ + j • β) ≠ ⊥) →
    μ + n • β ∈ S) (g : WithConv (A →ₐ[k] k)) : ∀ u ∈ ⨆ μ ∈ S, wt I ρ μ, ρ g u ∈ ⨆ μ ∈ S, wt I ρ μ := by
  have key : ∀ g : WithConv (A →ₐ[k] k), (∀ μ ∈ S, ∀ u ∈ wt I ρ μ, ρ g u ∈ ⨆ μ ∈ S, wt I ρ μ) →
      ∀ u ∈ ⨆ μ ∈ S, wt I ρ μ, ρ g u ∈ ⨆ μ ∈ S, wt I ρ μ := fun g h => by
    have : ⨆ μ ∈ S, wt I ρ μ ≤ (⨆ μ ∈ S, wt I ρ μ).comap (ρ g) := iSup₂_le fun μ hμ u hu => h μ hμ u hu
    exact this
  refine stable_of_torus_of_root hred hT (fun t ht => key t fun μ hμ u hu => ?_) (fun β hβ a => key _ fun μ hμ u hu => ?_) g
  · rw [hu t ((mem_killSubgroup_iff I t).1 ht)]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hu))
  · obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hβ
    rw [hX.rep_apply]
    refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
    by_cases h0 : X n u = 0
    · rw [h0]; exact zero_mem _
    · refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (hS μ hμ β hβ n fun j hj hnj hbot => ?_) (hX.mem_wt hu n))
      have h1 := hX.mem_wt hu j
      rw [hbot, Submodule.mem_bot] at h1
      have h2 := hX.mul (n - j) j u
      rw [h1, map_zero, Nat.sub_add_cancel hj, Nat.choose_symm hj] at h2
      exact h0 ((smul_eq_zero.1 h2.symm).resolve_left hnj)

/-- A set of weights which is closed under adding multiples of roots contains all weights of a simple module. -/
theorem forall_wt_mem (S : Set (CharLattice k I)) (hS : ∀ μ ∈ S, wt I ρ μ ≠ ⊥ → ∀ β ∈ rootSet I hT.isTorus, ∀ n : ℕ,
    (∀ j, j ≤ n → (n.choose j : k) ≠ 0 → wt I ρ (μ + j • β) ≠ ⊥) → μ + n • β ∈ S)
    {μ : CharLattice k I} (hμ : μ ∈ S) (hμ0 : wt I ρ μ ≠ ⊥) {ν : CharLattice k I} (hν : wt I ρ ν ≠ ⊥) : ν ∈ S := by
  let S' : Set (CharLattice k I) := {μ | μ ∈ S ∧ wt I ρ μ ≠ ⊥}
  have h1 := stable_of_chain hred hT hρ S' fun μ hμ β hβ n h => ⟨hS μ hμ.1 hμ.2 β hβ n h, h n le_rfl (by rw [Nat.choose_self, Nat.cast_one]; exact one_ne_zero)⟩
  have h2 : ⨆ μ ∈ S', wt I ρ μ = ⊤ := (hs _ h1).resolve_left fun h0 => hμ0 (le_bot_iff.1 (h0 ▸ le_iSup₂_of_le (f := fun μ (_ : μ ∈ S') => wt I ρ μ) μ ⟨hμ, hμ0⟩ le_rfl))
  by_contra hνS
  have h3 := (iSupIndep_wt hT.isTorus (ρ := ρ)).disjoint_biSup_biSup (s := S') (t := {ν}) (Set.disjoint_left.2 fun x hx hx' => by
    rw [Set.mem_singleton_iff] at hx'; subst hx'; exact hνS hx.1)
  rw [h2, top_disjoint] at h3
  exact hν (le_bot_iff.1 (h3 ▸ le_iSup₂_of_le (f := fun μ (_ : μ ∈ ({ν} : Set (CharLattice k I))) => wt I ρ μ) ν rfl le_rfl))

end Simple

end GroupScheme
end AlgebraicGeometry
