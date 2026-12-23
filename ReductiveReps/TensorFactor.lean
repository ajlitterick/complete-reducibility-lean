/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Basic

/-!
# Factors of a semisimple tensor product (Serre)

Let `E` and `B` be representations of a group over a field `k`, with `B` finite-dimensional and `dim B ≠ 0` in `k`.
If `E ⊗ B` is semisimple then `E` is semisimple (`IsSemisimpleRepresentation.of_tprod`). This is Theorem 2.4 of
J.-P. Serre, *Semisimplicity and tensor products of group representations: converse theorems*,
J. Algebra 194 (1997), 496–520. No finiteness of `E` is needed.

The proof takes an equivariant projection `T` of `E ⊗ B` onto `E' ⊗ B` and shows that its partial trace over `B`
(`partialTrace`), divided by `dim B`, is an equivariant projection of `E` onto `E'`.
-/

open scoped TensorProduct

namespace Representation

variable {k : Type*} [Field k] {E B : Type*} [AddCommGroup E] [Module k E] [AddCommGroup B] [Module k B]

/-- For `T ∈ End(E ⊗ B)`, a linear form `φ` on `E` and `e ∈ E`, the endomorphism
`b ↦ (φ ⊗ 1)(T (e ⊗ b))` of `B`. -/
noncomputable def sliceEnd (T : E ⊗[k] B →ₗ[k] E ⊗[k] B) (φ : E →ₗ[k] k) (e : E) : B →ₗ[k] B :=
  (TensorProduct.lid k B).toLinearMap ∘ₗ TensorProduct.map φ LinearMap.id ∘ₗ T ∘ₗ TensorProduct.mk k E B e

section PartialTrace

variable [FiniteDimensional k B]

/-- The partial trace over `B` of an endomorphism of `E ⊗ B`. -/
noncomputable def partialTrace (T : E ⊗[k] B →ₗ[k] E ⊗[k] B) : E →ₗ[k] E :=
  ∑ i, (TensorProduct.rid k E).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id ((Module.finBasis k B).coord i) ∘ₗ T ∘ₗ
      (TensorProduct.mk k E B).flip (Module.finBasis k B i)

lemma partialTrace_apply (T : E ⊗[k] B →ₗ[k] E ⊗[k] B) (e : E) :
    partialTrace T e = ∑ i, TensorProduct.rid k E
      (TensorProduct.map LinearMap.id ((Module.finBasis k B).coord i) (T (e ⊗ₜ Module.finBasis k B i))) := by
  simp [partialTrace]

/-- The partial trace is characterised by `φ (tr_B(T) e) = tr (b ↦ (φ ⊗ 1)(T (e ⊗ b)))`. -/
lemma apply_partialTrace (T : E ⊗[k] B →ₗ[k] E ⊗[k] B) (φ : E →ₗ[k] k) (e : E) :
    φ (partialTrace T e) = LinearMap.trace k B (sliceEnd T φ e) := by
  rw [partialTrace_apply, map_sum, LinearMap.trace_eq_matrix_trace k (Module.finBasis k B), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have key : ∀ t : E ⊗[k] B,
      φ (TensorProduct.rid k E (TensorProduct.map LinearMap.id ((Module.finBasis k B).coord i) t)) =
        (Module.finBasis k B).coord i (TensorProduct.lid k B (TensorProduct.map φ LinearMap.id t)) := by
    intro t
    induction t with
    | tmul x y => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  simpa [sliceEnd] using key _

end PartialTrace

variable {G : Type*} [Group G] {ρ : Representation k G E} {σ : Representation k G B}

/-- **Serre's theorem.** If `E ⊗ B` is semisimple and `dim B ≠ 0` in `k`, then `E` is semisimple. -/
theorem IsSemisimpleRepresentation.of_tprod [FiniteDimensional k B]
    (h : (ρ.tprod σ).IsSemisimpleRepresentation) (hB : (Module.finrank k B : k) ≠ 0) :
    ρ.IsSemisimpleRepresentation := by
  refine isSemisimpleRepresentation_of_exists_projection fun E' hE' => ?_
  -- the image `E' ⊗ B` in `E ⊗ B`
  let F : Submodule k (E ⊗[k] B) := LinearMap.range (TensorProduct.map E'.subtype (LinearMap.id (M := B)))
  have hFmem : ∀ x ∈ E', ∀ b : B, x ⊗ₜ[k] b ∈ F := fun x hx b => ⟨(⟨x, hx⟩ : E') ⊗ₜ b, by simp⟩
  have hF : ∀ g, ∀ t ∈ F, (ρ.tprod σ) g t ∈ F := by
    rintro g _ ⟨t, rfl⟩
    induction t with
    | tmul x b => simpa using hFmem _ (hE' g x x.2) (σ g b)
    | add x y hx hy => simpa only [map_add] using F.add_mem hx hy
  obtain ⟨T, h1, h2, h3⟩ := h.exists_projection F hF
  -- the partial trace maps into `E'`
  have hF' : ∀ t ∈ F, ∀ β : B →ₗ[k] k,
      TensorProduct.rid k E (TensorProduct.map LinearMap.id β t) ∈ E' := by
    rintro _ ⟨t, rfl⟩ β
    induction t with
    | tmul x b => simpa using E'.smul_mem _ x.2
    | add x y hx hy => simpa only [map_add] using E'.add_mem hx hy
  -- it is multiplication by `dim B` on `E'`
  have hE'T : ∀ e ∈ E', partialTrace T e = (Module.finrank k B : k) • e := by
    intro e he
    rw [partialTrace_apply]
    simp only [h2 _ (hFmem e he _), TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply]
    simp [Nat.cast_smul_eq_nsmul]
  -- it is equivariant
  have hequi : ∀ g e, partialTrace T (ρ g e) = ρ g (partialTrace T e) := by
    intro g e
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
    intro φ
    rw [map_sub, sub_eq_zero]
    change _ = (φ ∘ₗ ρ g) _
    rw [apply_partialTrace, apply_partialTrace]
    have hslice : sliceEnd T φ (ρ g e) = (σ g * sliceEnd T (φ ∘ₗ ρ g) e) * σ g⁻¹ := by
      ext b
      have hb : ρ g e ⊗ₜ[k] b = (ρ.tprod σ) g (e ⊗ₜ σ g⁻¹ b) := by
        simp [← mul_apply_eq_comp, ← map_mul]
      have key : ∀ t : E ⊗[k] B, TensorProduct.lid k B (TensorProduct.map φ LinearMap.id ((ρ.tprod σ) g t)) =
          σ g (TensorProduct.lid k B (TensorProduct.map (φ ∘ₗ ρ g) LinearMap.id t)) := by
        intro t
        induction t with
        | tmul x y => simp
        | add x y hx hy => simp only [map_add, hx, hy]
      change TensorProduct.lid k B (TensorProduct.map φ LinearMap.id (T (ρ g e ⊗ₜ b))) =
        σ g (TensorProduct.lid k B (TensorProduct.map (φ ∘ₗ ρ g) LinearMap.id (T (e ⊗ₜ σ g⁻¹ b))))
      rw [hb, h3, key]
    rw [hslice, LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  refine ⟨(Module.finrank k B : k)⁻¹ • partialTrace T, fun v => ?_, fun v hv => ?_, fun g v => ?_⟩
  · rw [LinearMap.smul_apply, partialTrace_apply]
    exact E'.smul_mem _ (E'.sum_mem fun i _ => hF' _ (h1 _) _)
  · rw [LinearMap.smul_apply, hE'T v hv, smul_smul, inv_mul_cancel₀ hB, one_smul]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hequi, map_smul]

end Representation
