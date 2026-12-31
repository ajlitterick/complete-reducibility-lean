/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.FiltrationRationality
import AlgGroups.Structure.Dynamic.CocharacterGalois

/-! # Stability of the convolution under field automorphisms -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

open WeightFiltration

namespace WeightFiltration

variable {c : Cocharacter k (Spec[k] (k ⊗[F] A₀))}

variable (F) in
/-- Stability under automorphisms fixing F, without any separability
hypothesis. This is weaker than descent of the filtration. -/
def StableOver (c : Cocharacter k (Spec[k] (k ⊗[F] A₀))) : Prop :=
  ∀ (γ : k ≃ₐ[F] k) (n : ℤ), ∀ x ∈ wtFil c n, semi γ x ∈ wtFil c n

/-- Any permutation of the individual filtrations induced by γ
preserves their convolution. -/
theorem stableOver_convolution {κ : Type*} [Fintype κ] (ν : κ → Cocharacter k (Spec[k] (k ⊗[F] A₀)))
    (hc : ∀ n, wtFil c n = Submodule.span k
      {x | ∃ m : κ → ℤ, n ≤ ∑ i, m i ∧ ∀ i, x ∈ wtFil (A := (k ⊗[F] A₀)) (ν i) (m i)})
    (h : ∀ γ : k ≃ₐ[F] k, ∃ e : Equiv.Perm κ,
      ∀ i, actFil γ (filSet (ν i)) = filSet (ν (e i))) : StableOver F c := by
  intro γ n x hx
  obtain ⟨e, he⟩ := h γ
  rw [hc] at hx ⊢
  refine Submodule.span_induction (p := fun y _ => semi γ y ∈ Submodule.span k
    {z | ∃ m : κ → ℤ, n ≤ ∑ i, m i ∧ ∀ i, z ∈ wtFil (A := (k ⊗[F] A₀)) (ν i) (m i)}) ?_
    (by rw [map_zero]; exact zero_mem _) (fun _ _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun s _ _ hy => by rw [semi_smul]; exact Submodule.smul_mem _ _ hy) hx
  rintro y ⟨m, hm, hy⟩
  refine Submodule.subset_span ⟨fun i => m (e.symm i), by rwa [Equiv.sum_comp e.symm m], ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  change semi γ y ∈ filSet (ν (e j)) (m (e.symm (e j)))
  rw [e.symm_apply_apply, ← he]
  exact ⟨y, hy j, rfl⟩

/-- The orbit acts on itself, even if the extension has infinite
automorphism group. -/
theorem permutes_orbit (S : Set (ℤ → Set (k ⊗[F] A₀)))
    (hs : S = Set.range fun γ : k ≃ₐ[F] k => actFil γ (filSet c))
    (γ : k ≃ₐ[F] k) :
    ∃ e : Equiv.Perm S, ∀ i, actFil γ i.val = (e i).val := by
  have ha (σ : k ≃ₐ[F] k) (i : S) : actFil σ i.val ∈ S := by
    obtain ⟨τ, ht⟩ := (show i.val ∈ Set.range fun τ : k ≃ₐ[F] k =>
      actFil τ (filSet c) from hs ▸ i.property)
    change actFil τ (filSet c) = i.val at ht
    rw [← ht, actFil_mul, hs]
    exact Set.mem_range_self _
  refine ⟨⟨fun i => ⟨_, ha γ i⟩, fun i => ⟨_, ha γ⁻¹ i⟩, ?_, ?_⟩, fun _ => rfl⟩
  · intro i
    exact Subtype.ext (by
      change actFil γ⁻¹ (actFil γ i.val) = i.val
      rw [actFil_mul, inv_mul_cancel, actFil_one])
  · intro i
    exact Subtype.ext (by
      change actFil γ (actFil γ⁻¹ i.val) = i.val
      rw [actFil_mul, mul_inv_cancel, actFil_one])

end WeightFiltration

end AlgebraicGeometry.GroupScheme
