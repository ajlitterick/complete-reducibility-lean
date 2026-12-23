/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Isogeny.ConnectedCosets
import ReductiveReps.TensorCover

/-!
# Connected groups permuting subspaces

`map_eq_of_isConnectedClosedPoints`: a closed connected group which permutes a finite set of subspaces of a rational
module stabilises each of them. In particular a connected group which normalises `X` stabilises the isotypic components
of a module for `X`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {R : Type u} [CommRing R] [HopfAlgebra k R]
  {n : Type} [Fintype n] [DecidableEq n]

/-- The matrix coefficient `g ↦ f (g v)` is a regular function. -/
lemma exists_matrixCoeff (σ : GLHopf k n →ₐc[k] R) (f : Module.Dual k (n → k)) (v : n → k) :
    ∃ F : R, ∀ g : WithConv (R →ₐ[k] k), g.ofConv F = f (stdRep σ g v) := by
  refine ⟨∑ i, ∑ j, (f (Pi.single i 1) * v j) • σ (glX k n i j), fun g => ?_⟩
  have h : stdRep σ g v = ∑ i, stdRep σ g v i • (Pi.single i (1 : k) : n → k) := by
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, map_smul, stdRep_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

/-- The stabiliser of a subspace. -/
def stabiliser (σ : GLHopf k n →ₐc[k] R) (M : Submodule k (n → k)) : Subgroup (WithConv (R →ₐ[k] k)) where
  carrier := {g | M.map (stdRep σ g) = M}
  one_mem' := by
    change M.map (stdRep σ 1) = M
    rw [map_one]; exact Submodule.map_id M
  mul_mem' {g h} hg hh := by
    change M.map (stdRep σ (g * h)) = M
    rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp, show M.map (stdRep σ h) = M from hh]
    exact hg
  inv_mem' {g} hg := by
    change M.map (stdRep σ g⁻¹) = M
    conv_lhs => rw [← show M.map (stdRep σ g) = M from hg]
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    exact Submodule.map_id M

/-- The stabiliser of a subspace is closed. -/
lemma isZariskiClosedPoints_stabiliser (σ : GLHopf k n →ₐc[k] R) (M : Submodule k (n → k)) :
    IsZariskiClosedPoints (stabiliser σ M) := by
  intro x hx
  have hle : M.map (stdRep σ x) ≤ M := by
    rintro _ ⟨v, hv, rfl⟩
    by_contra hne
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
    obtain ⟨F, hF⟩ := exists_matrixCoeff σ f v
    refine hf1 ?_
    rw [← hF]
    refine hx F fun g hg => ?_
    have h1 : stdRep σ g v ∈ M := by
      have h2 : M.map (stdRep σ g) = M := hg
      rw [← h2]; exact Submodule.mem_map_of_mem hv
    have h3 := Submodule.mem_map_of_mem (f := f) h1
    rw [hf2] at h3
    rw [hF]; simpa using h3
  exact Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq ((stdComodule σ).toAutHom x) M)

/-- **A closed connected group which permutes a finite set of subspaces stabilises each of them.** -/
theorem map_eq_of_isConnectedClosedPoints (σ : GLHopf k n →ₐc[k] R) {Y : Subgroup (WithConv (R →ₐ[k] k))}
    (hY : IsConnectedClosedPoints Y) {F : Set (Submodule k (n → k))} (hF : F.Finite)
    (hp : ∀ y ∈ Y, ∀ M ∈ F, M.map (stdRep σ y) ∈ F) {y : WithConv (R →ₐ[k] k)} (hy : y ∈ Y)
    {M : Submodule k (n → k)} (hM : M ∈ F) : M.map (stdRep σ y) = M := by
  classical
  have := hF.to_subtype
  let Q : F → WithConv (R →ₐ[k] k) := fun N => if h : ∃ y ∈ Y, M.map (stdRep σ y) = N.1 then h.choose else 1
  refine le_of_finite_cosets hY (isZariskiClosedPoints_stabiliser σ M) (Set.toFinite (Set.range Q)).toFinset
    (fun y hy => ?_) hy
  have h : ∃ y' ∈ Y, M.map (stdRep σ y') = M.map (stdRep σ y) := ⟨y, hy, rfl⟩
  let N : F := ⟨M.map (stdRep σ y), hp y hy M hM⟩
  refine ⟨Q N, by simp, ?_⟩
  have hQ : M.map (stdRep σ (Q N)) = M.map (stdRep σ y) := by
    simp only [Q, N, dite_eq_left h]
    exact h.choose_spec.2
  change M.map (stdRep σ ((Q N)⁻¹ * y)) = M
  rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp, ← hQ, ← Submodule.map_comp, ← Module.End.mul_eq_comp,
    ← map_mul, inv_mul_cancel, map_one]
  exact Submodule.map_id M

end GroupScheme
end AlgebraicGeometry
