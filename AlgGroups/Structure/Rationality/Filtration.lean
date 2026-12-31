/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.FiltrationRestriction
import AlgGroups.Structure.Rationality.FiltrationSplitting
import AlgGroups.Structure.Rationality.Cocharacters

/-! # Filtrations over the ground field -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

open WeightFiltration

variable {D₀ : Type u} [CommRing D₀] [HopfAlgebra F D₀]
  {c : Cocharacter k (Spec[k] (k ⊗[F] A₀))}

/-- The weight projections commute with field extension. -/
theorem wtProj_cocharExt_one_tmul (d₀ : Cocharacter F (Spec[F] A₀)) (i : ℤ) (a : A₀) :
    wtProj (A := (k ⊗[F] A₀)) (cocharExt k d₀) i (1 ⊗ₜ[F] a) = 1 ⊗ₜ[F] wtProj (A := A₀) d₀ i a := by
  let r := Coalgebra.Repr.arbitrary F a
  rw [wtProj, wtProj, rightConv_one_tmul _ r, rightConv_repr _ r, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wtFun_apply, wtFun_apply, cocharAlg_cocharExt_one_tmul, laurentMap_coeff,
    ← TensorProduct.smul_tmul]
  exact congrArg (fun z : k => z ⊗ₜ[F] r.left j)
    (Algebra.algebraMap_eq_smul_one ((cocharAlg F d₀ (r.right j)).coeff i))

theorem RationalCochar.fil (hc : RationalCochar F c) : FilDefinedOver (k := k) (A₀ := A₀) F c := by
  obtain ⟨c₀, rfl⟩ := hc
  intro i x hx
  refine wtFil_induction (p := fun x => x ∈ Submodule.span k
    {y | y ∈ wtFil (A := (k ⊗[F] A₀)) (cocharExt k c₀) i ∧ ∃ a : A₀, y = 1 ⊗ₜ[F] a})
    (zero_mem _) (fun _ _ => add_mem) ?_ hx
  intro j y hj hy
  rw [← show wtProj (A := (k ⊗[F] A₀)) (cocharExt k c₀) j y = y from hy]
  clear hy hx
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul r a =>
    have he : r ⊗ₜ[F] a = r • ((1 : k) ⊗ₜ[F] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul]
    exact Submodule.smul_mem _ r (Submodule.subset_span
      ⟨(isWt_wtProj j _).mem_wtFil hj, _, wtProj_cocharExt_one_tmul c₀ j a⟩)

/-- A surjective coordinate map that sends rational coordinates to
rational coordinates preserves rationality of the filtration. -/
theorem WeightFiltration.FilDefinedOver.restrict
    (f : (k ⊗[F] A₀) →ₐc[k] (k ⊗[F] D₀)) (hf : Function.Surjective f)
    (hr : ∀ a : A₀, ∃ b : D₀, f (1 ⊗ₜ[F] a) = 1 ⊗ₜ[F] b)
    {d : Cocharacter k (Spec[k] (k ⊗[F] D₀))} (h : FilDefinedOver (k := k) (A₀ := A₀) F (cocharPush (A := k ⊗[F] D₀) (B := (k ⊗[F] A₀)) f d)) :
    FilDefinedOver F d := by
  intro i x hx
  rw [← wtFil_map_eq f hf d i] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine Submodule.span_induction (p := fun z _ => f z ∈ Submodule.span k
    {w | w ∈ wtFil d i ∧ ∃ b : D₀, w = 1 ⊗ₜ[F] b}) ?_ (by rw [map_zero]; exact zero_mem _)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun s _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ s hx) (h i y hy)
  rintro z ⟨hz, a, rfl⟩
  exact Submodule.subset_span ⟨wtFil_map_le f d i ⟨_, hz, rfl⟩, hr a⟩

/-- A rational filtration admits a rational splitting obtained from
the given one by conjugation inside its unipotent radical. -/
theorem WeightFiltration.FilDefinedOver.exists_uni_conj [IsAlgClosed k] [Algebra.FiniteType F A₀]
    [_root_.IsReduced (k ⊗[F] A₀)] (h : FilDefinedOver F c) :
    ∃ u ∈ uniSubgroup (A := (k ⊗[F] A₀)) k k c, RationalCochar (A₀ := A₀) F (cocharConj (A := (k ⊗[F] A₀)) u c) := by
  obtain ⟨c₀, he, -⟩ := exists_cocharExt_of_wtFil h
  obtain ⟨u, ⟨hu, he'⟩, -⟩ := wtFil_eq_iff_existsUnique.mp (fun i => (he i).symm)
  exact ⟨u, hu, c₀, he'.symm⟩

end AlgebraicGeometry.GroupScheme
