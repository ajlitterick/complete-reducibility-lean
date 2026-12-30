import Papers.OnRelativeCompleteReducibility.Rationality.Points
import Papers.OnRelativeCompleteReducibility.Parabolics.Centralizer

/-! # Detecting rationality by evaluation of Laurent polynomials

A Laurent polynomial taking values in a ground-field subspace on an
infinite set of ground-field parameters has all its coefficients in
that subspace. This also applies to inseparable extensions.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]

noncomputable abbrev groundUnit (k : Type u) [Field k] [Algebra F k] : Fˣ →* kˣ :=
  Units.map (algebraMap F k).toMonoidHom

theorem groundUnit_injective : Function.Injective (groundUnit (F := F) k) :=
  Units.map_injective (algebraMap F k).injective

/-- Evaluate a linear functional coefficientwise. -/
noncomputable def mapLaurentLinear (φ : k →ₗ[F] F) : GmHopf k →+ GmHopf F where
  toFun f := AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) f.coeff)
  map_zero' := by
    apply AddMonoidAlgebra.coeff_injective
    simp
  map_add' x y := by
    apply AddMonoidAlgebra.coeff_injective
    simp only [AddMonoidAlgebra.coeff_add,
      Finsupp.mapRange_add (map_add φ)]

theorem eval_mapLaurentLinear (φ : k →ₗ[F] F) (t : Fˣ) (f : GmHopf k) :
    laurentEvalT F t (mapLaurentLinear φ f) = φ (laurentEvalT k (groundUnit k t) f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single n a =>
    have he : mapLaurentLinear φ (AddMonoidAlgebra.single n a) =
        AddMonoidAlgebra.single n (φ a) := by
      apply AddMonoidAlgebra.coeff_injective
      exact Finsupp.mapRange_single (hf := map_zero φ)
    rw [he, laurentEvalT_single, laurentEvalT_single]
    change (t : F) ^ n • φ a = φ (algebraMap F k t ^ n • a)
    rw [← map_zpow₀, smul_eq_mul (α := k), ← Algebra.smul_def, map_smul]

theorem laurent_coeff_mem_of_eval_mem {S : Submodule F k} {s : Set Fˣ} (hs : s.Infinite)
    {f : GmHopf k} (h : ∀ t ∈ s, laurentEvalT k (groundUnit k t) f ∈ S)
    (i : ℤ) : f.coeff i ∈ S := by
  by_contra hn
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hn
  have hz : mapLaurentLinear φ f = 0 := by
    apply laurent_ext_of_infinite_subset hs
    intro t ht
    rw [evalUnitAlgHom_eq_laurentEvalT, map_zero, eval_mapLaurentLinear]
    exact hker (h t ht)
  apply hφ
  have he := congrArg (fun p : GmHopf F => p.coeff i) hz
  rw [AddMonoidAlgebra.coeff_zero] at he
  exact he

end AlgebraicGeometry.GroupScheme
