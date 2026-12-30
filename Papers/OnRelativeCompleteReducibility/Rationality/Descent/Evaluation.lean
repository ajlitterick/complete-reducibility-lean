import Papers.OnRelativeCompleteReducibility.Rationality.Descent.LaurentDescent
import Papers.OnRelativeCompleteReducibility.Rationality.Arithmetic

/-! # Detecting a rational cocharacter from its values

It suffices to test any infinite set of ground-field parameters.
In particular a single parameter of infinite multiplicative order
suffices. No hypothesis on the group beyond affineness is used.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {c : Cocharacter k (Spec[k] (k ⊗[F] A₀))}

theorem RationalCochar.eval (hc : RationalCochar F c) (t : Fˣ) :
    Spec.mapMulEquiv (cocharEval (k := k) c (groundUnit k t)) ∈ rationalPoints F k A₀ := by
  rw [mapMulEquiv_mem_rationalPoints_iff]
  intro a
  obtain ⟨d, rfl⟩ := hc
  refine ⟨laurentEvalT F t (cocharAlg F d a), ?_⟩
  rw [cocharEval_apply, cocharAlg_cocharExt_one_tmul]
  generalize cocharAlg F d a = f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single n x =>
    have h : laurentMap F (Algebra.ofId F k) (AddMonoidAlgebra.single n x) =
        AddMonoidAlgebra.single n (algebraMap F k x) := AddMonoidAlgebra.mapAlgHom_single _ _ _
    rw [h, laurentEvalT_single, laurentEvalT_single, smul_eq_mul, smul_eq_mul, map_mul, map_zpow₀]
    rfl

theorem rationalCochar_iff_eval {s : Set Fˣ} (hs : s.Infinite) :
    RationalCochar F c ↔ ∀ t ∈ s,
      Spec.mapMulEquiv (cocharEval (k := k) c (groundUnit k t)) ∈ rationalPoints F k A₀ := by
  refine ⟨fun h t _ => h.eval t, fun h => WeightFiltration.exists_cocharExt_eq_of_coeff ?_⟩
  intro a n
  let L := Algebra.linearMap F k
  have hv (t : Fˣ) (ht : t ∈ s) :
      laurentEvalT k (groundUnit k t) (cocharAlg k c (1 ⊗ₜ[F] a)) ∈ LinearMap.range L := by
    obtain ⟨r, hr⟩ := (mapMulEquiv_mem_rationalPoints_iff _).mp (h t ht) a
    rw [cocharEval_apply] at hr
    exact ⟨r, hr.symm⟩
  obtain ⟨r, hr⟩ := laurent_coeff_mem_of_eval_mem hs hv n
  exact ⟨r, hr.symm⟩

theorem rationalCochar_iff_eval_one {t : Fˣ} (ht : Function.Injective (fun m : ℤ => t ^ m)) :
    RationalCochar F c ↔
      Spec.mapMulEquiv (cocharEval (k := k) c (groundUnit k t)) ∈ rationalPoints F k A₀ := by
  refine ⟨fun h => h.eval t, fun h => (rationalCochar_iff_eval
    (Set.infinite_range_of_injective ht)).mpr ?_⟩
  rintro _ ⟨m, rfl⟩
  rw [map_zpow, cocharEval_zpow, map_zpow]
  exact Subgroup.zpow_mem _ h m

end AlgebraicGeometry.GroupScheme
