/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.ParabolicIdeal
import AlgGroups.Structure.Rationality.FiltrationOrbit
import AlgGroups.Structure.Dynamic.Units.Centraliser
import CompleteReducibility.Relative.Rationality.Family
import AlgGroups.Structure.Dynamic.FiltrationRationality

/-! # A common Levi for an orbit of filtrations

Represent all twists inside K, fixing P and its chosen Levi.
They then commute without any choice of a maximal torus.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

open WeightFiltration

namespace WeightFiltration

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

theorem filSet_conj_of_mem [_root_.IsReduced (k ⊗[F] A₀)]
    {g : (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))} (hg : g ∈ dynamicParabolic k (k ⊗[F] A₀) c) :
    filSet (A₀ := A₀) (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c) = filSet c := by
  obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := k)).surjective g
  exact filSet_congr (wtFil_cocharConj ((mem_dynamicParabolic_mapMulEquiv_iff k (k ⊗[F] A₀) c u).mp hg))

/-- F-rationality of the *parabolic* suffices to align all conjugates
of its filtration with a fixed Levi. -/
theorem exists_aligned_conjugate (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (a : Cocharacter k K.carrier)
    (hp : IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a)))
    (γ : k ≃ₐ[F] k) :
    ∃ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)),
      (∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) d t) ∈ K.pointsSubgroup (baseSpec k)) ∧
      dynamicParabolic k (k ⊗[F] A₀) d = dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a) ∧
      dynamicLevi k (k ⊗[F] A₀) d = dynamicLevi k (k ⊗[F] A₀) (K.cocharacter k a) ∧
      filSet d = actFil γ (filSet (K.cocharacter k a)) := by
  have := isReduced_of_isReductive hG
  obtain ⟨d, hd⟩ := exists_conjugate γ (K.cocharacter k a)
  obtain ⟨b, rfl⟩ := K.exists_cocharacter_of_eval_mem d
    (mem_conjugate hK (mapMulEquiv_cocharEval_mem K a) hd)
  obtain ⟨I, hi⟩ := hp.parabolic_ideal
  have he : dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k b) =
      dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a) := by
    ext x
    obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := k)).surjective x
    rw [← killsIdeal_parabolic_iff_mem, ← killsIdeal_parabolic_iff_mem,
      dynamicParabolicIdeal_conjugate hd hi]
  obtain ⟨u, hu, hL⟩ := leviConjugacy_of_isReductive hG K b a he
  have hm := dynamicUnipotent_le_dynamicParabolic _ _ _ hu
  refine ⟨_, ?_, (dynamicParabolic_conj_of_mem k (k ⊗[F] A₀) _ hm).trans he, hL,
    (filSet_conj_of_mem hm).trans (filSet_conjugate hd)⟩
  rw [← cocharacter_conj_point]
  exact mapMulEquiv_cocharEval_mem K _

end WeightFiltration

end AlgebraicGeometry.GroupScheme
