/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.SumFiltrations
import AlgGroups.Structure.Rationality.StableConvolution
import CompleteReducibility.Relative.Rationality.Descent.FiltrationAlignment
import AlgGroups.Structure.Dynamic.ParabolicSums
import AlgGroups.Structure.Dynamic.UnipotentOrder

/-! # Averaging a relative cocharacter

In a disconnected ambient group the sum need only define a larger
parabolic. Equality of the unipotent factors will be enough for
relative complete reducibility.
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

/-- The orbit of the filtration is finite, even when the orbit of
the splitting cocharacter is infinite. -/
theorem finite_filtration_orbit [_root_.IsReduced (k ⊗[F] A₀)]
    (hp : IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) c)) :
    (Set.range fun γ : k ≃ₐ[F] k => actFil γ (filSet c)).Finite := by
  obtain ⟨_, _, _, hb, hba, hgen⟩ := exists_generating_matrix F (k := k) (A₀ := A₀)
  obtain ⟨_, he⟩ := hp.parabolic_ideal
  exact finite_orbit hb hba hgen he

theorem exists_stable_relative (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (a : Cocharacter k K.carrier)
    (hp : IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a))) :
    ∃ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), StableOver F d ∧
      (∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) d t) ∈
        K.pointsSubgroup (baseSpec k) ⊓ dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a)) ∧
      dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a) ≤ dynamicParabolic k (k ⊗[F] A₀) d ∧
      dynamicUnipotent k (k ⊗[F] A₀) (K.cocharacter k a) = dynamicUnipotent k (k ⊗[F] A₀) d := by
  classical
  have := isReduced_of_isReductive hG
  let P := dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a)
  let U := dynamicUnipotent k (k ⊗[F] A₀) (K.cocharacter k a)
  let J := K.pointsSubgroup (baseSpec k) ⊓ P
  let S := Set.range fun γ : k ≃ₐ[F] k => actFil γ (filSet (K.cocharacter k a))
  have : Fintype S := (finite_filtration_orbit hp).fintype
  have : Nonempty S := ⟨⟨_, 1, rfl⟩⟩
  have hν : ∀ i : S, ∃ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)),
      (∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) d t) ∈ K.pointsSubgroup (baseSpec k)) ∧
      dynamicParabolic k (k ⊗[F] A₀) d = P ∧ dynamicLevi k (k ⊗[F] A₀) d = dynamicLevi k (k ⊗[F] A₀) (K.cocharacter k a) ∧
      filSet d = i.val := by
    rintro ⟨_, γ, rfl⟩
    exact exists_aligned_conjugate hG hK a hp γ
  choose ν hj hP hL hS using hν
  have hc : CommuteFamily (k := k) (A := (k ⊗[F] A₀)) ν := by
    intro i j s t
    have he := cocharFactorsThrough_dynamicLevi_of_le
      ((hL j).trans (hL i).symm).le (cocharFactorsThrough_dynamicLeviIdeal _)
    exact (killsIdeal_dynamicLeviIdeal_iff_commute _ _).mp
      ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp he t) s
  have hJ (i : S) (t : kˣ) : Spec.mapMulEquiv (cocharEval (k := k) (ν i) t) ∈ J :=
    ⟨hj i t, (hP i).le ((killsIdeal_parabolic_iff_mem _ _).mp
      ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
        (cocharFactorsThrough_dynamicParabolicIdeal _) t))⟩
  obtain ⟨d, hd, he, hu, hm⟩ := hc.exists_sum J P U hJ (fun i => (hP i).ge)
    (fun i => dynamicUnipotent_antitone hG (hP i).le)
  refine ⟨d, stableOver_convolution ν hm ?_, hd, he, le_antisymm hu (dynamicUnipotent_antitone hG he)⟩
  intro γ
  obtain ⟨e, he⟩ := permutes_orbit (c := K.cocharacter k a) S rfl γ
  exact ⟨e, fun i => by rw [hS, hS, he]⟩

end WeightFiltration

end AlgebraicGeometry.GroupScheme
