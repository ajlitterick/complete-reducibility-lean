/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.StableConvolution
import AlgGroups.Structure.Rationality.SubgroupFiltration
import AlgGroups.Structure.Dynamic.WholeGroup

/-! # Automorphism-stable splittings in a rational subgroup

A cocharacter of H whose parabolic contains H defines the whole
parabolic in H. Thus we can check the derivation condition over H even
if we have no field of definition for the ambient parabolic.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

open WeightFiltration

variable {c : Cocharacter k (Spec[k] (k ⊗[F] A₀))} {H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem semi_scalarQuotient (I : Ideal A₀) [I.IsHopfIdeal F] (γ : k ≃ₐ[F] k) (x : (k ⊗[F] A₀)) :
    semi γ (scalarQuotient F k I x) = scalarQuotient F k I (semi γ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul s a => rw [scalarQuotient_tmul, semi_tmul, semi_tmul, scalarQuotient_tmul]

theorem WeightFiltration.StableOver.restrict (I : Ideal A₀) [I.IsHopfIdeal F]
    {d : Cocharacter k (Spec[k] (k ⊗[F] (A₀ ⧸ I)))}
    (h : StableOver (k := k) (A₀ := A₀) F (cocharPush (scalarQuotient F k I) d)) :
    StableOver F d := by
  intro γ n x hx
  rw [← wtFil_map_eq _ (scalarQuotient_surjective F k I) d n] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨semi γ y, h γ n y hy, (semi_scalarQuotient I γ y).symm⟩

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

/-- Stability suffices for a rational splitting if the parabolic is
the full group. In particular, the group need not be connected. -/
theorem WeightFiltration.StableOver.fil_of_top [_root_.IsReduced (k ⊗[F] A₀)]
    (h : StableOver F c) (ht : dynamicParabolic k (k ⊗[F] A₀) c = ⊤) : FilDefinedOver F c := by
  obtain ⟨_, _, _, hb, hba, hgen⟩ := exists_generating_matrix F (k := k) (A₀ := A₀)
  apply filDefinedOver_of_stable hb hba hgen (I₀ := ⊥) _ h
  rw [Ideal.map_bot]
  exact (dynamicParabolic_eq_top_iff_ideal_eq_bot c).mp ht

theorem WeightFiltration.StableOver.descend_in_ideal (I : Ideal A₀) [I.IsHopfIdeal F]
    [_root_.IsReduced ((k ⊗[F] A₀) ⧸ extendIdeal F k I)]
    (hF : StableOver F c) (hI : CocharFactorsThrough (extendIdeal F k I) c)
    (hp : ∀ g : WithConv ((k ⊗[F] A₀) →ₐ[k] k), KillsIdeal k (k ⊗[F] A₀) (extendIdeal F k I) g →
      Spec.mapMulEquiv g ∈ dynamicParabolic k (k ⊗[F] A₀) c) :
    ∃ g : WithConv ((k ⊗[F] A₀) →ₐ[k] k), KillsIdeal k (k ⊗[F] A₀) (extendIdeal F k I) g ∧
      g ∈ uniSubgroup (A := (k ⊗[F] A₀)) k k c ∧
      RationalCochar (A₀ := A₀) F (cocharConj (A := (k ⊗[F] A₀)) g c) := by
  let f := scalarQuotient F k I
  have hf : Function.Surjective f := scalarQuotient_surjective F k I
  obtain ⟨d, rfl⟩ := exists_cocharPush_of_ker f hf (scalarQuotient_ker F k I) hI
  have := isReduced_tensorQuotient F k I
  have := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F I) Ideal.Quotient.mk_surjective
  have hg (u : WithConv ((k ⊗[F] (A₀ ⧸ I)) →ₐ[k] k)) :
      KillsIdeal k (k ⊗[F] A₀) (extendIdeal F k I) (kPointsPullHom (k := k) f u) := by
    intro x hx
    rw [← scalarQuotient_ker] at hx
    change f x = 0 at hx
    change u.ofConv (f x) = 0
    rw [hx, map_zero]
  have ht : dynamicParabolic k (k ⊗[F] (A₀ ⧸ I)) d = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨u, rfl⟩ :=
      (Spec.mapMulEquiv (R := k) (S := k ⊗[F] (A₀ ⧸ I)) (T := k)).surjective x
    rw [mem_dynamicParabolic_mapMulEquiv_iff, ← kPointsPullHom_mem_parSubgroup_cocharPush_iff f hf]
    exact (mem_dynamicParabolic_mapMulEquiv_iff _ _ _ _).mp (hp _ (hg u))
  have hd := (hF.restrict I).fil_of_top ht
  obtain ⟨u, hu, d₀, hd₀⟩ := hd.exists_uni_conj
  refine ⟨_, hg u, kPointsPullHom_mem_uniSubgroup_cocharPush f d hu, ?_⟩
  rw [← cocharPush_cocharConj, ← hd₀]
  exact ⟨_, (cocharExt_push_scalarQuotient I d₀).symm⟩

/-- Descent by a conjugator in H ∩ U(c), using only automorphism
stability and the two incidence conditions. -/
theorem IsDefinedOver.descend_stable (hH : IsDefinedOver F H)
    (hF : StableOver F c)
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ H)
    (hp : H ≤ dynamicParabolic k (k ⊗[F] A₀) c) :
    ∃ g ∈ H, g ∈ dynamicUnipotent k (k ⊗[F] A₀) c ∧
      RationalCochar F (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c) := by
  obtain ⟨I, hI, he⟩ := hH.exists_hopfIdeal
  have : _root_.IsReduced ((k ⊗[F] A₀) ⧸ extendIdeal F k I) := by
    rw [← he]
    infer_instance
  have hc' : CocharFactorsThrough (extendIdeal F k I) c := by
    rw [← he, cocharFactorsThrough_iff_forall_cocharEval]
    exact fun t x hx => hx _ (hc t)
  obtain ⟨u, hu, hu', hr⟩ := hF.descend_in_ideal I hc' fun g hg => by
    rw [← he] at hg
    exact hp (hH.1 g hg)
  refine ⟨Spec.mapMulEquiv u, ?_, (mem_dynamicUnipotent_mapMulEquiv_iff k (k ⊗[F] A₀) c _).mpr hu', hr⟩
  rw [← he] at hu
  exact hH.1 u hu

end AlgebraicGeometry.GroupScheme
