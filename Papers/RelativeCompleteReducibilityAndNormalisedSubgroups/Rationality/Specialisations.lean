import AlgGroups.Structure.GIT.TupleLimitMorphisms
import AlgGroups.Structure.Rationality.TupleSets
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Rationality.Normaliser

/-! # Rational specialisations in the normaliser

A specialisation by K descends through π. Conversely, every
specialisation by Q of a projected tuple is induced by a
specialisation of the original tuple by K.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.GroundNormaliser

variable {F k A B D : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra F A] [Algebra.FiniteType F A]
  [CommRing B] [HopfAlgebra F B] [Algebra.FiniteType F B]
  [CommRing D] [HopfAlgebra F D] [Algebra.FiniteType F D]
  {K : Ideal (k ⊗[F] A)} [K.IsHopfIdeal k] {j : (k ⊗[F] A) →ₐc[k] (k ⊗[F] D)}
  {π : (k ⊗[F] B) →ₐc[k] (k ⊗[F] D)} {n : ℕ}

local notation:max "Geo" Y:max => (k ⊗[F] Y)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" g:max => kPointsPullHom (k := k) g
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k (Geo A) K
local notation "ιN" => affinePoints (k := k) (A := Geo A) (D := Geo D) j
local notation "πN" => affinePoints (k := k) (A := Geo B) (D := Geo D) π
local notation "Tₖ" => rationalPointsIn (k := k) (A₀ := A) F Kₛ

variable (h : GroundNormaliser F K j π)
include h

omit [Algebra.FiniteType F B] [Algebra.FiniteType F D] in
theorem rational_actor_le : Tₖ ≤ (ιN).range := by
  intro x hx
  obtain ⟨y,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Geo A) (T := k)).surjective x
  have hy : y ∈ V K :=
    (mem_killSubgroup_iff _ _).mpr ((mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff
      k (Geo A) K k y).mp hx.2)
  obtain ⟨z,hz⟩ := h.actor_le hy
  exact ⟨_,(affinePoints_apply j z).trans (congrArg Spec.mapMulEquiv hz)⟩

omit [Algebra.FiniteType F B] [Algebra.FiniteType F D] in
theorem projected_actor_le : Subgroup.map πN (Subgroup.comap ιN Tₖ) ≤ rationalPoints F k B := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Geo D) (T := k)).surjective x
  have hy : ιN (Spec.mapMulEquiv y) ∈ rationalPoints F k A := (mem_comap.mp hx).1
  rw [affinePoints_apply] at hy ⊢
  exact h.quotient.point (h.immersion.point hy)

omit [Algebra.FiniteType F B] [Algebra.FiniteType F D] in
theorem push_specialization {v : Fin n → Points (Spec[k] (Geo D)) (baseSpec k)}
    {c : Cocharacter k (Spec[k] (Geo A))} (hc : RationalIn F Kₛ c)
    {y : Fin n → Points (Spec[k] (Geo A)) (baseSpec k)} (hy : HasTupleLimit c (ιN ∘ v) y) :
    ∃ z : Fin n → Points (Spec[k] (Geo D)) (baseSpec k), ιN ∘ z = y ∧
      ∃ d : Cocharacter k (Spec[k] (Geo B)), RationalIn F (ClosedSubgroupScheme.top (Spec[k] (Geo B))) d ∧
        HasTupleLimit d (πN ∘ v) (πN ∘ z) := by
  have hx := (cochar_mem_iff_eval Kₛ c).mp hc.2
  rw [algPoints_ofHopf K] at hx
  obtain ⟨a,rfl⟩ := h.immersion.lift_cochar (fun t => h.actor_le (hx t))
  have hv : ∀ i, v i ∈ dynamicParabolic k (Geo D) a :=
    fun i => (pull_par_iff j h.immersion.surj (v i)).mp ((hasTupleLimit_iff.mp hy).choose i)
  have hz := hasTupleLimit hv
  exact ⟨_,(push_tuple_limit j hz).unique hy,cocharPush π a,
    ⟨h.quotient.cochar (h.immersion.cochar hc.1),
      by rw [ClosedSubgroupScheme.top_pointsSubgroup]; trivial⟩,push_tuple_limit π hz⟩

variable [Algebra.IsAlgebraic F k] [_root_.IsReduced (k ⊗[F] D)] [_root_.IsReduced (k ⊗[F] B)]
  [_root_.IsReduced ((k ⊗[F] D) ⧸ kerIdeal π)]

theorem lift_specialization {v : Fin n → Points (Spec[k] (Geo D)) (baseSpec k)}
    {d : Cocharacter k (Spec[k] (Geo B))} (hd : RationalIn F (ClosedSubgroupScheme.top (Spec[k] (Geo B))) d)
    {y : Fin n → Points (Spec[k] (Geo B)) (baseSpec k)} (hy : HasTupleLimit d (πN ∘ v) y) :
    ∃ z : Fin n → Points (Spec[k] (Geo D)) (baseSpec k), πN ∘ z = y ∧
      ∃ c : Cocharacter k (Spec[k] (Geo A)), RationalIn F Kₛ c ∧
        HasTupleLimit c (ιN ∘ v) (ιN ∘ z) := by
  obtain ⟨hQ,J,_,m,hs,hX⟩ := h.supplement
  obtain ⟨a,ha,r,hr,he⟩ := hs.rational_lift h.quotient hd.1
  let b := cocharPush m a
  have hb : RationalIn F Kₛ (cocharPush j b) := by
    refine ⟨h.immersion.defined.cochar ha,(cochar_mem_iff_eval Kₛ _).mpr ?_⟩
    rw [algPoints_ofHopf K]
    intro t
    rw [push_eval]
    exact hX (StableSupplement.component_mem (m := m) a t)
  have hp (i : Fin n) : v i ∈ dynamicParabolic k (Geo D) b := by
    have hx : πN (v i) ∈ dynamicParabolic k (Geo B) d := (hasTupleLimit_iff.mp hy).choose i
    obtain ⟨x,hx'⟩ := (Spec.mapMulEquiv (R := k) (S := Geo D) (T := k)).surjective (v i)
    rw [← hx',affinePoints_apply,mem_dynamicParabolic_mapMulEquiv_iff,← he.mem_parSubgroup_iff hr] at hx
    rw [← hx',mem_dynamicParabolic_mapMulEquiv_iff]
    exact hs.par_preimage a hx
  have hz := hasTupleLimit hp
  exact ⟨_,(push_tuple_limit_pow π he hr hz).unique hy,_,hb,push_tuple_limit j hz⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.GroundNormaliser
