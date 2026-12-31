/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Relative.Parabolics.Family
import CompleteReducibility.DisconnectedKempf
import AlgGroups.Structure.Dynamic.ReductiveIntersection
import AlgGroups.Structure.Dynamic.LimitPoints

/-! # Representatives in a second relative parabolic -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Put a representative of the first parabolic inside the second.
Only the first conjugating element needs to be retained. -/
theorem exists_cocharConj_mem_parSubgroup (hred : IsReductive k (Spec[k] A))
    (c d : Cocharacter k (Spec[k] A)) :
    ∃ p ∈ parSubgroup k k c,
      ∀ t : kˣ, cocharEval (k := k) (cocharConj p c) t ∈ parSubgroup k k d := by
  have := finiteType_of_isReductive hred
  obtain ⟨p, hp, q, hq, hcomm⟩ := exists_commute_cocharConj hred c d
  refine ⟨p, hp, fun t => ?_⟩
  rw [← WeightFiltration.parSubgroup_cocharConj_of_mem hq]
  exact leviSubgroup_le_parSubgroup _ _
    ((mem_leviSubgroup_iff_commute _ _).mpr fun s => (hcomm t s).symm)

omit [IsAlgClosed k] in
/-- Inclusion in a parabolic can be checked after restricting the cocharacter
to a closed subgroup and pulling back points. -/
theorem mem_parSubgroup_cocharRestrict_iff (I : Ideal A) [I.IsHopfIdeal k]
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
    (g : WithConv ((A ⧸ I) →ₐ[k] k)) :
    g ∈ parSubgroup k k (cocharRestrict I c hc) ↔
      kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I) g ∈ parSubgroup k k c := by
  rw [← killsIdeal_parabolic_iff, ← map_mk_dynamicParabolicIdeal, killsIdeal_map_mk_iff,
    killsIdeal_parabolic_iff]

/-- For P and Q in P_K, one may represent P by a cocharacter of K
whose image lies in Q. The ambient group need only be of finite type. -/
theorem IsRelativeRParabolic.exists_cocharacter_mem [Algebra.FiniteType k A]
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q)
    (hK : K.IsReductive k) :
    ∃ c : Cocharacter k K.carrier, P = dynamicParabolic k A (K.cocharacter k c) ∧
      ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) (K.cocharacter k c) t) ∈ Q := by
  obtain ⟨c, rfl⟩ := hP
  obtain ⟨d, rfl⟩ := hQ
  obtain ⟨I, hI, h₁, h₂⟩ := ClosedSubgroupScheme.exists_ofHopfIdeal_equiv K
  have hc := cocharFactorsThrough_of_le K I h₁ c
  have hd := cocharFactorsThrough_of_le K I h₁ d
  obtain ⟨p, hp, hpq⟩ := exists_cocharConj_mem_parSubgroup
    (isReductive_quotient_of_le_of_le K hK I h₁ h₂)
    (cocharRestrict I _ hc) (cocharRestrict I _ hd)
  let f := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
  have hpK : Spec.mapMulEquiv (f p) ∈ K.pointsSubgroup (baseSpec k) :=
    ClosedSubgroupScheme.pointsSubgroup_mono h₂ _
      ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mpr (killsIdeal_kPointsPullHom_mk I p))
  obtain ⟨x, hx⟩ := hpK
  have hx' : x ≫ K.incl = Spec.mapMulEquiv (f p) := hx
  refine ⟨Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ x) c, ?_, ?_⟩
  · rw [cocharacter_conj_point, hx']
    exact (dynamicParabolic_conj_of_mem k A _
      ((mem_dynamicParabolic_mapMulEquiv_iff k A _ _).mpr
        ((mem_parSubgroup_cocharRestrict_iff I _ hc p).mp hp))).symm
  · intro t
    rw [cocharacter_conj_point, hx', mem_dynamicParabolic_mapMulEquiv_iff]
    change cocharEval (k := k) (cocharConj (f p) (K.cocharacter k c)) t ∈ _
    have h := (mem_parSubgroup_cocharRestrict_iff I _ hd _).mp (hpq t)
    rw [cocharEval_cocharConj, map_mul, map_mul, map_inv,
      kPointsPullHom_cocharEval_cocharRestrict] at h
    rw [cocharEval_cocharConj]
    exact h

end AlgebraicGeometry.GroupScheme
