import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.TorusIntersections

/-!
# Relative complete reducibility of intersections

For an intersection of two allowed parabolics of a reductive G,
relative complete reducibility is equivalent to being an ambient
Levi realised from K. For arbitrary intersections one must also
control the centraliser. The proofs use only points.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q H : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {D : Set (Subgroup (Points (Spec[k] A) (baseSpec k)))}

/-- A representative of P with image in Q gives one of the two
inclusions needed for control of the centraliser. -/
theorem IsRParabolic.centralizer_inf_le_left (hG : IsReductive k (Spec[k] A))
    (hP : IsRParabolic k A P) (hQ : IsRParabolic k A Q) :
    Subgroup.centralizer (↑(P ⊓ Q) : Set _) ≤ P := by
  have := finiteType_of_isReductive hG
  obtain ⟨c, rfl, hc⟩ := (isRelativeRParabolic_top_iff.mpr hP).exists_cocharacter_mem
    (isRelativeRParabolic_top_iff.mpr hQ) hG
  let d := (ClosedSubgroupScheme.top (Spec[k] A)).cocharacter k c
  refine le_trans ?_ (dynamicLevi_le_dynamicParabolic k A d)
  rw [dynamicLevi_eq_centralizer]
  intro x hx
  refine Subgroup.mem_centralizer_iff.mpr (Set.forall_mem_range.mpr fun t =>
    Subgroup.mem_centralizer_iff.mp hx _ ⟨?_, hc t⟩)
  exact (killsIdeal_parabolic_iff_mem d _).mp
    ((cocharFactorsThrough_iff_forall_cocharEval _ d).mp
      (cocharFactorsThrough_dynamicParabolicIdeal d) t)

/-- The centraliser of the intersection of any two R-parabolics
of a reductive group is contained in the intersection. -/
theorem IsRParabolic.centralizer_inf_le (hG : IsReductive k (Spec[k] A))
    (hP : IsRParabolic k A P) (hQ : IsRParabolic k A Q) :
    Subgroup.centralizer (↑(P ⊓ Q) : Set _) ≤ P ⊓ Q := by
  refine le_inf (hP.centralizer_inf_le_left hG hQ) ?_
  rw [inf_comm]
  exact hQ.centralizer_inf_le_left hG hP

/-- Simultaneously put H in an allowed Levi inside every member of D.
Only the centraliser of H in K must be contained in H. This makes
all cocharacters centralising H commute with one another. -/
theorem IsRelativelyGCompletelyReducible.exists_levi_le_sInf [Algebra.FiniteType k A]
    (h : IsRelativelyGCompletelyReducible k A K H)
    (hz : K.pointsSubgroup (baseSpec k) ⊓ Subgroup.centralizer (H : Set _) ≤ H)
    (hD : ∀ P ∈ D, IsRelativeRParabolic k A K P) (hle : H ≤ sInf D) :
    ∃ c : Cocharacter k K.carrier,
      H ≤ dynamicLevi k A (K.cocharacter k c) ∧ dynamicLevi k A (K.cocharacter k c) ≤ sInf D := by
  have := Algebra.FiniteType.isNoetherianRing k A
  refine sInf_induction_of_isRParabolic (fun P hp => (hD P hp).isRParabolic)
    (fun S => ∃ c : Cocharacter k K.carrier,
      H ≤ dynamicLevi k A (K.cocharacter k c) ∧ dynamicLevi k A (K.cocharacter k c) ≤ S) ?_ ?_
  · refine ⟨trivialCocharacter k K.carrier, ?_, le_top⟩
    rw [K.cocharacter_trivial, dynamicLevi_trivial]
    exact le_top
  rintro R hr S - ⟨d, hd, hs⟩
  obtain ⟨a, ha⟩ := hD R hr
  obtain ⟨c, hc, hl⟩ := h a (hle.trans ((sInf_le hr).trans ha.le))
  have hcd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d) := by
    rw [cocharFactorsThrough_iff_forall_cocharEval]
    intro t
    rw [killsIdeal_levi_iff_mem]
    exact hl (hz ⟨mapMulEquiv_cocharEval_mem K d t,
      (le_dynamicLevi_iff_cocharEval_mem_centralizer _).mp hd t⟩)
  obtain ⟨m, hm⟩ := exists_relative_cocharacter_nsmul_add c d hcd
  obtain ⟨e, -, -, he⟩ := hm m le_rfl
  refine ⟨e, (le_inf hl hd).trans he.ge, he.le.trans (inf_le_inf ?_ hs)⟩
  rw [ha, hc]
  exact dynamicLevi_le_dynamicParabolic _ _ _

/-- Recognition of allowed Levis among arbitrary intersections. -/
theorem exists_levi_eq_sInf_iff (hG : IsReductive k (Spec[k] A))
    (hD : ∀ P ∈ D, IsRelativeRParabolic k A K P) :
    (∃ c : Cocharacter k K.carrier, sInf D = dynamicLevi k A (K.cocharacter k c)) ↔
      IsRelativelyGCompletelyReducible k A K (sInf D) ∧
      K.pointsSubgroup (baseSpec k) ⊓ Subgroup.centralizer (↑(sInf D) : Set _) ≤ sInf D := by
  have := finiteType_of_isReductive hG
  constructor
  · rintro ⟨c, he⟩
    rw [he]
    exact ⟨isRelativelyGCompletelyReducible_dynamicLevi_of_reductive c
      (isReductive_dynamicLevi_of_isReductive hG _), inf_le_right.trans (centralizer_dynamicLevi_le _)⟩
  · rintro ⟨h, hz⟩
    obtain ⟨c, hl, hr⟩ := h.exists_levi_le_sInf hz hD le_rfl
    exact ⟨c, le_antisymm hl hr⟩

/-- An ambient Levi presented as an intersection of allowed parabolics
can be realised by a cocharacter of K exactly when it contains a
maximal torus of K°. -/
theorem IsRLevi.containsMaxTorusOf_sInf_iff [Algebra.FiniteType k A]
    (hG : IsReductive k (Spec[k] A)) (hl : IsRLevi k A (sInf D))
    (hD : ∀ P ∈ D, IsRelativeRParabolic k A K P) :
    ContainsMaxTorusOf k A K (sInf D) ↔
      ∃ c : Cocharacter k K.carrier, sInf D = dynamicLevi k A (K.cocharacter k c) := by
  constructor
  · intro ht
    refine (exists_levi_eq_sInf_iff hG hD).mpr ⟨ht.relativeCR_of_isRLevi hG hl, ?_⟩
    obtain ⟨c, he⟩ := hl
    rw [he]
    exact inf_le_right.trans (centralizer_dynamicLevi_le _)
  · rintro ⟨c, he⟩
    rw [he]
    exact containsMaxTorusOf_dynamicLevi c

/-- The centraliser condition is automatic for two members. -/
theorem IsRelativeRParabolic.relativeCR_inf_iff_exists_cocharacter
    (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q) :
    IsRelativelyGCompletelyReducible k A K (P ⊓ Q) ↔
      ∃ c : Cocharacter k K.carrier, P ⊓ Q = dynamicLevi k A (K.cocharacter k c) := by
  have hD : ∀ R ∈ ({P, Q} : Set _), IsRelativeRParabolic k A K R := by
    rintro R (rfl | h)
    · exact hP
    · exact (Set.mem_singleton_iff.mp h).symm ▸ hQ
  have h := exists_levi_eq_sInf_iff hG hD
  rw [sInf_insert, csInf_singleton] at h
  exact (h.trans (and_iff_left (inf_le_right.trans
    (hP.isRParabolic.centralizer_inf_le hG hQ.isRParabolic)))).symm

/-- This is an intrinsic test on the given intersection, with no
reductivity assumption on K. -/
theorem IsRelativeRParabolic.relativeCR_inf_iff_levi_and_maxTorus [Algebra.FiniteType k A]
    (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q) :
    IsRelativelyGCompletelyReducible k A K (P ⊓ Q) ↔
      IsRLevi k A (P ⊓ Q) ∧ ContainsMaxTorusOf k A K (P ⊓ Q) := by
  refine ⟨fun h => ?_, fun h => h.2.relativeCR_of_isRLevi hG h.1⟩
  obtain ⟨c, he⟩ := (hP.relativeCR_inf_iff_exists_cocharacter hG hQ).mp h
  exact ⟨⟨_, he⟩, he.symm ▸ containsMaxTorusOf_dynamicLevi c⟩

/-- For reductive K the torus clause can be dropped. -/
theorem IsRelativeRParabolic.relativeCR_inf_iff_isRLevi
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q) :
    IsRelativelyGCompletelyReducible k A K (P ⊓ Q) ↔ IsRLevi k A (P ⊓ Q) := by
  have := finiteType_of_isReductive hG
  exact (hP.relativeCR_inf_iff_levi_and_maxTorus hG hQ).trans
    (and_iff_left (hP.containsMaxTorusOf_inf hK hQ))

end AlgebraicGeometry.GroupScheme
