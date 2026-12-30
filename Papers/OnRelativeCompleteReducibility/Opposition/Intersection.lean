import Papers.OnRelativeCompleteReducibility.Opposition.Basic
import Papers.OnRelativeCompleteReducibility.Opposition.ReductiveIntersection
import CompleteReducibility.DisconnectedKempf

/-!
# The relative test by ambient Levi intersections

An intersection that is an ambient Levi suffices for the existential test
on H. This does not identify the original pair of parabolics with a pair
coming from opposite signs. The proof chooses a representative of P with
image in Q and then applies the reductive subgroup lemma to P ∩ Q.
-/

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

/-- If the intersection is the point group of a reductive closed subgroup,
we can replace Q by a cocharacter partner without losing any point of P ∩ Q.
Reductivity of G is unnecessary in this direction. -/
theorem IsRelativeRParabolic.exists_partner_of_reductive_inf [Algebra.FiniteType k A]
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q)
    (hK : K.IsReductive k) {M : ClosedSubgroupScheme (Spec[k] A)} (hM : M.IsReductive k)
    (he : P ⊓ Q = M.pointsSubgroup (baseSpec k)) :
    ∃ Q', IsRelativeParabolicPartner k A K P Q' ∧ P ⊓ Q ≤ P ⊓ Q' := by
  obtain ⟨c, rfl, hc⟩ := hP.exists_cocharacter_mem hQ hK
  refine ⟨_, ⟨c, rfl, rfl⟩, ?_⟩
  rw [dynamicParabolic_inter_neg]
  exact dynamicParabolic_inf_le_dynamicLevi_of_reductive_inf _ hc hM he

/-- For a prescribed pair, the intersection can be realised *exactly* by a
representative of P from K iff it is a Levi of P. There is no condition on
the intersection as a Levi of Q, and Q need not be the negative parabolic. -/
theorem IsRelativeRParabolic.isRLeviOf_inf_iff
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q)
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    IsRLeviOf k A (P ⊓ Q) P ↔
      ∃ c : Cocharacter k K.carrier, P = dynamicParabolic k A (K.cocharacter k c) ∧
        P ⊓ Q = dynamicLevi k A (K.cocharacter k c) := by
  have := finiteType_of_isReductive hG
  constructor
  · intro hL
    obtain ⟨c, rfl, hc⟩ := hP.exists_cocharacter_mem hQ hK
    refine ⟨c, rfl, hL.eq_dynamicLevi_of_le hG ?_⟩
    obtain ⟨d, -, hd⟩ := hL
    exact dynamicParabolic_inf_le_dynamicLevi_of_isRLevi hG _ hc ⟨d, hd⟩
  · rintro ⟨c, he, hl⟩
    exact ⟨_, he, hl⟩

/-- A weakening of the intersection test. Only the intersection on points
has to be realised by a reductive closed subgroup. -/
theorem isRelativelyGCompletelyReducible_iff_exists_reductive_inf
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsRelativeRParabolic k A K P → H ≤ P →
        ∃ Q, IsRelativeRParabolic k A K Q ∧ H ≤ Q ∧
          ∃ M : ClosedSubgroupScheme (Spec[k] A), M.IsReductive k ∧
            P ⊓ Q = M.pointsSubgroup (baseSpec k) := by
  have := finiteType_of_isReductive hG
  rw [isRelativelyGCompletelyReducible_iff_exists_partner]
  constructor
  · intro h P hP hp
    obtain ⟨Q, hQ, hq⟩ := h P hP hp
    exact ⟨Q, hQ.right, hq, hQ.isRLevi.exists_reductive_points hG⟩
  · intro h P hP hp
    obtain ⟨Q, hQ, hq, M, hM, he⟩ := h P hP hp
    obtain ⟨Q', hQ', hle⟩ := hP.exists_partner_of_reductive_inf hQ hK hM he
    exact ⟨Q', hQ', (le_inf hp hq).trans (hle.trans inf_le_right)⟩

/-- The assertion before Theorem 1.2, using the literal ambient R-Levi test
and allowing disconnected reductive groups. This is an existential test on H.
The Q supplied by that test may have to be replaced. -/
theorem isRelativelyGCompletelyReducible_iff_exists_isRLevi_inf
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsRelativeRParabolic k A K P → H ≤ P →
        ∃ Q, IsRelativeRParabolic k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q) := by
  have := finiteType_of_isReductive hG
  constructor
  · intro h P hP hp
    obtain ⟨Q, hQ, hq⟩ := isRelativelyGCompletelyReducible_iff_exists_partner.mp h P hP hp
    exact ⟨Q, hQ.right, hq, hQ.isRLevi⟩
  · intro h
    refine (isRelativelyGCompletelyReducible_iff_exists_isRLevi_inf_of_lift ?_).mpr
      (fun P hP _ => h P hP)
    intro P Q hP _ hQ hL
    obtain ⟨c, rfl, hc⟩ := hP.exists_cocharacter_mem hQ hK
    exact ⟨c, rfl, dynamicParabolic_inf_le_dynamicLevi_of_isRLevi hG _ hc hL⟩

/-- If opposition requires a common Levi of the two parabolics, the same
existential criterion holds. No uniqueness of the second parabolic is used. -/
theorem isRelativelyGCompletelyReducible_iff_exists_common_levi
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsRelativeRParabolic k A K P → H ≤ P →
        ∃ Q, IsRelativeRParabolic k A K Q ∧ H ≤ Q ∧
          IsRLeviOf k A (P ⊓ Q) P ∧ IsRLeviOf k A (P ⊓ Q) Q := by
  refine ⟨fun h _ => h.exists_common_levi, fun h => ?_⟩
  apply (isRelativelyGCompletelyReducible_iff_exists_isRLevi_inf hG hK).mpr
  intro P hP hp
  obtain ⟨Q, hQ, hq, ⟨c, -, hL⟩, -⟩ := h P hP hp
  exact ⟨Q, hQ, hq, c, hL⟩

end AlgebraicGeometry.GroupScheme
