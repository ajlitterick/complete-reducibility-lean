import Papers.OnRelativeCompleteReducibility.Opposition.OppositionByRadicals
import Papers.OnRelativeCompleteReducibility.Parabolics.Compatibility

/-!
# Minimal allowed parabolics over H

Minimise by Noetherianity of the coordinate ring. For a commuting
representative d of any other allowed parabolic over H, minimality of
P(c) forces L(c) ≤ P(d). The proof uses a positive combination and
projection to L(c). It works even for nonreductive G and K.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

/-- Projection to L(c) cancels U(c) in a join. No normality assumption
on M inside the Levi is required. -/
theorem sup_dynamicUnipotent_inf_dynamicLevi
    {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
    (c : Cocharacter R (Spec[R] A)) {M : Subgroup (Points (Spec[R] A) (baseSpec R))}
    (hm : M ≤ dynamicLevi R A c) :
    (M ⊔ dynamicUnipotent R A c) ⊓ dynamicLevi R A c = M := by
  refine le_antisymm ?_ (le_inf le_sup_left hm)
  have hle : M ⊔ dynamicUnipotent R A c ≤
      (M.comap (limitMap R A c)).map (dynamicParabolic R A c).subtype := by
    apply sup_le
    · intro x hx
      let p : dynamicParabolic R A c := ⟨x, dynamicLevi_le_dynamicParabolic R A c (hm hx)⟩
      refine ⟨p, ?_, rfl⟩
      change limitMap R A c p ∈ M
      rw [limitMap_eq_self_of_mem_dynamicLevi c p (hm hx)]
      exact hx
    · intro x hx
      obtain ⟨hp, hu⟩ := (mem_dynamicUnipotent_iff R A c x).mp hx
      exact ⟨⟨x, hp⟩, Subgroup.mem_comap.mpr (hu.symm ▸ M.one_mem), rfl⟩
  rintro x ⟨hx, hl⟩
  obtain ⟨p, hp, rfl⟩ := hle hx
  change limitMap R A c p ∈ M at hp
  rw [limitMap_eq_self_of_mem_dynamicLevi c p hl] at hp
  exact hp

section Noetherian

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Minimise any nonempty family of subgroups cut out by equations on
points. Compare their vanishing ideals to avoid a density or smoothness
hypothesis. Neither finite type nor a base field is required. -/
theorem exists_minimal_of_closed_points [IsNoetherianRing A]
    {D : Set (Subgroup (Points (Spec[k] A) (baseSpec k)))}
    (hD : ∀ P ∈ D, ∃ J : Ideal A, ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A J g ↔ Spec.mapMulEquiv g ∈ P)
    (hne : D.Nonempty) : ∃ P, Minimal (· ∈ D) P := by
  let I : Subgroup (Points (Spec[k] A) (baseSpec k)) → Ideal A := fun P => {
    carrier := {a : A | ∀ g : WithConv (A →ₐ[k] k), Spec.mapMulEquiv g ∈ P → g.ofConv a = 0}
    add_mem' := fun ha hb g hg => by rw [map_add, ha g hg, hb g hg, add_zero]
    zero_mem' := fun g _ => map_zero _
    smul_mem' := fun c a ha g hg => by rw [smul_eq_mul, map_mul, ha g hg, mul_zero] }
  obtain ⟨J, hJ⟩ := WellFoundedGT.exists_maximal inferInstance (I '' D) (hne.image I)
  obtain ⟨P, hp, rfl⟩ := hJ.prop
  refine ⟨P, hp, ?_⟩
  intro Q hq hle
  have hv : I Q ≤ I P := hJ.2 ⟨Q, hq, rfl⟩ (fun _ hf g hg => hf g (hle hg))
  obtain ⟨J, he⟩ := hD Q hq
  intro x hx
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  refine (he g).mp fun a ha => ?_
  exact hv (show a ∈ I Q from fun t ht => (he t).mpr ht a ha) g hx

/-- A nonempty family of R-parabolic point groups has a minimal member. -/
theorem exists_minimal_of_isRParabolic [IsNoetherianRing A]
    {D : Set (Subgroup (Points (Spec[k] A) (baseSpec k)))}
    (hD : ∀ P ∈ D, IsRParabolic k A P) (hne : D.Nonempty) :
    ∃ P, Minimal (· ∈ D) P := by
  refine exists_minimal_of_closed_points (fun P hp => ?_) hne
  obtain ⟨c, rfl⟩ := hD P hp
  refine ⟨dynamicParabolicIdeal k A c, fun g => ?_⟩
  rw [killsIdeal_parabolic_iff, mem_dynamicParabolic_mapMulEquiv_iff]

/-- Minimal among all allowed parabolics containing H. -/
def IsMinimalRelativeOvergroup (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [HopfAlgebra k A] (K : ClosedSubgroupScheme (Spec[k] A))
    (H P : Subgroup (Points (Spec[k] A) (baseSpec k))) : Prop :=
  Minimal (fun Q => IsRelativeRParabolic k A K Q ∧ H ≤ Q) P

theorem IsRelativeRParabolic.exists_minimal_overgroup [IsNoetherianRing A]
    (hp : IsRelativeRParabolic k A K P) (h : H ≤ P) :
    ∃ Q, IsMinimalRelativeOvergroup k A K H Q ∧ Q ≤ P := by
  let D := {Q | IsRelativeRParabolic k A K Q ∧ H ≤ Q ∧ Q ≤ P}
  obtain ⟨Q, hq⟩ := exists_minimal_of_isRParabolic (D := D)
    (fun _ hQ => hQ.1.isRParabolic) ⟨P, hp, h, le_rfl⟩
  exact ⟨Q, ⟨⟨hq.prop.1, hq.prop.2.1⟩, fun _ hx hl =>
    hq.2 ⟨hx.1, hx.2, hl.trans hq.prop.2.2⟩ hl⟩, hq.prop.2.2⟩

end Noetherian

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- The parabolic obtained by adjoining U(c) to a parabolic in L(c)
defined by a commuting d is allowed. -/
theorem isRelativeRParabolic_inf_sup_unipotent [Algebra.FiniteType k A]
    (c d : Cocharacter k K.carrier)
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d)) :
    IsRelativeRParabolic k A K
      ((dynamicParabolic k A (K.cocharacter k d) ⊓ dynamicLevi k A (K.cocharacter k c)) ⊔
        dynamicUnipotent k A (K.cocharacter k c)) := by
  obtain ⟨m, he⟩ := exists_relative_cocharacter_nsmul_add c d hd
  obtain ⟨e, -, hp, -⟩ := he m le_rfl
  exact ⟨e, hp.symm⟩

/-- The intersection is always contained in the parabolic for
m c + d with m large, even without a common Borel. -/
theorem dynamicParabolic_inf_le_sum_of_commute (c d : Cocharacter k (Spec[k] A))
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d) :
    dynamicParabolic k A c ⊓ dynamicParabolic k A d ≤
      (dynamicParabolic k A d ⊓ dynamicLevi k A c) ⊔ dynamicUnipotent k A c := by
  rintro x ⟨hx, hy⟩
  let p : dynamicParabolic k A c := ⟨x, hx⟩
  have hb : limitMap k A c p ∈ dynamicParabolic k A d := by
    rw [← dynamicParabolicScheme_pointsSubgroup]
    apply limitMap_mem_pointsSubgroup_of_mem
    · rw [dynamicParabolicScheme_pointsSubgroup]
      exact hd.levi_symm.eval_mem_parabolic
    · rw [dynamicParabolicScheme_pointsSubgroup]
      exact hy
  have hl : limitMap k A c p ∈ dynamicParabolic k A d ⊓ dynamicLevi k A c :=
    ⟨hb, limitMap_mem_dynamicLevi _ _ _ p⟩
  have he := ((dynamicParabolic k A d ⊓ dynamicLevi k A c) ⊔ dynamicUnipotent k A c).mul_mem
    (Subgroup.mem_sup_left hl) (Subgroup.mem_sup_right (inv_limitMap_mul_mem_dynamicUnipotent c p))
  rw [mul_inv_cancel_left] at he
  exact he

/-- Minimality forces every other parabolic over H defined by a
commuting cocharacter to contain the entire Levi of P(c). -/
theorem IsMinimalRelativeOvergroup.levi_le_of_commute [Algebra.FiniteType k A]
    {c d : Cocharacter k K.carrier}
    (hm : IsMinimalRelativeOvergroup k A K H (dynamicParabolic k A (K.cocharacter k c)))
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d))
    (hh : H ≤ dynamicParabolic k A (K.cocharacter k d)) :
    dynamicLevi k A (K.cocharacter k c) ≤ dynamicParabolic k A (K.cocharacter k d) := by
  let a := K.cocharacter k c
  let b := K.cocharacter k d
  let M := dynamicParabolic k A b ⊓ dynamicLevi k A a
  have hP : IsRelativeRParabolic k A K (M ⊔ dynamicUnipotent k A a) :=
    isRelativeRParabolic_inf_sup_unipotent c d hd
  have hh' : H ≤ M ⊔ dynamicUnipotent k A a :=
    (le_inf hm.1.2 hh).trans (dynamicParabolic_inf_le_sum_of_commute a b hd)
  have hle := hm.2 ⟨hP, hh'⟩ (sup_le (inf_le_right.trans
    (dynamicLevi_le_dynamicParabolic _ _ _)) (dynamicUnipotent_le_dynamicParabolic _ _ _))
  have he : (M ⊔ dynamicUnipotent k A a) ⊓ dynamicLevi k A a = M :=
    sup_dynamicUnipotent_inf_dynamicLevi a inf_le_right
  exact (le_inf ((dynamicLevi_le_dynamicParabolic _ _ _).trans hle) le_rfl).trans
    (he.le.trans inf_le_left)

/-- Conversely, if H lies in L(c), the test inside that Levi implies
minimality, using reductivity of G for the unipotent inclusion. -/
theorem isMinimalRelativeOvergroup_iff (hG : IsReductive k (Spec[k] A))
    (c : Cocharacter k K.carrier) (h : H ≤ dynamicLevi k A (K.cocharacter k c)) :
    IsMinimalRelativeOvergroup k A K H (dynamicParabolic k A (K.cocharacter k c)) ↔
      ∀ d : Cocharacter k K.carrier,
        CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d) →
        H ≤ dynamicParabolic k A (K.cocharacter k d) →
        dynamicLevi k A (K.cocharacter k c) ≤ dynamicParabolic k A (K.cocharacter k d) := by
  have := finiteType_of_isReductive hG
  refine ⟨fun hm _ => hm.levi_le_of_commute, fun hr => ?_⟩
  refine ⟨⟨⟨c, rfl⟩, h.trans (dynamicLevi_le_dynamicParabolic _ _ _)⟩, ?_⟩
  rintro Q ⟨hq, hh⟩ hle
  have hu : dynamicUnipotent k A (K.cocharacter k c) ≤ Q := by
    obtain ⟨d, rfl⟩ := hq
    exact BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ hle
  have hc := hq.isRParabolic.cocharEval_mem_of_unipotent_le hG _ hu
  obtain ⟨d, rfl, hd⟩ := hq.exists_cocharacter_in_levi_of_mem hc
  exact (dynamicParabolic_le_iff _).mpr ⟨hr d hd hh, hu⟩

end AlgebraicGeometry.GroupScheme
