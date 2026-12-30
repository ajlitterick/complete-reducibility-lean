import Papers.OnRelativeCompleteReducibility.Parabolics.Reconstruction
import AlgGroups.RootData.RootFaces
import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.TorusRepresentatives
import AlgGroups.Structure.RootDatum.RootDatumBridge
import AlgGroups.Structure.Weyl.WeylLength

/-!
# A point separating a maximal parabolic from an upper interval

For P ≤ Q with Q maximal proper in a connected reductive group, there
is a point outside Q which belongs to every parabolic above P not
contained in Q. Relative separation now proves Lemma 2.2(i) for an
arbitrary closed acting subgroup.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

section ConnectedDomain

variable [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {c d : Cocharacter k (Spec[k] A)}

/-- The root sign comparison on point groups. -/
theorem dynamicParabolic_le_iff_nonnegative_roots (hT : IsTorus k (Spec[k] (A ⧸ I)))
    (hc : CocharFactorsThrough I c) (hd : CocharFactorsThrough I d) :
    dynamicParabolic k A c ≤ dynamicParabolic k A d ↔
    ∀ i : rootSet I hT, 0 ≤ cocharLatticeOf I c hc i.1 → 0 ≤ cocharLatticeOf I d hd i.1 := by
  rw [Subtype.forall, ← dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff I hT d c hd hc]
  have := isDomain_dynamicParabolic c
  constructor
  · exact fun h => le_of_forall_killsIdeal (k := k) _ _ fun x hx =>
      (killsIdeal_parabolic_iff_mem d x).mpr (h ((killsIdeal_parabolic_iff_mem c x).mp hx))
  · intro h x hx
    obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
    rw [← killsIdeal_parabolic_iff_mem] at hx ⊢
    exact fun a ha => hx a (h ha)

/-- For P ≤ Q proper choose a proper overgroup D of Q and a parabolic
R not contained in D, such that every parabolic above P is below D or
above R. A fixed maximal torus of P is used throughout. -/
theorem exists_parabolic_dichotomy_of_torus (hG : IsReductive k (Spec[k] A))
    (hT : IsMaxTorusIdeal k A I) (hc : CocharFactorsThrough I c) (hd : CocharFactorsThrough I d)
    (h : dynamicParabolic k A c ≤ dynamicParabolic k A d) (hne : dynamicParabolic k A d ≠ ⊤) :
    ∃ D R, IsRParabolic k A D ∧ IsRParabolic k A R ∧ dynamicParabolic k A d ≤ D ∧ ¬ R ≤ D ∧
      ∀ S, IsRParabolic k A S → dynamicParabolic k A c ≤ S → S ≤ D ∨ R ≤ S := by
  let Φ := reductiveRootDatum I hG hT
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  have : Φ.IsReduced := isReduced_reductiveRootDatum I hG hT
  have hg : ¬ ∀ i : rootSet I hT.isTorus, 0 ≤ cocharLatticeOf I d hd i.1 := by
    intro hpos
    apply hne
    apply top_unique
    rw [← dynamicParabolic_trivial k A]
    exact (dynamicParabolic_le_iff_nonnegative_roots hT.isTorus
      (cocharFactorsThrough_trivialCocharacter I) hd).mpr (fun i _ => hpos i)
  obtain ⟨v, w, hv, hw, hcases⟩ := Φ.exists_separating_covectors
    (cocharLatticeOf I c hc) (cocharLatticeOf I d hd)
    ((dynamicParabolic_le_iff_nonnegative_roots hT.isTorus hc hd).mp h) hg
  obtain ⟨a, ha, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus v
  obtain ⟨b, hb, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus w
  refine ⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩,
    (dynamicParabolic_le_iff_nonnegative_roots hT.isTorus hd ha).mpr hv,
    mt (dynamicParabolic_le_iff_nonnegative_roots hT.isTorus hb ha).mp hw, ?_⟩
  intro S hS hs
  obtain ⟨e, he, rfl⟩ := hS.exists_cocharacter_of_maxTorus_le hT fun g hg =>
    hs ((killsIdeal_parabolic_iff_mem c g).mp fun x hx => hg _
      (dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hc
        (dynamicParabolicIdeal_le_dynamicLeviIdeal k A c hx)))
  exact (hcases (cocharLatticeOf I e he)
    ((dynamicParabolic_le_iff_nonnegative_roots hT.isTorus hc he).mp hs)).imp
      (dynamicParabolic_le_iff_nonnegative_roots hT.isTorus he ha).mpr
      (dynamicParabolic_le_iff_nonnegative_roots hT.isTorus hb he).mpr

end ConnectedDomain

variable [ConnectedSpace (Spec ↧A)]

/-- On the interval above P, containment in an ambient maximal
proper Q is detected by exclusion of a single point. -/
theorem IsRParabolic.exists_point_detecting_maximal (hG : IsReductive k (Spec[k] A))
    (hP : IsRParabolic k A P)
    (hQ : Maximal (fun S => IsRParabolic k A S ∧ S ≠ ⊤) Q) (h : P ≤ Q) :
    ∃ x, x ∉ Q ∧ ∀ S, IsRParabolic k A S → P ≤ S → (x ∉ S ↔ S ≤ Q) := by
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  have : IsDomain A := (connectedSpace_spec_iff_isDomain k A).mp inferInstance
  obtain ⟨c, rfl⟩ := hP
  obtain ⟨I, hT, hI⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le c
  have := hT.isHopfIdeal
  have := hT.isDomain
  obtain ⟨d, hd, rfl⟩ := hQ.prop.1.exists_cocharacter_of_maxTorus_le hT fun g hg =>
    h ((killsIdeal_parabolic_iff_mem c g).mp fun a ha =>
      hg a (hI (dynamicParabolicIdeal_le_dynamicLeviIdeal k A c ha)))
  obtain ⟨D, R, hD, -, hle, hn, hcases⟩ := exists_parabolic_dichotomy_of_torus hG hT
    (cocharFactorsThrough_of_dynamicLeviIdeal_le c hT hI) hd h hQ.prop.2
  have he : D = dynamicParabolic k A d :=
    le_antisymm (hQ.2 ⟨hD, fun ht => hn (by rw [ht]; exact le_top)⟩ hle) hle
  subst D
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hn
  refine ⟨x, hx', fun S hS hs => ⟨fun hm => ?_, fun hl hmem => hx' (hl hmem)⟩⟩
  exact (hcases S hS hs).resolve_right fun hr => hm (hr hx)

/-- Lemma 2.2(i). A maximal proper ambient parabolic over P contains
a maximal proper allowed member over P, even for nonreductive K. -/
theorem IsRelativeRParabolic.exists_maximal_le_of_maximal_ambient
    (hG : IsReductive k (Spec[k] A)) (hP : IsRelativeRParabolic k A K P)
    (hQ : Maximal (fun S => IsRParabolic k A S ∧ S ≠ ⊤) Q) (h : P ≤ Q) :
    ∃ M, IsMaximalRelativeRParabolic k A K M ∧ P ≤ M ∧ M ≤ Q := by
  obtain ⟨x, hx, htest⟩ := hP.isRParabolic.exists_point_detecting_maximal hG hQ h
  obtain ⟨M, ⟨hM, hm⟩, hmiss⟩ :=
    hP.isRelativeRParabolic'_iff_separates.mp (hP.isRelativeRParabolic'_of_connected hG)
      x (fun hp => hx (h hp))
  exact ⟨M, hM, hm, (htest M hM.isRelativeRParabolic.isRParabolic hm).mp hmiss⟩

end AlgebraicGeometry.GroupScheme
