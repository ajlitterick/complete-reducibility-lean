import AlgGroups.Structure.Dynamic.OppositeLimits
import CompleteReducibility.Relative.Parabolics.Family
import CompleteReducibility.RelativeCR

/-!
# Relative parabolics and cocharacter partners

We work with subgroups of the group of R-points of G = Spec A, for a commutative
ring R. The closed subgroup scheme K supplies the cocharacters. All parabolics
and Levis are taken in G, and H need not lie in K.

The partner criterion uses one cocharacter of K for both signs. An intersection
which is an ambient R-Levi need not exhibit such a witness for that pair.
See Attenborough–Bate–Gruchot–Litterick–Röhrle, *On relative complete reducibility*,
Definition 2.1 and the families in Theorems 1.2 and 1.4.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  {K : ClosedSubgroupScheme (Spec[R] A)}
  {H P Q : Subgroup (Points (Spec[R] A) (baseSpec R))}

/-- In Definition 2.1 one can replace the Levi test for the new representative
by the parabolic test for its negative. The positive test follows from the
equality of the parabolics. -/
theorem isRelativelyGCompletelyReducible_iff_exists_neg :
    IsRelativelyGCompletelyReducible R A K H ↔
      ∀ c : Cocharacter R K.carrier, H ≤ dynamicParabolic R A (K.cocharacter R c) →
        ∃ ν : Cocharacter R K.carrier,
          dynamicParabolic R A (K.cocharacter R c) = dynamicParabolic R A (K.cocharacter R ν) ∧
          H ≤ dynamicParabolic R A (K.cocharacter R ν).neg := by
  constructor
  · intro h c hc
    obtain ⟨ν, he, hL⟩ := h c hc
    exact ⟨ν, he, ((le_dynamicLevi_iff _).mp hL).2⟩
  · intro h c hc
    obtain ⟨ν, he, hn⟩ := h c hc
    exact ⟨ν, he, (le_dynamicLevi_iff _).mpr ⟨hc.trans he.le, hn⟩⟩

/-! ## Cocharacters and the family of relative R-parabolics -/

/-- The family criterion. Membership of Q in P_K is automatic by
`IsRelativeParabolicPartner.right`. -/
theorem isRelativelyGCompletelyReducible_iff_exists_partner :
    IsRelativelyGCompletelyReducible R A K H ↔
      ∀ P, IsRelativeRParabolic R A K P → H ≤ P →
        ∃ Q, IsRelativeParabolicPartner R A K P Q ∧ H ≤ Q := by
  rw [isRelativelyGCompletelyReducible_iff_exists_neg]
  constructor
  · rintro h _ ⟨c, rfl⟩ hc
    obtain ⟨ν, he, hn⟩ := h c hc
    exact ⟨_, ⟨ν, he, rfl⟩, hn⟩
  · intro h c hc
    obtain ⟨_, ⟨ν, he, rfl⟩, hn⟩ := h _ ⟨c, rfl⟩ hc
    exact ⟨ν, he, hn⟩

/-- The whole group partners itself. -/
theorem top_isRelativeParabolicPartner : IsRelativeParabolicPartner R A K ⊤ ⊤ := by
  refine ⟨trivialCocharacter R K.carrier, ?_, ?_⟩
  · rw [K.cocharacter_trivial, dynamicParabolic_trivial]
  · rw [K.cocharacter_trivial]
    exact (top_unique (((le_dynamicLevi_iff _).mp (dynamicLevi_trivial R A).ge).2)).symm

/-- One can discard the top test without any assumption on the family. -/
theorem isRelativelyGCompletelyReducible_iff_proper_has_partner :
    IsRelativelyGCompletelyReducible R A K H ↔
      ∀ P, IsRelativeRParabolic R A K P → P ≠ ⊤ → H ≤ P →
        ∃ Q, IsRelativeParabolicPartner R A K P Q ∧ H ≤ Q := by
  rw [isRelativelyGCompletelyReducible_iff_exists_partner]
  refine ⟨fun h P hP _ => h P hP, ?_⟩
  intro h P hP hp
  rcases eq_or_ne P ⊤ with rfl | ht
  · exact ⟨⊤, top_isRelativeParabolicPartner, le_top⟩
  · exact h P hP ht hp

/-- Necessary even in ring generality. The intersection is a Levi of both
members, strengthening the assertion that it is an ambient R-Levi. -/
theorem IsRelativelyGCompletelyReducible.exists_common_levi
    (h : IsRelativelyGCompletelyReducible R A K H) (hP : IsRelativeRParabolic R A K P)
    (hp : H ≤ P) :
    ∃ Q, IsRelativeRParabolic R A K Q ∧ H ≤ Q ∧
      IsRLeviOf R A (P ⊓ Q) P ∧ IsRLeviOf R A (P ⊓ Q) Q := by
  obtain ⟨Q, hQ, hq⟩ := isRelativelyGCompletelyReducible_iff_exists_partner.mp h P hP hp
  exact ⟨Q, hQ.right, hq, hQ.isRLeviOf_left, hQ.isRLeviOf_right⟩

theorem dynamicParabolic_le_iff (c : Cocharacter R (Spec[R] A)) :
    dynamicParabolic R A c ≤ Q ↔ dynamicLevi R A c ≤ Q ∧ dynamicUnipotent R A c ≤ Q := by
  constructor
  · intro h
    exact ⟨(dynamicLevi_le_dynamicParabolic R A c).trans h,
      (dynamicUnipotent_le_dynamicParabolic R A c).trans h⟩
  · rintro ⟨hl, hu⟩ x hx
    obtain ⟨⟨l, v⟩, he, -⟩ := dynamicParabolic_decomp R A c hx
    exact he.symm ▸ Q.mul_mem (hl l.property) (hu v.property)

theorem disjoint_dynamicParabolic_dynamicUnipotent_neg (c : Cocharacter R (Spec[R] A)) :
    Disjoint (dynamicParabolic R A c) (dynamicUnipotent R A c.neg) := by
  rw [disjoint_iff, inf_comm]
  exact ((dynamicParabolic_inf_le_dynamicLevi_iff _).mp
    (by rw [inf_comm, dynamicParabolic_inter_neg, dynamicLevi_neg])).1

/-- A reduction for the intrinsic criterion. The geometric hypothesis `lift`
only asks to fit the intersection into an allowed Levi of P. It need not
identify the given Q with the negative parabolic, or even give equality
with that Levi. Only proper P need to be tested. -/
theorem isRelativelyGCompletelyReducible_iff_exists_isRLevi_inf_of_lift
    (lift : ∀ P Q, IsRelativeRParabolic R A K P → P ≠ ⊤ → IsRelativeRParabolic R A K Q →
      IsRLevi R A (P ⊓ Q) → ∃ c : Cocharacter R K.carrier,
        P = dynamicParabolic R A (K.cocharacter R c) ∧ P ⊓ Q ≤ dynamicLevi R A (K.cocharacter R c)) :
    IsRelativelyGCompletelyReducible R A K H ↔
      ∀ P, IsRelativeRParabolic R A K P → P ≠ ⊤ → H ≤ P →
        ∃ Q, IsRelativeRParabolic R A K Q ∧ H ≤ Q ∧ IsRLevi R A (P ⊓ Q) := by
  rw [isRelativelyGCompletelyReducible_iff_proper_has_partner]
  constructor
  · intro h P hP ht hp
    obtain ⟨Q, hQ, hq⟩ := h P hP ht hp
    exact ⟨Q, hQ.right, hq, hQ.isRLevi⟩
  · intro h P hP ht hp
    obtain ⟨Q, hQ, hq, hL⟩ := h P hP ht hp
    obtain ⟨ν, he, hν⟩ := lift P Q hP ht hQ hL
    exact ⟨_, ⟨ν, he, rfl⟩, ((le_dynamicLevi_iff _).mp ((le_inf hp hq).trans hν)).2⟩

/-! ## Maximal proper members and intersections -/

section Maximal

variable (R A K)

/-- Membership in M_K. Take maximal elements *after* restricting to proper
members, since P_K itself has a greatest element. -/
def IsMaximalRelativeRParabolic (P : Subgroup (Points (Spec[R] A) (baseSpec R))) : Prop :=
  Maximal (fun Q => IsRelativeRParabolic R A K Q ∧ Q ≠ ⊤) P

/-- The maximal proper members containing P. -/
def maximalRelativeOvergroups (P : Subgroup (Points (Spec[R] A) (baseSpec R))) :
    Set (Subgroup (Points (Spec[R] A) (baseSpec R))) :=
  {Q | IsMaximalRelativeRParabolic R A K Q ∧ P ≤ Q}

/-- Membership in P′_K as in Theorem 1.4. Membership in P_K is required
separately from the intersection formula. -/
def IsRelativeRParabolic' (P : Subgroup (Points (Spec[R] A) (baseSpec R))) : Prop :=
  IsRelativeRParabolic R A K P ∧ P = sInf (maximalRelativeOvergroups R A K P)

end Maximal

theorem IsMaximalRelativeRParabolic.isRelativeRParabolic
    (h : IsMaximalRelativeRParabolic R A K P) : IsRelativeRParabolic R A K P :=
  h.prop.1

theorem IsMaximalRelativeRParabolic.ne_top (h : IsMaximalRelativeRParabolic R A K P) :
    P ≠ ⊤ :=
  h.prop.2

theorem le_sInf_maximalRelativeOvergroups :
    P ≤ sInf (maximalRelativeOvergroups R A K P) :=
  le_sInf fun _ h => h.2

theorem IsMaximalRelativeRParabolic.isRelativeRParabolic'
    (h : IsMaximalRelativeRParabolic R A K P) : IsRelativeRParabolic' R A K P :=
  ⟨h.isRelativeRParabolic, le_antisymm le_sInf_maximalRelativeOvergroups
    (sInf_le (show P ∈ maximalRelativeOvergroups R A K P from ⟨h, le_rfl⟩))⟩

@[simp]
theorem maximalRelativeOvergroups_top :
    maximalRelativeOvergroups R A K ⊤ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => h.1.ne_top (top_unique h.2)

theorem top_isRelativeRParabolic' : IsRelativeRParabolic' R A K ⊤ := by
  refine ⟨top_isRelativeRParabolic, ?_⟩
  rw [maximalRelativeOvergroups_top, sInf_empty]

/-- For an allowed P, *any* expression as an intersection of members of M_K
suffices. No finiteness or chain condition is needed for this step. -/
theorem IsRelativeRParabolic.isRelativeRParabolic'_iff_exists_sInf
    (hP : IsRelativeRParabolic R A K P) :
    IsRelativeRParabolic' R A K P ↔
      ∃ S : Set (Subgroup (Points (Spec[R] A) (baseSpec R))),
        (∀ Q ∈ S, IsMaximalRelativeRParabolic R A K Q) ∧ P = sInf S := by
  constructor
  · exact fun h => ⟨maximalRelativeOvergroups R A K P, fun _ hQ => hQ.1, h.2⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨hP, le_antisymm le_sInf_maximalRelativeOvergroups
      (sInf_le_sInf fun Q hQ => ⟨hS Q hQ, sInf_le hQ⟩)⟩

/-- Reconstruction is equivalent to separating each point outside P by a
maximal proper overgroup of P. -/
theorem IsRelativeRParabolic.isRelativeRParabolic'_iff_separates
    (hP : IsRelativeRParabolic R A K P) :
    IsRelativeRParabolic' R A K P ↔
      ∀ x ∉ P, ∃ Q ∈ maximalRelativeOvergroups R A K P, x ∉ Q := by
  constructor
  · intro h x hx
    by_contra! hn
    exact hx (h.2.ge (Subgroup.mem_sInf.mpr hn))
  · intro h
    refine ⟨hP, le_antisymm le_sInf_maximalRelativeOvergroups ?_⟩
    intro x hx
    by_contra hn
    obtain ⟨Q, hQ, hxQ⟩ := h x hn
    exact hxQ (Subgroup.mem_sInf.mp hx Q hQ)

/-- Containment in a reconstructed member can be tested on maximal members. -/
theorem IsRelativeRParabolic'.le_iff (hP : IsRelativeRParabolic' R A K P) :
    H ≤ P ↔ ∀ Q ∈ maximalRelativeOvergroups R A K P, H ≤ Q :=
  by rw [← le_sInf_iff, ← hP.2]

/-! ## Transfer by parabolic containment -/

variable {D : Subgroup (Points (Spec[R] A) (baseSpec R))}

/-- Incidence with just the members of P_K suffices for fixed K. Neither
subgroup needs to contain the other. -/
theorem relative_iff_of_same_relative_parabolics
    (same : ∀ P, IsRelativeRParabolic R A K P → (H ≤ P ↔ D ≤ P)) :
    (IsRelativelyGCompletelyReducible R A K H ↔ IsRelativelyGCompletelyReducible R A K D) ∧
    (IsRelativelyGIrreducible R A K H ↔ IsRelativelyGIrreducible R A K D) := by
  have hs (c : Cocharacter R K.carrier) :
      H ≤ dynamicParabolic R A (K.cocharacter R c) ↔ D ≤ dynamicParabolic R A (K.cocharacter R c) :=
    same _ ⟨c, rfl⟩
  simp only [isRelativelyGCompletelyReducible_iff_exists_neg, IsRelativelyGIrreducible,
    ← K.cocharacter_neg, hs, iff_self, and_self]

/-- For transfer it suffices to reconstruct the members containing at least
one of the two subgroups. This requires no assertion about opposites of
maximal members. -/
theorem relative_iff_of_same_maximal_overgroups
    (reconstruct : ∀ P, IsRelativeRParabolic R A K P → H ≤ P ∨ D ≤ P →
      IsRelativeRParabolic' R A K P)
    (same : ∀ Q, IsMaximalRelativeRParabolic R A K Q → (H ≤ Q ↔ D ≤ Q)) :
    (IsRelativelyGCompletelyReducible R A K H ↔ IsRelativelyGCompletelyReducible R A K D) ∧
    (IsRelativelyGIrreducible R A K H ↔ IsRelativelyGIrreducible R A K D) := by
  apply relative_iff_of_same_relative_parabolics
  intro P hP
  constructor
  · intro h
    exact (reconstruct P hP (.inl h)).le_iff.mpr fun Q hQ => (same Q hQ.1).mp (h.trans hQ.2)
  · intro h
    exact (reconstruct P hP (.inr h)).le_iff.mpr fun Q hQ => (same Q hQ.1).mpr (h.trans hQ.2)

/-! ## Absolute and degenerate cases -/

/-- With K = G the family is exactly the ambient one. -/
theorem isRelativeRParabolic_top_iff :
    IsRelativeRParabolic R A (ClosedSubgroupScheme.top _) P ↔ IsRParabolic R A P := by
  simp only [IsRelativeRParabolic, ClosedSubgroupScheme.top_cocharacter, IsRParabolic]
  rfl

/-- The absolute criterion has no residual reference to the inclusion of K. -/
theorem isGCompletelyReducible_iff_exists_neg :
    IsGCompletelyReducible R A H ↔
      ∀ c : Cocharacter R (Spec[R] A), H ≤ dynamicParabolic R A c →
        ∃ ν : Cocharacter R (Spec[R] A),
          dynamicParabolic R A c = dynamicParabolic R A ν ∧ H ≤ dynamicParabolic R A ν.neg := by
  rw [← isRelativelyGCompletelyReducible_top_iff,
    isRelativelyGCompletelyReducible_iff_exists_neg]
  simp only [ClosedSubgroupScheme.top_cocharacter]
  rfl

/-- If the family has only its top member then every H is relatively completely
reducible and there are no maximal proper members. -/
theorem relativeCR_and_no_maximal_of_forall_eq_top
    (ht : ∀ c : Cocharacter R K.carrier, dynamicParabolic R A (K.cocharacter R c) = ⊤) :
    IsRelativelyGCompletelyReducible R A K H ∧ ∀ P, ¬ IsMaximalRelativeRParabolic R A K P := by
  refine ⟨IsRelativelyGIrreducible.isRelativelyGCompletelyReducible (fun c _ => ht c), ?_⟩
  intro P hP
  obtain ⟨c, rfl⟩ := hP.isRelativeRParabolic
  exact hP.ne_top (ht c)

/-- Centrality only needs to be checked on the images of the cocharacters as
Gₘ-valued points, against constant points coming from G(R). -/
theorem dynamicParabolic_eq_top_of_commute (c : Cocharacter R (Spec[R] A))
    (hc : ∀ g, Commute c.hom (gmProjPointsHom R A g)) :
    dynamicParabolic R A c = ⊤ := by
  apply top_unique
  refine le_trans ?_ (dynamicLevi_le_dynamicParabolic R A c)
  intro g _
  change c.hom * gmProjPointsHom R A g * c.hom⁻¹ = gmProjPointsHom R A g
  rw [(hc g).eq, mul_inv_cancel_right]

/-- A sufficient centrality test on K(Gₘ), using morphisms from
Gₘ so there is no density assumption on units of R. -/
theorem dynamicParabolic_eq_top_of_central
    (hz : K.pointsSubgroup (Gm R) ≤ Subgroup.center _)
    (c : Cocharacter R K.carrier) : dynamicParabolic R A (K.cocharacter R c) = ⊤ := by
  have hc : (K.cocharacter R c).hom ∈ K.pointsSubgroup (Gm R) := ⟨c.hom, rfl⟩
  exact dynamicParabolic_eq_top_of_commute _ fun g =>
    (Subgroup.mem_center_iff.mp (hz hc) (gmProjPointsHom R A g)).symm

/-- The identity section of a separated group scheme is a closed immersion. -/
theorem isClosedImmersion_one_of_isSeparated {S : Scheme.{u}} (G : Over S) [GrpObj G]
    [IsSeparated G.hom] : IsClosedImmersion η[G].left := by
  have : IsClosedImmersion (η[G].left ≫ G.hom) := by
    rw [Over.w, Over.tensorUnit_hom]
    exact inferInstanceAs (IsClosedImmersion (𝟙 S))
  exact IsClosedImmersion.of_comp _ G.hom

private theorem affine_one_closed : IsClosedImmersion η[Spec[R] A].left := by
  have : IsSeparated (Spec[R] A).hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap R A))))
  exact isClosedImmersion_one_of_isSeparated _

/-- The trivial closed subgroup scheme of an affine group, as the kernel of its identity. -/
noncomputable def trivialAffineSubgroup (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [HopfAlgebra R A] : ClosedSubgroupScheme (Spec[R] A) :=
  let := affine_one_closed (R := R) (A := A)
  ClosedSubgroupScheme.ker (𝟙 (Spec[R] A))

@[simp]
theorem trivialAffineSubgroup_points (T : Over (Spec ↧R)) :
    (trivialAffineSubgroup R A).pointsSubgroup T = ⊥ := by
  let := affine_one_closed (R := R) (A := A)
  ext x
  rw [trivialAffineSubgroup, ClosedSubgroupScheme.mem_ker_pointsSubgroup_iff, Subgroup.mem_bot]
  change x ≫ 𝟙 _ = _ ↔ _
  rw [Category.comp_id]

/-- Regression test with the actual trivial subgroup scheme, for arbitrary H. -/
theorem relativeCR_and_no_maximal_trivial :
    IsRelativelyGCompletelyReducible R A (trivialAffineSubgroup R A) H ∧
      ∀ P, ¬ IsMaximalRelativeRParabolic R A (trivialAffineSubgroup R A) P :=
  relativeCR_and_no_maximal_of_forall_eq_top
    (dynamicParabolic_eq_top_of_central (by rw [trivialAffineSubgroup_points]; exact bot_le))

#check @isRelativelyGCompletelyReducible_iff_exists_neg
#print axioms isRelativelyGCompletelyReducible_iff_exists_neg
#check @isRelativelyGCompletelyReducible_iff_exists_partner
#print axioms isRelativelyGCompletelyReducible_iff_exists_partner
end AlgebraicGeometry.GroupScheme
