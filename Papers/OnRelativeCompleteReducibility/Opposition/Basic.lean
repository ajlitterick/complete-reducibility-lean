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

/-- Containment in a dynamic Levi is equivalent to the two parabolic tests. -/
theorem le_dynamicLevi_iff (c : Cocharacter R (Spec[R] A)) :
    H ≤ dynamicLevi R A c ↔
      H ≤ dynamicParabolic R A c ∧ H ≤ dynamicParabolic R A c.neg := by
  rw [← dynamicParabolic_inter_neg, le_inf_iff]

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

/-- Negation is precomposition on the source, so it commutes with any pushforward. -/
theorem Cocharacter.map_neg (R : Type u) [CommRing R]
    {G G' : Over (Spec ↧R)} [GrpObj G] [GrpObj G']
    (φ : G ⟶ G') [IsMonHom φ] (c : Cocharacter R G) :
    Cocharacter.map R φ c.neg = (Cocharacter.map R φ c).neg := rfl

@[simp]
theorem ClosedSubgroupScheme.cocharacter_neg (R : Type u) [CommRing R]
    {G : Over (Spec ↧R)} [GrpObj G] (K : ClosedSubgroupScheme G) (c : Cocharacter R K.carrier) :
    K.cocharacter R c.neg = (K.cocharacter R c).neg :=
  Cocharacter.map_neg R K.incl c

/-- Inversion on the multiplicative group is involutive over any commutative ring. -/
theorem gmInv_comp_gmInv (R : Type u) [CommRing R] :
    gmInv R ≫ gmInv R = 𝟙 (Gm R) := by
  have he : (GmHopf.powAlgHom R (-1)).comp (GmHopf.powAlgHom R (-1)) =
      AlgHom.id R (GmHopf R) := by
    apply GmHopf.algHom_ext R
    rw [AlgHom.comp_apply, GmHopf.powAlgHom_T_one]
    exact powAlgHom_neg_one_single R (-1) 1
  ext1
  change Spec.map (CommRingCat.ofHom (GmHopf.powAlgHom R (-1)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (GmHopf.powAlgHom R (-1)).toRingHom) = 𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact (congrArg (fun f : GmHopf R →ₐ[R] GmHopf R =>
    Spec.map (CommRingCat.ofHom f.toRingHom)) he).trans (Spec.map_id _)

/-- The double negative identity for cocharacters of any group scheme over R. -/
theorem Cocharacter.neg_involutive (R : Type u) [CommRing R]
    {G : Over (Spec ↧R)} [GrpObj G] : Function.Involutive (Cocharacter.neg R (G := G)) := by
  intro c
  apply Cocharacter.ext
  change gmInv R ≫ gmInv R ≫ c.hom = c.hom
  rw [← Category.assoc, gmInv_comp_gmInv, Category.id_comp]

section Families

variable (R A K)

/-- Membership in the paper's family P_K, including the whole group. -/
def IsRelativeRParabolic (P : Subgroup (Points (Spec[R] A) (baseSpec R))) : Prop :=
  ∃ c : Cocharacter R K.carrier, P = dynamicParabolic R A (K.cocharacter R c)

/-- The pair is represented by the two signs of a single cocharacter of K.
In particular we may choose a new representative of P when looking for Q. -/
def IsRelativeParabolicPartner (P Q : Subgroup (Points (Spec[R] A) (baseSpec R))) : Prop :=
  ∃ c : Cocharacter R K.carrier,
    P = dynamicParabolic R A (K.cocharacter R c) ∧
    Q = dynamicParabolic R A (K.cocharacter R c).neg

end Families

theorem IsRelativeRParabolic.isRParabolic (h : IsRelativeRParabolic R A K P) :
    IsRParabolic R A P := by
  obtain ⟨c, hc⟩ := h
  exact ⟨_, hc⟩

theorem top_isRelativeRParabolic : IsRelativeRParabolic R A K ⊤ := by
  refine ⟨trivialCocharacter R K.carrier, ?_⟩
  rw [K.cocharacter_trivial, dynamicParabolic_trivial]

namespace IsRelativeParabolicPartner

theorem left (h : IsRelativeParabolicPartner R A K P Q) : IsRelativeRParabolic R A K P := by
  obtain ⟨c, hP, -⟩ := h
  exact ⟨c, hP⟩

theorem symm (h : IsRelativeParabolicPartner R A K P Q) :
    IsRelativeParabolicPartner R A K Q P := by
  obtain ⟨c, hP, hQ⟩ := h
  refine ⟨c.neg, ?_, ?_⟩
  · rwa [K.cocharacter_neg]
  · rw [K.cocharacter_neg, Cocharacter.neg_involutive R _, hP]

theorem right (h : IsRelativeParabolicPartner R A K P Q) : IsRelativeRParabolic R A K Q :=
  h.symm.left

/-- The intersection is an R-Levi of P, with an explicit cocharacter witness. -/
theorem isRLeviOf_left (h : IsRelativeParabolicPartner R A K P Q) :
    IsRLeviOf R A (P ⊓ Q) P := by
  obtain ⟨c, rfl, rfl⟩ := h
  exact ⟨_, rfl, dynamicParabolic_inter_neg R A _⟩

theorem isRLeviOf_right (h : IsRelativeParabolicPartner R A K P Q) :
    IsRLeviOf R A (P ⊓ Q) Q := by
  rw [inf_comm]
  exact h.symm.isRLeviOf_left

theorem isRLevi (h : IsRelativeParabolicPartner R A K P Q) : IsRLevi R A (P ⊓ Q) := by
  obtain ⟨c, -, he⟩ := h.isRLeviOf_left
  exact ⟨c, he⟩

end IsRelativeParabolicPartner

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

/-- On the Levi the limit is the original point. -/
theorem limitMap_eq_self_of_mem_dynamicLevi (c : Cocharacter R (Spec[R] A))
    (x : dynamicParabolic R A c) (hl : x.val ∈ dynamicLevi R A c) :
    limitMap R A c x = x.val :=
  congrArg Subtype.val (limitRetract_of_mem_levi R A c ⟨x.val, hl⟩)

/-- The unipotent factor of x obtained from the limit retraction. -/
theorem inv_limitMap_mul_mem_dynamicUnipotent (c : Cocharacter R (Spec[R] A))
    (x : dynamicParabolic R A c) :
    (limitMap R A c x)⁻¹ * x.val ∈ dynamicUnipotent R A c := by
  have hl := limitMap_mem_dynamicLevi R A c x
  let y : dynamicParabolic R A c :=
    ⟨limitMap R A c x, dynamicLevi_le_dynamicParabolic R A c hl⟩
  refine (mem_dynamicUnipotent_iff R A c _).mpr ⟨(y⁻¹ * x).property, ?_⟩
  change limitMap R A c (y⁻¹ * x) = 1
  rw [map_mul, map_inv, limitMap_eq_self_of_mem_dynamicLevi c y hl]
  exact inv_mul_cancel _

/-- A criterion for fitting an intersection into a particular Levi. For arbitrary
Q it is enough that the limit stays in Q and the kernel meets Q trivially.
This splits the geometric step into two separate obligations. -/
theorem dynamicParabolic_inf_le_dynamicLevi_iff (c : Cocharacter R (Spec[R] A)) :
    dynamicParabolic R A c ⊓ Q ≤ dynamicLevi R A c ↔
      dynamicUnipotent R A c ⊓ Q = ⊥ ∧
      ∀ x : dynamicParabolic R A c, x.val ∈ Q → limitMap R A c x ∈ Q := by
  constructor
  · intro h
    constructor
    · apply bot_unique
      rintro g ⟨hu, hq⟩
      have hl := h (show g ∈ dynamicParabolic R A c ⊓ Q from
        ⟨dynamicUnipotent_le_dynamicParabolic R A c hu, hq⟩)
      rw [← dynamicLevi_inf_dynamicUnipotent R A c]
      exact ⟨hl, hu⟩
    · intro x hq
      have hl : x.val ∈ dynamicLevi R A c := h ⟨x.property, hq⟩
      rwa [limitMap_eq_self_of_mem_dynamicLevi c x hl]
  · rintro ⟨hu, hs⟩ g ⟨hp, hq⟩
    let x : dynamicParabolic R A c := ⟨g, hp⟩
    have h1 : (limitMap R A c x)⁻¹ * g ∈ dynamicUnipotent R A c ⊓ Q :=
      ⟨inv_limitMap_mul_mem_dynamicUnipotent c x, Q.mul_mem (Q.inv_mem (hs x hq)) hq⟩
    rw [hu, Subgroup.mem_bot, inv_mul_eq_one] at h1
    exact h1 ▸ limitMap_mem_dynamicLevi R A c x

/-- The Levi does not depend on the sign of the cocharacter. -/
theorem dynamicLevi_neg (c : Cocharacter R (Spec[R] A)) :
    dynamicLevi R A c.neg = dynamicLevi R A c := by
  rw [← dynamicParabolic_inter_neg, Cocharacter.neg_involutive R _, inf_comm,
    dynamicParabolic_inter_neg]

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
