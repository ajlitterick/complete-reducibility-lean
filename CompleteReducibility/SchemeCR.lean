import CompleteReducibility.DynamicScheme
import CompleteReducibility.SubgroupOrder
import CompleteReducibility.RelativeCR

/-!
# Complete reducibility for closed subgroup schemes

In `GCR` and `RelativeCR` a "subgroup `H` of `G`" is an abstract subgroup of the group of rational
points `G(R)`, and `P_λ`, `L_λ` are subgroups of `G(R)` too. Over an algebraically closed field
this matches the literature, where a closed subgroup is identified with its points, but over other
bases it is the wrong notion.

Here `H` is a closed subgroup scheme of the affine group scheme `G = Spec A`, the dynamic
subgroups are the closed subgroup schemes `dynamicParabolicScheme`, `dynamicLeviScheme`,
`dynamicUnipotentScheme` of `CompleteReducibility.DynamicScheme`, and containment is
containment of closed subschemes (`CompleteReducibility.SubgroupOrder`).

## Definitions (all in the namespace `ClosedSubgroupScheme`)

* `IsGCompletelyReducible R A H`, `IsGIrreducible R A H`: Serre's notions.
* `IsRelativelyGCompletelyReducible R A K H`, `IsRelativelyGIrreducible R A K H`: Definition 2.1
  of Attenborough–Bate–Gruchot–Litterick–Röhrle, *On relative complete reducibility*,
  Q. J. Math. 71 (2020).

Equality `P_λ = P_ν` of closed subgroup schemes is expressed as containment in both directions,
because `ClosedSubgroupScheme` is only preordered.

## Comparison with the definitions on points

Let `k` be an algebraically closed field and let `H` be reduced and locally of finite type over
`k`.

* `le_dynamicParabolicScheme_iff`, `le_dynamicLeviScheme_iff`, `le_dynamicUnipotentScheme_iff`:
  `H ≤ P_λ` as schemes if and only if `H(k) ≤ P_λ(k)`, and likewise for `L_λ`, `U_λ`.
* `IsRelativelyGCompletelyReducible.pointsSubgroup` etc.: the scheme-theoretic notions imply the
  notions on points for `H(k)`.
* `isRelativelyGCompletelyReducible_iff_pointsSubgroup` etc.: they are equivalent if moreover the
  schemes `P_λ` are reduced (`DynamicParabolicsReduced`).

The last hypothesis is needed to pass from `P_λ(k) = P_ν(k)` to `P_λ = P_ν`. For smooth `G` the
scheme `P_λ` is smooth, hence reduced (Conrad–Gabber–Prasad, *Pseudo-reductive groups*,
Proposition 2.1.8), but that theorem is not formalised here, so the hypothesis is explicit.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

namespace ClosedSubgroupScheme

section Definitions

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- **`G`-complete reducibility** of a closed subgroup scheme `H` of `G`: whenever `H` lies in
the subgroup scheme `P_λ` there is a cocharacter `ν` with `P_λ = P_ν` and `H ≤ L_ν`. -/
def IsGCompletelyReducible (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R))) : Prop :=
  ∀ c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)), H ≤ dynamicParabolicScheme R A c →
    ∃ ν : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)),
      dynamicParabolicScheme R A c ≤ dynamicParabolicScheme R A ν ∧
      dynamicParabolicScheme R A ν ≤ dynamicParabolicScheme R A c ∧
      H ≤ dynamicLeviScheme R A ν

/-- **`G`-irreducibility** of a closed subgroup scheme: `H ≤ P_λ` forces `P_λ = G`. -/
def IsGIrreducible (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R))) : Prop :=
  ∀ c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)), H ≤ dynamicParabolicScheme R A c →
    top _ ≤ dynamicParabolicScheme R A c

/-- **Relative `G`-complete reducibility** of a closed subgroup scheme `H` of `G` with respect to
a closed subgroup scheme `K` (Definition 2.1 of Attenborough–Bate–Gruchot–Litterick–Röhrle): for
every `λ ∈ Y(K)` with `H ≤ P_λ` there is `ν ∈ Y(K)` with `P_λ = P_ν` and `H ≤ L_ν`. -/
def IsRelativelyGCompletelyReducible
    (K H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R))) : Prop :=
  ∀ c : Cocharacter R K.carrier, H ≤ dynamicParabolicScheme R A (K.cocharacter R c) →
    ∃ ν : Cocharacter R K.carrier,
      dynamicParabolicScheme R A (K.cocharacter R c) ≤
        dynamicParabolicScheme R A (K.cocharacter R ν) ∧
      dynamicParabolicScheme R A (K.cocharacter R ν) ≤
        dynamicParabolicScheme R A (K.cocharacter R c) ∧
      H ≤ dynamicLeviScheme R A (K.cocharacter R ν)

/-- **Relative `G`-irreducibility** with respect to `K`: `H ≤ P_λ` with `λ ∈ Y(K)` forces
`P_λ = G`. -/
def IsRelativelyGIrreducible
    (K H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R))) : Prop :=
  ∀ c : Cocharacter R K.carrier, H ≤ dynamicParabolicScheme R A (K.cocharacter R c) →
    top _ ≤ dynamicParabolicScheme R A (K.cocharacter R c)

variable {R A}

/-- A relatively `G`-irreducible subgroup scheme is relatively `G`-completely reducible. -/
theorem IsRelativelyGIrreducible.isRelativelyGCompletelyReducible
    {K H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R))}
    (h : IsRelativelyGIrreducible R A K H) : IsRelativelyGCompletelyReducible R A K H := by
  intro c hc
  have hP := h c hc
  have htriv : top _ ≤ dynamicLeviScheme R A (K.cocharacter R (trivialCocharacter R K.carrier)) := by
    rw [K.cocharacter_trivial]
    refine (le_ofHopfIdeal_iff _ _).mpr fun a ha => ?_
    rw [dynamicLeviIdeal_trivial] at ha
    rw [(Submodule.mem_bot A).mp ha, map_zero]
  have htrivP : top _ ≤
      dynamicParabolicScheme R A (K.cocharacter R (trivialCocharacter R K.carrier)) := by
    rw [K.cocharacter_trivial]
    refine (le_ofHopfIdeal_iff _ _).mpr fun a ha => ?_
    rw [dynamicParabolicIdeal_trivial] at ha
    rw [(Submodule.mem_bot A).mp ha, map_zero]
  exact ⟨trivialCocharacter R K.carrier, (le_top_group _).trans htrivP, (le_top_group _).trans hP,
    (le_top_group _).trans htriv⟩

/-- `L_λ ≤ P_λ` as closed subgroup schemes. -/
lemma dynamicLeviScheme_le_dynamicParabolicScheme
    (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    dynamicLeviScheme R A c ≤ dynamicParabolicScheme R A c :=
  (ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr (dynamicParabolicIdeal_le_dynamicLeviIdeal R A c)

/-- `U_λ ≤ P_λ` as closed subgroup schemes. -/
lemma dynamicUnipotentScheme_le_dynamicParabolicScheme
    (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    dynamicUnipotentScheme R A c ≤ dynamicParabolicScheme R A c :=
  (ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr (dynamicParabolicIdeal_le_dynamicUnipotentIdeal R A c)

end Definitions

/-! ### Comparison with rational points over an algebraically closed field -/

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

section Containment

variable (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)))
  [IsReduced H.carrier.left] [LocallyOfFiniteType H.carrier.hom]
  (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

/-- For reduced `H` of finite type over an algebraically closed field, `H ≤ P_λ` as schemes if
and only if `H(k) ≤ P_λ(k)`. -/
theorem le_dynamicParabolicScheme_iff :
    H ≤ dynamicParabolicScheme k A c ↔ H.pointsSubgroup (baseSpec k) ≤ dynamicParabolic k A c := by
  rw [← dynamicParabolicScheme_pointsSubgroup]
  exact le_ofHopfIdeal_iff_pointsSubgroup_le H _

/-- For reduced `H` of finite type over an algebraically closed field, `H ≤ L_λ` as schemes if
and only if `H(k) ≤ L_λ(k)`. -/
theorem le_dynamicLeviScheme_iff :
    H ≤ dynamicLeviScheme k A c ↔ H.pointsSubgroup (baseSpec k) ≤ dynamicLevi k A c := by
  rw [← dynamicLeviScheme_pointsSubgroup]
  exact le_ofHopfIdeal_iff_pointsSubgroup_le H _

/-- For reduced `H` of finite type over an algebraically closed field, `H ≤ U_λ` as schemes if
and only if `H(k) ≤ U_λ(k)`. -/
theorem le_dynamicUnipotentScheme_iff :
    H ≤ dynamicUnipotentScheme k A c ↔
      H.pointsSubgroup (baseSpec k) ≤ dynamicUnipotent k A c := by
  rw [← dynamicUnipotentScheme_pointsSubgroup]
  exact le_ofHopfIdeal_iff_pointsSubgroup_le H _

end Containment

variable (k A) in
/-- The hypothesis that every dynamic parabolic subgroup scheme `P_λ` of `G = Spec A` is reduced.
For smooth `G` this holds, since `P_λ` is then smooth (Conrad–Gabber–Prasad, *Pseudo-reductive
groups*, Proposition 2.1.8); over an algebraically closed field this is the instance
`dynamicParabolicsReduced_of_isReduced` of `CompleteReducibility.Structure.ParabolicsReduced`. -/
class DynamicParabolicsReduced : Prop where
  isReduced : ∀ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
    IsReduced (dynamicParabolicScheme k A c).carrier.left

attribute [instance] DynamicParabolicsReduced.isReduced

/-- If the schemes `P_λ` are reduced, `P_λ ≤ P_ν` as schemes if and only if `P_λ(k) ≤ P_ν(k)`. -/
theorem dynamicParabolicScheme_le_iff [Algebra.FiniteType k A] [DynamicParabolicsReduced k A]
    (c ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    dynamicParabolicScheme k A c ≤ dynamicParabolicScheme k A ν ↔
      dynamicParabolic k A c ≤ dynamicParabolic k A ν := by
  rw [le_dynamicParabolicScheme_iff, dynamicParabolicScheme_pointsSubgroup]

/-- If the schemes `P_λ` are reduced, `P_λ = P_ν` as schemes (containment both ways) if and only
if `P_λ(k) = P_ν(k)`. -/
theorem dynamicParabolicScheme_le_and_le_iff [Algebra.FiniteType k A]
    [DynamicParabolicsReduced k A] (c ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    (dynamicParabolicScheme k A c ≤ dynamicParabolicScheme k A ν ∧
      dynamicParabolicScheme k A ν ≤ dynamicParabolicScheme k A c) ↔
      dynamicParabolic k A c = dynamicParabolic k A ν := by
  rw [dynamicParabolicScheme_le_iff, dynamicParabolicScheme_le_iff, le_antisymm_iff]

section Points

variable {K H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))}
  [IsReduced H.carrier.left] [LocallyOfFiniteType H.carrier.hom]

omit [IsAlgClosed k] [IsReduced H.carrier.left] [LocallyOfFiniteType H.carrier.hom] in
private lemma parabolic_points_eq {c ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (h₁ : dynamicParabolicScheme k A c ≤ dynamicParabolicScheme k A ν)
    (h₂ : dynamicParabolicScheme k A ν ≤ dynamicParabolicScheme k A c) :
    dynamicParabolic k A c = dynamicParabolic k A ν := by
  have e₁ := pointsSubgroup_mono h₁ (baseSpec k)
  have e₂ := pointsSubgroup_mono h₂ (baseSpec k)
  rw [dynamicParabolicScheme_pointsSubgroup, dynamicParabolicScheme_pointsSubgroup] at e₁ e₂
  exact le_antisymm e₁ e₂

/-- A reduced closed subgroup scheme `H` of finite type over an algebraically closed field that is
relatively `G`-completely reducible with respect to `K` has `H(k)` relatively `G`-completely
reducible with respect to `K` in the sense of `GroupScheme.IsRelativelyGCompletelyReducible`. -/
theorem IsRelativelyGCompletelyReducible.pointsSubgroup
    (h : IsRelativelyGCompletelyReducible k A K H) :
    GroupScheme.IsRelativelyGCompletelyReducible k A K (H.pointsSubgroup (baseSpec k)) := by
  intro c hc
  obtain ⟨ν, h₁, h₂, hL⟩ := h c ((le_dynamicParabolicScheme_iff H _).mpr hc)
  exact ⟨ν, parabolic_points_eq h₁ h₂, (le_dynamicLeviScheme_iff H _).mp hL⟩

/-- Over an algebraically closed field, for `H` reduced of finite type and reduced `P_λ`, the
scheme-theoretic and point-theoretic notions of relative `G`-complete reducibility agree. -/
theorem isRelativelyGCompletelyReducible_iff_pointsSubgroup [Algebra.FiniteType k A]
    [DynamicParabolicsReduced k A] :
    IsRelativelyGCompletelyReducible k A K H ↔
      GroupScheme.IsRelativelyGCompletelyReducible k A K (H.pointsSubgroup (baseSpec k)) := by
  refine ⟨fun h => h.pointsSubgroup, fun h c hc => ?_⟩
  obtain ⟨ν, hP, hL⟩ := h c ((le_dynamicParabolicScheme_iff H _).mp hc)
  obtain ⟨h₁, h₂⟩ := (dynamicParabolicScheme_le_and_le_iff _ _).mpr hP
  exact ⟨ν, h₁, h₂, (le_dynamicLeviScheme_iff H _).mpr hL⟩

/-- The scheme-theoretic notion of `G`-complete reducibility implies the notion on points. -/
theorem IsGCompletelyReducible.pointsSubgroup (h : IsGCompletelyReducible k A H) :
    GroupScheme.IsGCompletelyReducible k A (H.pointsSubgroup (baseSpec k)) := by
  intro c hc
  obtain ⟨ν, h₁, h₂, hL⟩ := h c ((le_dynamicParabolicScheme_iff H _).mpr hc)
  exact ⟨_, ⟨ν, parabolic_points_eq h₁ h₂, rfl⟩, (le_dynamicLeviScheme_iff H _).mp hL⟩

/-- Over an algebraically closed field, for `H` reduced of finite type and reduced `P_λ`, the
scheme-theoretic and point-theoretic notions of `G`-complete reducibility agree. -/
theorem isGCompletelyReducible_iff_pointsSubgroup [Algebra.FiniteType k A]
    [DynamicParabolicsReduced k A] :
    IsGCompletelyReducible k A H ↔
      GroupScheme.IsGCompletelyReducible k A (H.pointsSubgroup (baseSpec k)) := by
  refine ⟨fun h => h.pointsSubgroup, fun h c hc => ?_⟩
  obtain ⟨L, ⟨ν, hP, rfl⟩, hL⟩ := h c ((le_dynamicParabolicScheme_iff H _).mp hc)
  obtain ⟨h₁, h₂⟩ := (dynamicParabolicScheme_le_and_le_iff _ _).mpr hP
  exact ⟨ν, h₁, h₂, (le_dynamicLeviScheme_iff H _).mpr hL⟩

omit [IsReduced H.carrier.left] [LocallyOfFiniteType H.carrier.hom] in
private lemma top_le_parabolic_iff [IsReduced (Spec ↧A)] [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    top _ ≤ dynamicParabolicScheme k A c ↔ dynamicParabolic k A c = ⊤ := by
  have : IsReduced (top ((Spec ↧A).asOver (Spec ↧k))).carrier.left := ‹IsReduced (Spec ↧A)›
  have : LocallyOfFiniteType (top ((Spec ↧A).asOver (Spec ↧k))).carrier.hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (RingHom.finiteType_algebraMap).mpr ‹_›
  rw [le_dynamicParabolicScheme_iff, top_pointsSubgroup, top_le_iff]

/-- Over an algebraically closed field, for reduced `G` of finite type and `H` reduced of finite
type, the scheme-theoretic and point-theoretic notions of relative `G`-irreducibility agree. -/
theorem isRelativelyGIrreducible_iff_pointsSubgroup [IsReduced (Spec ↧A)]
    [Algebra.FiniteType k A] :
    IsRelativelyGIrreducible k A K H ↔
      GroupScheme.IsRelativelyGIrreducible k A K (H.pointsSubgroup (baseSpec k)) := by
  refine forall_congr' fun c => ?_
  rw [le_dynamicParabolicScheme_iff, top_le_parabolic_iff]

/-- Over an algebraically closed field, for reduced `G` of finite type and `H` reduced of finite
type, the scheme-theoretic and point-theoretic notions of `G`-irreducibility agree. -/
theorem isGIrreducible_iff_pointsSubgroup [IsReduced (Spec ↧A)] [Algebra.FiniteType k A] :
    IsGIrreducible k A H ↔ GroupScheme.IsGIrreducible k A (H.pointsSubgroup (baseSpec k)) := by
  refine forall_congr' fun c => ?_
  rw [le_dynamicParabolicScheme_iff, top_le_parabolic_iff]

end Points

end AlgClosed

end ClosedSubgroupScheme

end GroupScheme

end AlgebraicGeometry
