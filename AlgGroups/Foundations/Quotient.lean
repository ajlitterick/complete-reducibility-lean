/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Action
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Quotients of group schemes by closed subgroup schemes

Let `G` be a group scheme over an arbitrary base scheme `S` and `H` a closed subgroup scheme.
A morphism `π : G ⟶ X` of `S`-schemes *is the quotient `G/H`* (`GroupScheme.IsQuotient H π`) if it
is flat, surjective and locally of finite presentation, and two `T`-points `g`, `h` of `G` have the
same image in `X` if and only if `g⁻¹h ∈ H(T)`, for every `S`-scheme `T`. The existence of a
quotient is not discussed here; everything below holds for any such `π`:

* the universal property `IsQuotient.existsUnique_desc` and uniqueness `IsQuotient.existsUnique_iso`;
* the action `IsQuotient.action` of `G` on `X` by left translation, characterised by
  `g • π(h) = π(gh)` (`IsQuotient.smulPoints_comp`, `IsQuotient.eq_action`);
* `X` is separated over `S` (`IsQuotient.isSeparated`), because `H` is closed in `G`;
* `H` is the scheme-theoretic stabiliser of the base point (`IsQuotient.smulPoints_basePoint_iff`);
* change of base point (`IsQuotient.translate`, `IsQuotient.action_translate`);
* if `V × H ⟶ G`, `(v, h) ↦ vh`, is an open immersion, then so is `V ⟶ G/H`
  (`IsQuotient.isOpenImmersion_comp`).

The proofs use descent along morphisms that are flat, surjective and locally of finite presentation.

We also record that, over an algebraically closed field `k`, an open subset of a scheme locally of
finite type over `k` which contains every `k`-point is the whole scheme
(`opens_eq_top_of_forall_point_mem`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry

/-- Let `X` be locally of finite type over an algebraically closed field `k`. An open subset of `X`
containing the image of every `k`-point is all of `X`: the closed points of `X` are the `k`-points,
and they are dense in every closed subset as `X` is a Jacobson space. -/
theorem opens_eq_top_of_forall_point_mem {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec ↧k) [LocallyOfFiniteType f] (U : X.Opens)
    (h : ∀ p : Spec ↧k ⟶ X, p ≫ f = 𝟙 _ → p (IsLocalRing.closedPoint k) ∈ U) : U = ⊤ := by
  have := LocallyOfFiniteType.jacobsonSpace f
  have hZ : IsClosed (U : Set X)ᶜ := U.isOpen.isClosed_compl
  have h0 : (U : Set X)ᶜ ∩ closedPoints X = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx.1 ?_
    have := h (pointOfClosedPoint f x hx.2) (pointOfClosedPoint_comp f x hx.2)
    exact pointOfClosedPoint_apply f x hx.2 (IsLocalRing.closedPoint k) ▸ this
  have h1 := closure_inter_closedPoints hZ
  rw [h0, closure_empty] at h1
  exact TopologicalSpace.Opens.ext (Set.compl_empty_iff.mp h1.symm)

namespace GroupScheme

/-- `opens_eq_top_of_forall_point_mem` for the `k`-points `Spec k ⟶ X` in the category of
`k`-schemes. -/
theorem opens_eq_top_of_forall_kPoints_mem {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec ↧k)} [LocallyOfFiniteType X.hom] (U : X.left.Opens)
    (h : ∀ x : kPoints X, x.left (IsLocalRing.closedPoint k) ∈ U) : U = ⊤ :=
  opens_eq_top_of_forall_point_mem X.hom U fun p hp => h (Over.homMk p hp)

variable {S : Scheme.{u}}

/-- A square of `S`-schemes which is cartesian on `T`-points is cartesian. -/
private theorem isPullback_of_points {P X Y Z : Over S} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (w : fst ≫ f = snd ≫ g)
    (hex : ∀ {T : Over S} (a : T ⟶ X) (b : T ⟶ Y), a ≫ f = b ≫ g →
      ∃ l : T ⟶ P, l ≫ fst = a ∧ l ≫ snd = b)
    (huniq : ∀ {T : Over S} (l m : T ⟶ P), l ≫ fst = m ≫ fst → l ≫ snd = m ≫ snd → l = m) :
    IsPullback fst snd f g :=
  ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => (hex s.fst s.snd s.condition).choose)
    (fun s => (hex s.fst s.snd s.condition).choose_spec.1)
    (fun s => (hex s.fst s.snd s.condition).choose_spec.2)
    fun s _ h1 h2 => huniq _ _ (h1.trans (hex s.fst s.snd s.condition).choose_spec.1.symm)
      (h2.trans (hex s.fst s.snd s.condition).choose_spec.2.symm)⟩⟩

/-- Descent of morphisms along an epimorphism `p` of `S`-schemes which is an effective epimorphism
of schemes: `f` factors through `p` as soon as it identifies the `T`-points identified by `p`. -/
private theorem exists_desc {Y X Z : Over S} (p : Y ⟶ X) [EffectiveEpi p.left] (f : Y ⟶ Z)
    (hf : ∀ {T : Over S} (a b : T ⟶ Y), a ≫ p = b ≫ p → a ≫ f = b ≫ f) :
    ∃ φ : X ⟶ Z, p ≫ φ = f := by
  have key : ∀ {T : Scheme.{u}} (a b : T ⟶ Y.left), a ≫ p.left = b ≫ p.left →
      a ≫ f.left = b ≫ f.left := by
    intro T a b hab
    have hw : b ≫ Y.hom = a ≫ Y.hom := by
      rw [← Over.w p, reassoc_of% hab]
    let a' : Over.mk (a ≫ Y.hom) ⟶ Y := Over.homMk a rfl
    let b' : Over.mk (a ≫ Y.hom) ⟶ Y := Over.homMk b hw
    have h1 : a' ≫ p = b' ≫ p := by ext1; exact hab
    exact congrArg CommaMorphism.left (hf a' b' h1)
  have hd : p.left ≫ EffectiveEpi.desc p.left f.left key = f.left := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk (EffectiveEpi.desc p.left f.left key) ?_, ?_⟩
  · rw [← cancel_epi p.left, reassoc_of% hd]; simp
  · ext1; exact hd

/-- Being universally closed descends along flat surjective morphisms locally of finite
presentation. -/
private theorem descendsAlong_universallyClosed :
    MorphismProperty.DescendsAlong @UniversallyClosed.{u}
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  have h : ∀ (P : MorphismProperty Scheme.{u})
      [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] [IsZariskiLocalAtTarget P],
      P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    fun _ _ _ => inferInstance
  exact h _

section Quotient

variable {G : Over S} [GrpObj G]

/-- `π : G ⟶ X` **is the quotient `G/H`**: it is an fppf cover and its fibres on `T`-points are
exactly the cosets `gH(T)`, for every `S`-scheme `T` (i.e. `G × H ≅ G ×_X G`). -/
structure IsQuotient (H : ClosedSubgroupScheme G) {X : Over S} (π : G ⟶ X) : Prop where
  flat : Flat π.left
  surjective : Surjective π.left
  locallyOfFinitePresentation : LocallyOfFinitePresentation π.left
  comp_eq_comp_iff : ∀ {T : Over S} (g h : Points G T),
    g ≫ π = h ≫ π ↔ g⁻¹ * h ∈ H.pointsSubgroup T

namespace IsQuotient

variable {H : ClosedSubgroupScheme G} {X : Over S} {π : G ⟶ X}

/-- The quotient morphism is an effective epimorphism of schemes. -/
theorem effEpi (hq : IsQuotient H π) : EffectiveEpi π.left := by
  have := hq.flat; have := hq.surjective; have := hq.locallyOfFinitePresentation; infer_instance

/-- The quotient morphism is an epimorphism of `S`-schemes. -/
theorem epi (hq : IsQuotient H π) : Epi π := by
  have := hq.effEpi; have : Epi π.left := inferInstance; exact Over.epi_of_epi_left π

/-- **Universal property**: an `H`-invariant morphism `f : G ⟶ Z` factors uniquely through `π`. -/
theorem existsUnique_desc (hq : IsQuotient H π) {Z : Over S} (f : G ⟶ Z)
    (hf : ∀ {T : Over S} (g h : Points G T), h ∈ H.pointsSubgroup T → (g * h) ≫ f = g ≫ f) :
    ∃! φ : X ⟶ Z, π ≫ φ = f := by
  have := hq.effEpi
  have := hq.epi
  obtain ⟨φ, hφ⟩ := exists_desc π f fun a b hab => by
    have h3 := hf a _ ((hq.comp_eq_comp_iff a b).mp hab)
    rw [mul_inv_cancel_left] at h3
    exact h3.symm
  exact ⟨φ, hφ, fun ψ hψ => by rw [← cancel_epi π, hψ, hφ]⟩

/-- A quotient morphism is invariant under right translation by `H`. -/
theorem mul_comp (hq : IsQuotient H π) {T : Over S} (g h : Points G T)
    (hh : h ∈ H.pointsSubgroup T) : (g * h) ≫ π = g ≫ π :=
  ((hq.comp_eq_comp_iff _ _).mpr (by rwa [inv_mul_cancel_left])).symm

/-- **Uniqueness** of the quotient. -/
theorem existsUnique_iso (hq : IsQuotient H π) {X' : Over S} {π' : G ⟶ X'}
    (hq' : IsQuotient H π') : ∃! e : X ≅ X', π ≫ e.hom = π' := by
  have := hq.epi
  have := hq'.epi
  obtain ⟨a, ha, -⟩ := hq.existsUnique_desc π' hq'.mul_comp
  obtain ⟨b, hb, -⟩ := hq'.existsUnique_desc π hq.mul_comp
  refine ⟨⟨a, b, ?_, ?_⟩, ha, fun e he => ?_⟩
  · rw [← cancel_epi π, reassoc_of% ha, hb, Category.comp_id]
  · rw [← cancel_epi π', reassoc_of% hb, ha, Category.comp_id]
  · ext1
    rw [← cancel_epi π, he, ha]

/-- The base change `Y × G ⟶ Y × X` of the quotient morphism is an fppf cover. -/
theorem fppf_whisker (hq : IsQuotient H π) (Y : Over S) :
    Flat (Y ◁ π).left ∧ Surjective (Y ◁ π).left ∧ LocallyOfFinitePresentation (Y ◁ π).left := by
  have := hq.flat; have := hq.surjective; have := hq.locallyOfFinitePresentation
  have hpb : IsPullback (Y ◁ π) (snd Y G) (snd Y X) π := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.fst ≫ fst _ _) s.snd) ?_ ?_ ?_⟩⟩
    · intro s
      have := s.condition
      apply CartesianMonoidalCategory.hom_ext <;> simp [this]
    · intro s; simp
    · intro s m h1 h2
      apply CartesianMonoidalCategory.hom_ext
      · simp [← h1]
      · simpa using h2
  have hpb' := hpb.map (Over.forget S)
  exact ⟨MorphismProperty.of_isPullback (P := @Flat) hpb'.flip ‹_›,
    MorphismProperty.of_isPullback (P := @Surjective) hpb'.flip ‹_›,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hpb'.flip ‹_›⟩

/-- `Y × G ⟶ Y × X` is an effective epimorphism of schemes. -/
private theorem effEpi_whisker (hq : IsQuotient H π) (Y : Over S) :
    EffectiveEpi (Y ◁ π).left := by
  obtain ⟨h1, h2, h3⟩ := hq.fppf_whisker Y
  infer_instance

/-- `Y × G ⟶ Y × X` is an epimorphism of `S`-schemes. -/
theorem epi_whisker (hq : IsQuotient H π) (Y : Over S) : Epi (Y ◁ π) := by
  have := hq.effEpi_whisker Y
  have : Epi (Y ◁ π).left := inferInstance
  exact Over.epi_of_epi_left _

/-- `(g, hH) ↦ ghH` is well defined. -/
private theorem exists_act (hq : IsQuotient H π) : ∃ a : G ⊗ X ⟶ X, G ◁ π ≫ a = μ[G] ≫ π := by
  have := hq.effEpi_whisker G
  refine exists_desc (G ◁ π) (μ[G] ≫ π) fun {T} a b hab => ?_
  have hmul : ∀ c : T ⟶ G ⊗ G, c ≫ μ[G] = (c ≫ fst G G : Points G T) * (c ≫ snd G G) := by
    intro c
    rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
  have h1 : a ≫ fst G G = b ≫ fst G G := by
    simpa using congrArg (· ≫ fst G X) hab
  have h2 : (a ≫ snd G G) ≫ π = (b ≫ snd G G) ≫ π := by
    simpa using congrArg (· ≫ snd G X) hab
  rw [← Category.assoc, ← Category.assoc, hmul, hmul, h1, hq.comp_eq_comp_iff, mul_inv_rev,
    mul_assoc, inv_mul_cancel_left, ← hq.comp_eq_comp_iff]
  exact h2

private theorem lift_comp_act {a : G ⊗ X ⟶ X} (ha : G ◁ π ≫ a = μ[G] ≫ π) {T : Over S}
    (g h : Points G T) : lift g (h ≫ π) ≫ a = (g * h) ≫ π := by
  have h1 : lift g (h ≫ π) = lift g h ≫ G ◁ π := by simp
  rw [h1, Category.assoc, ha, Hom.mul_def, Category.assoc]

/-- The action of `G` on `G/H` by left translation. -/
noncomputable def action (hq : IsQuotient H π) : Action G X where
  act := hq.exists_act.choose
  one_act := by
    have := hq.epi
    have h1 : π ≫ lift (toUnit X ≫ η[G]) (𝟙 X) = lift (1 : Points G G) (𝟙 G ≫ π) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc,
          toUnit_unique (π ≫ toUnit X) (toUnit G)]
        rfl
      · simp
    rw [← cancel_epi π, ← Category.assoc, h1, lift_comp_act hq.exists_act.choose_spec, one_mul,
      Category.id_comp, Category.comp_id]
  mul_act := by
    have := hq.epi_whisker (G ⊗ G)
    have hs := hq.exists_act.choose_spec
    let a : Points G ((G ⊗ G) ⊗ G) := fst _ _ ≫ fst _ _
    let b : Points G ((G ⊗ G) ⊗ G) := fst _ _ ≫ snd _ _
    let c : Points G ((G ⊗ G) ⊗ G) := snd _ _
    have h1 : (G ⊗ G) ◁ π ≫ (μ[G] ⊗ₘ 𝟙 X) = lift (a * b) (c ≫ π) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, whiskerLeft_fst_assoc, lift_fst, Hom.mul_def,
          ← comp_lift, lift_fst_snd, Category.comp_id]
      · simp [c]
    have h2 : (G ⊗ G) ◁ π ≫ (α_ G G X).hom ≫ (𝟙 G ⊗ₘ hq.exists_act.choose) =
        lift a (lift b (c ≫ π) ≫ hq.exists_act.choose) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [a]
      · simp only [Category.assoc, tensorHom_snd, lift_snd]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext <;> simp [b, c]
    rw [← cancel_epi ((G ⊗ G) ◁ π), reassoc_of% h1, lift_comp_act hs]
    have h3 := congrArg (· ≫ hq.exists_act.choose) h2
    simp only [Category.assoc] at h3
    rw [h3, lift_comp_act hs, lift_comp_act hs, mul_assoc]

/-- `g • (hH) = (gh)H` on `T`-points; this determines the action (`IsQuotient.eq_action`). -/
theorem smulPoints_comp (hq : IsQuotient H π) {T : Over S} (g h : Points G T) :
    hq.action.smulPoints g (h ≫ π) = (g * h) ≫ π :=
  lift_comp_act hq.exists_act.choose_spec g h

/-- The action by left translation is the only action of `G` on `G/H` with `g • (hH) = (gh)H`
on `T`-points. -/
theorem eq_action (hq : IsQuotient H π) (α : Action G X)
    (hα : ∀ {T : Over S} (g h : Points G T), α.smulPoints g (h ≫ π) = (g * h) ≫ π) :
    α = hq.action := by
  have := hq.epi_whisker G
  have key : α.act = hq.action.act := by
    have h1 : G ◁ π = lift (fst G G) (snd G G ≫ π) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← cancel_epi (G ◁ π), h1]
    exact (hα (fst G G) (snd G G)).trans (hq.smulPoints_comp _ _).symm
  cases α
  generalize hq.action = β at key
  cases β
  cases key
  rfl

/-- **`H` is the scheme-theoretic stabiliser of the base point.** -/
theorem smulPoints_basePoint_iff (hq : IsQuotient H π) {T : Over S} (g : Points G T) :
    hq.action.smulPoints g (toUnit T ≫ η[G] ≫ π) = toUnit T ≫ η[G] ≫ π ↔
      g ∈ H.pointsSubgroup T := by
  have h1 : toUnit T ≫ η[G] ≫ π = (1 : Points G T) ≫ π := by
    rw [← Category.assoc]; rfl
  rw [h1, hq.smulPoints_comp, mul_one, hq.comp_eq_comp_iff, mul_one, inv_mem_iff]

private theorem comp_rightTranslation {T : Over S} (x : Points G T) (g : kPoints G) :
    x ≫ lift (𝟙 G) (toUnit G ≫ g) ≫ μ[G] = x * (toUnit T ≫ g) := by
  rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc,
    toUnit_unique (x ≫ toUnit G) (toUnit T), Hom.mul_def]

private theorem isIso_rightTranslation (g : kPoints G) :
    IsIso (lift (𝟙 G) (toUnit G ≫ g) ≫ μ[G]) := by
  have h : ∀ a b : kPoints G, a * b = 1 → (lift (𝟙 G) (toUnit G ≫ a) ≫ μ[G]) ≫
      lift (𝟙 G) (toUnit G ≫ b) ≫ μ[G] = 𝟙 G := by
    intro a b hab
    have h1 := comp_rightTranslation (𝟙 G : Points G G) a
    rw [Category.id_comp] at h1
    rw [h1, comp_rightTranslation, mul_assoc, ← MonObj.comp_mul, hab, MonObj.comp_one, mul_one]
  exact ⟨lift (𝟙 G) (toUnit G ≫ g⁻¹) ≫ μ[G], h _ _ (mul_inv_cancel g), h _ _ (inv_mul_cancel g)⟩

/-- Change of base point: `x ↦ π(xg)` exhibits `X` as `G/H'` when `H' = gHg⁻¹` on points. -/
theorem translate (hq : IsQuotient H π) (g : kPoints G) (H' : ClosedSubgroupScheme G)
    (h : ∀ (T : Over S) (x : Points G T), x ∈ H'.pointsSubgroup T ↔
      (toUnit T ≫ g)⁻¹ * x * (toUnit T ≫ g) ∈ H.pointsSubgroup T) :
    IsQuotient H' (lift (𝟙 G) (toUnit G ≫ g) ≫ μ[G] ≫ π) := by
  have := hq.flat; have := hq.surjective; have := hq.locallyOfFinitePresentation
  have := isIso_rightTranslation g
  have hl : (lift (𝟙 G) (toUnit G ≫ g) ≫ μ[G] ≫ π).left =
      (lift (𝟙 G) (toUnit G ≫ g) ≫ μ[G]).left ≫ π.left := by
    rw [← Over.comp_left, Category.assoc]
  have : IsIso (lift (𝟙 G) (toUnit G ≫ g) ≫ μ[G]).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (lift (𝟙 G) (toUnit G ≫ g) ≫ μ[G])))
  refine ⟨?_, ?_, ?_, fun {T} x y => ?_⟩
  · rw [hl]; infer_instance
  · rw [hl]; infer_instance
  · rw [hl]; infer_instance
  · have hc : ∀ z : Points G T, z ≫ lift (𝟙 G) (toUnit G ≫ g) ≫ μ[G] ≫ π =
        (z * (toUnit T ≫ g)) ≫ π := by
      intro z
      rw [← comp_rightTranslation]
      simp only [Category.assoc]
    rw [hc, hc, hq.comp_eq_comp_iff, h]
    simp only [mul_inv_rev, mul_assoc]

/-- The action does not depend on the base point. -/
theorem action_translate (hq : IsQuotient H π) (g : kPoints G) (H' : ClosedSubgroupScheme G)
    (hq' : IsQuotient H' (lift (𝟙 G) (toUnit G ≫ g) ≫ μ[G] ≫ π)) :
    hq'.action = hq.action := by
  refine (hq'.eq_action hq.action fun {T} x y => ?_).symm
  have hc : ∀ z : Points G T, z ≫ lift (𝟙 G) (toUnit G ≫ g) ≫ μ[G] ≫ π =
      (z * (toUnit T ≫ g)) ≫ π := by
    intro z
    rw [← comp_rightTranslation]
    simp only [Category.assoc]
  rw [hc, hc, hq.smulPoints_comp, mul_assoc]

/-- For `i : V ⟶ G`, the square with sides `V × H ⟶ G`, `(v, h) ↦ i(v)h`, and `V ⟶ G/H` is
cartesian. -/
theorem cellPullback (hq : IsQuotient H π) {V : Over S} (i : V ⟶ G) :
    IsPullback (fst V H.carrier) ((i ⊗ₘ H.incl) ≫ μ[G]) (i ≫ π) π := by
  have hm : ∀ {T : Over S} (v : T ⟶ V) (h : T ⟶ H.carrier),
      lift v h ≫ (i ⊗ₘ H.incl) ≫ μ[G] = (v ≫ i : Points G T) * (h ≫ H.incl : Points G T) := by
    intro T v h
    rw [← Category.assoc, lift_map]; rfl
  have hcond : fst V H.carrier ≫ i ≫ π = ((i ⊗ₘ H.incl) ≫ μ[G]) ≫ π := by
    have h1 := hm (fst V H.carrier) (snd V H.carrier)
    rw [lift_fst_snd, Category.id_comp] at h1
    rw [h1, ← Category.assoc, hq.comp_eq_comp_iff, inv_mul_cancel_left]
    exact ⟨snd V H.carrier, rfl⟩
  have hex : ∀ s : PullbackCone (i ≫ π) π, ∃ h : Points H.carrier s.pt,
      h ≫ H.incl = (s.fst ≫ i : Points G s.pt)⁻¹ * s.snd := fun s => by
    have := s.condition
    rw [← Category.assoc, hq.comp_eq_comp_iff] at this
    exact this
  refine ⟨⟨hcond⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift s.fst (hex s).choose) ?_ ?_ ?_⟩⟩
  · intro s; simp
  · intro s
    rw [hm, (hex s).choose_spec, mul_inv_cancel_left]
  · intro s m h1 h2
    have hi : Mono H.incl := by
      have : Mono H.incl.left := inferInstance
      exact Over.mono_of_mono_left _
    have h3 := hm (m ≫ fst _ _) (m ≫ snd _ _)
    rw [← comp_lift, lift_fst_snd, Category.comp_id, h2, h1] at h3
    apply CartesianMonoidalCategory.hom_ext
    · simpa using h1
    · rw [lift_snd, ← cancel_mono H.incl, (hex s).choose_spec, h3, inv_mul_cancel_left]

/-- The square expressing that `(g, h)` maps into the diagonal of `G/H` iff `g⁻¹h ∈ H`. -/
private theorem isPullback_diagonal (hq : IsQuotient H π) :
    IsPullback (lift (fst G H.carrier) ((𝟙 G ⊗ₘ H.incl) ≫ μ[G])) (fst G H.carrier ≫ π)
      (π ⊗ₘ π) (lift (𝟙 X) (𝟙 X)) := by
  have hpb := hq.cellPullback (𝟙 G)
  rw [Category.id_comp] at hpb
  refine isPullback_of_points ?_ (fun {T} a b hab => ?_) (fun l m h1 h2 => ?_)
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa using hpb.w.symm
  · have h1 : (a ≫ fst G G) ≫ π = b := by simpa using congrArg (· ≫ fst X X) hab
    have h2 : (a ≫ snd G G) ≫ π = b := by simpa using congrArg (· ≫ snd X X) hab
    refine ⟨hpb.lift _ _ (h1.trans h2.symm), ?_, ?_⟩
    · rw [comp_lift, hpb.lift_fst, hpb.lift_snd, ← comp_lift, lift_fst_snd, Category.comp_id]
    · rw [← Category.assoc, hpb.lift_fst, h1]
  · rw [comp_lift, comp_lift] at h1
    refine hpb.hom_ext ?_ ?_
    · simpa using congrArg (· ≫ fst G G) h1
    · simpa using congrArg (· ≫ snd G G) h1

/-- `G × H ⟶ G × G`, `(g, h) ↦ (g, gh)`, is a closed immersion: it is the base change of the
inclusion of `H` along `(g, h) ↦ g⁻¹h`. -/
private theorem isClosedImmersion_shear (H : ClosedSubgroupScheme G) :
    IsClosedImmersion (lift (fst G H.carrier) ((𝟙 G ⊗ₘ H.incl) ≫ μ[G])).left := by
  have hm : (𝟙 G ⊗ₘ H.incl) ≫ μ[G] =
      (fst G H.carrier : Points G _) * (snd G H.carrier ≫ H.incl) := by
    rw [Hom.mul_def]
    congr 1
  have hi : Mono H.incl := by
    have : Mono H.incl.left := inferInstance
    exact Over.mono_of_mono_left _
  have hpb : IsPullback (lift (fst G H.carrier) ((𝟙 G ⊗ₘ H.incl) ≫ μ[G])) (snd G H.carrier)
      ((fst G G : Points G (G ⊗ G))⁻¹ * snd G G) H.incl := by
    refine isPullback_of_points ?_ (fun {T} a b hab => ?_) (fun l m h1 h2 => ?_)
    · rw [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, hm, inv_mul_cancel_left]
    · rw [MonObj.comp_mul, GrpObj.comp_inv] at hab
      refine ⟨lift (a ≫ fst G G) b, ?_, by simp⟩
      rw [hm, comp_lift, MonObj.comp_mul, ← Category.assoc, lift_fst, lift_snd, ← hab,
        mul_inv_cancel_left, ← comp_lift, lift_fst_snd, Category.comp_id]
    · apply CartesianMonoidalCategory.hom_ext
      · simpa using congrArg (· ≫ fst G G) h1
      · exact h2
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (hpb.map (Over.forget S)).flip
    (inferInstanceAs (IsClosedImmersion H.incl.left))

/-- `G/H` is separated: the pullback of its diagonal along the fppf cover `G × G ⟶ G/H × G/H` is
`{(g, h) | g⁻¹h ∈ H}`, which is closed. -/
theorem isSeparated (hq : IsQuotient H π) : IsSeparated X.hom := by
  have hcov : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation :
      MorphismProperty Scheme.{u}) (π ⊗ₘ π).left := by
    obtain ⟨a1, a2, a3⟩ := hq.fppf_whisker X
    obtain ⟨b1, b2, b3⟩ := hq.fppf_whisker G
    have hb : (π ▷ G).left = (β_ G G).hom.left ≫ (G ◁ π).left ≫ (β_ G X).hom.left := by
      rw [← Over.comp_left, ← Over.comp_left]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have i1 : IsIso (β_ G G).hom.left :=
      inferInstanceAs (IsIso ((Over.forget S).map (β_ G G).hom))
    have i2 : IsIso (β_ G X).hom.left :=
      inferInstanceAs (IsIso ((Over.forget S).map (β_ G X).hom))
    have h : (π ⊗ₘ π).left = (π ▷ G).left ≫ (X ◁ π).left := by
      rw [← Over.comp_left, MonoidalCategory.tensorHom_def]
    rw [h, hb]
    exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hshear := isClosedImmersion_shear H
  have hpb := hq.isPullback_diagonal.map (Over.forget S)
  have := descendsAlong_universallyClosed.{u}
  have huc : UniversallyClosed (lift (𝟙 X) (𝟙 X)).left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed)
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) hpb hcov
      (inferInstanceAs (UniversallyClosed
        (lift (fst G H.carrier) ((𝟙 G ⊗ₘ H.incl) ≫ μ[G])).left))
  have hd : (lift (𝟙 X) (𝟙 X)).left = pullback.diagonal X.hom := by
    apply pullback.hom_ext
    · exact (congrArg CommaMorphism.left (lift_fst (𝟙 X) (𝟙 X))).trans
        (pullback.diagonal_fst X.hom).symm
    · exact (congrArg CommaMorphism.left (lift_snd (𝟙 X) (𝟙 X))).trans
        (pullback.diagonal_snd X.hom).symm
  have huc' : UniversallyClosed (pullback.diagonal X.hom) := hd ▸ huc
  exact ⟨IsClosedImmersion.of_isPreimmersion _
    (pullback.diagonal X.hom).isClosedMap.isClosed_range⟩

/-- **Opposite cell, general form**: if `V × H ⟶ G` is an open immersion then so is
`V ⟶ G/H`. -/
theorem isOpenImmersion_comp (hq : IsQuotient H π) {V : Over S} (i : V ⟶ G)
    (h : IsOpenImmersion ((i ⊗ₘ H.incl) ≫ μ[G]).left) : IsOpenImmersion (i ≫ π).left := by
  have := hq.flat; have := hq.surjective; have := hq.locallyOfFinitePresentation
  have hpb := (hq.cellPullback i).map (Over.forget S)
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsOpenImmersion)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) hpb.flip
    ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ h

end IsQuotient

end Quotient

end GroupScheme

end AlgebraicGeometry
