/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Quotient atlases: gluing a quotient of a scheme from local slices

Let `G` be a scheme with an equivalence relation "same fibre" of which we want the quotient.
A `QuotientAtlas` of `G` consists of open subschemes `j i : W i ⟶ G` covering `G`, each with a
"slice" `p i : W i ⟶ U i` having a section `s i`, such that the relation on the overlaps is
detected by the slices. The two compatibility axioms are statements about `T`-points `a : T ⟶ W i`,
`b : T ⟶ W i'`:

* `sat`: if `a` and `b` are the same point of `G`, then the section point `s (p a)` of the slice
  through `a` lies in the chart `W i'`, where it has the same `p i'`-coordinate as `b`;
* `sat'`: if the section point `s (p a)` lies in the chart `W i'`, then so does `a` itself.

The intended example is `G/P` for a parabolic subgroup `P = P_λ` of an algebraic group `G`,
covered by the translates of the opposite cell: `W g = U⁻ × P` with `j g (u, x) = g u x`,
`U g = U⁻`, `p g` the first projection and `s g u = (u, 1)`, where `g` runs over the
`k`-points of `G` and `U⁻ = U_{-λ}`.

From these data the schemes `U i` glue (`Scheme.GlueData`) to a scheme `X = D.X`, and the maps
`p i` glue to `π = D.π : G ⟶ X`.

## Main statements

* `QuotientAtlas.glueData`, `QuotientAtlas.X`, `QuotientAtlas.inc`: the glued scheme and its open
  charts `inc i : U i ⟶ X`;
* `QuotientAtlas.π`, `QuotientAtlas.j_π`: the quotient map, which is `inc i ∘ p i` on `W i`;
* `QuotientAtlas.inc_eq`, `QuotientAtlas.inc_eq'`: `T`-points of two charts have the same image in
  `X` exactly when they define the same class (both stated on `T`-points);
* `QuotientAtlas.surjective_π`, `QuotientAtlas.flat_π`, `QuotientAtlas.locallyOfFinitePresentation_π`;
* `QuotientAtlas.existsUnique_desc`: a morphism `φ : G ⟶ Z` which is constant along the slices
  factors uniquely through `π`; applied to a structure morphism `G ⟶ S` this makes `X` an
  `S`-scheme with `π` an `S`-morphism (`QuotientAtlas.descOfBase`).
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- A **quotient atlas** of a scheme `G`: an open cover `j i : W i ⟶ G` with slices
`p i : W i ⟶ U i` and sections `s i`, compatible on overlaps in the sense of `sat` and `sat'`.
For `G/P` the charts are the translates `g U⁻ P` of the opposite big cell, and `p i` forgets the
`P`-coordinate. -/
structure QuotientAtlas (G : Scheme.{u}) where
  /-- The index set of the charts. -/
  ι : Type u
  /-- The open pieces of the total space. -/
  W : ι → Scheme.{u}
  /-- The inclusion of a piece into `G`. -/
  j : ∀ i, W i ⟶ G
  /-- Each `j i` is an open immersion. -/
  [open_j : ∀ i, IsOpenImmersion (j i)]
  /-- The pieces cover `G`. -/
  covers : ∀ x : G, ∃ i, x ∈ Set.range (j i)
  /-- The charts of the quotient. -/
  U : ι → Scheme.{u}
  /-- The quotient map on a piece. -/
  p : ∀ i, W i ⟶ U i
  /-- A section of the quotient map on a piece. -/
  s : ∀ i, U i ⟶ W i
  /-- `s i` is a section of `p i`. -/
  s_p : ∀ i, s i ≫ p i = 𝟙 _
  /-- If `a` and `b` define the same point of `G`, the section point of the class of `a` lies in
  `W i'` and has the same coordinate there as `b`. -/
  sat : ∀ (i i' : ι) {T : Scheme.{u}} (a : T ⟶ W i) (b : T ⟶ W i'), a ≫ j i = b ≫ j i' →
    ∃ b' : T ⟶ W i', b' ≫ j i' = a ≫ p i ≫ s i ≫ j i ∧ b' ≫ p i' = b ≫ p i'
  /-- If the section point of the class of `a` lies in `W i'`, then so does `a`. -/
  sat' : ∀ (i i' : ι) {T : Scheme.{u}} (a : T ⟶ W i) (b' : T ⟶ W i'),
    b' ≫ j i' = a ≫ p i ≫ s i ≫ j i → ∃ b : T ⟶ W i', b ≫ j i' = a ≫ j i

namespace QuotientAtlas
variable {G : Scheme.{u}} (D : QuotientAtlas G)
attribute [instance] QuotientAtlas.open_j

private noncomputable abbrev V (i i' : D.ι) : Scheme.{u} := pullback (D.s i ≫ D.j i) (D.j i')
private noncomputable abbrev f (i i' : D.ι) : D.V i i' ⟶ D.U i := pullback.fst _ _
private noncomputable abbrev q (i i' : D.ι) : D.V i i' ⟶ D.W i' := pullback.snd _ _

private lemma exT (i i' : D.ι) : ∃ t : D.V i i' ⟶ D.V i' i,
    t ≫ D.f i' i = D.q i i' ≫ D.p i' ∧ t ≫ D.q i' i ≫ D.p i = D.f i i' := by
  obtain ⟨b, h1, h2⟩ := D.sat i' i (D.q i i') (D.f i i' ≫ D.s i)
    (by rw [Category.assoc]; exact pullback.condition.symm)
  refine ⟨pullback.lift (D.q i i' ≫ D.p i') b (by simpa using h1.symm), pullback.lift_fst _ _ _, ?_⟩
  rw [pullback.lift_snd_assoc, h2, Category.assoc, D.s_p, Category.comp_id]

private noncomputable def t (i i' : D.ι) : D.V i i' ⟶ D.V i' i := (D.exT i i').choose
private lemma t_f (i i' : D.ι) : D.t i i' ≫ D.f i' i = D.q i i' ≫ D.p i' := (D.exT i i').choose_spec.1
private lemma t_q (i i' : D.ι) : D.t i i' ≫ D.q i' i ≫ D.p i = D.f i i' := (D.exT i i').choose_spec.2

private lemma exT' (i i' i'' : D.ι) : ∃ t : pullback (D.f i i') (D.f i i'') ⟶ pullback (D.f i' i'') (D.f i' i),
    t ≫ pullback.snd _ _ = pullback.fst _ _ ≫ D.t i i' ∧
    t ≫ pullback.fst _ _ ≫ D.q i' i'' ≫ D.p i'' = pullback.snd _ _ ≫ D.q i i'' ≫ D.p i'' := by
  obtain ⟨b, h1, h2⟩ := D.sat i' i'' (pullback.fst (D.f i i') (D.f i i'') ≫ D.q i i')
    (pullback.snd (D.f i i') (D.f i i'') ≫ D.q i i'') (by
      rw [Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition,
        pullback.condition_assoc])
  refine ⟨pullback.lift (pullback.lift (pullback.fst _ _ ≫ D.q i i' ≫ D.p i') b
    (by simpa using h1.symm)) (pullback.fst _ _ ≫ D.t i i') ?_, pullback.lift_snd _ _ _, ?_⟩
  · rw [pullback.lift_fst, Category.assoc, D.t_f]
  · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, h2, Category.assoc]

private lemma isIso_f (i : D.ι) : IsIso (D.f i i) := by
  have : IsSplitEpi (D.f i i) := ⟨⟨pullback.lift (𝟙 _) (D.s i) (by simp), pullback.lift_fst _ _ _⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- The gluing data of the charts `U i`: the overlap of `U i` with `U i'` is the open subscheme
where the section point `s i u` lies in `W i'`. -/
noncomputable def glueData : Scheme.GlueData.{u} where
  J := D.ι
  U := D.U
  V x := D.V x.1 x.2
  f := D.f
  f_open i i' := inferInstance
  f_id := D.isIso_f
  t := D.t
  t_id i := by
    rw [← cancel_mono (D.f i i), D.t_f, Category.id_comp]
    have : D.q i i = D.f i i ≫ D.s i := by
      rw [← cancel_mono (D.j i), Category.assoc]; exact pullback.condition.symm
    rw [this, Category.assoc, D.s_p, Category.comp_id]
  t' i i' i'' := (D.exT' i i' i'').choose
  t_fac i i' i'' := (D.exT' i i' i'').choose_spec.1
  cocycle i i' i'' := by
    rw [← cancel_mono (pullback.fst _ _ ≫ D.f i i')]
    have h2 := fun a b c => (D.exT' a b c).choose_spec.2
    have h1 := fun a b c => (D.exT' a b c).choose_spec.1
    simp only [Category.assoc, Category.id_comp]
    rw [pullback.condition, reassoc_of% (h1 i'' i i'), D.t_f, h2 i' i'' i, reassoc_of% (h1 i i' i''), D.t_q, pullback.condition]

/-- The quotient: the scheme glued from the charts `U i`. -/
noncomputable abbrev X : Scheme.{u} := D.glueData.glued

/-- The chart `U i` of the quotient. -/
noncomputable abbrev inc (i : D.ι) : D.U i ⟶ D.X := D.glueData.ι i

instance isOpenImmersion_inc (i : D.ι) : IsOpenImmersion (D.inc i) :=
  D.glueData.ι_isOpenImmersion i

/-- The charts `inc i` cover the quotient. -/
lemma exists_inc_eq (x : D.X) : ∃ (i : D.ι) (y : D.U i), D.inc i y = x :=
  D.glueData.ι_jointly_surjective x

/-- The open cover of the quotient by the charts. -/
noncomputable def chartCover : D.X.OpenCover :=
  Scheme.Cover.mkOfCovers D.ι D.U D.inc D.exists_inc_eq (fun i => D.isOpenImmersion_inc i)

/-- **Same class implies same image**: if `T`-points `a` of `W i` and `b` of `W i'` define the same
point of `G`, then their classes agree in the quotient. -/
lemma inc_eq (i i' : D.ι) {T : Scheme.{u}} (a : T ⟶ D.W i) (b : T ⟶ D.W i')
    (h : a ≫ D.j i = b ≫ D.j i') : a ≫ D.p i ≫ D.inc i = b ≫ D.p i' ≫ D.inc i' := by
  obtain ⟨b', h1, h2⟩ := D.sat i i' a b h
  let v : T ⟶ D.V i i' := pullback.lift (a ≫ D.p i) b' (by simpa using h1.symm)
  have hg : D.t i i' ≫ D.f i' i ≫ D.inc i' = D.f i i' ≫ D.inc i := D.glueData.glue_condition i i'
  rw [reassoc_of% (D.t_f i i')] at hg
  have := congrArg (v ≫ ·) hg
  simp only [v, pullback.lift_snd_assoc, pullback.lift_fst_assoc] at this
  rw [reassoc_of% h2] at this
  simpa using this.symm

/-- **Same image implies same class**: if `T`-points `a` of `W i` and `b` of `W i'` have the same
image in the quotient, then `a` lies in `W i'` (as a point `c` of it), with the same coordinate
there as `b`. -/
lemma inc_eq' (i i' : D.ι) {T : Scheme.{u}} (a : T ⟶ D.W i) (b : T ⟶ D.W i')
    (h : a ≫ D.p i ≫ D.inc i = b ≫ D.p i' ≫ D.inc i') :
    ∃ c : T ⟶ D.W i', c ≫ D.j i' = a ≫ D.j i ∧ c ≫ D.p i' = b ≫ D.p i' := by
  let hl := D.glueData.vPullbackConeIsLimit i i'
  let v : T ⟶ D.V i i' := PullbackCone.IsLimit.lift hl (a ≫ D.p i) (b ≫ D.p i') ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm))
  have hv1 : v ≫ D.f i i' = a ≫ D.p i := PullbackCone.IsLimit.lift_fst hl _ _ _
  have hv2 : v ≫ D.t i i' ≫ D.f i' i = b ≫ D.p i' := PullbackCone.IsLimit.lift_snd hl _ _ _
  have hq : (v ≫ D.q i i') ≫ D.j i' = a ≫ D.p i ≫ D.s i ≫ D.j i := by
    rw [Category.assoc, ← pullback.condition, reassoc_of% hv1]
  obtain ⟨c, hc⟩ := D.sat' i i' a _ hq
  refine ⟨c, hc, ?_⟩
  obtain ⟨b', h1, h2⟩ := D.sat i i' a c hc.symm
  have : b' = v ≫ D.q i i' := by rw [← cancel_mono (D.j i'), h1, hq]
  rw [← h2, this, Category.assoc, ← D.t_f, hv2]

/-- The open cover of `G` by the pieces `W i`. -/
noncomputable def cover : G.OpenCover :=
  Scheme.Cover.mkOfCovers D.ι D.W D.j (fun x => by
    obtain ⟨i, y, h⟩ := D.covers x; exact ⟨i, y, h⟩) (fun i => D.open_j i)

/-- The quotient map `G ⟶ X`. -/
noncomputable def π : G ⟶ D.X :=
  D.cover.glueMorphisms (fun i => D.p i ≫ D.inc i) (fun i i' => D.inc_eq i i' _ _ pullback.condition)

/-- On the piece `W i`, the quotient map is `p i` followed by the chart `inc i`. -/
@[reassoc]
lemma j_π (i : D.ι) : D.j i ≫ D.π = D.p i ≫ D.inc i := D.cover.ι_glueMorphisms _ _ i

/-- The section point of a chart maps back to the chart. -/
@[reassoc]
lemma s_j_π (i : D.ι) : (D.s i ≫ D.j i) ≫ D.π = D.inc i := by
  rw [Category.assoc, D.j_π, reassoc_of% (D.s_p i)]

/-- The quotient map is surjective. -/
lemma surjective_π : Surjective D.π := by
  refine ⟨fun x => ?_⟩
  obtain ⟨i, y, rfl⟩ := D.glueData.ι_jointly_surjective x
  exact ⟨(D.s i ≫ D.j i) y, congrArg (fun f : D.U i ⟶ D.X => f y) (D.s_j_π i)⟩

/-- The quotient map is flat if all slices are. -/
lemma flat_π (h : ∀ i, Flat (D.p i)) : Flat D.π := by
  have : IsZariskiLocalAtSource (@Flat.{u}) := HasRingHomProperty.instIsZariskiLocalAtSource
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat.{u}) D.cover).mpr ?_
  have key : ∀ i : D.ι, Flat (D.j i ≫ D.π) := fun i => by
    have := h i
    rw [j_π]; infer_instance
  exact key

/-- The quotient map is locally of finite presentation if all slices are. -/
lemma locallyOfFinitePresentation_π (h : ∀ i, LocallyOfFinitePresentation (D.p i)) : LocallyOfFinitePresentation D.π := by
  have : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{u}) := HasRingHomProperty.instIsZariskiLocalAtSource
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation.{u}) D.cover).mpr ?_
  have key : ∀ i : D.ι, LocallyOfFinitePresentation (D.j i ≫ D.π) := fun i => by
    have := h i
    rw [j_π]; infer_instance
  exact key

/-! ### Descent of morphisms -/

section Desc

variable {Z : Scheme.{u}} (φ : G ⟶ Z) (hφ : ∀ i, D.j i ≫ φ = D.p i ≫ D.s i ≫ D.j i ≫ φ)

/-- The morphism `X ⟶ Z` induced by a morphism `φ : G ⟶ Z` which is constant along the slices:
on the chart `U i` it is `φ` evaluated at the section point. -/
noncomputable def desc : D.X ⟶ Z :=
  Multicoequalizer.desc D.glueData.diagram Z (fun i : D.ι => (D.s i ≫ D.j i) ≫ φ) (by
    rintro ⟨i, i'⟩
    change D.f i i' ≫ (D.s i ≫ D.j i) ≫ φ = (D.t i i' ≫ D.f i' i) ≫ (D.s i' ≫ D.j i') ≫ φ
    have h : D.f i i' ≫ D.s i ≫ D.j i = D.q i i' ≫ D.j i' := pullback.condition
    rw [Category.assoc (D.t i i'), Category.assoc (D.s i), Category.assoc (D.s i'),
      reassoc_of% h, reassoc_of% (D.t_f i i')]
    exact congrArg (D.q i i' ≫ ·) (hφ i'))

/-- `desc` on a chart. -/
@[reassoc]
lemma inc_desc (i : D.ι) : D.inc i ≫ D.desc φ hφ = (D.s i ≫ D.j i) ≫ φ :=
  Multicoequalizer.π_desc D.glueData.diagram _ _ _ i

/-- `desc` is a factorisation of `φ` through the quotient map. -/
@[reassoc (attr := simp)]
lemma π_desc : D.π ≫ D.desc φ hφ = φ := by
  refine D.cover.hom_ext _ _ (fun (i : D.ι) => ?_)
  change D.j i ≫ D.π ≫ D.desc φ hφ = D.j i ≫ φ
  rw [D.j_π_assoc, D.inc_desc, Category.assoc, ← hφ]

include hφ in
/-- **Universal property** of the glued quotient: a morphism which is constant along the slices
factors uniquely through `π`. -/
theorem existsUnique_desc : ∃! ψ : D.X ⟶ Z, D.π ≫ ψ = φ := by
  refine ⟨D.desc φ hφ, D.π_desc φ hφ, fun ψ hψ => ?_⟩
  refine D.chartCover.hom_ext _ _ (fun (i : D.ι) => ?_)
  change D.inc i ≫ ψ = D.inc i ≫ D.desc φ hφ
  rw [D.inc_desc, ← hψ, ← Category.assoc (D.s i ≫ D.j i), D.s_j_π]

end Desc

/-! ### Descent to a base -/

section Base

variable {S : Scheme.{u}} (σ : G ⟶ S) (τ : ∀ i, D.U i ⟶ S) (hτ : ∀ i, D.p i ≫ τ i = D.j i ≫ σ)

include hτ in
/-- If `σ : G ⟶ S` and the charts have compatible morphisms to `S`, then `σ` is constant along the
slices. -/
lemma comp_eq_of_base (i : D.ι) : D.j i ≫ σ = D.p i ≫ D.s i ≫ D.j i ≫ σ := by
  rw [← hτ, reassoc_of% (D.s_p i)]

/-- **Descent to a base**: the quotient of an `S`-scheme by an atlas whose slices are `S`-morphisms
has a unique structure morphism to `S` for which `π` is an `S`-morphism. -/
noncomputable def descOfBase : D.X ⟶ S :=
  D.desc σ (D.comp_eq_of_base σ τ hτ)

/-- `π` is a morphism over `S`. -/
@[reassoc (attr := simp)]
lemma π_descOfBase : D.π ≫ D.descOfBase σ τ hτ = σ :=
  D.π_desc _ _

/-- The charts `inc i` are morphisms over `S`. -/
@[reassoc (attr := simp)]
lemma inc_descOfBase (i : D.ι) : D.inc i ≫ D.descOfBase σ τ hτ = τ i := by
  rw [descOfBase, D.inc_desc, Category.assoc, ← hτ, reassoc_of% (D.s_p i)]

include hτ in
/-- The structure morphism of the quotient is unique. -/
theorem existsUnique_desc_of_base : ∃! ψ : D.X ⟶ S, D.π ≫ ψ = σ :=
  D.existsUnique_desc σ (D.comp_eq_of_base σ τ hτ)

end Base

end QuotientAtlas

end AlgebraicGeometry
