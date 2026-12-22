import CompleteReducibility.FlagVariety
import CompleteReducibility.ReductiveCentralizer
import AlgGroups.Structure.UnipotentRadicalRelative

/-!
# The connected components of `(G/P_λ)^J`

Let `G = Spec A` be a reductive group, possibly disconnected, over an algebraically closed field `k`, let `J ≤ G(k)`
be `G`-completely reducible and put `C = C_G(J)°`, a reduced connected closed subgroup of `G`. Let `(G/P_λ)^J` be
the fixed-point scheme `hq.fixed J`.

* `IsQuotient.exists_fixed_component`: if `(G/P_λ)^J` is smooth, then each of its connected components is the orbit
  of `C` on a closed point `gP_λ`, it is open and closed in `(G/P_λ)^J`, and it is isomorphic to `C/P_ν(C)` for a
  cocharacter `ν` of `C` with `P_ν(G) = gP_λg⁻¹`.

Proof. Let `gP_λ` be a closed point of `(G/P_λ)^J` and choose a cocharacter `ν` with `P_ν = gP_λg⁻¹` and `J ≤ L_ν`.
Then `ν` is a cocharacter of `C`, and the opposite cell at `gP_λ` is `C_{U_{-ν}}(J)`. As it is smooth it is reduced,
so it is `U_{-ν}(C)`. This is also the opposite cell of `C/P_ν(C)`, so the orbit map `C/P_ν(C) ⟶ (G/P_λ)^J` is an
open immersion near the base point, and by homogeneity everywhere. Therefore all orbits of `C` on `(G/P_λ)^J` are
open; as they are disjoint, they are also closed. No completeness of `C/P_ν(C)` is used, and no dimensions.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory WithConv
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Closed subgroups and their points -/

private lemma mono_incl {S : Scheme.{u}} {G : Over S} [GrpObj G] (H : ClosedSubgroupScheme G) : Mono H.incl := by
  have : Mono H.incl.left := inferInstance
  exact Over.mono_of_mono_left _

private lemma incl_mem {S : Scheme.{u}} {G : Over S} [GrpObj G] (H : ClosedSubgroupScheme G) :
    (H.incl : Points G H.carrier) ∈ H.pointsSubgroup H.carrier :=
  ⟨𝟙 _, Category.id_comp H.incl⟩

/-- Two monomorphisms which factor through each other have isomorphic sources. -/
private lemma exists_iso_of_factors {C : Type*} [Category* C] {V W G : C} (v : V ⟶ G) (w : W ⟶ G) [Mono v] [Mono w]
    (h1 : ∃ a : V ⟶ W, a ≫ w = v) (h2 : ∃ b : W ⟶ V, b ≫ v = w) : ∃ e : V ≅ W, e.hom ≫ w = v := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨⟨a, b, by rw [← cancel_mono v, Category.assoc, hb, ha, Category.id_comp],
    by rw [← cancel_mono w, Category.assoc, ha, hb, Category.id_comp]⟩, ha⟩

/-- Every `T`-point of `G/H` lifts to `G` after a cover of `T`. -/
private lemma IsQuotient.exists_lift_cover {S : Scheme.{u}} {G X : Over S} [GrpObj G] {H : ClosedSubgroupScheme G}
    {π : G ⟶ X} (hq : IsQuotient H π) {T : Over S} (a : T ⟶ X) :
    ∃ (T' : Over S) (p : T' ⟶ T) (g : T' ⟶ G), Epi p ∧ p ≫ a = g ≫ π := by
  have := hq.flat; have := hq.surjective; have := hq.locallyOfFinitePresentation
  let p : Over.mk (pullback.fst a.left π.left ≫ T.hom) ⟶ T := Over.homMk (pullback.fst a.left π.left) rfl
  refine ⟨_, p, Over.homMk (pullback.snd a.left π.left) ?_, ?_, ?_⟩
  · change pullback.snd a.left π.left ≫ G.hom = pullback.fst a.left π.left ≫ T.hom
    rw [← Over.w π, ← pullback.condition_assoc, Over.w a]
  · have : EffectiveEpi (pullback.fst a.left π.left) := inferInstance
    have : Epi p.left := inferInstanceAs (Epi (pullback.fst a.left π.left))
    exact Over.epi_of_epi_left p
  · ext1
    exact pullback.condition

/-- A property of morphisms that is local on the source holds for `f : X ⟶ Y` if it holds on the members of a jointly
surjective family of open immersions into `X`. -/
private lemma of_forall_exists_isOpenImmersion {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtSource P]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (h : ∀ x : X, ∃ (W : Scheme.{u}) (i : W ⟶ X), IsOpenImmersion i ∧
      x ∈ Set.range i ∧ P (i ≫ f)) : P f := by
  choose W i hi hx hP using h
  have := hi
  exact IsZariskiLocalAtSource.of_openCover
    (Scheme.Cover.mkOfCovers X W i (fun x => ⟨x, hx x⟩) hi) hP

private lemma left_comp_apply {S : Scheme.{u}} {Y Z W : Over S} {f : Y ⟶ Z} {g : Z ⟶ W}
    {h : Y ⟶ W} (hfg : f ≫ g = h) (y : Y.left) : g.left (f.left y) = h.left y := by
  rw [← hfg, Over.comp_left, Scheme.Hom.comp_apply]

section Restrict

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- The inclusion `Spec (A ⧸ I) ⟶ Spec A`. -/
noncomputable abbrev quotIncl (I : Ideal A) [I.IsHopfIdeal k] :
    (Spec ↧(A ⧸ I)).asOver (Spec ↧k) ⟶ (Spec ↧A).asOver (Spec ↧k) :=
  (ClosedSubgroupScheme.ofHopfIdeal k A I).incl

instance isMonHom_quotIncl (I : Ideal A) [I.IsHopfIdeal k] : IsMonHom (quotIncl (k := k) I) :=
  (ClosedSubgroupScheme.ofHopfIdeal k A I).isMonHom

private lemma mul_quotIncl (I : Ideal A) [I.IsHopfIdeal k] {T : Over (Spec ↧k)}
    (y z : Points ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) T) :
    (y * z) ≫ quotIncl (k := k) I = (y ≫ quotIncl (k := k) I : Points _ T) * (z ≫ quotIncl (k := k) I) :=
  map_mul ((ClosedSubgroupScheme.ofHopfIdeal k A I).pointsHom T) y z

private lemma inv_quotIncl (I : Ideal A) [I.IsHopfIdeal k] {T : Over (Spec ↧k)}
    (y : Points ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) T) :
    (y⁻¹) ≫ quotIncl (k := k) I = (y ≫ quotIncl (k := k) I : Points _ T)⁻¹ :=
  map_inv ((ClosedSubgroupScheme.ofHopfIdeal k A I).pointsHom T) y

/-- For Hopf ideals `I`, `K` of `A` and a Hopf ideal `K'` of `A ⧸ I` generated by the image of `K`: a `T`-point of
`Spec (A ⧸ I)` lies in `Spec (A ⧸ K)` iff it lies in `Spec ((A ⧸ I) ⧸ K')`. -/
private lemma comp_quotIncl_mem_iff (I K : Ideal A) [I.IsHopfIdeal k] [K.IsHopfIdeal k] (K' : Ideal (A ⧸ I))
    [K'.IsHopfIdeal k] (hK : K.map (Ideal.Quotient.mk I) = K') {T : Over (Spec ↧k)}
    (y : Points ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) T) :
    y ≫ quotIncl (k := k) I ∈ (ClosedSubgroupScheme.ofHopfIdeal k A K).pointsSubgroup T ↔
      y ∈ (ClosedSubgroupScheme.ofHopfIdeal k (A ⧸ I) K').pointsSubgroup T := by
  rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_iff,
    ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_iff]
  have key : ∀ a : A, ClosedSubgroupScheme.sectionsPullback (A := ↧A) (ClosedSubgroupScheme.affineLeft
      (y ≫ quotIncl (k := k) I)) a =
      ClosedSubgroupScheme.sectionsPullback (A := ↧(A ⧸ I)) (ClosedSubgroupScheme.affineLeft y)
        (Ideal.Quotient.mk I a) := fun a =>
    congr($(ClosedSubgroupScheme.sectionsPullback_comp_map (ClosedSubgroupScheme.affineLeft y)
      (CommRingCat.ofHom (Ideal.Quotient.mkₐ k I).toRingHom)) a)
  subst hK
  constructor
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hb
    rw [← key]
    exact h a ha
  · intro h a ha
    rw [key]
    exact h _ (Ideal.mem_map_of_mem _ ha)

end Restrict

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-! ### The group `C = C_G(J)°` -/

/-- The ideal of `C_G(J)°`. -/
private noncomputable abbrev cIdeal (J : Subgroup (WithConv (A →ₐ[k] k))) : Ideal A :=
  centralizerIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k)))

private lemma centralizerPtsIdeal_le_cIdeal (J : Subgroup (WithConv (A →ₐ[k] k))) :
    centralizerPtsIdeal J ≤ cIdeal J := by
  refine Ideal.le_radical.trans ?_
  rw [radical_centralizerPtsIdeal_eq_vanishingIdeal, cIdeal, centralizerIdentityIdeal_eq_closureIdentityIdeal]
  exact vanishingIdeal_le_closureIdentityIdeal _

/-- **`λ ∈ Y(C)`**: for `J ≤ L_λ(k)`, the cocharacter `λ` factors through `C_G(J)°`. -/
theorem cocharFactorsThrough_centralizerIdentityIdeal {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {J : Subgroup (WithConv (A →ₐ[k] k))} (hJ : J ≤ leviSubgroup k k c) :
    CocharFactorsThrough (centralizerIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k)))) c := by
  have h := cocharFactorsThrough_radical_centralizerPtsIdeal hJ
  have _ : (RingHom.ker (cocharBialgHom c).toAlgHom.toRingHom).IsHopfIdeal k :=
    isHopfIdeal_ker_bialgHom (cocharBialgHom c)
  have _ : (RingHom.ker (cocharBialgHom c).toAlgHom.toRingHom).IsPrime := RingHom.ker_isPrime _
  have hk : ∀ a, a ∈ RingHom.ker (cocharBialgHom c).toAlgHom.toRingHom ↔ cocharAlg k c a = 0 := fun a => by
    rw [← cocharBialgHom_toAlgHom c]; rfl
  have hle := centralizerIdentityIdeal_le k A (J : Set (WithConv (A →ₐ[k] k)))
    (RingHom.ker (cocharBialgHom c).toAlgHom.toRingHom) fun g hg => by
      have h1 : KillsIdeal k A (centralizerPtsIdeal J).radical g := fun a ha => hg a ((hk a).2 (h a ha))
      rw [radical_centralizerPtsIdeal_eq_vanishingIdeal] at h1
      have h2 : KillsIdeal k A (centralizerSetIdeal k A (J : Set (WithConv (A →ₐ[k] k)))) g := fun a ha =>
        h1 a fun x hx => (killsIdeal_centralizerSetIdeal_kPoints_iff k A _ x).2 hx a ha
      exact (killsIdeal_centralizerSetIdeal_kPoints_iff k A _ g).1 h2
  exact fun a ha => (hk a).1 (hle ha)

/-- If the scheme `C_{U_λ}(J)` is reduced, then it is `U_λ ∩ C_G(J)°`. -/
private lemma sup_cIdeal_eq [_root_.IsReduced A] {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {J : Subgroup (WithConv (A →ₐ[k] k))} (hJ : J ≤ leviSubgroup k k c)
    (hr : _root_.IsReduced (A ⧸ (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J))) :
    dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J = dynamicUnipotentIdeal k A c ⊔ cIdeal J := by
  set V := (centralizerPtsIdeal J).radical with hV
  have hVe : V = vanishingIdeal k A (Subgroup.centralizer (J : Set (WithConv (A →ₐ[k] k)))) :=
    radical_centralizerPtsIdeal_eq_vanishingIdeal J
  have _ : V.IsHopfIdeal k := by rw [hVe]; infer_instance
  have hc : CocharFactorsThrough V c := cocharFactorsThrough_radical_centralizerPtsIdeal hJ
  have _ : _root_.IsReduced (A ⧸ V) := (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have _ : Algebra.FiniteType k (A ⧸ V) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k V) Ideal.Quotient.mk_surjective
  have hU : dynamicUnipotentIdeal k A c ⊔ V = Ideal.comap (Ideal.Quotient.mk V)
      (dynamicUnipotentIdeal k (A ⧸ V) (cocharRestrict V c hc)) := by
    rw [← map_mk_dynamicUnipotentIdeal V c hc, comap_map_mk_eq_sup]
  have hprime : (dynamicUnipotentIdeal k (A ⧸ V) (cocharRestrict V c hc)).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).1 (isDomain_dynamicUnipotent _)
  have hR : dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J = dynamicUnipotentIdeal k A c ⊔ V := by
    refine le_antisymm (sup_le_sup_left Ideal.le_radical _) (sup_le le_sup_left ?_)
    exact (Ideal.radical_mono le_sup_right).trans ((Ideal.isRadical_iff_quotient_reduced _).2 hr)
  have hP : (dynamicUnipotentIdeal k A c ⊔ centralizerPtsIdeal J).IsPrime := by
    rw [hR, hU]; exact Ideal.comap_isPrime _ _
  refine le_antisymm (sup_le_sup_left (centralizerPtsIdeal_le_cIdeal J) _) (sup_le le_sup_left ?_)
  refine centralizerIdentityIdeal_le k A _ _ fun g hg => ?_
  have h1 : KillsIdeal k A V g := fun a ha => hg a (hR ▸ Ideal.mem_sup_right ha)
  rw [hVe] at h1
  exact (killsIdeal_centralizerSetIdeal_kPoints_iff k A _ g).1 fun a ha =>
    h1 a fun x hx => (killsIdeal_centralizerSetIdeal_kPoints_iff k A _ x).2 hx a ha

/-- `C_G(J)°` centralises `J` on `T`-points. -/
private lemma commute_of_mem_cIdeal {J : Subgroup (WithConv (A →ₐ[k] k))} {T : Over (Spec ↧k)}
    {u : Points ((Spec ↧A).asOver (Spec ↧k)) T}
    (hu : u ∈ (ClosedSubgroupScheme.ofHopfIdeal k A (cIdeal J)).pointsSubgroup T)
    {j : WithConv (A →ₐ[k] k)} (hj : j ∈ J) :
    (toUnit T ≫ ratPt j : Points ((Spec ↧A).asOver (Spec ↧k)) T) * u = u * (toUnit T ≫ ratPt j) := by
  let _ := gammaAlgebra T
  obtain ⟨x, rfl⟩ := (pointsEquivGamma (k := k) (A := A) T).surjective u
  rw [pointsEquivGamma_mem_iff] at hu
  have h := (killsIdeal_centralizerPtsIdeal_iff J x).1
    (fun a ha => hu a (centralizerPtsIdeal_le_cIdeal J ha)) j hj
  rw [toUnit_comp_ratPt, ← map_mul, ← map_mul]
  exact congrArg _ (mul_inv_eq_iff_eq_mul.1 h)

/-! ### The orbit map near the base point -/

section Cell

variable [_root_.IsReduced A]

/-- **The orbit map on the opposite cell.** Let `J ≤ L_λ(k)`, let `C = C_G(J)°` and suppose that `(G/P_λ)^J` is
smooth. Then the orbit map `C ⟶ (G/P_λ)^J`, `z ↦ zP_λ`, restricts to an open immersion on `U_{-λ}(C)`. -/
private lemma isOpenImmersion_orbit_cell {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {X : Over (Spec ↧k)} {π : (Spec ↧A).asOver (Spec ↧k) ⟶ X}
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    {J : Subgroup (WithConv (A →ₐ[k] k))} (hJ : J ≤ leviSubgroup k k c)
    (α : Action ((Spec ↧A).asOver (Spec ↧k)) X) (hα : hq.action = α)
    (hs : Smooth (α.fixedBy (ratPt '' (J : Set (WithConv (A →ₐ[k] k))))).hom)
    (hc : CocharFactorsThrough (cIdeal J) c)
    (f : (Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k) ⟶ α.fixedBy (ratPt '' (J : Set (WithConv (A →ₐ[k] k)))))
    (hf : f ≫ α.fixedByIncl _ = quotIncl (k := k) (cIdeal J) ≫ π) :
    IsOpenImmersion ((dynamicUnipotentScheme k (A ⧸ cIdeal J)
      (cocharRestrict (cIdeal J) c hc).neg).incl ≫ f).left := by
  subst hα
  obtain ⟨i, hi, hic⟩ := hq.exists_chart_basePoint hJ
  have hJ' : J ≤ leviSubgroup k k c.neg := (leviSubgroup_neg c k).symm ▸ hJ
  have hsm : Smooth (unipotentFixedScheme c.neg J).carrier.hom := by
    rw [← Over.w i]; infer_instance
  have hfin : Algebra.FiniteType k (A ⧸ (dynamicUnipotentIdeal k A c.neg ⊔ centralizerPtsIdeal J)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have hr : _root_.IsReduced (A ⧸ (dynamicUnipotentIdeal k A c.neg ⊔ centralizerPtsIdeal J)) :=
    (isSmooth_spec_iff_isReduced_of_isAlgClosed (k := k)).1 hsm
  have heq := sup_cIdeal_eq hJ' hr
  have hK : (dynamicUnipotentIdeal k A c.neg).map (Ideal.Quotient.mk (cIdeal J)) =
      dynamicUnipotentIdeal k (A ⧸ cIdeal J) (cocharRestrict (cIdeal J) c hc).neg := by
    rw [← cocharRestrict_neg, map_mk_dynamicUnipotentIdeal]
  set U := dynamicUnipotentScheme k (A ⧸ cIdeal J) (cocharRestrict (cIdeal J) c hc).neg with hU
  let inc := quotIncl (k := k) (cIdeal J)
  have hmem : ∀ {T : Over (Spec ↧k)} (u : Points ((Spec ↧A).asOver (Spec ↧k)) T),
      u ∈ (unipotentFixedScheme c.neg J).pointsSubgroup T ↔
        u ∈ (dynamicUnipotentScheme k A c.neg).pointsSubgroup T ∧
          u ∈ (ClosedSubgroupScheme.ofHopfIdeal k A (cIdeal J)).pointsSubgroup T := fun {T} u => by
    let _ := gammaAlgebra T
    obtain ⟨x, rfl⟩ := (pointsEquivGamma (k := k) (A := A) T).surjective u
    rw [pointsEquivGamma_mem_iff, pointsEquivGamma_mem_iff, pointsEquivGamma_mem_iff, heq, killsIdeal_sup_iff]
  have hmj : Mono inc := mono_incl _
  have := mono_incl U
  have := mono_incl (unipotentFixedScheme c.neg J)
  have hmU : Mono (U.incl ≫ inc) := mono_comp _ _
  obtain ⟨e, he⟩ := exists_iso_of_factors (U.incl ≫ inc) (unipotentFixedScheme c.neg J).incl
    ((hmem _).2 ⟨(comp_quotIncl_mem_iff (cIdeal J) _ _ hK U.incl).2 (incl_mem U), U.incl, rfl⟩)
    (by
      obtain ⟨h1, y, hy⟩ := (hmem _).1 (incl_mem (unipotentFixedScheme c.neg J))
      change y ≫ inc = _ at hy
      rw [← hy] at h1
      obtain ⟨z, hz⟩ := (comp_quotIncl_mem_iff (cIdeal J) _ _ hK y).1 h1
      change z ≫ U.incl = y at hz
      exact ⟨z, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ inc) hz).trans hy)⟩)
  have hfe : U.incl ≫ f = e.hom ≫ i := by
    rw [← cancel_mono (hq.action.fixedByIncl _), Category.assoc, Category.assoc, hf, hic]
    rw [reassoc_of% he]
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  rw [hfe, Over.comp_left]
  infer_instance

/-- **The orbit map is an open immersion.** Let `J ≤ L_λ(k)`, let `C = C_G(J)°` and suppose that `(G/P_λ)^J` is
smooth. Then `zP_λ(C) ↦ zP_λ` is an open immersion `C/P_λ(C) ⟶ (G/P_λ)^J`. -/
private lemma exists_orbit {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {X : Over (Spec ↧k)} {π : (Spec ↧A).asOver (Spec ↧k) ⟶ X}
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    {J : Subgroup (WithConv (A →ₐ[k] k))} (hJ : J ≤ leviSubgroup k k c)
    (α : Action ((Spec ↧A).asOver (Spec ↧k)) X) (hα : hq.action = α)
    (hs : Smooth (α.fixedBy (ratPt '' (J : Set (WithConv (A →ₐ[k] k))))).hom)
    (hc : CocharFactorsThrough (cIdeal J) c)
    {Y : Over (Spec ↧k)} {ρ : (Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k) ⟶ Y}
    (hρ : IsQuotient (dynamicParabolicScheme k (A ⧸ cIdeal J) (cocharRestrict (cIdeal J) c hc)) ρ) :
    ∃ f : Y ⟶ α.fixedBy (ratPt '' (J : Set (WithConv (A →ₐ[k] k)))), IsOpenImmersion f.left ∧
      ρ ≫ f ≫ α.fixedByIncl _ = quotIncl (k := k) (cIdeal J) ≫ π := by
  let inc := quotIncl (k := k) (cIdeal J)
  -- points of the parabolic subgroups of `C`
  have hpar : ∀ (ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hν : CocharFactorsThrough (cIdeal J) ν)
      {T : Over (Spec ↧k)} (y : Points ((Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k)) T),
      y ≫ inc ∈ (dynamicParabolicScheme k A ν).pointsSubgroup T ↔
      y ∈ (dynamicParabolicScheme k (A ⧸ cIdeal J) (cocharRestrict (cIdeal J) ν hν)).pointsSubgroup T :=
    fun ν hν {T} y => comp_quotIncl_mem_iff (cIdeal J) _ _ (map_mk_dynamicParabolicIdeal (cIdeal J) ν hν) y
  -- the orbit map on `C`
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : (Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k) ⟶
      α.fixedBy (ratPt '' (J : Set (WithConv (A →ₐ[k] k)))), f₀ ≫ α.fixedByIncl _ = inc ≫ π := by
    subst hα
    refine (hq.exists_comp_fixedByIncl_iff J (inc ≫ π)).2 fun j hj => ?_
    have hcm : (toUnit _ ≫ ratPt j : Points ((Spec ↧A).asOver (Spec ↧k)) _) * inc = inc * (toUnit _ ≫ ratPt j) :=
      commute_of_mem_cIdeal (incl_mem _) hj
    rw [hq.smulPoints_comp]
    refine (congrArg (· ≫ π) hcm).trans (hq.mul_comp _ _ (toUnit_comp_ratPt_mem (dynamicParabolicIdeal k A c) _ ?_))
    rw [killsIdeal_parabolic_iff, mem_parSubgroup_iff]
    exact fun a n hn => (mem_leviSubgroup_iff k k c j).1 (hJ hj) a n hn.ne
  have hfib : ∀ {T : Over (Spec ↧k)} (g h : Points ((Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k)) T),
      g ≫ f₀ = h ≫ f₀ ↔ g ≫ ρ = h ≫ ρ := fun {T} g h => by
    rw [← cancel_mono (α.fixedByIncl _), Category.assoc, Category.assoc, hf₀, ← Category.assoc, ← Category.assoc,
      hq.comp_eq_comp_iff, hρ.comp_eq_comp_iff, ← hpar c hc, mul_quotIncl, inv_quotIncl]
  -- it factors through `C/P_λ(C)`
  obtain ⟨f, hf, -⟩ := hρ.existsUnique_desc f₀ fun {T} g h hh => (hfib _ _).2 (hρ.mul_comp g h hh)
  refine ⟨f, ?_, by rw [reassoc_of% hf, hf₀]⟩
  -- it is a monomorphism
  have hmono : Mono f := ⟨fun {T} a b hab => by
    obtain ⟨T₁, p, g, hp, h1⟩ := hρ.exists_lift_cover a
    obtain ⟨T₂, q, h, hq', h2⟩ := hρ.exists_lift_cover (p ≫ b)
    rw [← cancel_epi p, ← cancel_epi q, h2, h1, ← Category.assoc, ← hfib, ← hf, Category.assoc, ← reassoc_of% h1,
      ← reassoc_of% h2, hab]⟩
  have hfin : Algebra.FiniteType k (A ⧸ cIdeal J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  -- the translates of the cell
  have hcell : ∀ g : WithConv ((A ⧸ cIdeal J) →ₐ[k] k), ∃ (W : Over (Spec ↧k)) (i : W ⟶ Y)
      (e : 𝟙_ (Over (Spec ↧k)) ⟶ W), IsOpenImmersion i.left ∧ IsOpenImmersion (i ≫ f).left ∧
        e ≫ i = ratPt g ≫ ρ := fun g => by
    obtain ⟨g', hg'⟩ := ratPt_bijective.2 (ratPt g ≫ inc)
    have hgJ : g' ∈ Subgroup.centralizer (J : Set (WithConv (A →ₐ[k] k))) :=
      mem_centralizer_of_killsIdeal_centralizerIdentityIdeal ((ratPt_mem_iff _ _).1 (hg' ▸ ⟨ratPt g, rfl⟩))
    have hJ' : J ≤ leviSubgroup k k (cocharConj g' c) := fun j hj => by
      rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_cocharConj_iff, killsIdeal_levi_iff, mul_assoc,
        Subgroup.mem_centralizer_iff.1 hgJ j hj, inv_mul_cancel_left]
      exact hJ hj
    have hc' := cocharFactorsThrough_centralizerIdentityIdeal hJ'
    have hcoe : ∀ T : Over (Spec ↧k), toUnit T ≫ ratPt g' = (toUnit T ≫ ratPt g) ≫ inc := fun T => by
      rw [hg', Category.assoc]
    have hq' := hq.translate (ratPt g') (dynamicParabolicScheme k A (cocharConj g' c))
      (mem_dynamicParabolicScheme_pointsSubgroup_iff_conj rfl)
    have hρ' := hρ.translate (ratPt g) (dynamicParabolicScheme k (A ⧸ cIdeal J)
      (cocharRestrict (cIdeal J) (cocharConj g' c) hc')) fun T z => by
        rw [← hpar _ hc', ← hpar c hc, mul_quotIncl, mul_quotIncl, inv_quotIncl, ← hcoe]
        exact mem_dynamicParabolicScheme_pointsSubgroup_iff_conj rfl T _
    refine ⟨_, _, η, hρ'.isOpenImmersion_cell, ?_, ?_⟩
    · rw [Category.assoc]
      refine isOpenImmersion_orbit_cell hq' hJ' α ((hq.action_translate _ _ hq').trans hα) hs hc' _ ?_
      have h1 : lift (𝟙 _) (toUnit _ ≫ ratPt g) ≫ μ ≫ inc = inc ≫ lift (𝟙 _) (toUnit _ ≫ ratPt g') ≫ μ := by
        have h2 := mul_quotIncl (cIdeal J) (𝟙 ((Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k)))
          (toUnit ((Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k)) ≫ ratPt g)
        rw [← hcoe, Hom.mul_def, Hom.mul_def, Category.id_comp, Category.assoc] at h2
        rw [h2, ← Category.assoc inc, comp_lift, Category.comp_id, ← Category.assoc inc,
          toUnit_unique (inc ≫ toUnit _) (toUnit _)]
      simp only [Category.assoc]
      have h5 : ρ ≫ f ≫ α.fixedByIncl _ = inc ≫ π := by rw [reassoc_of% hf, hf₀]
      rw [h5]
      rw [reassoc_of% h1]
    · rw [← Category.assoc, IsMonHom.one_hom, ← Category.assoc, comp_lift, Category.comp_id,
        ← Category.assoc η, toUnit_unique (η ≫ toUnit _) (𝟙 _), Category.id_comp, ← Category.assoc]
      congr 1
      have h1 : (η : 𝟙_ (Over (Spec ↧k)) ⟶ (Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k)) =
        (1 : Points ((Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k)) (𝟙_ (Over (Spec ↧k)))) := (kPoints_one _).symm
      rw [h1]
      exact one_mul (ratPt g : Points ((Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k)) (𝟙_ (Over (Spec ↧k))))
  choose W i e hi hif he using hcell
  have hlft : LocallyOfFiniteType ((Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k)).hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ cIdeal J))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (RingHom.finiteType_algebraMap (A := k) (B := A ⧸ cIdeal J)).mpr inferInstance
  have htop : ρ.left ⁻¹ᵁ (⨆ g, (i g).left.opensRange) = ⊤ := by
    refine opens_eq_top_of_forall_kPoints_mem _ fun x => ?_
    obtain ⟨g, rfl⟩ := ratPt_bijective.2 x
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨g, (e g).left (IsLocalRing.closedPoint k), ?_⟩
    exact (left_comp_apply (he g) _).trans (left_comp_apply rfl _).symm
  have hcov : ∀ y : Y.left, ∃ (W : Scheme.{u}) (j : W ⟶ Y.left), IsOpenImmersion j ∧ y ∈ Set.range j ∧
      IsOpenImmersion (j ≫ f.left) := fun y => by
    have := hρ.surjective
    obtain ⟨z, rfl⟩ := ρ.left.surjective y
    obtain ⟨g, hg⟩ := TopologicalSpace.Opens.mem_iSup.1
      (show z ∈ ρ.left ⁻¹ᵁ (⨆ g, (i g).left.opensRange) from htop ▸ trivial)
    exact ⟨_, (i g).left, hi g, hg, hif g⟩
  have : IsZariskiLocalAtSource @Flat.{u} := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  have h1 : Flat f.left := of_forall_exists_isOpenImmersion (P := @Flat) _ fun y => by
    obtain ⟨W, j, hj, hy, h⟩ := hcov y
    exact ⟨W, j, hj, hy, inferInstance⟩
  have h2 : LocallyOfFinitePresentation f.left :=
    of_forall_exists_isOpenImmersion (P := @LocallyOfFinitePresentation) _ fun y => by
      obtain ⟨W, j, hj, hy, h⟩ := hcov y
      exact ⟨W, j, hj, hy, inferInstance⟩
  have h3 : Mono f.left := inferInstance
  exact IsOpenImmersion.of_flat_of_mono _

/-! ### The components of `(G/P_λ)^J` -/

/-- A `k`-point in the image of an open immersion `C/P ⟶ F` lifts to `C`. -/
private lemma exists_lift_kPoint {G Y F : Over (Spec ↧k)} [GrpObj G] {H : ClosedSubgroupScheme G} {ρ : G ⟶ Y}
    (hρ : IsQuotient H ρ) (f : Y ⟶ F) (hf : IsOpenImmersion f.left) (z : 𝟙_ (Over (Spec ↧k)) ⟶ F)
    (hz : z.left (IsLocalRing.closedPoint k) ∈ Set.range f.left) : ∃ a : kPoints G, a ≫ ρ ≫ f = z := by
  have hr : Set.range z.left ⊆ Set.range f.left := by
    rintro _ ⟨t, rfl⟩
    have : t = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
    rwa [this]
  let l : 𝟙_ (Over (Spec ↧k)) ⟶ Y := Over.homMk (IsOpenImmersion.lift f.left z.left hr) (by
    rw [← Over.w f, IsOpenImmersion.lift_fac_assoc, Over.w z])
  have hl : l ≫ f = z := by ext1; exact IsOpenImmersion.lift_fac _ _ _
  obtain ⟨a, ha⟩ := hρ.exists_kPoints_comp_eq l
  exact ⟨a, by rw [reassoc_of% ha, hl]⟩

/-- A nonempty open subset of a scheme locally of finite type over `k` contains a `k`-point. -/
private lemma exists_kPoint_mem {F : Over (Spec ↧k)} [LocallyOfFiniteType F.hom] (V : F.left.Opens)
    (hV : (V : Set F.left).Nonempty) :
    ∃ z : 𝟙_ (Over (Spec ↧k)) ⟶ F, z.left (IsLocalRing.closedPoint k) ∈ V := by
  by_contra! h
  obtain ⟨v, hv⟩ := hV
  have h1 := opens_eq_top_of_forall_point_mem (V.ι ≫ F.hom) ⊥ fun p hp =>
    absurd (p (IsLocalRing.closedPoint k)).2 (h (Over.homMk (p ≫ V.ι) (by rw [Category.assoc]; exact hp)))
  have h2 : (⟨v, hv⟩ : V) ∈ (⊥ : (V : Scheme.{u}).Opens) := h1 ▸ trivial
  exact h2

/-- `exists_orbit` at any closed point `x = gP_λ` of `(G/P_λ)^J`, for `J` `G`-completely reducible. -/
private lemma exists_orbit_at (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {X : Over (Spec ↧k)} {π : (Spec ↧A).asOver (Spec ↧k) ⟶ X}
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : IsGCompletelyReducible k A
      (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (hs : Smooth (hq.fixed J).hom) (x : 𝟙_ (Over (Spec ↧k)) ⟶ hq.fixed J) :
    ∃ (g : WithConv (A →ₐ[k] k)) (ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
      (hν : CocharFactorsThrough (cIdeal J) ν),
      x ≫ hq.action.fixedByIncl _ = ratPt g ≫ π ∧
      dynamicParabolicIdeal k A ν = dynamicParabolicIdeal k A (cocharConj g c) ∧
      J ≤ leviSubgroup k k ν ∧
      ∀ {Y : Over (Spec ↧k)} {ρ : (Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k) ⟶ Y},
        IsQuotient (dynamicParabolicScheme k (A ⧸ cIdeal J) (cocharRestrict (cIdeal J) ν hν)) ρ →
        ∃ f : Y ⟶ hq.fixed J, IsOpenImmersion f.left ∧
          ρ ≫ f ≫ hq.action.fixedByIncl _ = quotIncl (k := k) (cIdeal J) ≫ hq.action.orbitMap (ratPt g ≫ π) ∧
          x.left (IsLocalRing.closedPoint k) ∈ Set.range f.left := by
  obtain ⟨g, ν, -, h1, h2, h3, -⟩ := hq.exists_chart hred hJ x
  have hν := cocharFactorsThrough_centralizerIdentityIdeal h3
  have hq' := hq.translate (ratPt g) (dynamicParabolicScheme k A ν)
    (mem_dynamicParabolicScheme_pointsSubgroup_iff_conj h2)
  refine ⟨g, ν, hν, h1, h2, h3, fun {Y ρ} hρ => ?_⟩
  obtain ⟨f, hf, hc⟩ := exists_orbit hq' h3 hq.action (hq.action_translate _ _ hq') hs hν hρ
  have ho : hq.action.orbitMap (ratPt g ≫ π) = lift (𝟙 _) (toUnit _ ≫ ratPt g) ≫ μ ≫ π := by
    have h := hq.smulPoints_comp (𝟙 ((Spec ↧A).asOver (Spec ↧k)) : Points _ _) (toUnit _ ≫ ratPt g)
    rw [Hom.mul_def, Category.assoc, Category.assoc] at h
    exact h
  rw [← ho] at hc
  refine ⟨f, hf, hc, ?_⟩
  have hx : η ≫ ρ ≫ f = x := by
    rw [← cancel_mono (hq.action.fixedByIncl _), Category.assoc, Category.assoc, hc, h1, ← Category.assoc,
      IsMonHom.one_hom, Action.comp_orbitMap]
    have h4 : (η : 𝟙_ (Over (Spec ↧k)) ⟶ (Spec ↧A).asOver (Spec ↧k)) =
      (1 : Points ((Spec ↧A).asOver (Spec ↧k)) (𝟙_ (Over (Spec ↧k)))) := (kPoints_one _).symm
    rw [h4, Action.smulPoints_one, toUnit_unique (toUnit (𝟙_ (Over (Spec ↧k)))) (𝟙 _), Category.id_comp]
  exact ⟨(η ≫ ρ).left (IsLocalRing.closedPoint k), left_comp_apply (by rw [Category.assoc, hx]) _⟩

/-- **The connected components of `(G/P_λ)^J`.** Let `G` be reductive, possibly disconnected, let `J` be
`G`-completely reducible, put `C = C_G(J)°` and suppose that the fixed-point scheme `(G/P_λ)^J` is smooth. For every
point `x` of `(G/P_λ)^J` there are `g ∈ G(k)` and a cocharacter `ν` of `C` with `P_ν(G) = gP_λg⁻¹` and `J ≤ L_ν(G)`
such that, for every quotient `C/P_ν(C)`, the orbit map `zP_ν(C) ↦ zgP_λ` is an isomorphism from `C/P_ν(C)` to the
connected component of `(G/P_λ)^J` containing `x`, which is open and closed. -/
theorem IsQuotient.exists_fixed_component (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    {X : Over (Spec ↧k)} {π : (Spec ↧A).asOver (Spec ↧k) ⟶ X}
    (hq : IsQuotient (dynamicParabolicScheme k A c) π)
    {J : Subgroup (WithConv (A →ₐ[k] k))}
    (hJ : IsGCompletelyReducible k A
      (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (hs : Smooth (hq.fixed J).hom) (x : (hq.fixed J).left) :
    ∃ (g : WithConv (A →ₐ[k] k)) (ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
      (hν : CocharFactorsThrough (centralizerIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k)))) ν),
      dynamicParabolicIdeal k A ν = dynamicParabolicIdeal k A (cocharConj g c) ∧
      J ≤ leviSubgroup k k ν ∧
      ∀ {Y : Over (Spec ↧k)} {ρ : (Spec ↧(A ⧸ centralizerIdentityIdeal k A
          (J : Set (WithConv (A →ₐ[k] k))))).asOver (Spec ↧k) ⟶ Y},
        IsQuotient (dynamicParabolicScheme k (A ⧸ centralizerIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k))))
          (cocharRestrict _ ν hν)) ρ →
        ∃ f : Y ⟶ hq.fixed J,
          ρ ≫ f ≫ hq.action.fixedByIncl _ = quotIncl (k := k) (centralizerIdentityIdeal k A
            (J : Set (WithConv (A →ₐ[k] k)))) ≫ hq.action.orbitMap (ratPt g ≫ π) ∧
          IsOpenImmersion f.left ∧ IsClosedImmersion f.left ∧ Set.range f.left = connectedComponent x := by
  have hlft := hq.locallyOfFiniteType_fixed (fun ν => isOpenImmersion_cellMul ν) J
  have hfin : Algebra.FiniteType k (A ⧸ cIdeal J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  let p₀ := IsLocalRing.closedPoint k
  choose g ν hν hx hP hL hf using fun y => exists_orbit_at hred hq hJ hs y
  choose Y ρ hρ using fun y =>
    exists_isQuotient_dynamicParabolicScheme (k := k) (cocharRestrict (cIdeal J) (ν y) (hν y))
  choose f hfo hfc hfx using fun y => hf y (hρ y)
  -- closed points on one orbit
  have hpt : ∀ (y : 𝟙_ (Over (Spec ↧k)) ⟶ hq.fixed J) (a : kPoints ((Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k))),
      (a ≫ ρ y ≫ f y) ≫ hq.action.fixedByIncl _ =
        hq.action.smulPoints (a ≫ quotIncl (k := k) (cIdeal J)) (y ≫ hq.action.fixedByIncl _) := fun y a => by
    rw [Category.assoc, Category.assoc, hfc, ← Category.assoc, Action.comp_orbitMap, hx,
      toUnit_unique (toUnit (𝟙_ (Over (Spec ↧k)))) (𝟙 _), Category.id_comp]
  -- two orbits which meet are equal
  have hmeet : ∀ y y' z : 𝟙_ (Over (Spec ↧k)) ⟶ hq.fixed J, z.left p₀ ∈ Set.range (f y).left →
      z.left p₀ ∈ Set.range (f y').left → y'.left p₀ ∈ Set.range (f y).left := fun y y' z h h' => by
    obtain ⟨a, ha⟩ := exists_lift_kPoint (hρ y) (f y) (hfo y) z h
    obtain ⟨a', ha'⟩ := exists_lift_kPoint (hρ y') (f y') (hfo y') z h'
    have h1 : (a'⁻¹ * a) ≫ ρ y ≫ f y = y' := by
      rw [← cancel_mono (hq.action.fixedByIncl _), hpt, mul_quotIncl, inv_quotIncl, Action.smulPoints_mul, ← hpt, ha,
        ← ha', hpt, ← Action.smulPoints_mul, inv_mul_cancel, Action.smulPoints_one]
    exact ⟨((a'⁻¹ * a : kPoints _) ≫ ρ y).left p₀, left_comp_apply (by rw [Category.assoc, h1]) _⟩
  have hdisj : ∀ y y', y'.left p₀ ∉ Set.range (f y).left →
      Disjoint (Set.range (f y).left) (Set.range (f y').left) := fun y y' h => by
    by_contra hne
    obtain ⟨z, h1, h2⟩ := exists_kPoint_mem ((f y).left.opensRange ⊓ (f y').left.opensRange)
      (Set.not_disjoint_iff_nonempty_inter.1 hne)
    exact h (hmeet y y' z h1 h2)
  -- hence the orbits are closed
  let S := fun y => {y' : 𝟙_ (Over (Spec ↧k)) ⟶ hq.fixed J // y'.left p₀ ∉ Set.range (f y).left}
  have hclosed : ∀ y, IsClosed (Set.range (f y).left) := fun y => by
    have htop : (f y).left.opensRange ⊔ (⨆ y' : S y, (f y').left.opensRange) =
        ⊤ := opens_eq_top_of_forall_kPoints_mem _ fun y' => by
      by_cases h : y'.left p₀ ∈ Set.range (f y).left
      · exact Or.inl h
      · exact Or.inr (TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y', h⟩, hfx y'⟩)
    have hcompl : (Set.range (f y).left)ᶜ =
        ⋃ y' : S y, Set.range (f y').left := by
      refine Set.Subset.antisymm (fun w hw => ?_) (Set.iUnion_subset fun y' => (hdisj y y' y'.2).subset_compl_left)
      rcases (show w ∈ (f y).left.opensRange ⊔ (⨆ y' : S y,
        (f y').left.opensRange) from htop ▸ trivial) with h | h
      · exact absurd h hw
      · obtain ⟨y', hy'⟩ := TopologicalSpace.Opens.mem_iSup.1 h
        exact Set.mem_iUnion.2 ⟨y', hy'⟩
    rw [← isOpen_compl_iff, hcompl]
    exact isOpen_iUnion fun y' => (f y').left.opensRange.isOpen
  -- the orbits cover
  obtain ⟨y, hy⟩ : ∃ y, x ∈ Set.range (f y).left := by
    have htop : (⨆ y, (f y).left.opensRange) = ⊤ := opens_eq_top_of_forall_kPoints_mem _ fun y =>
      TopologicalSpace.Opens.mem_iSup.2 ⟨y, hfx y⟩
    exact TopologicalSpace.Opens.mem_iSup.1 (show x ∈ ⨆ y, (f y).left.opensRange from htop ▸ trivial)
  refine ⟨g y, ν y, hν y, hP y, hL y, fun {Y' ρ'} hρ' => ?_⟩
  obtain ⟨f', hfo', hfc', -⟩ := hf y hρ'
  have hr : Set.range f'.left = Set.range (f y).left := by
    have h0 : ρ' ≫ f' = ρ y ≫ f y := by
      rw [← cancel_mono (hq.action.fixedByIncl _), Category.assoc, Category.assoc, hfc', hfc]
    have h1 : ∀ {Z : Over (Spec ↧k)} (σ : (Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k) ⟶ Z) (φ : Z ⟶ hq.fixed J),
        Surjective σ.left → Set.range φ.left = Set.range (σ ≫ φ).left := fun σ φ hσ => by
      rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, hσ.surj.range_comp]
    rw [h1 ρ' f' hρ'.surjective, h1 (ρ y) (f y) (hρ y).surjective, h0]
  have hcl : IsClosed (Set.range f'.left) := hr ▸ hclosed y
  refine ⟨f', hfc', hfo', IsClosedImmersion.of_isPreimmersion _ hcl, ?_⟩
  have hxr : x ∈ Set.range f'.left := hr ▸ hy
  have hirr : IrreducibleSpace ((Spec ↧(A ⧸ cIdeal J)).asOver (Spec ↧k)).left :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (A ⧸ cIdeal J)))
  have hYc : PreconnectedSpace Y'.left := by
    have := hρ'.surjective
    exact ⟨by rw [← ρ'.left.surjective.range_eq]; exact isPreconnected_range ρ'.left.continuous⟩
  exact Set.Subset.antisymm ((isPreconnected_range f'.left.continuous).subset_connectedComponent hxr)
    (IsClopen.connectedComponent_subset ⟨hcl, f'.left.opensRange.isOpen⟩ hxr)

end Cell

end GroupScheme

end AlgebraicGeometry
