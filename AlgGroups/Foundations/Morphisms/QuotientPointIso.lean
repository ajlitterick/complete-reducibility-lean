import AlgGroups.Foundations.HopfPoints

/-! # Points of a Hopf quotient over an arbitrary base ring -/

open AlgebraicGeometry WithConv

universe u v

namespace AlgebraicGeometry.GroupScheme

variable {R A B : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  [CommRing B] [HopfAlgebra R B] {T : Type u} [CommRing T] [Algebra R T]

variable (T) in
noncomputable def pullOnPoints (f : A →ₐc[R] B) :
    WithConv (B →ₐ[R] T) →* WithConv (A →ₐ[R] T) where
  toFun z := toConv (z.ofConv.comp f.toAlgHom)
  map_one' := by
    apply ofConv_injective
    apply AlgHom.ext
    intro x
    exact congrArg (algebraMap R T) (LinearMap.congr_fun f.counit_comp x)
  map_mul' z w := ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib z w f)

lemma pullOnPoints_injective (f : A →ₐc[R] B) (hf : Function.Surjective f) :
    Function.Injective (pullOnPoints T f) := by
  intro z w h
  apply ofConv_injective
  apply AlgHom.ext
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact AlgHom.congr_fun (congrArg ofConv h) x

variable (I : Ideal A) [I.IsHopfIdeal R]

variable (R T) in
noncomputable abbrev quotientPull :=
  pullOnPoints T (Bialgebra.Quotient.mkBialgHom (R := R) I)

lemma quotientPull_kills (z : WithConv ((A ⧸ I) →ₐ[R] T)) :
    KillsIdeal R A I (quotientPull R T I z) := by
  intro a ha
  change z.ofConv (Ideal.Quotient.mk I a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]

lemma quotientPull_injective :
    Function.Injective (quotientPull R T I) :=
  pullOnPoints_injective _ Ideal.Quotient.mk_surjective

lemma quotientPull_range (z : WithConv (A →ₐ[R] T)) :
    z ∈ Set.range (quotientPull R T I) ↔ KillsIdeal R A I z := by
  constructor
  · rintro ⟨w,rfl⟩
    exact quotientPull_kills I w
  · intro h
    refine ⟨toConv (Ideal.Quotient.liftₐ I z.ofConv h),?_⟩
    apply ofConv_injective
    apply AlgHom.ext
    intro x
    rfl

variable {G : Type v} [Group G] (e : WithConv (A →ₐ[R] T) ≃* G) (H : Subgroup G)
  (h : ∀ z, KillsIdeal R A I z ↔ e z ∈ H)

/-- Transport the description by equations into a multiplicative
equivalence on points, allowing a change of ambient group. -/
noncomputable def quotientPointIso (h : ∀ z, KillsIdeal R A I z ↔ e z ∈ H) :
    WithConv ((A ⧸ I) →ₐ[R] T) ≃* H := by
  let m := (e.toMonoidHom.comp (quotientPull R T I)).codRestrict H
    (fun z => (h _).mp (quotientPull_kills I z))
  refine MulEquiv.ofBijective m ⟨fun x y he =>
    quotientPull_injective I (e.injective (congrArg Subtype.val he)),?_⟩
  rintro ⟨g,hg⟩
  obtain ⟨z,rfl⟩ := e.surjective g
  obtain ⟨w,rfl⟩ := (quotientPull_range I z).mpr ((h _).mpr hg)
  exact ⟨w,rfl⟩

lemma quotientPointIso_val (z : WithConv ((A ⧸ I) →ₐ[R] T)) :
    (quotientPointIso I e H h z).val = e (quotientPull R T I z) := rfl

end AlgebraicGeometry.GroupScheme
