import Mathlib.RingTheory.Localization.Away.Basic

/-! # Recognising a principal open set by points over algebras -/

universe u

namespace IsLocalization.Away

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

lemma liftAlgHom_algebraMap {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (x : A) {f : A →ₐ[R] B} (h : IsUnit (f x)) (a : A) :
    liftAlgHom x h (algebraMap A (Localization.Away x) a) = f a :=
  lift_eq (S := Localization.Away x) (g := f.toRingHom) x h a

/-- It suffices to test the image and injectivity statements on B
and the principal localisation itself. -/
theorem exists_iso_of_points (x : A) (f : A →ₐ[R] B)
    (hu : IsUnit (f x))
    (hi : Function.Injective (fun g : B →ₐ[R] B => g.comp f))
    (hs : ∃ g : B →ₐ[R] Localization.Away x,
      g.comp f = IsScalarTower.toAlgHom R A (Localization.Away x)) :
    ∃ e : Localization.Away x ≃ₐ[R] B, ∀ a, e (algebraMap A _ a) = f a := by
  obtain ⟨g,hg⟩ := hs
  let l : Localization.Away x →ₐ[R] B := liftAlgHom x hu
  have hl (a : A) : l (algebraMap A (Localization.Away x) a) = f a :=
    liftAlgHom_algebraMap x hu a
  have hg' (a : A) : g (f a) = algebraMap A (Localization.Away x) a :=
    AlgHom.congr_fun hg a
  have he : g.comp l = AlgHom.id R (Localization.Away x) := by
    apply IsLocalization.algHom_ext (Submonoid.powers x)
    apply AlgHom.ext
    intro a
    change g (l (algebraMap A (Localization.Away x) a)) = _
    rw [hl,hg']
    rfl
  have he' : l.comp g = AlgHom.id R B := by
    apply hi
    apply AlgHom.ext
    intro a
    change l (g (f a)) = f a
    rw [hg',hl]
  exact ⟨AlgEquiv.ofAlgHom l g he' he,hl⟩

/-- A form convenient for chart calculations. -/
theorem exists_iso_of_range (x : A) (f : A →ₐ[R] B)
    (hi : ∀ {U : Type u} [CommRing U] [Algebra R U],
      Function.Injective (fun g : B →ₐ[R] U => g.comp f))
    (hs : ∀ {U : Type u} [CommRing U] [Algebra R U] (g : A →ₐ[R] U),
      g ∈ Set.range (fun z : B →ₐ[R] U => z.comp f) ↔ IsUnit (g x)) :
    ∃ e : Localization.Away x ≃ₐ[R] B, ∀ a, e (algebraMap A _ a) = f a :=
  exists_iso_of_points x f ((hs f).mp ⟨AlgHom.id _ _,rfl⟩) hi
    ((hs _).mpr (algebraMap_isUnit (S := Localization.Away x) x))

end IsLocalization.Away
