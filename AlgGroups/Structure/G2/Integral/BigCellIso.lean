import AlgGroups.Structure.G2.Integral.CellRing
import AlgGroups.Structure.G2.Integral.Points

/-! # The principal open big cell as an isomorphism of coordinate rings -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace SplitG2

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]

variable (R)

noncomputable def principalMinors : IntegralCoord R :=
  matrixEntry R 0 0 * (matrixEntry R 0 0 * matrixEntry R 1 1 -
    matrixEntry R 0 1 * matrixEntry R 1 0)

noncomputable def cellMap : IntegralCoord R →ₐ[R] CellRing R :=
  ((integralPoints R (CellRing R)).symm (cellToForms _ (universalData R))).ofConv

lemma cellMap_entry (i j : Fin 7) :
    cellMap R (matrixEntry R i j) = cellWord (universalData R) (unitAxis _ j) i := by
  rw [cellMap,← integralPoints_entry,MulEquiv.apply_symm_apply]
  rfl

lemma map_cellWord_entry {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (z : CellData A) (i j : Fin 7) :
    φ (cellWord z (unitAxis A j) i) = cellWord (mapCellData φ z) (unitAxis B j) i := by
  have hj : φ ∘ unitAxis A j = unitAxis B j := congrFun (map_unitAxis φ) j
  have he := map_cellWord φ z (unitAxis A j)
  rw [hj] at he
  exact congrFun he i

lemma cellMap_eval (φ : CellRing R →ₐ[R] T) :
    integralPoints R T (toConv (φ.comp (cellMap R))) = cellToForms T (readData R φ) := by
  apply forms_ext
  intro i j
  rw [integralPoints_entry,ofConv_toConv,AlgHom.comp_apply,cellMap_entry]
  dsimp only [cellToForms,readData]
  exact map_cellWord_entry φ.toRingHom (universalData R) i j

theorem cellMap_injective_points :
    Function.Injective (fun φ : CellRing R →ₐ[R] T => φ.comp (cellMap R)) := by
  intro φ ψ h
  have he := congrArg (fun g => integralPoints R T (toConv g)) h
  rw [cellMap_eval,cellMap_eval] at he
  apply (dataEquiv R T).injective
  apply cellWord_injective
  exact congrArg Subtype.val he

lemma principalMinors_unit (g : IntegralCoord R →ₐ[R] T) :
    IsUnit (g (principalMinors R)) ↔ BigCell (integralPoints R T (toConv g)).val := by
  rw [BigCell,minorTwo]
  simp only [principalMinors,map_mul,map_sub,integralPoints_entry]
  constructor
  · intro h
    exact ⟨(integralPoints R T (toConv g)).property,
      isUnit_of_mul_isUnit_left h,isUnit_of_mul_isUnit_right h⟩
  · exact fun h => h.2.1.mul h.2.2

theorem cellMap_range (g : IntegralCoord R →ₐ[R] T) :
    g ∈ Set.range (fun φ : CellRing R →ₐ[R] T => φ.comp (cellMap R)) ↔
      IsUnit (g (principalMinors R)) := by
  rw [principalMinors_unit,← cellWord_range]
  constructor
  · rintro ⟨φ,rfl⟩
    rw [cellMap_eval]
    exact ⟨readData R φ,rfl⟩
  · rintro ⟨z,hz⟩
    obtain ⟨φ,rfl⟩ := (dataEquiv R T).surjective z
    refine ⟨φ,toConv_injective ((integralPoints R T).injective ?_)⟩
    rw [cellMap_eval]
    exact Subtype.ext hz

theorem exists_bigCellIso :
    ∃ e : Localization.Away (principalMinors R) ≃ₐ[R] CellRing R,
      ∀ x, e (algebraMap (IntegralCoord R) _ x) = cellMap R x :=
  IsLocalization.Away.exists_iso_of_range (principalMinors R) (cellMap R)
    (fun {_} _ _ {_ _} h => cellMap_injective_points R h) (fun {_} _ _ g => cellMap_range R g)

noncomputable def bigCellIso := (exists_bigCellIso R).choose

lemma bigCellIso_entry (i j : Fin 7) :
    bigCellIso R (algebraMap (IntegralCoord R) _ (matrixEntry R i j)) =
      cellWord (universalData R) (unitAxis _ j) i :=
  ((exists_bigCellIso R).choose_spec _).trans (cellMap_entry R i j)

end SplitG2
