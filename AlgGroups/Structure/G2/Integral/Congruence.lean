import AlgGroups.Structure.G2.Integral.CellKernel
import AlgGroups.Structure.G2.Integral.MapForms

/-! # The kernel of reduction for the split group -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace SplitG2

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]

variable (R T)

lemma mapTransform_eq_of_axes {g : Transform R} {h : Transform T}
    (he : ∀ j, algebraMap R T ∘ g (unitAxis R j) = h (unitAxis T j)) :
    mapTransform R T g = h := by
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun T (Fin 7)).ext
  intro j
  rw [Pi.basisFun_apply]
  change mapTransform R T g (unitAxis T j) = h (unitAxis T j)
  ext i
  rw [mapTransform_entry]
  exact congrFun (he j) i

theorem mapTransform_cell (z : CellData R) :
    mapTransform R T (cellWord z) = cellWord (mapCellData (algebraMap R T) z) := by
  apply mapTransform_eq_of_axes
  intro j
  have hj : algebraMap R T ∘ unitAxis R j = unitAxis T j :=
    congrFun (map_unitAxis (algebraMap R T)) j
  rw [map_cellWord,hj]

lemma mapTransform_minorTwo (g : Transform R) :
    minorTwo (mapTransform R T g) = algebraMap R T (minorTwo g) := by
  simp only [minorTwo,mapTransform_entry,map_sub,map_mul]

lemma minorTwo_one : minorTwo (1 : Transform R) = 1 := by
  simp [minorTwo,unitAxis]

lemma ker_iff {g : formSubgroup R} :
    g ∈ (mapForms R T).ker ↔ mapTransform R T g.val = 1 := by
  rw [MonoidHom.mem_ker,Subtype.ext_iff,mapForms_val]
  rfl

def cellToForms (z : CellData R) : formSubgroup R :=
  ⟨cellWord z,cellWord_preserves z⟩

lemma cellToForms_ker (z : CellData R) :
    cellToForms R z ∈ (mapForms R T).ker ↔
      mapCellData (algebraMap R T) z = baseCell T := by
  rw [ker_iff]
  change mapTransform R T (cellWord z) = 1 ↔ _
  rw [mapTransform_cell,← cellWord_base (R := T),cellWord_injective.eq_iff]

def cellInKernel (z : CellKernel (algebraMap R T)) : (mapForms R T).ker :=
  ⟨cellToForms R z.val,(cellToForms_ker R T z.val).mpr z.property⟩

variable [IsLocalHom (algebraMap R T)]

theorem kernel_in_bigCell (g : formSubgroup R) (hg : g ∈ (mapForms R T).ker) :
    BigCell g.val := by
  have he := (ker_iff R T).mp hg
  refine ⟨g.property,isUnit_of_map_unit (algebraMap R T) _ ?_,
    isUnit_of_map_unit (algebraMap R T) _ ?_⟩
  · rw [← mapTransform_entry,he]
    simp [unitAxis]
  · rw [← mapTransform_minorTwo,he,minorTwo_one]
    exact isUnit_one

theorem cellInKernel_bijective : Function.Bijective (cellInKernel R T) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply cellWord_injective
    exact congrArg (fun g => g.val.val) h
  · rintro ⟨g,hg⟩
    obtain ⟨z,hz⟩ := (cellWord_range _).mpr (kernel_in_bigCell R T g hg)
    have he : cellToForms R z = g := Subtype.ext hz
    exact ⟨⟨z,(cellToForms_ker R T z).mp (he.symm ▸ hg)⟩,Subtype.ext he⟩

/-- A bijection of sets. No finiteness or nilpotence assumption on
the kernel, no surjectivity assumption on the map. -/
noncomputable def congruenceEquiv :
    Fourteen (RingHom.ker (algebraMap R T)) ≃ (mapForms R T).ker :=
  (kernelCellEquiv (algebraMap R T)).trans (Equiv.ofBijective _ (cellInKernel_bijective R T))

end SplitG2
