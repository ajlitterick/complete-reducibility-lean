import AlgGroups.Structure.GIT.TupleOrbits.ClosedSets

/-! # Closed orbits above the orbit of a projected tuple

In Theorem 4.12 the inverse image is tested for Zariski closedness
in the ambient product Gⁿ. -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
open DisconnectedKempf RelativeOrbit
variable {k A B D : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [CommRing D] [HopfAlgebra k D] {n : ℕ}
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

/-- The inverse image of the projected orbit, regarded as a subset of Gⁿ.
The actor T lies in N and acts on both sides by its images. -/
def orbitFibre (j : Pt D →* Pt A) (p : Pt D →* Pt B)
    (T : Subgroup (Pt D)) (v : Fin n → Pt D) : Set (Fin n → Pt A) :=
  (fun w => j ∘ w) '' {w : Fin n → Pt D | ∃ g ∈ T.map p,
    p ∘ w = conjTuples (Fin n) g (p ∘ v)}

theorem mem_orbitFibre (j : Pt D →* Pt A) (p : Pt D →* Pt B)
    (T : Subgroup (Pt D)) (v : Fin n → Pt D) :
    j ∘ v ∈ orbitFibre j p T v :=
  ⟨v,⟨1,one_mem _,by rw [map_one]; rfl⟩,rfl⟩

end AlgebraicGeometry.GroupScheme
