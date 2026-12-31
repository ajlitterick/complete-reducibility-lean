import AlgGroups.Structure.Lie.LimitGrade
import AlgGroups.Structure.Lie.Separability.Basic
import AlgGroups.Structure.Lie.WeightFiltration

/-! # Fixed vectors in a split weight filtration

We compare the fixed vectors of H on Lie K to those of the limit
subgroup. On each graded piece the action is that of the
limit subgroup. Semisimplicity gives an H-stable section, so no new
fixed vectors can appear in the associated graded module. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
local notation:max "D₀" => PointDerivation k A
local notation:max "P" c:max i:max => pdWeightProj c i
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

variable (c : Cocharacter k (Spec[k] A)) [Algebra.FiniteType k A] [IsAlgClosed k] [_root_.IsReduced A]

variable (K : Ideal A) (H : Subgroup (WithConv (A →ₐ[k] k)))
local notation:max "L" => pointDerivationKill (k := k) K

private theorem part_stable (hs : AdStable H L) (hp : H ≤ parSubgroup k k c) (i : ℤ) :
    AdStable H (part c L i) := by
  rintro x hx D ⟨hd,h⟩
  refine ⟨hs x hx D hd,fun j hj => ?_⟩
  rw [on_grade c (hp hx) j D (fun n hn => h n (hn.trans hj)),h j hj,map_zero]

/-- A fixed vector in a grade lifts to a fixed vector of the original
group when the action on Lie K is semisimple. -/
theorem lift_fixed_grade (hs : AdStable H L) (hp : H ≤ parSubgroup k k c)
    (hss : IsSemisimpleAd K H) (i : ℤ) (D : D₀) (hD : D ∈ L)
    (hfix : D ∈ lieFixed (limitImage c H)) (hlo : ∀ j < i, P c j D = 0) :
    ∃ F ∈ part c (L ⊓ lieFixed H) i, P c i F = P c i D := by
  obtain ⟨U,hd,hsum,hu⟩ := hss (part c L (i+1)) (fun _ hx => hx.1) (part_stable c K H hs hp (i+1))
  obtain ⟨E,hE,F,hF,he⟩ := Submodule.mem_sup.mp (hsum.ge hD)
  have hFL : F ∈ L := hsum.le (Submodule.mem_sup_right hF)
  have hproj (j : ℤ) (hj : j ≤ i) : P c j F = P c j D := by
    rw [← he,map_add,hE.2 j (by omega),zero_add]
  have hpart : F ∈ part c L i :=
    ⟨hFL,fun j hj => (hproj j hj.le).trans (hlo j hj)⟩
  refine ⟨F,⟨⟨hFL,?_⟩,hpart.2⟩,hproj i le_rfl⟩
  intro x hx
  apply sub_eq_zero.mp
  apply (Submodule.mem_bot k).mp
  apply hd.le_bot
  refine ⟨?_,U.sub_mem (hu x hx F hF) hF⟩
  rw [part_succ]
  refine ⟨Submodule.sub_mem _ (part_stable c K H hs hp i x hx F hpart) hpart,?_⟩
  change P c i (Ad x F - F) = 0
  rw [map_sub,on_grade c (hp hx) i F hpart.2,hproj i le_rfl,
    ← pdWeightProj_Ad (limitMapPoints_mem_leviSubgroup c _)]
  have hx' : limitMapPoints c ⟨x,hp hx⟩ ∈ limitImage c H :=
    (mem_limitImage_iff c hp _).mpr ⟨x,hx,rfl⟩
  rw [hfix _ hx',sub_self]

/-- Fixed vectors of the limit subgroup on Lie K have dimension at most
that of the original fixed vectors when the H-action is semisimple. -/
theorem limit_lieFixed_le (hs : AdStable H L) (hp : H ≤ parSubgroup k k c)
    (hss : IsSemisimpleAd K H) :
    Module.finrank k (L ⊓ lieFixed (limitImage c H) : Submodule k D₀) ≤
      Module.finrank k (L ⊓ lieFixed H : Submodule k D₀) := by
  apply compare_parts c
  intro i
  rintro _ ⟨D,⟨⟨hD,hfix⟩,hlo⟩,rfl⟩
  exact lift_fixed_grade c K H hs hp hss i D hD hfix hlo

end AlgebraicGeometry.GroupScheme
