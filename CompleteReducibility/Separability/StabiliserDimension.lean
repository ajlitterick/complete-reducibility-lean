import AlgGroups.Structure.GIT.OrbitDimension
import ReductiveReps.GIT.OrbitLimit
import CompleteReducibility.DisconnectedKempf

/-! # Relative centralisers under degeneration

For Theorem 5.1 we need the strict increase of the stabiliser dimension
on the boundary of an orbit. The tuples can be indexed by an entire
subgroup. Noetherianity of the square of the acting group gives finite
sets of functions detecting the fibres of each of the two orbit maps.
We use the generic fibre theorem for the resulting finitely generated
algebra and translate a generic fibre back to the stabiliser. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme
open DisconnectedKempf

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f

variable [IsAlgClosed k]

variable {I : Type u}
local notation:max "F" => tupleFun k A I
local notation:max "stab" φ:max v:max => Subgroup.comap (pull φ) (Subgroup.centralizer (Set.range v))

omit [Algebra.FiniteType k B] [IsAlgClosed k] in
private theorem orbit_equation_iff (φ : A →ₐc[k] B)
    (v : I → Pt A) (θ : F →ₐ[k] B)
    (ht : ∀ (f : F) (g : Pt B), g.ofConv (θ f) = f.1 (conjTuples I (pull φ g) v))
    (x y : Pt B) : (∀ a, x.ofConv (θ a) = y.ofConv (θ a)) ↔ y⁻¹ * x ∈ stab φ v := by
  have hxy : (∀ a, x.ofConv (θ a) = y.ofConv (θ a)) ↔
      conjTuples I (pull φ x) v = conjTuples I (pull φ y) v := by
    simp only [ht]
    constructor
    · intro h
      funext i
      apply ofConv_injective
      ext a
      exact h ⟨_,coord_mem_tupleFun i a⟩
    · intro h a
      rw [h]
  rw [hxy,Subgroup.mem_comap,map_mul,map_inv,mem_centralizer_iff]
  constructor
  · rintro h _ ⟨i,rfl⟩
    have he : pull φ x * v i * (pull φ x)⁻¹ = pull φ y * v i * (pull φ y)⁻¹ := congrFun h i
    calc
      _ = (pull φ y)⁻¹ * (pull φ y * v i * (pull φ y)⁻¹) * pull φ x := by group
      _ = _ := by rw [← he]; group
  · intro h
    funext i
    change pull φ x * v i * (pull φ x)⁻¹ = pull φ y * v i * (pull φ y)⁻¹
    have e := h _ ⟨i,rfl⟩
    calc
      _ = pull φ y * ((pull φ y)⁻¹ * pull φ x * v i) * (pull φ x)⁻¹ := by group
      _ = _ := by rw [← e]; group

/-- A tuple on the boundary of an orbit of a connected group has a
strictly larger stabiliser. Tuples need not be finite. -/
theorem stabiliser_boundary_lt [IsDomain B] (φ : A →ₐc[k] B)
    (v w : I → Pt A) (hw : InClosure (pull φ).range v w)
    (hne : ∀ g ∈ (pull φ).range, w ≠ conjTuples I g v) :
    algDim (B ⧸ vanishingIdeal k B (stab φ v)) <
      algDim (B ⧸ vanishingIdeal k B (stab φ w)) := by
  classical
  have orb (z : I → Pt A) : ∃ θ : F →ₐ[k] B,
      ∀ (f : F) (g : Pt B), g.ofConv (θ f) = f.1 (conjTuples I (pull φ g) z) := by
    apply exists_orbit_algHom
    intro f hf
    obtain ⟨a,h⟩ := exists_regular_orbitMap hf z
    exact ⟨φ a,fun g => h (pull φ g)⟩
  obtain ⟨θ,hθ⟩ := orb v
  obtain ⟨ψ,hψ⟩ := orb w
  obtain ⟨s,hs⟩ := finite_orbit_equations θ
  obtain ⟨t,ht⟩ := finite_orbit_equations ψ
  obtain ⟨b,hb,hbv,hbw⟩ := exists_tupleFun_boundary_hom φ v
  let a : F := ⟨b,hb⟩
  let u := insert a (s ∪ t)
  let R := Algebra.adjoin k (u : Set F)
  have : Algebra.FiniteType k R := R.fg_iff_finiteType.mp ⟨u,rfl⟩
  have d₁ := orbit_dimension (θ.comp R.val) (stab φ v) fun x y =>
    (Iff.trans ⟨fun h => hs x y fun i hi => h ⟨i,Algebra.subset_adjoin
      (show i ∈ u from Finset.mem_insert_of_mem (Finset.mem_union_left _ hi))⟩,
      fun h i => h i.1⟩ (orbit_equation_iff φ v θ hθ x y))
  have d₂ := orbit_dimension (ψ.comp R.val) (stab φ w) fun x y =>
    (Iff.trans ⟨fun h => ht x y fun i hi => h ⟨i,Algebra.subset_adjoin
      (show i ∈ u from Finset.mem_insert_of_mem (Finset.mem_union_right _ hi))⟩,
      fun h i => h i.1⟩ (orbit_equation_iff φ w ψ hψ x y))
  have hlt : RingHom.ker (θ.comp R.val).toRingHom < RingHom.ker (ψ.comp R.val).toRingHom := by
    refine lt_of_le_not_ge ?_ ?_
    · intro f hf
      change θ f.1 = 0 at hf
      change ψ f.1 = 0
      apply eq_of_forall_point (k := k)
      intro g
      rw [hψ,map_zero]
      have hg : pull φ g ∈ (pull φ).range := ⟨_,rfl⟩
      apply hw.trans (inClosure_of_mem hg w) _ f.1.2
      rintro _ ⟨x,rfl⟩
      rw [← hθ,hf,map_zero]
    · intro h
      have hz : ψ a = 0 := by
        apply eq_of_forall_point (k := k)
        intro g
        rw [hψ,map_zero]
        have hg : pull φ g ∈ (pull φ).range := ⟨_,rfl⟩
        refine hbw _ (hw.trans (inClosure_of_mem hg w)) fun y hy he => ?_
        apply hne _ ((pull φ).range.mul_mem ((pull φ).range.inv_mem hg) hy)
        rw [map_mul,map_inv,Equiv.Perm.mul_apply]
        rw [← he]
        exact ((conjTuples I (pull φ g)).symm_apply_apply w).symm
      have ha : a ∈ R := Algebra.subset_adjoin (show a ∈ u from Finset.mem_insert_self _ _)
      have hz' : θ a = 0 := h (x := ⟨a,ha⟩) hz
      have e := hθ a 1
      rw [hz',map_zero,map_one,map_one] at e
      exact hbv e.symm
  have hsum := orbit_dimension_lt _ _ hlt
  omega

end AlgebraicGeometry.GroupScheme
