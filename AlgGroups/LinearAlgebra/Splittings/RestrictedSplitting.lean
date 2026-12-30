import AlgGroups.LinearAlgebra.Splittings.ChainProjectionTransport
import AlgGroups.LinearAlgebra.Splittings.ChainCoordinates

/-! # Linear parameters for changes of splitting constrained to a subring -/

namespace Submodule

open Module

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E : Set (Submodule R V)} {U W Y Z : Submodule R V}
    {B : Subring (End R V)} {f g : End R V}

variable {S : Set (End R V)}

/-- A unitriangular operator in a subring is already a unit there. -/
theorem UnitriangularOn.unit_in_subring (ht : UnitriangularOn F f) (hf : F.Finite)
    (hc : IsChain (· ≤ ·) F) (hm : f ∈ B) : IsUnit (⟨f,hm⟩ : B) := by
  let u : B := ⟨f,hm⟩
  have he : SameGraded F f 1 := ht
  have hn : IsNilpotent (u-1) := by
    refine ⟨F.ncard + 1,Subtype.ext ?_⟩
    change B.subtype ((u-1) ^ (F.ncard+1)) = 0
    rw [map_pow,map_sub,map_one]
    exact he.pow_sub hf hc
  simpa only [sub_add_cancel] using hn.isUnit_add_one

/-- A splitting with projections in B is transported to another such
splitting precisely when the unique change operator lies in B. -/
theorem ChangesSplitting.projectionsIn_iff (h : ChangesSplitting F D E f)
    (hf : F.Finite) (hc : IsChain (· ≤ ·) F) (hd : SplitsChain F D)
    (he : SplitsChain F E) (hp : ProjectionsIn B F D) :
    ProjectionsIn B F E ↔ f ∈ B := by
  refine ⟨h.mem_of_projections hf hc hd he hp,?_⟩
  intro hm U hu Z hz hb
  obtain ⟨Y,hy,ha⟩ := hd.complement _ hu
  have hmul : U.projection Z hb * f ∈ B := by
    rw [← h.projection hc hu hy hz ha hb]
    exact B.mul_mem hm (hp U hu Y hy ha)
  obtain ⟨u,hu'⟩ := h.unitriangular.unit_in_subring hf hc hm
  have hi : f * (↑(u⁻¹) : B).val = 1 := by
    have h' : (u : B) * (↑(u⁻¹) : B) = 1 := u.val_inv
    rw [hu'] at h'
    exact congrArg Subtype.val h'
  have := B.mul_mem hmul (↑(u⁻¹) : B).property
  rwa [mul_assoc,hi,mul_one] at this

theorem projectionsIn_coordinates (hf : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hs : ∀ a ∈ S, PreservesChain F a) (hd : D ∈ invariantSplittings F S)
    (hp : ProjectionsIn B F D) (n : loweringMaps F S) :
    ProjectionsIn B F (splittingCoordinates hf hc hs hd n).val ↔ n.val ∈ B := by
  have ht : UnitriangularOn F (loweringEquiv hf hc n).toLinearMap :=
    ((mem_loweringMaps_iff _).mp n.property).1
  have he := (loweringEquiv_image hf hc hd n).1
  rw [splittingCoordinates_apply,
    (ht.changes_image hc hd.1.chain).projectionsIn_iff hf hc hd.1.toSplitsChain
      he.toSplitsChain hp,loweringEquiv_apply]
  change n.val + (1 : End R V) ∈ B ↔ _
  exact ⟨fun h => by simpa only [add_sub_cancel_right] using B.sub_mem h B.one_mem,
    fun h => B.add_mem h B.one_mem⟩

/-- Restriction of the original transport coordinates. -/
noncomputable def restrictedSplittingCoordinates (hf : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hs : ∀ a ∈ S, PreservesChain F a) (hd : D ∈ invariantSplittings F S)
    (hp : ProjectionsIn B F D) :
    {n : End R V // n ∈ loweringMaps F S ∧ n ∈ B} ≃
      {E // E ∈ invariantSplittings F S ∧ ProjectionsIn B F E} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ loweringMaps F S) (· ∈ B)).symm.trans
    ((Equiv.subtypeEquiv (splittingCoordinates hf hc hs hd)
      (fun n => (projectionsIn_coordinates hf hc hs hd hp n).symm)).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ invariantSplittings F S) (ProjectionsIn B F)))

end Submodule
