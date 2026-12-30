import AlgGroups.LinearAlgebra.Splittings.ChainGraded

/-! # Opposite chains as splittings over any ring -/

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}

/-- D consists of exactly the chosen complements to F. -/
structure SplittingFlag (F D : Set (Submodule R V)) : Prop extends SplitsChain F D where
  exhaustive : ∀ W ∈ D, ∃ U ∈ F, IsCompl U W

variable {e : V ≃ₗ[R] V}

lemma UnitriangularOn.fixes (ht : UnitriangularOn F e.toLinearMap)
    (hc : IsChain (· ≤ ·) F) (hu : U ∈ F) : orderIsoMapComap e U = U := by
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [orderIsoMapComap_apply,mem_map_equiv,LinearEquiv.symm_apply_apply]
  exact (ht.mem_iff hc hu y).symm

lemma UnitriangularOn.map_complement (ht : UnitriangularOn F e.toLinearMap)
    (hc : IsChain (· ≤ ·) F) (hu : U ∈ F) (ha : IsCompl U W) :
    IsCompl U (orderIsoMapComap e W) := by
  have hs := (orderIsoMapComap e).isCompl_iff.mp ha
  rwa [ht.fixes hc hu] at hs

theorem SplittingFlag.map (hd : SplittingFlag F D)
    (hc : IsChain (· ≤ ·) F) (ht : UnitriangularOn F e.toLinearMap) :
    SplittingFlag F (orderIsoMapComap e '' D) := by
  constructor
  · refine ⟨IsChain.image_iso_iff.mpr hd.chain,?_⟩
    intro U hu
    obtain ⟨W,hw,ha⟩ := hd.complement U hu
    exact ⟨_,Set.mem_image_of_mem _ hw,ht.map_complement hc hu ha⟩
  rintro _ ⟨W,hw,rfl⟩
  obtain ⟨U,hu,ha⟩ := hd.exhaustive W hw
  exact ⟨U,hu,ht.map_complement hc hu ha⟩

lemma UnitriangularOn.changes_image (ht : UnitriangularOn F e.toLinearMap)
    (hc : IsChain (· ≤ ·) F) (hd : IsChain (· ≤ ·) D) :
    ChangesSplitting F D (orderIsoMapComap e '' D) e.toLinearMap := by
  refine ⟨ht,?_⟩
  intro U hu W hw Z hz ha hb v hv
  have hchain : IsChain (· ≤ ·) (orderIsoMapComap e '' D) := IsChain.image_iso_iff.mpr hd
  apply chain_complement_anti hchain hz (Set.mem_image_of_mem _ hw) hb
    (ht.map_complement hc hu ha) le_rfl
  exact mem_map_of_mem hv

theorem SplittingFlag.change_image (hd : SplittingFlag F D) (he : SplittingFlag F E)
    (h : F.Finite) (hc : IsChain (· ≤ ·) F) :
    orderIsoMapComap (changeSplitting h hc hd.toSplitsChain he.toSplitsChain) '' D = E := by
  let e := changeSplitting h hc hd.toSplitsChain he.toSplitsChain
  have eq (U) (hu : U ∈ F) (W) (hw : W ∈ D) (Z) (hz : Z ∈ E)
      (ha : IsCompl U W) (hb : IsCompl U Z) : orderIsoMapComap e W = Z := by
    ext v
    obtain ⟨x,rfl⟩ := e.surjective v
    rw [orderIsoMapComap_apply,mem_map_equiv,LinearEquiv.symm_apply_apply]
    exact (changeSplitting_mem_iff h hc hd.toSplitsChain he.toSplitsChain hu hw hz ha hb x).symm
  apply Set.Subset.antisymm
  · rintro _ ⟨W,hw,rfl⟩
    obtain ⟨U,hu,ha⟩ := hd.exhaustive W hw
    obtain ⟨Z,hz,hb⟩ := he.complement U hu
    exact (eq U hu W hw Z hz ha hb).symm ▸ hz
  intro Z hz
  obtain ⟨U,hu,hb⟩ := he.exhaustive Z hz
  obtain ⟨W,hw,ha⟩ := hd.complement U hu
  exact ⟨W,hw,eq _ hu W hw Z hz ha hb⟩

theorem SplittingFlag.eq_change (hd : SplittingFlag F D) (he : SplittingFlag F E)
    (h : F.Finite) (hc : IsChain (· ≤ ·) F) (ht : UnitriangularOn F e.toLinearMap)
    (hi : orderIsoMapComap e '' D = E) :
    e = changeSplitting h hc hd.toSplitsChain he.toSplitsChain := by
  have ha := ht.changes_image hc hd.chain
  rw [hi] at ha
  exact LinearEquiv.toLinearMap_injective (ha.unique (changeSplitting_spec h hc
    hd.toSplitsChain he.toSplitsChain) h hc hd.toSplitsChain he.toSplitsChain)

end Submodule
