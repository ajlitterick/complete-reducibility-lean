import AlgGroups.LinearAlgebra.Splittings.ChainOpposite
import AlgGroups.LinearAlgebra.Splittings.ChainNilpotence

/-! # Equivariant changes of splitting and strictly lowering maps -/

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}
    {S : Set (Module.End R V)}

/-- The full flag of complements, with invariance under an arbitrary
family of endomorphisms. The maps need not commute with one another. -/
def invariantSplittings (F : Set (Submodule R V)) (S : Set (Module.End R V)) :
    Set (Set (Submodule R V)) :=
  {D | SplittingFlag F D ∧ ∀ a ∈ S, PreservesChain D a}

/-- The strictly lowering endomorphisms commuting with the family S. -/
def loweringMaps (F : Set (Submodule R V)) (S : Set (Module.End R V)) :
    Set (Module.End R V) :=
  {f | SameGraded F f 0 ∧ ∀ a ∈ S, f.comp a = a.comp f}

lemma mem_loweringMaps_iff (f : Module.End R V) :
    f ∈ loweringMaps F S ↔ UnitriangularOn F (f + LinearMap.id) ∧
      ∀ a ∈ S, (f + LinearMap.id).comp a = a.comp (f + LinearMap.id) := by
  simp only [loweringMaps,Set.mem_ofPred_eq,SameGraded,LinearMap.zero_apply,sub_zero,
    UnitriangularOn,LinearMap.add_apply,LinearMap.id_apply,add_sub_cancel_right,
    LinearMap.add_comp,LinearMap.comp_add,LinearMap.id_comp,LinearMap.comp_id,add_left_inj]

lemma sub_id_mem_loweringMaps_iff (f : Module.End R V) :
    f - LinearMap.id ∈ loweringMaps F S ↔ UnitriangularOn F f ∧
      ∀ a ∈ S, f.comp a = a.comp f := by
  rw [mem_loweringMaps_iff,sub_add_cancel]

lemma preservesChain_image_of_commute {e : V ≃ₗ[R] V} {a : Module.End R V}
    (ha : PreservesChain D a) (he : e.toLinearMap.comp a = a.comp e.toLinearMap) :
    PreservesChain (orderIsoMapComap e '' D) a := by
  rintro _ ⟨W,hw,rfl⟩ x hx
  rw [orderIsoMapComap_apply] at hx ⊢
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
  exact mem_map.mpr ⟨_,ha W hw v hv,DFunLike.congr_fun he v⟩

theorem invariantSplittings_map {e : V ≃ₗ[R] V}
    (hd : D ∈ invariantSplittings F S) (hc : IsChain (· ≤ ·) F)
    (ht : UnitriangularOn F e.toLinearMap)
    (he : ∀ a ∈ S, e.toLinearMap.comp a = a.comp e.toLinearMap) :
    orderIsoMapComap e '' D ∈ invariantSplittings F S :=
  ⟨hd.1.map hc ht,fun a ha => preservesChain_image_of_commute (hd.2 a ha) (he a ha)⟩

theorem changeSplitting_sub_id_mem
    (h : F.Finite) (hc : IsChain (· ≤ ·) F) (hs : ∀ a ∈ S, PreservesChain F a)
    (hd : D ∈ invariantSplittings F S) (he : E ∈ invariantSplittings F S) :
    (changeSplitting h hc hd.1.toSplitsChain he.1.toSplitsChain).toLinearMap - LinearMap.id ∈
      loweringMaps F S := by
  have ht := changeSplitting_spec h hc hd.1.toSplitsChain he.1.toSplitsChain
  exact (sub_id_mem_loweringMaps_iff _).mpr ⟨ht.unitriangular,fun a ha =>
    ht.commutes h hc hd.1.toSplitsChain he.1.toSplitsChain (hs a ha) (hd.2 a ha) (he.2 a ha)⟩

noncomputable def loweringEquiv (h : F.Finite) (hc : IsChain (· ≤ ·) F)
    (n : loweringMaps F S) : V ≃ₗ[R] V :=
  LinearEquiv.ofBijective (n.val + LinearMap.id)
    (((mem_loweringMaps_iff _).mp n.property).1.bijective h hc)

lemma loweringEquiv_apply (h : F.Finite) (hc : IsChain (· ≤ ·) F)
    (n : loweringMaps F S) :
    (loweringEquiv h hc n).toLinearMap = n.val + LinearMap.id := rfl

lemma loweringEquiv_image (h : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hd : D ∈ invariantSplittings F S) (n : loweringMaps F S) :
    orderIsoMapComap (loweringEquiv h hc n) '' D ∈ invariantSplittings F S := by
  obtain ⟨ht,he⟩ := (mem_loweringMaps_iff _).mp n.property
  exact invariantSplittings_map hd hc ht he

end Submodule
