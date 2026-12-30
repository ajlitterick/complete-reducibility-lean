import AlgGroups.LinearAlgebra.Splittings.ChainEquivariant

/-! # A bijection with all invariant splittings of a finite chain -/

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}
    {S : Set (Module.End R V)}

variable (h : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hs : ∀ a ∈ S, PreservesChain F a) (hd : D ∈ invariantSplittings F S)

/-- After fixing D, send n to (1+n)D. The inverse is the unique
change of splitting minus the identity. -/
noncomputable def splittingCoordinates (h : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hs : ∀ a ∈ S, PreservesChain F a) (hd : D ∈ invariantSplittings F S) :
    loweringMaps F S ≃ invariantSplittings F S where
  toFun n := ⟨_,loweringEquiv_image h hc hd n⟩
  invFun E := ⟨_,changeSplitting_sub_id_mem h hc hs hd E.property⟩
  left_inv n := by
    have ht : UnitriangularOn F (loweringEquiv h hc n).toLinearMap :=
      ((mem_loweringMaps_iff _).mp n.property).1
    have he := (loweringEquiv_image h hc hd n).1
    have heq := hd.1.eq_change he h hc ht rfl
    apply Subtype.ext
    change (changeSplitting h hc hd.1.toSplitsChain he.toSplitsChain).toLinearMap -
      LinearMap.id = n.val
    rw [← heq,loweringEquiv_apply,add_sub_cancel_right]
  right_inv E := by
    let e := changeSplitting h hc hd.1.toSplitsChain E.property.1.toSplitsChain
    let n : loweringMaps F S := ⟨_,changeSplitting_sub_id_mem h hc hs hd E.property⟩
    have he : loweringEquiv h hc n = e := by
      apply LinearEquiv.toLinearMap_injective
      rw [loweringEquiv_apply]
      exact sub_add_cancel e.toLinearMap _
    apply Subtype.ext
    change orderIsoMapComap (loweringEquiv h hc n) '' D = E.val
    rw [he]
    exact hd.1.change_image E.property.1 h hc

lemma splittingCoordinates_apply (n : loweringMaps F S) :
    (splittingCoordinates h hc hs hd n).val = orderIsoMapComap (loweringEquiv h hc n) '' D := rfl

lemma splittingCoordinates_symm_apply (E : invariantSplittings F S) :
    ((splittingCoordinates h hc hs hd).symm E).val =
      (changeSplitting h hc hd.1.toSplitsChain E.property.1.toSplitsChain).toLinearMap -
        LinearMap.id := rfl

include h hc hs hd in
theorem invariantSplittings_subsingleton_iff :
    (invariantSplittings F S).Subsingleton ↔ ∀ n ∈ loweringMaps F S, n = 0 := by
  let e := splittingCoordinates h hc hs hd
  have hz : (0 : Module.End R V) ∈ loweringMaps F S :=
    ⟨.refl _ _,fun _ _ => by simp⟩
  constructor
  · intro hu n hn
    exact congrArg Subtype.val (e.injective (Subtype.ext (hu (e ⟨n,hn⟩).property
      (e ⟨0,hz⟩).property)))
  intro hu X hx Y hy
  have eq (m : loweringMaps F S) : m.val = 0 := hu _ m.property
  exact congrArg Subtype.val (e.symm.injective (Subtype.ext
    ((eq (e.symm ⟨X,hx⟩)).trans (eq (e.symm ⟨Y,hy⟩)).symm)))

end Submodule
