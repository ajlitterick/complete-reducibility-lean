import AlgGroups.LinearAlgebra.Splittings.ChainSplittingEquiv

/-! # Comparing the actions on the graded pieces -/

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}

variable {a b : V →ₗ[R] V}

/-- A comparison of graded endomorphisms is exactly an intertwining
identity for the unique splitting change. -/
theorem ChangesSplitting.intertwines_iff (hf : ChangesSplitting F D E f)
    (h : F.Finite) (hc : IsChain (· ≤ ·) F) (hd : SplitsChain F D) (he : SplitsChain F E)
    (ha : PreservesChain F a) (had : PreservesChain D a)
    (hb : PreservesChain F b) (hbe : PreservesChain E b) :
    f.comp a = b.comp f ↔ SameGraded F a b := by
  have hi : SameGraded F f LinearMap.id := hf.unitriangular
  have hl : SameGraded F (f.comp a) a := hi.comp_right ha
  have hr : SameGraded F (b.comp f) b := hi.comp_left hb
  constructor
  · intro e
    rw [e] at hl
    exact hl.symm.trans hr hc
  intro hab
  apply eq_of_splitting_difference h hc ((hl.trans hab hc).trans hr.symm hc)
  intro U hu
  obtain ⟨W,hw,hc'⟩ := hd.complement U hu
  obtain ⟨Z,hz,hc''⟩ := he.complement U hu
  have ht := hf.sends U hu W hw Z hz hc' hc''
  exact ⟨W,Z,hc',hc'',fun x hx => Z.sub_mem (ht _ (had W hw x hx)) (hbe Z hz _ (ht x hx))⟩

theorem ChangesSplitting.commutes (hf : ChangesSplitting F D E f)
    (h : F.Finite) (hc : IsChain (· ≤ ·) F) (hd : SplitsChain F D) (he : SplitsChain F E)
    (ha : PreservesChain F a) (had : PreservesChain D a) (hae : PreservesChain E a) :
    f.comp a = a.comp f :=
  (hf.intertwines_iff h hc hd he ha had ha hae).mpr (.refl _ _)

end Submodule
