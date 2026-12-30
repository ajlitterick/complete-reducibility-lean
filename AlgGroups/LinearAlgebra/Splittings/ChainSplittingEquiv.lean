import AlgGroups.LinearAlgebra.Splittings.ChainExtensionMap

/-! # Canonical transport and its composition laws -/

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}

variable (h : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hd : SplitsChain F D) (he : SplitsChain F E) (hb : SplitsChain F B)

noncomputable def changeSplitting (h : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hd : SplitsChain F D) (he : SplitsChain F E) : V ≃ₗ[R] V :=
  let f := (exists_change_of_splitting h hc hd he).choose
  let hf := (exists_change_of_splitting h hc hd he).choose_spec
  let g := (exists_change_of_splitting h hc he hd).choose
  let hg := (exists_change_of_splitting h hc he hd).choose_spec
  LinearEquiv.ofLinearMap f g
    ((hf.comp hg hc hd).unique (.id F he.chain) h hc he he)
    ((hg.comp hf hc he).unique (.id F hd.chain) h hc hd hd)

theorem changeSplitting_spec :
    ChangesSplitting F D E (changeSplitting h hc hd he).toLinearMap :=
  (exists_change_of_splitting h hc hd he).choose_spec

lemma changeSplitting_symm :
    (changeSplitting h hc hd he).symm = changeSplitting h hc he hd := rfl

lemma changeSplitting_self : changeSplitting h hc hd hd = LinearEquiv.refl R V := by
  exact LinearEquiv.toLinearMap_injective
    ((changeSplitting_spec h hc hd hd).unique (.id F hd.chain) h hc hd hd)

theorem changeSplitting_trans :
    (changeSplitting h hc hd he).trans (changeSplitting h hc he hb) =
      changeSplitting h hc hd hb := by
  exact LinearEquiv.toLinearMap_injective
    (((changeSplitting_spec h hc he hb).comp (changeSplitting_spec h hc hd he) hc he).unique
      (changeSplitting_spec h hc hd hb) h hc hd hb)

theorem changeSplitting_mem_iff (hu : U ∈ F) (hw : W ∈ D) (hz : Z ∈ E)
    (ha : IsCompl U W) (hb : IsCompl U Z) (x : V) :
    changeSplitting h hc hd he x ∈ Z ↔ x ∈ W := by
  refine ⟨fun hm => ?_,(changeSplitting_spec h hc hd he).sends U hu W hw Z hz ha hb x⟩
  have ht : (changeSplitting h hc hd he).symm (changeSplitting h hc hd he x) ∈ W :=
    (changeSplitting_spec h hc he hd).sends U hu Z hz W hw hb ha _ hm
  simpa using ht

end Submodule
