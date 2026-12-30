import Papers.OnRelativeCompleteReducibility.G2.Roots.RootEntries

/-! # The exact root set, in every characteristic -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k] [IsAlgClosed k]

variable (k) in
noncomputable def charEquiv : CharLattice k (torusIdeal k) ≃+ Lattice :=
  (wtPsi sevenWeights_generate (formIdeal k) formIdeal_le_torus).trans AddEquiv.ulift

theorem root_iff (α : CharLattice k (torusIdeal k)) :
    α ∈ rootSet (torusIdeal k) max_torus.isTorus ↔ charEquiv k α ∈ Phi := by
  rw [mem_rootSet_wt_iff_psi sevenWeights_generate (formIdeal k) formIdeal_le_torus α]
  constructor
  · rintro ⟨h0,X,hX,i,j,hij,hne⟩
    have he : charEquiv k α = sevenWeights i - sevenWeights j := congrArg ULift.down hij
    rw [he]
    apply lie_diff_mem hX i j _ hne
    exact fun h => h0 (ULift.ext (he.trans h))
  · rintro ⟨a,neg,he⟩
    obtain ⟨X,hX,hij⟩ := root_entry (k := k) a neg
    refine ⟨fun h => rootCoord_ne a neg (he.symm.trans (congrArg ULift.down h)),
      X,hX,rootRow a neg,rootCol a neg,ULift.ext he,?_⟩
    rw [hij]
    exact one_ne_zero

theorem root_image :
    charEquiv k '' rootSet (torusIdeal k) max_torus.isTorus = Phi := by
  ext v
  obtain ⟨α,rfl⟩ := (charEquiv k).surjective v
  constructor
  · rintro ⟨β,hβ,he⟩
    rw [← he]
    exact (root_iff _).mp hβ
  · exact fun h => ⟨α,(root_iff _).mpr h,rfl⟩

end SplitG2
