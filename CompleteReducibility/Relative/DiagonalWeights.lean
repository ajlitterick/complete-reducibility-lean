import AlgGroups.Structure.Classical.GLInSO
import AlgGroups.Structure.Classical.LinearFlags
import AlgGroups.Structure.Dynamic.SubgroupCocharacters
import CompleteReducibility.Relative.Actors

/-! # Diagonal weights and relative irreducibility in GL

A cocharacter of the actor may be conjugated into its maximal torus.
The subgroup being tested is conjugated by the same element.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
open FlagParabolics «GL» Orth

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]
local notation:max "A" => GLHopf k n

/-- If no actor conjugate of H lies in a parabolic defined by nonzero
cocharacter weights on a maximal torus, H is relatively irreducible. -/
theorem isRelativelyGIrreducible_of_weight_test {r : ℕ} {w : n → Fin r → ℤ}
    (hw : AddSubgroup.closure (Set.range w) = ⊤)
    (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)] (hK : K ≤ wtTorusIdeal k w)
    (hT : IsMaxTorusIdeal k (A ⧸ K) ((wtTorusIdeal k w).map (Ideal.Quotient.mk K)))
    (H : Subgroup (Pt k n))
    (htest : ∀ x, KillsIdeal k A K x → ∀ y : Fin r → ℤ,
      H.map (MulAut.conj (Spec.mapMulEquiv x)).toMonoidHom ≤
        dynamicParabolic k A (cocharOfWeights k (fun i => ∑ l, y l * w i l)) → y = 0) :
    IsRelativelyGIrreducible k A (ClosedSubgroupScheme.ofHopfIdeal k A K) H := by
  intro d hp
  let c := (ClosedSubgroupScheme.ofHopfIdeal k A K).cocharacter k d
  have hc : CocharFactorsThrough K c :=
    (ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff K c).mp ⟨d,rfl⟩
  obtain ⟨g,y,he⟩ := exists_cocharConj_eq_cocharOfWeightsWt hw K hK hT (cocharRestrict K c hc)
  let f := Bialgebra.Quotient.mkBialgHom (R := k) K
  let z (i : n) := ∑ l, y l * w i l
  have hconj : cocharConj (kPointsPullHom f g) c = cocharOfWeights k z := by
    have hh := congrArg (cocharPush f) he
    rw [cocharOfWeightsWt,restrict_push] at hh
    rw [cocharPush,map_cocharConj] at hh
    change cocharConj _ (cocharPush _ _) = _ at hh
    rw [restrict_push] at hh
    exact hh
  let x := Spec.mapMulEquiv (kPointsPullHom f g)
  have hm : (dynamicParabolic k _ c).map (MulAut.conj x).toMonoidHom =
      dynamicParabolic k _ (cocharOfWeights k z) :=
    (parabolic_conj c _).trans (congrArg (dynamicParabolic k _) hconj)
  have hy := htest _ (killsIdeal_kPointsPullHom_mk K g) y ((map_mono hp).trans hm.le)
  apply Subgroup.map_injective (f := (MulAut.conj x).toMonoidHom) (MulAut.conj x).injective
  rw [hm,Subgroup.map_top,MonoidHom.range_eq_top.mpr (MulAut.conj x).surjective]
  apply top_unique
  intro t _
  obtain ⟨M,rfl⟩ := (ofMatrix k).surjective t
  rw [mem_dynamicParabolic_cocharOfWeights_iff]
  simp [z,hy]

end AlgebraicGeometry.GroupScheme
