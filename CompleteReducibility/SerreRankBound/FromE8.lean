/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Radical.DerivedGroupType
import ReductiveReps.Existence.E8
import ReductiveReps.Isomorphism.SimplyConnected
import CompleteReducibility.HereditaryExamples
import CompleteReducibility.SerreRankBound.E8Eleven.Main

/-!
# From type `E₈` to the types of its Levi subgroups

* `SerreBound.serreA1_of_E8`: if the image of every homomorphism from `SL₂` to a simply connected group of type `E₈` is completely reducible, then the same is true for the simply connected
  groups whose diagram is contained in the diagram of `E₈`.
* `SerreBound.serreA1_E7_eleven`: type `E₇` in characteristic `11`.

Let `E` be simply connected of type `E₈`, let `D` be the derived group of a Levi subgroup, of type `t`, and let `G → D` be the central isogeny from the simply connected group `G` of
type `t`. A homomorphism `SL₂ → G` gives a homomorphism `SL₂ → E`. Complete reducibility of the image does not change under the isogeny, and is the same in `D`, in the Levi subgroup
and in `E`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreBound

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **From `E₈` to its Levi subgroups.** -/
theorem serreA1_of_E8 {t : SimpleDynkinType} {f : Fin t.rank → Fin 8} (hf : Function.Injective f)
    (hcart : t.cartanMatrix = SimpleDynkinType.E8.cartanMatrix.submatrix f f) (h : SerreA1 k .E8) : SerreA1 k t := by
  intro A _ _ _ _ hred I _ _ hT hsc hty φ
  obtain ⟨E, _, _, _, _, hredE, ⟨J, _, _, hTJ⟩, hE⟩ := exists_group_E8 k
  obtain ⟨hEt, hEs⟩ := hE J inferInstance inferInstance hTJ
  -- the derived group of the Levi subgroup, a semisimple group `D`, and its simply connected cover
  obtain ⟨c, _, _, hredK, IK, _, _, hTK, htK⟩ := exists_levi_derived_isOfDynkinType J hredE hTJ .E8 t hf hcart hEt
  obtain ⟨_, hredL⟩ := isReductive_dynamicLevi hredE c
  obtain ⟨ID, _, _, hTD, -, hssD, htD⟩ := exists_derived_isSemisimple_isOfDynkinType IK hredK hTK htK
  have hredD := isReductive_derivedSubgroup hredK
  obtain ⟨B, _, _, _, _, hredB, IB, _, _, hTB, g, hle, hg⟩ := centralIsogenyFromSimplyConnected (k := k) (_ ⧸ _) hredD ID hTD hssD
  have hfin := finite_ker_of_algDim_eq_zero g (hg.isRootIsogeny.algDim_ker
    (centraliserIdeal_maximalTorus_eq_self hredD ID hTD) (centraliserIdeal_maximalTorus_eq_self hredB IB hTB))
  -- the cover is `Spec A`
  obtain ⟨e, -⟩ := isomorphismTheoremSC k B A hredB hred IB I hTB hT t hg.2.2.1 (hg.isOfDynkinType htD) hsc hty
  have he : Function.Injective (kPointsPullHom (k := k) e.toBialgHom) := fun x y hxy => by
    refine WithConv.ofConv_injective (AlgHom.ext fun a => ?_)
    obtain ⟨b, rfl⟩ := e.surjective a
    exact DFunLike.congr_fun (congrArg WithConv.ofConv hxy) b
  have hfin' : ((kPointsPullHom (k := k) e.toBialgHom).ker : Set (WithConv (A →ₐ[k] k))).Finite := by
    rw [(MonoidHom.ker_eq_bot_iff _).2 he]; exact Set.finite_singleton 1
  -- the homomorphism to `E`
  let q := Bialgebra.Quotient.mkBialgHom (R := k) (dynamicLeviIdeal k E c)
  let d := Bialgebra.Quotient.mkBialgHom (R := k) (derivedIdeal k (E ⧸ dynamicLeviIdeal k E c))
  let d' := Bialgebra.Quotient.mkBialgHom (R := k) (derivedIdeal k ((E ⧸ dynamicLeviIdeal k E c) ⧸ derivedIdeal k (E ⧸ dynamicLeviIdeal k E c)))
  have h1 := h E hredE J hTJ hEs hEt (((((φ.comp e.toBialgHom).comp g).comp d').comp d).comp q)
  have h2 : ∀ {C D : Type u} [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D] (a : C →ₐc[k] D) (b : D →ₐc[k] SLHopf k (Fin 2)),
      (kPointsPullHom (k := k) (b.comp a)).range = (kPointsPullHom (k := k) b).range.map (kPointsPullHom (k := k) a) := fun a b => by
    rw [MonoidHom.map_range]; rfl
  rw [h2, h2, h2, h2, h2] at h1
  have h3 := (isGCompletelyReducible_levi_iff c hredE _).2 h1
  have h4 := (isGCompletelyReducible_map_pull_derivedIdeal_iff hredL _).1 h3
  have h4' := (isGCompletelyReducible_map_pull_derivedIdeal_iff hredK _).1 h4
  have h5 := isGCompletelyReducible_of_map_of_finite_ker hredD g hg.2.1 hfin h4'
  exact isGCompletelyReducible_of_map_of_finite_ker hredB e.toBialgHom e.injective hfin' h5

/-- **Type `E₇`, characteristic `11`**: the image of every homomorphism from `SL₂` to a simply connected group of type `E₇` is completely reducible. -/
theorem serreA1_E7_eleven (k : Type u) [Field k] [IsAlgClosed k] [CharP k 11] : SerreA1 k .E7 :=
  serreA1_of_E8 (f := Fin.castLE (by norm_num : 7 ≤ 8)) (Fin.castLE_injective _) SimpleDynkinType.cartanMatrixE7_eq_submatrix_E8.symm
    (SerreRankBound.SerreA1.serreA1_E8_eleven k)

end SerreBound
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
