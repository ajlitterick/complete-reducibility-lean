/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.GIT.LunaChevalley

/-!
# Maximal tori are self-centralising and contain the centre

Throughout, `k` is an algebraically closed field and `G = Spec A` is a connected affine algebraic
group over `k` (`A` a finitely generated Hopf algebra that is a domain). Closed subgroups are
given by Hopf ideals; a maximal torus is a Hopf ideal `I_T` with `A ⧸ I_T` a domain and
`Spec (A ⧸ I_T)` a torus, minimal among such ideals. This file builds on `LunaChevalley`.

## Main results

For `G` connected reductive and `T` a maximal torus:

* `centraliserIdeal_maximalTorus_eq_self`, `centraliserScheme_maximalTorus_eq_self`,
  `centraliser_maximalTorus_kPoints_eq_self`: `C_G(T) = T`, as ideals, as closed subgroup
  schemes and on `k`-points.
* `maximalTorus_le_centreIdeal`, `centreScheme_le_maximalTorus`: `Z(G) ⊆ T` scheme-theoretically.
* `centre_kPoints_eq_iInter_maximalTori`: an element of `G(k)` is central if and only if it lies
  in every maximal torus.

For `G` connected, not necessarily reductive:

* `mem_centre_of_forall_maximalTorus_mem`: an element of `G(k)` lying in every maximal torus is
  central.
* `mem_maximalTorus_of_central_isSemisimple`, `central_torus_le_maximalTorus`: a central
  semisimple element, and a central torus, lie in every maximal torus.

References: A. Borel, *Linear Algebraic Groups* (2nd ed.); J. E. Humphreys, *Linear Algebraic
Groups*; T. A. Springer, *Linear Algebraic Groups* (2nd ed.); J. S. Milne, *Algebraic Groups*
(Ch. 17, including Luna's proof of Chevalley's theorem).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ## `C_G(T) = T` and `Z(G) ≤ T` -/

section Theorem3And5

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Theorem (3) (scheme-theoretic)**: for a connected reductive linear algebraic group
`G = Spec A` over `k = k̄` and a maximal torus `T = Spec (A ⧸ I_T)`, the scheme-theoretic
centraliser of `T` in `G` equals `T` itself: `centraliserIdeal k A I_T = I_T`. -/
theorem centraliserIdeal_maximalTorus_eq_self {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hred : IsReductive k (Spec[k] A))
    (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsMaxTorusIdeal k A I_T) :
    centraliserIdeal k A I_T = I_T := by
  classical
  let I_C : Ideal A := centraliserIdeal k A I_T
  have hIC_dom : IsDomain (A ⧸ I_C) := isDomain_centraliser_of_isTorus I_T hT.isTorus
  have hIC_le_IT : I_C ≤ I_T := centraliserIdeal_le_self_of_isTorus I_T hT.isTorus
  have hC_solv : Group.IsSolvable (WithConv ((A ⧸ I_C) →ₐ[k] k)) :=
    (centraliser_maximalTorus_solvable I_T hT).2
  let C := A ⧸ I_C
  have _ : Algebra.FiniteType k C :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C) Ideal.Quotient.mk_surjective
  -- Pull back `Iu := unipotentPartIdeal k C` to `I_U` in `A`.
  let Iu : Ideal C := unipotentPartIdeal k C
  have ⟨hIu_hopf, _, _, _, _, _, _⟩ := unipotentPartIdeal_properties_of_solvable (k := k) (A := C) hC_solv
  have hIu_dom : IsDomain (C ⧸ Iu) := isDomain_unipotentPartIdeal_of_solvable (k := k) (A := C) hC_solv
  have hIu_unip : IsUnipotent k (Spec[k] (C ⧸ Iu)) :=
    isUnipotent_unipotentPartIdeal_of_solvable (k := k) (A := C) hC_solv
  let I_U : Ideal A := Ideal.comap (Ideal.Quotient.mk I_C) Iu
  let φU : A →ₐc[k] (C ⧸ Iu) := (Bialgebra.Quotient.mkBialgHom Iu).comp (Bialgebra.Quotient.mkBialgHom I_C)
  have hkerU : RingHom.ker φU.toAlgHom.toRingHom = I_U := by ext a; exact Ideal.Quotient.eq_zero_iff_mem
  have hIU_hopf : I_U.IsHopfIdeal k := hkerU ▸ isHopfIdeal_ker_bialgHom φU
  let eU_alg : (A ⧸ I_U) ≃ₐ[k] (C ⧸ Iu) :=
    (Ideal.quotientEquivAlgOfEq k hkerU.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := φU.toAlgHom)
        (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
  have hIU_dom : IsDomain (A ⧸ I_U) := Function.Injective.isDomain eU_alg.toRingHom eU_alg.injective
  let eU : (A ⧸ I_U) ≃ₐc[k] (C ⧸ Iu) :=
    { __ := eU_alg
      map_smul' := map_smul eU_alg
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Coalgebra.counit (R := k) (φU a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk I_U a)
        rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun φU.counit_comp a
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        change TensorProduct.map eU_alg.toLinearMap eU_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_U a)) = Coalgebra.comul (R := k) (φU a)
        rw [Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map eU_alg.toLinearMap eU_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_U).toLinearMap (Ideal.Quotient.mkₐ k I_U).toLinearMap =
            TensorProduct.map φU.toLinearMap φU.toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact (LinearMap.congr_fun hc (Coalgebra.comul (R := k) a)).trans
          (LinearMap.congr_fun φU.map_comp_comul a) }
  have hIU_unip : IsUnipotent k (Spec[k] (A ⧸ I_U)) := by
    have _ : Algebra.FiniteType k (A ⧸ I_U) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_U) Ideal.Quotient.mk_surjective
    have _ : Algebra.FiniteType k (C ⧸ Iu) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iu) Ideal.Quotient.mk_surjective
    rw [isUnipotent_iff_forall_isUnipotentPoint]
    intro x
    let y : WithConv ((C ⧸ Iu) →ₐ[k] k) := kPointsPullHom (k := k) eU.symm.toBialgHom x
    have hy_u : IsUnipotentPoint y :=
      (isUnipotent_iff_forall_isUnipotentPoint (k := k) (A := C ⧸ Iu)).mp hIu_unip y
    have hpull : kPointsPullHom (k := k) eU.toBialgHom y = x := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      change x.ofConv (eU.symm (eU z)) = x.ofConv z; simp
    rw [← hpull]; exact isUnipotentPoint_kPointsPullHom eU.toBialgHom hy_u
  -- Every Borel `I_B ≤ I_T` satisfies `I_B ≤ I_C ≤ I_U`, so Luna's theorem kills `I_U`.
  have hIU_triv : I_U = RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom :=
    luna_unipotent_eq_trivial_of_isReductive hred I_T hT I_U hIU_unip fun I_B hB hBT =>
      (centraliser_maximalTorus_le_borel I_T hT I_B hB hBT).trans (fun a ha => by
        change Ideal.Quotient.mk I_C a ∈ Iu
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact Iu.zero_mem)
  -- Therefore `algDim (C ⧸ Iu) = 0`.
  have hdim_Iu0 : algDim (C ⧸ Iu) = 0 := by
    rw [← algDim_eq_of_ringEquiv eU.toAlgEquiv.toRingEquiv, hIU_triv]
    have eK : (A ⧸ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom) ≃+* k :=
      (Ideal.quotientKerAlgEquivOfSurjective (f := Bialgebra.counitAlgHom k A) fun c =>
        ⟨algebraMap k A c, by simp⟩).toRingEquiv
    rw [algDim_eq_of_ringEquiv eK]
    exact (algDim_eq_zero_iff_moduleFinite (k := k) (A := k)).mpr inferInstance
  -- Push `I_T` down to `J_T` in `C`, apply `exists_maximalTorus_le_of_solvable_torus`, and conclude `I_C = I_T`.
  let J_T : Ideal C := Ideal.map (Ideal.Quotient.mk I_C) I_T
  let πT_alg : C →ₐ[k] (A ⧸ I_T) := Ideal.Quotient.factorₐ k hIC_le_IT
  let πT : C →ₐc[k] (A ⧸ I_T) :=
    { __ := πT_alg
      map_smul' := map_smul πT_alg
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a) =
          Coalgebra.counit (R := k) (Ideal.Quotient.mk I_C a)
        rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        change TensorProduct.map πT_alg.toLinearMap πT_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_C a)) =
          Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)
        rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map πT_alg.toLinearMap πT_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_C).toLinearMap (Ideal.Quotient.mkₐ k I_C).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
  have hkerJT : RingHom.ker πT.toAlgHom.toRingHom = J_T := by
    ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk I_T a = 0 ↔ Ideal.Quotient.mk I_C a ∈ J_T
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · exact fun ha => ⟨a, ha, rfl⟩
    · rintro ⟨a', ha', heq⟩
      have hsub : a - a' ∈ I_C := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, heq, sub_self])
      simpa using Ideal.add_mem I_T (hIC_le_IT hsub) ha'
  have hJT_hopf : J_T.IsHopfIdeal k := hkerJT ▸ isHopfIdeal_ker_bialgHom πT
  let eJT_alg : (C ⧸ J_T) ≃ₐ[k] (A ⧸ I_T) :=
    (Ideal.quotientEquivAlgOfEq k hkerJT.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := πT.toAlgHom) (Ideal.Quotient.factor_surjective hIC_le_IT))
  let eJT : (C ⧸ J_T) ≃ₐc[k] (A ⧸ I_T) :=
    { __ := eJT_alg
      map_smul' := map_smul eJT_alg
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a) =
          Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_C a))
        rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp only [LinearMap.comp_apply]
        change TensorProduct.map eJT_alg.toLinearMap eJT_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_C a))) =
          Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)
        rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map eJT_alg.toLinearMap eJT_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_C).toLinearMap (Ideal.Quotient.mkₐ k I_C).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
  obtain ⟨rT, ⟨eDT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hT.isTorus
  have hJT_tor : IsTorus k (Spec[k] (C ⧸ J_T)) :=
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eJT.trans eDT))
  obtain ⟨K, hKH, hKD, hKSplit, hK_le, hK_dim⟩ :=
    exists_maximalTorus_le_of_solvable_torus (k := k) (A := C) hC_solv J_T hJT_tor
  have hK_tor : IsTorus k (Spec[k] (C ⧸ K)) :=
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hKSplit
  -- Pull `K` back to `A`: by maximality of `I_T`, `comap mk K = I_T`, so `K = J_T`.
  let KA : Ideal A := Ideal.comap (Ideal.Quotient.mk I_C) K
  let φK : A →ₐc[k] (C ⧸ K) := (Bialgebra.Quotient.mkBialgHom K).comp (Bialgebra.Quotient.mkBialgHom I_C)
  have hkerKA : RingHom.ker φK.toAlgHom.toRingHom = KA := by ext a; exact Ideal.Quotient.eq_zero_iff_mem
  have hKA_hopf : KA.IsHopfIdeal k := hkerKA ▸ isHopfIdeal_ker_bialgHom φK
  let eKA_alg : (A ⧸ KA) ≃ₐ[k] (C ⧸ K) :=
    (Ideal.quotientEquivAlgOfEq k hkerKA.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := φK.toAlgHom)
        (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
  have hKA_dom : IsDomain (A ⧸ KA) := Function.Injective.isDomain eKA_alg.toRingHom eKA_alg.injective
  let eKA : (A ⧸ KA) ≃ₐc[k] (C ⧸ K) :=
    { __ := eKA_alg
      map_smul' := map_smul eKA_alg
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Coalgebra.counit (R := k) (φK a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk KA a)
        rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun φK.counit_comp a
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        change TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk KA a)) = Coalgebra.comul (R := k) (φK a)
        rw [Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map eKA_alg.toLinearMap eKA_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k KA).toLinearMap (Ideal.Quotient.mkₐ k KA).toLinearMap =
            TensorProduct.map φK.toLinearMap φK.toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact (LinearMap.congr_fun hc (Coalgebra.comul (R := k) a)).trans
          (LinearMap.congr_fun φK.map_comp_comul a) }
  obtain ⟨rK, ⟨eDK⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hK_tor
  have hKA_tor : IsTorus k (Spec[k] (A ⧸ KA)) :=
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eKA.trans eDK))
  have hKA_le : KA ≤ I_T := fun a ha => by
    have h1 : Ideal.Quotient.mk I_C a ∈ J_T := hK_le ha
    rw [← hkerJT] at h1; exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  have hKA_eq : KA = I_T := hT.forall_eq KA hKA_tor hKA_le
  have hK_eq_JT : K = J_T := le_antisymm hK_le fun z hz => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← hkerJT] at hz
    have ha : a ∈ I_T := Ideal.Quotient.eq_zero_iff_mem.mp hz
    have ha' : a ∈ KA := hKA_eq.symm ▸ ha
    exact ha'
  rw [hK_eq_JT, hdim_Iu0, Nat.sub_zero] at hK_dim
  -- `algDim (C ⧸ J_T) = algDim C` with `C` a domain forces `J_T = ⊥`, hence `I_C = I_T`.
  have hJT_bot : J_T = ⊥ := by
    by_contra hne
    have hJT_ne_top : J_T ≠ ⊤ := fun htop => by
      have h1 : (1 : C) ∈ J_T := htop ▸ Submodule.mem_top
      rw [← hkerJT] at h1
      have : (1 : A ⧸ I_T) = 0 := h1
      exact one_ne_zero this
    have hlt := algDim_quotient_lt_of_ne_bot (k := k) (A := C) hne hJT_ne_top
    omega
  apply le_antisymm hIC_le_IT
  intro a ha
  have hm : Ideal.Quotient.mk I_C a ∈ J_T := Ideal.mem_map_of_mem _ ha
  rw [hJT_bot] at hm
  exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hm)

/-- **Theorem (3) (`ClosedSubgroupScheme` version)**: `C_G(T) = T` as closed subgroup schemes of a
connected reductive group `G = Spec A` over `k = k̄`. -/
theorem centraliserScheme_maximalTorus_eq_self {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hred : IsReductive k (Spec[k] A))
    (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsMaxTorusIdeal k A I_T) :
    centraliserScheme k A I_T = ClosedSubgroupScheme.ofHopfIdeal k A I_T := by
  dsimp only [centraliserScheme]
  have heq := centraliserIdeal_maximalTorus_eq_self hred I_T hT
  have key : ∀ (I J : Ideal A) [I.IsHopfIdeal k] [J.IsHopfIdeal k], I = J →
      ClosedSubgroupScheme.ofHopfIdeal k A I = ClosedSubgroupScheme.ofHopfIdeal k A J := by
    intro I J _ _ h; subst h; rfl
  exact key _ _ heq

/-- **Theorem (3) (`k`-points version)**: for a connected reductive group `G = Spec A` over `k = k̄`
and a maximal torus `T = Spec (A ⧸ I_T)`, an element `g ∈ G(k)` commutes with all of `T(k)` iff
`g ∈ T(k)`. -/
theorem centraliser_maximalTorus_kPoints_eq_self {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hred : IsReductive k (Spec[k] A))
    (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsMaxTorusIdeal k A I_T)
    (g : WithConv (A →ₐ[k] k)) :
    (∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t → g * t = t * g) ↔
      KillsIdeal k A I_T g := by
  have h1 := killsIdeal_centraliserIdeal_kPoints_iff k A I_T g
  rw [centraliserIdeal_maximalTorus_eq_self hred I_T hT] at h1
  refine ⟨fun h => h1.mpr fun t ht => by rw [h t ht]; group,
    fun hg t ht => by
      have h2 := h1.mp hg t ht
      calc g * t = (g * t * g⁻¹) * g := by group
        _ = t * g := by rw [h2]⟩

/-- **Theorem (5) (scheme-theoretic, ideal version)**: in a connected reductive group `H = Spec A`
over `k = k̄`, the scheme-theoretic centre `Z(H)` is contained in every maximal torus `T`:
`I_T ≤ centreIdeal k A`. -/
theorem maximalTorus_le_centreIdeal {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hred : IsReductive k (Spec[k] A))
    (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsMaxTorusIdeal k A I_T) :
    I_T ≤ centreIdeal k A := by
  rw [← centraliserIdeal_maximalTorus_eq_self hred I_T hT]
  refine Ideal.span_mono ?_
  rintro x ⟨a, φ, rfl⟩
  let φ₀ : (A ⧸ (⊥ : Ideal A)) →ₗ[k] k :=
    φ.comp (Ideal.Quotient.factorₐ k (bot_le : (⊥ : Ideal A) ≤ I_T)).toLinearMap
  refine ⟨a, φ₀, ?_⟩
  have hcomp : φ₀ ∘ₗ (Ideal.Quotient.mkₐ k (⊥ : Ideal A)).toLinearMap =
      φ ∘ₗ (Ideal.Quotient.mkₐ k I_T).toLinearMap := by ext u; rfl
  rw [hcomp]

/-- **Theorem (5) (scheme-theoretic, `ClosedSubgroupScheme` version)**: `Z(H) ≤ T` for every
maximal torus `T` of a connected reductive group `H = Spec A` over `k = k̄`. -/
theorem centreScheme_le_maximalTorus {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hred : IsReductive k (Spec[k] A))
    (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsMaxTorusIdeal k A I_T) :
    centreScheme k A ≤ ClosedSubgroupScheme.ofHopfIdeal k A I_T := by
  dsimp only [centreScheme, centraliserScheme]
  exact (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr
    (maximalTorus_le_centreIdeal hred I_T hT)

/-- **Converse to Theorem (5) (valid for any connected smooth affine group)**: any `g ∈ G(k)`
lying in every maximal torus of `G` is central in `G(k)`. -/
theorem mem_centre_of_forall_maximalTorus_mem {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (g : WithConv (A →ₐ[k] k))
    (hall : ∀ (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)],
      IsTorus k (Spec[k] (A ⧸ I_T)) →
      (∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        IsTorus k (Spec[k] (A ⧸ J)) → J ≤ I_T → J = I_T) →
      KillsIdeal k A I_T g) :
    ∀ x : WithConv (A →ₐ[k] k), g * x = x * g := by
  classical
  -- Pick any maximal torus `I_T` (containing `1`).
  obtain ⟨I_T, hTH, hTD, hT, _, hT_max⟩ :=
    exists_maximalTorus_mem_of_isSemisimple (k := k) (A := A) 1 isSemisimplePoint_one
  -- For every `x ∈ G(k)`, `x⁻¹ * g * x` lies in `T(k)`.
  have hconj_in_T : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A I_T (x⁻¹ * g * x) := by
    intro x
    let I_T' : Ideal A := Ideal.comap (conjAlgEquiv x).toRingHom I_T
    obtain ⟨hT'H, hT'D, _, hT'K, _, hT'_tor_imp⟩ := conj_hopfIdeal_properties x I_T
    have hT'_max : ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        IsTorus k (Spec[k] (A ⧸ J)) → J ≤ I_T' → J = I_T' := by
      intro J _ _ hJ hJle
      let J' : Ideal A := Ideal.comap (conjAlgEquiv x⁻¹).toRingHom J
      obtain ⟨hJ'H, hJ'D, _, _, _, hJ'_tor_imp⟩ := conj_hopfIdeal_properties x⁻¹ J
      have hJ'_le : J' ≤ I_T := fun a ha => by
        have h1 := hJle ha
        change conjAlgEquiv x (conjAlgEquiv x⁻¹ a) ∈ I_T at h1
        rwa [conjAlgEquiv_apply_inv] at h1
      have hJ'_eq : J' = I_T := hT_max J' (hJ'_tor_imp hJ) hJ'_le
      apply le_antisymm hJle
      intro a ha
      have h1 : conjAlgEquiv x a ∈ J' := hJ'_eq.symm ▸ ha
      change conjAlgEquiv x⁻¹ (conjAlgEquiv x a) ∈ J at h1
      rwa [conjAlgEquiv_inv_apply] at h1
    exact (hT'K g).mp (hall I_T' (hT'_tor_imp hT) hT'_max)
  -- The conjugacy class of `g` lies inside the finite set `T(k) ∩ Cl(g)`.
  have hfin := finite_torus_inter_conjugacyClass I_T hT g
  let S_fin : Finset (WithConv (A →ₐ[k] k)) := hfin.toFinset
  have hmem_S : ∀ x : WithConv (A →ₐ[k] k), x⁻¹ * g * x ∈ S_fin := fun x =>
    hfin.mem_toFinset.mpr ⟨hconj_in_T x, x, rfl⟩
  -- For each `a : A`, `x ↦ (x * g * x⁻¹).ofConv a` is a regular function taking finitely many values
  -- on the integral domain `A`, hence constant.
  let ψ_g : A ⊗[k] A →ₐ[k] A :=
    Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp g.ofConv)
      (fun _ _ => Commute.all _ _)
  have hψ_eval : ∀ (x : WithConv (A →ₐ[k] k)) (a : A),
      x.ofConv (ψ_g (conjCoact k A a)) = (x * g * x⁻¹).ofConv a := fun x a => by
    have hcomp : x.ofConv.comp ψ_g =
        Algebra.TensorProduct.lift x.ofConv g.ofConv (fun _ _ => Commute.all _ _) := by
      apply Algebra.TensorProduct.ext
      · ext u; simp [ψ_g]
      · ext u; simp [ψ_g]
    exact (AlgHom.congr_fun hcomp (conjCoact k A a)).trans (lift_conjCoact (R := k) (A := A) x g a)
  have hconst : ∀ (x : WithConv (A →ₐ[k] k)) (a : A), (x * g * x⁻¹).ofConv a = g.ofConv a := by
    intro x a
    let φ_a : A := ψ_g (conjCoact k A a)
    let P : A := ∏ t ∈ S_fin, (φ_a - algebraMap k A (t.ofConv a))
    have hP0 : P = 0 := by
      refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun y => ?_).eq_zero
      let yC : WithConv (A →ₐ[k] k) := WithConv.toConv y
      rw [map_prod]
      refine Finset.prod_eq_zero (hmem_S yC⁻¹) ?_
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      change yC.ofConv φ_a - (yC⁻¹⁻¹ * g * yC⁻¹).ofConv a = 0
      rw [hψ_eval yC a, inv_inv, sub_self]
    rw [Finset.prod_eq_zero_iff] at hP0
    obtain ⟨t₀, _, ht₀⟩ := hP0
    have hφ_eq : φ_a = algebraMap k A (t₀.ofConv a) := sub_eq_zero.mp ht₀
    have h1 := hψ_eval 1 a
    rw [one_mul, inv_one, mul_one] at h1
    have ht₀_eq : t₀.ofConv a = g.ofConv a := by
      rw [← h1]
      change t₀.ofConv a = (1 : WithConv (A →ₐ[k] k)).ofConv φ_a
      rw [hφ_eq, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← hψ_eval x a]
    change x.ofConv φ_a = _
    rw [hφ_eq, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, ht₀_eq]
  intro x
  have hconj : x * g * x⁻¹ = g := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    exact hconst x a
  calc g * x = (x * g * x⁻¹) * x := by rw [hconj]
    _ = x * g := by group

/-- **Theorem (5) (`k`-points intersection characterisation)**: for a connected reductive group
`H = Spec A` over `k = k̄`, `Z(H)(k) = ⋂_{T maximal torus} T(k)`. -/
theorem centre_kPoints_eq_iInter_maximalTori {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hred : IsReductive k (Spec[k] A))
    (g : WithConv (A →ₐ[k] k)) :
    (∀ x : WithConv (A →ₐ[k] k), g * x = x * g) ↔
      ∀ (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)],
        IsTorus k (Spec[k] (A ⧸ I_T)) →
        (∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
          IsTorus k (Spec[k] (A ⧸ J)) → J ≤ I_T → J = I_T) →
        KillsIdeal k A I_T g := by
  refine ⟨fun hcent I_T _ _ hT hT_max => ?_, mem_centre_of_forall_maximalTorus_mem g⟩
  exact (centraliser_maximalTorus_kPoints_eq_self hred I_T ((isMaxTorusIdeal_iff _).2 ⟨hT, hT_max⟩) g).mp fun t _ => hcent t

/-- **Theorem (5) (general connected smooth affine group — central semisimple elements)**:
in *any* connected smooth affine group `H = Spec A` over `k = k̄`, every central semisimple
element lies in every maximal torus of `H`. -/
theorem mem_maximalTorus_of_central_isSemisimple {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (s : WithConv (A →ₐ[k] k)) (hs : IsSemisimplePoint s)
    (hcent : ∀ x : WithConv (A →ₐ[k] k), s * x = x * s)
    (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsMaxTorusIdeal k A I_T) :
    KillsIdeal k A I_T s := by
  obtain ⟨I_T₁, hT₁H, hT₁D, hT₁, hs_T₁, hT₁_max⟩ :=
    exists_maximalTorus_mem_of_isSemisimple (k := k) (A := A) s hs
  obtain ⟨g, hg⟩ := maximalTori_conjugate I_T₁ ((isMaxTorusIdeal_iff _).2 ⟨hT₁, hT₁_max⟩) I_T hT
  have hs_conj : KillsIdeal k A I_T (g⁻¹ * s * g) := by
    have h1 : KillsIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom I_T) s := hg ▸ hs_T₁
    exact ((conj_hopfIdeal_properties g I_T).2.2.2.1 s).mp h1
  have hfix : g⁻¹ * s * g = s := by
    calc g⁻¹ * s * g = g⁻¹ * (s * g) := by group
      _ = g⁻¹ * (g * s) := by rw [hcent g]
      _ = s := by group
  rwa [hfix] at hs_conj

/-- **Theorem (5) (general connected smooth affine group — central tori)**:
in *any* connected smooth affine group `H = Spec A` over `k = k̄`, every central torus `S`
is contained in every maximal torus `T` (`I_T ≤ I_S`). -/
theorem central_torus_le_maximalTorus {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (I_S : Ideal A) [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]
    (hS : IsTorus k (Spec[k] (A ⧸ I_S)))
    (hS_cent : ∀ s : WithConv (A →ₐ[k] k), KillsIdeal k A I_S s →
      ∀ x : WithConv (A →ₐ[k] k), s * x = x * s)
    (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsMaxTorusIdeal k A I_T) :
    I_T ≤ I_S := by
  intro a ha
  have _ : Algebra.FiniteType k (A ⧸ I_S) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_S) Ideal.Quotient.mk_surjective
  have hnil : IsNilpotent (Ideal.Quotient.mk I_S a) :=
    isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => by
      let s : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k I_S))
      have hs_S : KillsIdeal k A I_S s := fun u hu => by
        change φ (Ideal.Quotient.mk I_S u) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hu, map_zero]
      have hs_ss : IsSemisimplePoint s := isSemisimplePoint_of_killsIdeal_isTorus I_S hS hs_S
      exact mem_maximalTorus_of_central_isSemisimple s hs_ss (hS_cent s hs_S) I_T hT a ha
  exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero

end Theorem3And5

end GroupScheme

end AlgebraicGeometry
