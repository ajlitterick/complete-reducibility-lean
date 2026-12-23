/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Borel.CoveringTheorem

/-!
# Centralisers of maximal tori lie in Borel subgroups

* `centraliser_maximalTorus_le_borel`: `C_G(T) ≤ B` for a maximal torus `T` and a Borel subgroup `B ⊇ T`.
* `eq_bot_of_le_dynamic_factors`: a connected closed subgroup containing `U_G(c)`, `U_G(-c)` and `L_G(c)` is `G`.
* `eq_bot_of_isBorelIdeal_normal`: a normal Borel subgroup is `G`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### `C_G(T) ≤ B`, the dynamic-factor criterion, and normal Borel subgroups -/

section CentralizerInBorelsAndNormalizer

/-- Any torus `I_T` is commutative, so `C_G(T) ≥ T`, i.e., `centraliserIdeal k A I_T ≤ I_T`. -/
lemma centraliserIdeal_le_self_of_isTorus {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_T : Ideal A) [I_T.IsHopfIdeal k]
    (hT : IsTorus k (Spec[k] (A ⧸ I_T))) :
    centraliserIdeal k A I_T ≤ I_T := by
  classical
  obtain ⟨r, ⟨eT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hT
  have hT_dom : IsDomain (A ⧸ I_T) :=
    Function.Injective.isDomain eT.toAlgEquiv.toRingEquiv.toRingHom eT.injective
  have _ : Algebra.FiniteType k (A ⧸ I_T) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_T) Ideal.Quotient.mk_surjective
  intro a ha
  have hnil : IsNilpotent (Ideal.Quotient.mk I_T a) := by
    refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => ?_
    let t : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp (Ideal.Quotient.mkₐ k I_T))
    have ht : KillsIdeal k A I_T t := fun x hx => by
      change ψ (Ideal.Quotient.mk I_T x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    have ht_C : KillsIdeal k A (centraliserIdeal k A I_T) t := by
      rw [killsIdeal_centraliserIdeal_iff]
      intro T' _ _ α h hh
      let φ_T : A →ₐc[k] DiagHopf k (DiagM r) := eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)
      let ft : WithConv (DiagHopf k (DiagM r) →ₐ[k] T') :=
        WithConv.toConv ((α.comp (Ideal.Quotient.liftₐ I_T t.ofConv (fun x hx => ht x hx))).comp
          eT.symm.toAlgEquiv.toAlgHom)
      let fh : WithConv (DiagHopf k (DiagM r) →ₐ[k] T') :=
        WithConv.toConv ((Ideal.Quotient.liftₐ I_T h.ofConv (fun x hx => hh x hx)).comp
          eT.symm.toAlgEquiv.toAlgHom)
      have hpull : ∀ u v : WithConv (DiagHopf k (DiagM r) →ₐ[k] T'),
          WithConv.toConv (u.ofConv.comp φ_T.toAlgHom) * WithConv.toConv (v.ofConv.comp φ_T.toAlgHom) =
            WithConv.toConv ((u * v).ofConv.comp φ_T.toAlgHom) := fun u v => by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
        have h1 := LinearMap.congr_fun φ_T.map_comp_comul b
        simp only [LinearMap.comp_apply] at h1
        change TensorProduct.map φ_T.toLinearMap φ_T.toLinearMap (Coalgebra.comul (R := k) b) =
          Coalgebra.comul (R := k) (φ_T b) at h1
        change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (u.ofConv.comp φ_T.toAlgHom)
          (v.ofConv.comp φ_T.toAlgHom)) (Coalgebra.comul (R := k) b)) =
          (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map u.ofConv v.ofConv)
            (Coalgebra.comul (R := k) (φ_T b)))
        rw [← h1]
        have hcomp : (Algebra.TensorProduct.map u.ofConv v.ofConv).toLinearMap ∘ₗ
            TensorProduct.map φ_T.toLinearMap φ_T.toLinearMap =
            (Algebra.TensorProduct.map (u.ofConv.comp φ_T.toAlgHom) (v.ofConv.comp φ_T.toAlgHom)).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact congrArg (Algebra.TensorProduct.lmul' k) (LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) b)).symm
      have ht_eq : WithConv.toConv (α.comp t.ofConv) = WithConv.toConv (ft.ofConv.comp φ_T.toAlgHom) := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
        change α (t.ofConv x) = α ((Ideal.Quotient.liftₐ I_T t.ofConv (fun y hy => ht y hy))
          (eT.symm (eT (Ideal.Quotient.mk I_T x))))
        rw [eT.symm_apply_apply]; rfl
      have hh_eq : h = WithConv.toConv (fh.ofConv.comp φ_T.toAlgHom) := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
        change h.ofConv x = (Ideal.Quotient.liftₐ I_T h.ofConv (fun y hy => hh y hy))
          (eT.symm (eT (Ideal.Quotient.mk I_T x)))
        rw [eT.symm_apply_apply]; rfl
      have hcomm : WithConv.toConv (α.comp t.ofConv) * h = h * WithConv.toConv (α.comp t.ofConv) := by
        rw [ht_eq, hh_eq, hpull, hpull, mul_comm ft fh]
      rw [hcomm, mul_inv_cancel_right]
    exact ht_C a ha
  exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero

omit [IsAlgClosed k] in
/-- Conjugating a Hopf ideal `J` by `g` conjugates its centraliser ideal by `g`. -/
lemma comap_conj_centraliserIdeal {A : Type u} [CommRing A] [HopfAlgebra k A]
    (g : WithConv (A →ₐ[k] k)) (J : Ideal A) [J.IsHopfIdeal k] :
    Ideal.comap (conjAlgEquiv g).toRingHom (centraliserIdeal k A J) =
      centraliserIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom J) := by
  classical
  let J' : Ideal A := Ideal.comap (conjAlgEquiv g).toRingHom J
  have hleft_T : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (x : WithConv (A →ₐ[k] T)) (u : WithConv (A →ₐ[k] k)),
      x.ofConv.comp (leftTransAlgHom u) = (convPost k A (Algebra.ofId k T) u * x).ofConv := fun T _ _ x u => by
    ext a
    let uT : WithConv (A →ₐ[k] T) := convPost k A (Algebra.ofId k T) u
    have h2 : (x.ofConv.toLinearMap ∘ₗ (TensorProduct.lid k A).toLinearMap) ∘ₗ
          u.ofConv.toLinearMap.rTensor A =
        (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
          TensorProduct.map uT.ofConv.toLinearMap x.ofConv.toLinearMap := by
      apply TensorProduct.ext'; intro a₁ a₂
      simp [TensorProduct.lid_tmul, uT, convPost_ofConv_apply, Algebra.smul_def, Algebra.ofId_apply]
    have h1 : (x.ofConv.comp (leftTransAlgHom u)).toLinearMap =
        ((Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
          TensorProduct.map uT.ofConv.toLinearMap x.ofConv.toLinearMap) ∘ₗ
          Coalgebra.comul (R := k) (A := A) := by
      rw [AlgHom.comp_toLinearMap, leftTransAlgHom_toLinearMap,
        ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, h2]
    exact LinearMap.congr_fun h1 a
  have hright_T : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (x : WithConv (A →ₐ[k] T)) (u : WithConv (A →ₐ[k] k)),
      x.ofConv.comp (rightTransAlgHom u) = (x * convPost k A (Algebra.ofId k T) u).ofConv := fun T _ _ x u => by
    ext a
    let uT : WithConv (A →ₐ[k] T) := convPost k A (Algebra.ofId k T) u
    have h2 : (x.ofConv.toLinearMap ∘ₗ (TensorProduct.rid k A).toLinearMap) ∘ₗ
          u.ofConv.toLinearMap.lTensor A =
        (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
          TensorProduct.map x.ofConv.toLinearMap uT.ofConv.toLinearMap := by
      apply TensorProduct.ext'; intro a₁ a₂
      simp [TensorProduct.rid_tmul, uT, convPost_ofConv_apply, Algebra.smul_def, Algebra.ofId_apply, mul_comm]
    have h1 : (x.ofConv.comp (rightTransAlgHom u)).toLinearMap =
        ((Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
          TensorProduct.map x.ofConv.toLinearMap uT.ofConv.toLinearMap) ∘ₗ
          Coalgebra.comul (R := k) (A := A) := by
      rw [AlgHom.comp_toLinearMap, rightTransAlgHom_toLinearMap,
        ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, h2]
    exact LinearMap.congr_fun h1 a
  have hconj_symm_T : ∀ (T : Type u) [CommRing T] [Algebra k T] (x : WithConv (A →ₐ[k] T)),
      let gT : WithConv (A →ₐ[k] T) := convPost k A (Algebra.ofId k T) g
      WithConv.toConv (x.ofConv.comp (conjAlgEquiv g).symm.toAlgHom) = gT⁻¹ * x * gT := fun T _ _ x => by
    apply WithConv.ofConv_injective
    have hsymm : (conjAlgEquiv g).symm.toAlgHom =
        (rightTransAlgHom g).comp (leftTransAlgHom g⁻¹) := by
      ext a
      change rightTransAlgHom g⁻¹⁻¹ (leftTransAlgHom g⁻¹ a) = rightTransAlgHom g (leftTransAlgHom g⁻¹ a)
      rw [inv_inv]
    rw [hsymm, ← AlgHom.comp_assoc, hright_T T x g, hleft_T T (x * convPost k A (Algebra.ofId k T) g) g⁻¹,
      map_inv, mul_assoc]
  have hiff_T : ∀ (T : Type u) [CommRing T] [Algebra k T] (x : WithConv (A →ₐ[k] T)),
      KillsIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom (centraliserIdeal k A J)) x ↔
        KillsIdeal k A (centraliserIdeal k A J') x := fun T _ _ x => by
    let gT : WithConv (A →ₐ[k] T) := convPost k A (Algebra.ofId k T) g
    have hkill_comap : ∀ (I : Ideal A) (y : WithConv (A →ₐ[k] T)),
        KillsIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom I) y ↔
          KillsIdeal k A I (gT⁻¹ * y * gT) := fun I y => by
      constructor
      · intro hy a ha
        have ha' : (conjAlgEquiv g).symm a ∈ Ideal.comap (conjAlgEquiv g).toRingHom I := by
          change conjAlgEquiv g ((conjAlgEquiv g).symm a) ∈ I; rwa [(conjAlgEquiv g).apply_symm_apply]
        have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hconj_symm_T T y)) a
        change y.ofConv ((conjAlgEquiv g).symm a) = (gT⁻¹ * y * gT).ofConv a at h1
        exact h1.symm.trans (hy _ ha')
      · intro hy a ha
        have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hconj_symm_T T y)) (conjAlgEquiv g a)
        change y.ofConv ((conjAlgEquiv g).symm (conjAlgEquiv g a)) = (gT⁻¹ * y * gT).ofConv (conjAlgEquiv g a) at h1
        rw [(conjAlgEquiv g).symm_apply_apply] at h1
        exact h1.trans (hy _ ha)
    have hkill_comap_S : ∀ (S : Type u) [CommRing S] [Algebra k S] (I : Ideal A) (y : WithConv (A →ₐ[k] S)),
        KillsIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom I) y ↔
          KillsIdeal k A I ((convPost k A (Algebra.ofId k S) g)⁻¹ * y * convPost k A (Algebra.ofId k S) g) :=
      fun S _ _ I y => by
        constructor
        · intro hy a ha
          have ha' : (conjAlgEquiv g).symm a ∈ Ideal.comap (conjAlgEquiv g).toRingHom I := by
            change conjAlgEquiv g ((conjAlgEquiv g).symm a) ∈ I; rwa [(conjAlgEquiv g).apply_symm_apply]
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hconj_symm_T S y)) a
          change y.ofConv ((conjAlgEquiv g).symm a) = _ at h1
          exact h1.symm.trans (hy _ ha')
        · intro hy a ha
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hconj_symm_T S y)) (conjAlgEquiv g a)
          change y.ofConv ((conjAlgEquiv g).symm (conjAlgEquiv g a)) = _ at h1
          rw [(conjAlgEquiv g).symm_apply_apply] at h1
          exact h1.trans (hy _ ha)
    rw [hkill_comap (centraliserIdeal k A J) x, killsIdeal_centraliserIdeal_iff,
      killsIdeal_centraliserIdeal_iff]
    constructor
    · intro h S _ _ α y hy
      let gS : WithConv (A →ₐ[k] S) := convPost k A (Algebra.ofId k S) g
      let xS : WithConv (A →ₐ[k] S) := WithConv.toConv (α.comp x.ofConv)
      have hpost_eq : ∀ z : WithConv (A →ₐ[k] T), convPost k A α z = WithConv.toConv (α.comp z.ofConv) := fun z => by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rw [convPost_ofConv_apply]; rfl
      have hα_gT : convPost k A α gT = gS := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro u
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        simp [Algebra.ofId_apply, AlgHom.commutes]
      have hα_conj : WithConv.toConv (α.comp (gT⁻¹ * x * gT).ofConv) = gS⁻¹ * xS * gS := by
        rw [← hpost_eq (gT⁻¹ * x * gT), map_mul, map_mul, map_inv, hα_gT, hpost_eq x]
      have hy' : KillsIdeal k A J (gS⁻¹ * y * gS) := (hkill_comap_S S J y).mp hy
      have hres := h S α (gS⁻¹ * y * gS) hy'
      rw [hα_conj] at hres
      have hcancel : ∀ {G : Type u} [Group G] (a b c : G),
          (a⁻¹ * b * a) * (a⁻¹ * c * a) * (a⁻¹ * b * a)⁻¹ = a⁻¹ * c * a → b * c * b⁻¹ = c := by
        intro G _ a b c hEq
        have h1 := congrArg (fun z => a * z * a⁻¹) hEq
        simpa [mul_assoc] using h1
      exact hcancel gS xS y hres
    · intro h S _ _ α y hy
      let gS : WithConv (A →ₐ[k] S) := convPost k A (Algebra.ofId k S) g
      let xS : WithConv (A →ₐ[k] S) := WithConv.toConv (α.comp x.ofConv)
      have hpost_eq : ∀ z : WithConv (A →ₐ[k] T), convPost k A α z = WithConv.toConv (α.comp z.ofConv) := fun z => by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rw [convPost_ofConv_apply]; rfl
      have hα_gT : convPost k A α gT = gS := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro u
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        simp [Algebra.ofId_apply, AlgHom.commutes]
      have hα_conj : WithConv.toConv (α.comp (gT⁻¹ * x * gT).ofConv) = gS⁻¹ * xS * gS := by
        rw [← hpost_eq (gT⁻¹ * x * gT), map_mul, map_mul, map_inv, hα_gT, hpost_eq x]
      have hy' : KillsIdeal k A J' (gS * y * gS⁻¹) :=
        (hkill_comap_S S J (gS * y * gS⁻¹)).mpr (by dsimp only [gS]; simpa [mul_assoc] using hy)
      have hres := h S α (gS * y * gS⁻¹) hy'
      rw [hα_conj]
      calc (gS⁻¹ * xS * gS) * y * (gS⁻¹ * xS * gS)⁻¹
          = gS⁻¹ * (xS * (gS * y * gS⁻¹) * xS⁻¹) * gS := by group
        _ = gS⁻¹ * (gS * y * gS⁻¹) * gS := by rw [hres]
        _ = y := by group
  apply le_antisymm
  · intro a ha
    have hk : KillsIdeal k A (centraliserIdeal k A J')
        (WithConv.toConv (Ideal.Quotient.mkₐ k (centraliserIdeal k A J'))) := fun u hu =>
      Ideal.Quotient.eq_zero_iff_mem.mpr hu
    have hk' := (hiff_T (A ⧸ centraliserIdeal k A J') _).mpr hk
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hk' a ha)
  · intro a ha
    let I₁ := Ideal.comap (conjAlgEquiv g).toRingHom (centraliserIdeal k A J)
    have hk : KillsIdeal k A I₁ (WithConv.toConv (Ideal.Quotient.mkₐ k I₁)) := fun u hu =>
      Ideal.Quotient.eq_zero_iff_mem.mpr hu
    have hk' := (hiff_T (A ⧸ I₁) _).mp hk
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hk' a ha)

/-- Two maximal tori of `G` contained in a connected closed subgroup `H` are conjugate by an element of `H(k)`. -/
lemma exists_killsIdeal_comap_conj_eq_of_maximal {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_B₀ : Ideal A) [I_B₀.IsHopfIdeal k] [IsDomain (A ⧸ I_B₀)]
    (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)] (hB₀_le_T : I_B₀ ≤ I_T)
    (hT : IsMaxTorusIdeal k A I_T)
    (I_T' : Ideal A) [I_T'.IsHopfIdeal k] [IsDomain (A ⧸ I_T')] (hB₀_le_T' : I_B₀ ≤ I_T')
    (hT'_tor : IsMaxTorusIdeal k A I_T') :
    ∃ b : WithConv (A →ₐ[k] k), KillsIdeal k A I_B₀ b ∧ Ideal.comap (conjAlgEquiv b).toRingHom I_T' = I_T := by
  let B₀ := A ⧸ I_B₀
  have _ : Algebra.FiniteType k B₀ :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B₀) Ideal.Quotient.mk_surjective
  obtain ⟨hJT_hopf, hJT_dom, hJT_tor, hJT_max⟩ := exists_isTorus_map_mk_of_maximal I_B₀ I_T hB₀_le_T hT
  obtain ⟨hJT'_hopf, hJT'_dom, hJT'_tor, hJT'_max⟩ := exists_isTorus_map_mk_of_maximal I_B₀ I_T' hB₀_le_T' hT'_tor
  obtain ⟨bB, hbB_eq⟩ := maximalTori_conjugate
    (Ideal.map (Ideal.Quotient.mk I_B₀) I_T) ((isMaxTorusIdeal_iff _).2 ⟨hJT_tor, hJT_max⟩)
    (Ideal.map (Ideal.Quotient.mk I_B₀) I_T') ((isMaxTorusIdeal_iff _).2 ⟨hJT'_tor, hJT'_max⟩)
  let b : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) bB
  have hb_B₀ : KillsIdeal k A I_B₀ b := fun a ha => by
    change bB.ofConv (Ideal.Quotient.mk I_B₀ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hb_conj_T' : Ideal.comap (conjAlgEquiv b).toRingHom I_T' = I_T := by
    have hcomm_mk : ∀ a : A, Ideal.Quotient.mk I_B₀ (conjAlgEquiv b a) =
        conjAlgEquiv bB (Ideal.Quotient.mk I_B₀ a) := fun a => by
      have hnil : IsNilpotent (Ideal.Quotient.mk I_B₀ (conjAlgEquiv b a) -
          conjAlgEquiv bB (Ideal.Quotient.mk I_B₀ a)) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
        let xB : WithConv (B₀ →ₐ[k] k) := WithConv.toConv φ
        let xA : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) xB
        rw [map_sub, sub_eq_zero]
        have h1 := AlgHom.congr_fun (comp_conjAlgEquiv xA b) a
        have h2 := AlgHom.congr_fun (comp_conjAlgEquiv xB bB) (Ideal.Quotient.mk I_B₀ a)
        change (xA.ofConv.comp (conjAlgEquiv b).toAlgHom) a =
          (xB.ofConv.comp (conjAlgEquiv bB).toAlgHom) (Ideal.Quotient.mk I_B₀ a)
        rw [h1, h2]
        have hm : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) (bB * xB * bB⁻¹) =
            b * xA * b⁻¹ := by rw [map_mul, map_mul, map_inv]
        exact (AlgHom.congr_fun (congrArg WithConv.ofConv hm) a).symm
      exact sub_eq_zero.mp hnil.eq_zero
    ext a
    change conjAlgEquiv b a ∈ I_T' ↔ a ∈ I_T
    have hmem_map : ∀ (I : Ideal A), I_B₀ ≤ I → ∀ u : A,
        Ideal.Quotient.mk I_B₀ u ∈ Ideal.map (Ideal.Quotient.mk I_B₀) I ↔ u ∈ I := fun I hle u => by
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      constructor
      · rintro ⟨u', hu', heq⟩
        have hsub : u - u' ∈ I_B₀ := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, heq, sub_self])
        simpa using Ideal.add_mem I (hle hsub) hu'
      · exact fun hu => ⟨u, hu, rfl⟩
    rw [← hmem_map I_T' hB₀_le_T', ← hmem_map I_T hB₀_le_T, hcomm_mk]
    have h1 := SetLike.ext_iff.mp hbB_eq (Ideal.Quotient.mk I_B₀ a)
    exact h1
  exact ⟨b, hb_B₀, hb_conj_T'⟩

/-- **Centraliser of a maximal torus lies in every Borel subgroup containing it**:
for a connected affine algebraic group `G = Spec A` over `k = k̄`, maximal torus `I_T`, and
any Borel subgroup `I_B` containing `T` (`I_B ≤ I_T`), we have `I_B ≤ centraliserIdeal k A I_T`. -/
theorem centraliser_maximalTorus_le_borel {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsMaxTorusIdeal k A I_T)
    (I_B : Ideal A) (hB : IsBorelIdeal k A I_B) (hBT : I_B ≤ I_T) :
    I_B ≤ centraliserIdeal k A I_T := by
  classical
  let I_C : Ideal A := centraliserIdeal k A I_T
  have ⟨hC_dom, hC_solv⟩ := centraliser_maximalTorus_solvable I_T hT
  obtain ⟨I_B₀, hB₀, hB₀_le_C⟩ := exists_borelIdeal_le_of_solvable I_C hC_solv
  have hB₀_hopf : I_B₀.IsHopfIdeal k := hB₀.1
  have hB₀_dom : IsDomain (A ⧸ I_B₀) := hB₀.2.1
  have hC_le_T : I_C ≤ I_T := centraliserIdeal_le_self_of_isTorus I_T hT.isTorus
  have hB₀_le_T : I_B₀ ≤ I_T := hB₀_le_C.trans hC_le_T
  -- Conjugate `I_B` to `I_B₀` via `g : G(k)`: `comap (conj g) I_B = I_B₀`.
  obtain ⟨g, hg_B⟩ := borelIdeals_conjugate hB hB₀
  -- Then `I_T' := comap (conj g) I_T` is another maximal torus inside `B₀ = A ⧸ I_B₀`.
  let I_T' : Ideal A := Ideal.comap (conjAlgEquiv g).toRingHom I_T
  obtain ⟨hT'_hopf, hT'_dom, _, _, _, hT'_tor_imp⟩ := conj_hopfIdeal_properties g I_T
  have hT'_tor : IsTorus k (Spec[k] (A ⧸ I_T')) := hT'_tor_imp hT.isTorus
  have hB₀_le_T' : I_B₀ ≤ I_T' := by
    rw [← hg_B]; exact Ideal.comap_mono hBT
  have hT'_max : ∀ (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)],
      IsTorus k (Spec[k] (A ⧸ K)) → K ≤ I_T' → K = I_T' := by
    intro K _ _ hK hKle
    obtain ⟨hK₀_hopf, hK₀_dom, _, _, _, hK₀_tor_imp⟩ := conj_hopfIdeal_properties g⁻¹ K
    let K₀ : Ideal A := Ideal.comap (conjAlgEquiv g⁻¹).toRingHom K
    have hK₀_le : K₀ ≤ I_T := fun a ha => by
      have h1 := hKle ha
      change conjAlgEquiv g (conjAlgEquiv g⁻¹ a) ∈ I_T at h1
      rwa [conjAlgEquiv_apply_inv] at h1
    have hK₀_eq : K₀ = I_T := hT.forall_eq K₀ (hK₀_tor_imp hK) hK₀_le
    apply le_antisymm hKle
    intro a ha
    have h1 : conjAlgEquiv g a ∈ K₀ := hK₀_eq.symm ▸ ha
    change conjAlgEquiv g⁻¹ (conjAlgEquiv g a) ∈ K at h1
    rwa [conjAlgEquiv_inv_apply] at h1
  -- Both tori lie in `B₀`, so they are conjugate by `b ∈ B₀(k)`.
  obtain ⟨b, hb_B₀, hb_conj_T'⟩ := exists_killsIdeal_comap_conj_eq_of_maximal I_B₀ I_T hB₀_le_T hT
    I_T' hB₀_le_T' ((isMaxTorusIdeal_iff _).2 ⟨hT'_tor, hT'_max⟩)
  have hb_inv_B₀ : KillsIdeal k A I_B₀ b⁻¹ := fun a ha => by
    change b.ofConv (HopfAlgebra.antipode k a) = 0
    exact hb_B₀ _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
  -- `b` normalises `I_B₀` and maps `I_T'` to `I_T`, so `n := g * b` maps `I_B → I_B₀` and `I_T → I_T`.
  have hb_conj_B₀ : Ideal.comap (conjAlgEquiv b).toRingHom I_B₀ = I_B₀ := by
    have hnil_iff : ∀ (I : Ideal A) [IsDomain (A ⧸ I)] (a : A),
        a ∈ I ↔ ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A I x → x.ofConv a = 0 := fun I _ a => by
      constructor
      · exact fun ha x hx => hx a ha
      · intro hall
        have _ : Algebra.FiniteType k (A ⧸ I) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
        have hnil : IsNilpotent (Ideal.Quotient.mk I a) :=
          isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ =>
            hall (WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k I))) fun u hu => by
              change φ (Ideal.Quotient.mk I u) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hu, map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
    have hB₀'_dom : IsDomain (A ⧸ Ideal.comap (conjAlgEquiv b).toRingHom I_B₀) :=
      (conj_hopfIdeal_properties b I_B₀).2.1
    ext a
    rw [hnil_iff _ a, hnil_iff I_B₀ a]
    constructor
    · intro h x hx
      apply h x
      rw [(conj_hopfIdeal_properties b I_B₀).2.2.2.1 x]
      exact killsIdeal_mul_of_isHopfIdeal I_B₀
        (killsIdeal_mul_of_isHopfIdeal I_B₀ hb_inv_B₀ hx) hb_B₀
    · intro h x hx
      apply h x
      have hx' := ((conj_hopfIdeal_properties b I_B₀).2.2.2.1 x).mp hx
      have hmul := killsIdeal_mul_of_isHopfIdeal I_B₀
        (killsIdeal_mul_of_isHopfIdeal I_B₀ hb_B₀ hx') hb_inv_B₀
      simpa [mul_assoc] using hmul
  let n : WithConv (A →ₐ[k] k) := b * g
  have hconj_comp : ∀ u : A, conjAlgEquiv g (conjAlgEquiv b u) = conjAlgEquiv n u := fun u => by
    have hnil : IsNilpotent (conjAlgEquiv g (conjAlgEquiv b u) - conjAlgEquiv n u) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let x : WithConv (A →ₐ[k] k) := WithConv.toConv φ
      rw [map_sub, sub_eq_zero]
      have h1 := AlgHom.congr_fun (comp_conjAlgEquiv x g) (conjAlgEquiv b u)
      have h2 := AlgHom.congr_fun (comp_conjAlgEquiv (g * x * g⁻¹) b) u
      have h3 := AlgHom.congr_fun (comp_conjAlgEquiv x n) u
      change (x.ofConv.comp (conjAlgEquiv g).toAlgHom) (conjAlgEquiv b u) =
        (x.ofConv.comp (conjAlgEquiv n).toAlgHom) u
      rw [h1, h3]
      change ((g * x * g⁻¹).ofConv.comp (conjAlgEquiv b).toAlgHom) u = _
      rw [h2]
      have hgrp : b * (g * x * g⁻¹) * b⁻¹ = n * x * n⁻¹ := by dsimp only [n]; group
      rw [hgrp]
    exact sub_eq_zero.mp hnil.eq_zero
  have hn_B : Ideal.comap (conjAlgEquiv n).toRingHom I_B = I_B₀ := by
    ext a
    change conjAlgEquiv n a ∈ I_B ↔ a ∈ I_B₀
    rw [← hconj_comp]
    have h1 : conjAlgEquiv g (conjAlgEquiv b a) ∈ I_B ↔ conjAlgEquiv b a ∈ I_B₀ :=
      SetLike.ext_iff.mp hg_B (conjAlgEquiv b a)
    rw [h1]
    exact SetLike.ext_iff.mp hb_conj_B₀ a
  have hn_T : Ideal.comap (conjAlgEquiv n).toRingHom I_T = I_T := by
    ext a
    change conjAlgEquiv n a ∈ I_T ↔ a ∈ I_T
    rw [← hconj_comp]
    exact SetLike.ext_iff.mp hb_conj_T' a
  have hn_C : Ideal.comap (conjAlgEquiv n).toRingHom I_C = I_C := by
    dsimp only [I_C]; rw [comap_conj_centraliserIdeal, hn_T]
  intro a ha
  have ha' : conjAlgEquiv n⁻¹ a ∈ I_B₀ := by
    rw [← hn_B]; change conjAlgEquiv n (conjAlgEquiv n⁻¹ a) ∈ I_B; rwa [conjAlgEquiv_apply_inv]
  have haC : conjAlgEquiv n⁻¹ a ∈ I_C := hB₀_le_C ha'
  rw [← hn_C] at haC
  change conjAlgEquiv n (conjAlgEquiv n⁻¹ a) ∈ I_C at haC
  rwa [conjAlgEquiv_apply_inv] at haC

/-- Every unipotent reduced affine algebraic group over `k = k̄` has solvable `k`-points
(via Kolchin's upper-unitriangular basis theorem on a faithful finite-dimensional representation). -/
theorem isSolvable_of_isUnipotent {A : Type u} [CommRing A] [_root_.IsReduced A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (hU : IsUnipotent k (Spec[k] A)) :
    Group.IsSolvable (WithConv (A →ₐ[k] k)) := by
  classical
  obtain ⟨m, ρ, hfaith⟩ := exists_faithful_fin_comodule (k := k) (A := A)
  have hS_unip : ∀ f ∈ Set.range ρ.toAutHom, IsUnipotentElem f := by
    rintro _ ⟨g, rfl⟩
    have hg := (isUnipotent_iff_forall_isUnipotentPoint (k := k) (A := A)).mp hU g
    exact (isUnipotentPoint_iff_of_faithful ρ hfaith g).mp hg
  obtain ⟨eB, heB⟩ := kolchin_upperUnitriangular_basis (k := k) (V := Fin m → k)
    (Set.range ρ.toAutHom)
    (by rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩; exact ⟨g₁ * g₂, map_mul ρ.toAutHom g₁ g₂⟩)
    hS_unip
  let d := Module.finrank k (Fin m → k)
  let flag : Fin (d + 1) → Submodule k (Fin m → k) := fun j =>
    Submodule.span k { eB i | (i : Fin d) (_ : i.1 < j.1) }
  have hflag_mono : Monotone flag := fun a b hab =>
    Submodule.span_mono fun _ ⟨i, hi, hv⟩ => ⟨i, lt_of_lt_of_le hi hab, hv⟩
  have hflag_dim : ∀ r : Fin (d + 1), Module.finrank k (flag r) = r.1 := fun r => by
    let idx : Type := { i : Fin d // i.1 < r.1 }
    have hcard : Fintype.card idx = r.1 := by
      let eIdx : idx ≃ Fin r.1 :=
        { toFun := fun i => ⟨i.1.1, i.2⟩
          invFun := fun t => ⟨⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.lt_succ_iff.mp r.2)⟩, t.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eIdx, Fintype.card_fin]
    have hli : LinearIndependent k (fun i : idx => eB i.1) :=
      eB.linearIndependent.comp (fun i : idx => i.1) (fun _ _ h => Subtype.ext h)
    have hsp : Submodule.span k (Set.range (fun i : idx => eB i.1)) = flag r := by
      congr 1; ext v
      exact ⟨fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
    rw [← hsp, finrank_span_eq_card hli, hcard]
  have hstab : ∀ (g : WithConv (A →ₐ[k] k)) (j : Fin (d + 1)),
      ∀ v ∈ flag j, ρ.toAutHom g v ∈ flag j := fun g j v hv => by
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hv
    rintro _ ⟨i, hi, rfl⟩
    rw [← eB.sum_repr (ρ.toAutHom g (eB i))]
    refine Submodule.sum_mem _ fun l _ => ?_
    by_cases hli : l ≤ i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, lt_of_le_of_lt hli hi, rfl⟩)
    · have hgt : i < l := lt_of_not_ge hli
      have hzero : eB.repr (ρ.toAutHom g (eB i)) l = 0 := by
        have hmat := heB (ρ.toAutHom g) ⟨g, rfl⟩
        have htri := hmat.2 l i hgt
        simpa [LinearMap.toMatrix_apply] using htri
      rw [hzero, zero_smul]; exact Submodule.zero_mem _
  exact isSolvable_of_stabilises_completeFlag ρ.toAutHom hfaith flag hflag_dim hflag_mono hstab

/-- **Dynamic-factor generation criterion**: if `H = Spec (A ⧸ I)` is a connected closed subgroup
of `G = Spec A` (`[IsDomain A]`, `[Algebra.FiniteType k A]`) containing `U_G(c)`, `U_G(-c)`, and
`L_G(c)` for some cocharacter `c : 𝔾ₘ ⟶ G`, then `I = ⊥` (i.e., `H = G`). -/
theorem eq_bot_of_le_dynamic_factors {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (c : Cocharacter k (Spec[k] A))
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hle_pos : I ≤ dynamicUnipotentIdeal k A c)
    (hle_neg : I ≤ dynamicUnipotentIdeal k A c.neg)
    (hle_levi : I ≤ dynamicLeviIdeal k A c) :
    I = ⊥ := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c
  have hkill_top : pointDerivationKill (k := k) I = ⊤ := by
    rw [eq_top_iff]; intro D _
    rw [← pdWeightProj_sum c hS D]
    refine Submodule.sum_mem _ fun n _ => ?_
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hneg : pdWeightProj c n D ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c.neg) := by
        rw [mem_pointDerivationKill_dynamicUnipotent_neg_iff c]
        intro m hm
        rw [pdWeightProj_comp]
        split_ifs with hmn
        · omega
        · rfl
      exact fun a ha => hneg a (hle_neg ha)
    · have hzero : pdWeightProj c 0 D ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A c) := by
        rw [mem_pointDerivationKill_dynamicLevi_iff c]
        intro m hm
        rw [pdWeightProj_comp]
        split_ifs with hmn
        · exact absurd hmn hm
        · rfl
      exact fun a ha => hzero a (hle_levi ha)
    · have hpos : pdWeightProj c n D ∈ pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c) := by
        rw [mem_pointDerivationKill_dynamicUnipotent_iff c]
        intro m hm
        rw [pdWeightProj_comp]
        split_ifs with hmn
        · omega
        · rfl
      exact fun a ha => hpos a (hle_pos ha)
  have _ : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have hdimA := algDim_eq_finrank_pointDerivation (k := k) (A := A)
  have hdimI := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I)
  have hdim_eq : algDim (A ⧸ I) = algDim A := by
    rw [← hdimI, ← hdimA, (pointDerivationQuotEquiv (k := k) I).finrank_eq, hkill_top,
      finrank_top]
  by_contra hne
  have hne_top : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  have hlt := algDim_quotient_lt_of_ne_bot (k := k) (A := A) hne hne_top
  omega

/-- If a connected linear algebraic group `G = Spec A` has a Borel subgroup `I_B` that is normal
in `G` (equivalently, `I_B` is the unique Borel subgroup of `G`), then `I_B = ⊥` (so `G` is
solvable). -/
theorem eq_bot_of_isBorelIdeal_normal {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_B : Ideal A) (hB : IsBorelIdeal k A I_B)
    (hnorm : ∀ g : WithConv (A →ₐ[k] k), Ideal.comap (conjAlgEquiv g).toRingHom I_B = I_B) :
    I_B = ⊥ := by
  classical
  have hB_hopf : I_B.IsHopfIdeal k := hB.1
  have hB_dom : IsDomain (A ⧸ I_B) := hB.2.1
  -- Every Borel subgroup of `G` equals `I_B` (by `borelIdeals_conjugate` + normality).
  have huniq : ∀ J : Ideal A, IsBorelIdeal k A J → J = I_B := fun J hJ => by
    obtain ⟨g, hg⟩ := borelIdeals_conjugate hB hJ
    rw [← hg, hnorm g]
  -- Pick a maximal torus `I_T` of `G` (`I_B ≤ I_T`), and a cocharacter `c` with `L_G(c) = C_G(T)`.
  obtain ⟨I_T, hT_hopf, hT_dom, hT_tor, hT_max⟩ := exists_isTorus_maximal (k := k) A
  obtain ⟨c, hc_eq⟩ := exists_cochar_centraliser_isTorus_eq_dynamicLevi I_T hT_tor
  -- Each of `L_G(c) = C_G(T)`, `U_G(c)`, `U_G(-c)` is connected solvable, hence lies in a Borel `= I_B`.
  have hle_of_solv : ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
      Group.IsSolvable (WithConv ((A ⧸ J) →ₐ[k] k)) → I_B ≤ J := fun J _ _ hsolv => by
    obtain ⟨I_B', hB', hle'⟩ := exists_borelIdeal_le_of_solvable J hsolv
    rwa [huniq I_B' hB'] at hle'
  have ⟨hC_dom, hC_solv⟩ := centraliser_maximalTorus_solvable I_T ((isMaxTorusIdeal_iff _).2 ⟨hT_tor, hT_max⟩)
  have hle_levi : I_B ≤ dynamicLeviIdeal k A c := by
    rw [← hc_eq]; exact hle_of_solv (centraliserIdeal k A I_T) hC_solv
  have hsolv_unip : ∀ (d : Cocharacter k (Spec[k] A)),
      I_B ≤ dynamicUnipotentIdeal k A d := fun d => by
    have _ : IsDomain (A ⧸ dynamicUnipotentIdeal k A d) := isDomain_dynamicUnipotent d
    have _ : Algebra.FiniteType k (A ⧸ dynamicUnipotentIdeal k A d) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
    have hunip := isUnipotent_dynamicUnipotent (k := k) (A := A) d
    have hsolv : Group.IsSolvable (WithConv ((A ⧸ dynamicUnipotentIdeal k A d) →ₐ[k] k)) :=
      isSolvable_of_isUnipotent (k := k) (A := A ⧸ dynamicUnipotentIdeal k A d) hunip
    exact hle_of_solv (dynamicUnipotentIdeal k A d) hsolv
  exact eq_bot_of_le_dynamic_factors c I_B (hsolv_unip c) (hsolv_unip c.neg) hle_levi

end CentralizerInBorelsAndNormalizer

end GroupScheme

end AlgebraicGeometry
