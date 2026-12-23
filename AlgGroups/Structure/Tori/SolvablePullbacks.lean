/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Tori.SolvableCentralisers

/-!
# Connected pullbacks and the rank of tori in solvable groups

Pullbacks along surjections with connected kernel are connected (`pullback_connected_of_connected_kernel`), and bounds for the ranks of tori of a
connected solvable group.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Connected Pullbacks and Solvable Torus Rank -/

section SolvableToriHelpers

open scoped commutatorElement

variable {k : Type u} [Field k] [IsAlgClosed k]

lemma isSemisimplePoint_kPointsPullHom {B A : Type u} [CommRing B] [HopfAlgebra k B]
    [CommRing A] [HopfAlgebra k A] (f : B →ₐc[k] A) {g : WithConv (A →ₐ[k] k)}
    (hg : IsSemisimplePoint g) : IsSemisimplePoint (kPointsPullHom (k := k) f g) := by
  change WithConv.toConv (g.ofConv.comp f.toAlgHom) =
    jordanSemisimple (WithConv.toConv (g.ofConv.comp f.toAlgHom))
  rw [(jordan_map_bialgHom f g).1, ← hg]

lemma isUnipotentPoint_kPointsPullHom {B A : Type u} [CommRing B] [HopfAlgebra k B]
    [CommRing A] [HopfAlgebra k A] (f : B →ₐc[k] A) {g : WithConv (A →ₐ[k] k)}
    (hg : IsUnipotentPoint g) : IsUnipotentPoint (kPointsPullHom (k := k) f g) := by
  change WithConv.toConv (g.ofConv.comp f.toAlgHom) =
    jordanUnipotent (WithConv.toConv (g.ofConv.comp f.toAlgHom))
  rw [(jordan_map_bialgHom f g).2, ← hg]

omit [IsAlgClosed k] in
lemma killsIdeal_mul_of_isHopfIdeal {A T : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing T] [Algebra k T] (I : Ideal A) [I.IsHopfIdeal k]
    {g₁ g₂ : WithConv (A →ₐ[k] T)} (h₁ : KillsIdeal k A I g₁) (h₂ : KillsIdeal k A I g₂) :
    KillsIdeal k A I (g₁ * g₂) := by
  intro b hb
  let f₁ : (A ⧸ I.restrictScalars k) →ₗ[k] T := (I.restrictScalars k).liftQ g₁.ofConv.toLinearMap h₁
  let f₂ : (A ⧸ I.restrictScalars k) →ₗ[k] T := (I.restrictScalars k).liftQ g₂.ofConv.toLinearMap h₂
  have hcomp : (Algebra.TensorProduct.lmul' k (S := T)).toLinearMap ∘ₗ
      TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap =
      (Algebra.TensorProduct.lmul' k (S := T)).toLinearMap ∘ₗ
        TensorProduct.map f₁ f₂ ∘ₗ
        TensorProduct.map (I.restrictScalars k).mkQ (I.restrictScalars k).mkQ := by
    apply TensorProduct.ext'; intro x y; rfl
  change ((Algebra.TensorProduct.lmul' k (S := T)).toLinearMap ∘ₗ
    TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap) (Coalgebra.comul (R := k) b) = 0
  rw [hcomp, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := I.restrictScalars k) hb, map_zero, map_zero]

omit [IsAlgClosed k] in
lemma isSplitTorus_of_bialgEquiv_diagM {B : Type u} [CommRing B] [HopfAlgebra k B]
    {r : ℕ} (eBialg : B ≃ₐc[k] DiagHopf k (DiagM.{u} r)) :
    IsSplitTorus k (Spec[k] B) := by
  let eHopf : CommHopfAlgCat.of k B ≅ CommHopfAlgCat.of k (DiagHopf k (DiagM.{u} r)) :=
    CommHopfAlgCat.isoMk eBialg
  let eIso : (Spec[k] B) ≅ SplitTorus k r :=
    { hom := hopfSpecHom k eHopf.inv
      inv := hopfSpecHom k eHopf.hom
      hom_inv_id := by
        change ((hopfSpec ↧k).map eHopf.inv.op ≫ (hopfSpec ↧k).map eHopf.hom.op).hom.hom = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id,
          CategoryTheory.Functor.map_id]; rfl
      inv_hom_id := by
        change ((hopfSpec ↧k).map eHopf.hom.op ≫ (hopfSpec ↧k).map eHopf.inv.op).hom.hom = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id,
          CategoryTheory.Functor.map_id]; rfl }
  exact ⟨r, eIso, by dsimp [eIso]; infer_instance⟩

/-- Helper: an injective `k`-bialgebra hom `φ : B →ₐc[k] A` with `[IsDomain A]` induces a
surjection `A(k) ↠ B(k)` on `k`-points. -/
lemma kPointsPullHom_surjective_of_injective {B A : Type u} [CommRing B] [HopfAlgebra k B]
    [Algebra.FiniteType k B] [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (φ : B →ₐc[k] A) (hinj : Function.Injective φ) :
    Function.Surjective (kPointsPullHom (k := k) φ) := by
  intro y
  have him := image_pointsSubgroup_eq_imageClosure_of_isDomain (k := k) (ofBialgHom φ)
  have hcom : (comorph (ofBialgHom φ)).toAlgHom.toRingHom = φ.toAlgHom.toRingHom :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective (specMap_comorph (ofBialgHom φ)))
  have hker_bot : RingHom.ker (comorph (ofBialgHom φ)).toAlgHom.toRingHom = ⊥ := by
    rw [hcom]; exact (RingHom.injective_iff_ker_eq_bot _).mp hinj
  have hy_mem : affinePointsEquiv y ∈
      (ClosedSubgroupScheme.imageClosure (ofBialgHom φ)).pointsSubgroup (baseSpec k) := by
    rw [ClosedSubgroupScheme.imageClosure, ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff,
      hker_bot]
    intro b hb; rw [Ideal.mem_bot.mp hb, map_zero]
  rw [← him] at hy_mem
  obtain ⟨pt, hpt⟩ := hy_mem
  refine ⟨affinePointsEquiv.symm pt, ?_⟩
  apply affinePointsEquiv.injective
  rw [← hpt]
  ext1
  change Spec.map (CommRingCat.ofHom ((affinePointsEquiv.symm pt).ofConv.comp φ.toAlgHom).toRingHom) =
    pt.left ≫ (ofBialgHom φ).left
  rw [ofBialgHom_left]
  have hpt_eq : pt.left = Spec.map (CommRingCat.ofHom (affinePointsEquiv.symm pt).ofConv.toRingHom) :=
    (congrArg CommaMorphism.left (affinePointsEquiv.apply_symm_apply pt)).symm
  rw [hpt_eq]
  have hcomp : Spec.map (CommRingCat.ofHom ((affinePointsEquiv.symm pt).ofConv.comp φ.toAlgHom).toRingHom) =
      Spec.map (CommRingCat.ofHom (affinePointsEquiv.symm pt).ofConv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom φ.toAlgHom.toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  exact hcomp

/-- Helper: given a radical Hopf ideal `I` of `A` and `p₀ := identityComponentIdeal k (A ⧸ I)`,
`I₀ := p₀.comap (Ideal.Quotient.mk I)` is a prime Hopf ideal with `I ≤ I₀`, `IsDomain (A ⧸ I₀)`,
and `algDim (A ⧸ I₀) = algDim (A ⧸ I)`. -/
lemma identityComponentPull_properties {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I : Ideal A) [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)] :
    let p₀ := identityComponentIdeal k (A ⧸ I)
    let I₀ := p₀.comap (Ideal.Quotient.mk I)
    I₀.IsHopfIdeal k ∧ IsDomain (A ⧸ I₀) ∧ I ≤ I₀ ∧
    algDim (A ⧸ I₀) = algDim (A ⧸ I) ∧
    (∀ (J : Ideal A), I ≤ J → J.IsPrime → J ≤ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom →
      I₀ ≤ J) := by
  intro p₀ I₀
  have _ : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have _ : p₀.IsHopfIdeal k := isHopfIdeal_identityComponentIdeal k (A ⧸ I)
  have hp₀_prime : p₀.IsPrime := (identityComponentIdeal_mem_minimalPrimes k (A ⧸ I)).1.1
  let e₀ : (A ⧸ I₀) ≃ₐ[k] ((A ⧸ I) ⧸ p₀) :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ I₀ ((Ideal.Quotient.mkₐ k p₀).comp (Ideal.Quotient.mkₐ k I))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
      intro x y h
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      change Ideal.Quotient.mk I (a - b) ∈ p₀
      rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk I₀ a, rfl⟩⟩
  have hhopf : I₀.IsHopfIdeal k := by
    refine
      { counit_eq_zero := fun a ha => ?_
        map_mkQ_comul_eq_zero := fun a ha => ?_
        antipode_mem := fun a ha => ?_ }
    · have h1 := Submodule.IsCoideal.counit_eq_zero (I := p₀.restrictScalars k) ha
      rwa [Bialgebra.Quotient.counit_mk] at h1
    · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := p₀.restrictScalars k) ha
      change TensorProduct.map (Ideal.Quotient.mkₐ k p₀).toLinearMap (Ideal.Quotient.mkₐ k p₀).toLinearMap
        (Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)) = 0 at h1
      rw [Bialgebra.Quotient.comul_mk] at h1
      change TensorProduct.map (Ideal.Quotient.mkₐ k I₀).toLinearMap (Ideal.Quotient.mkₐ k I₀).toLinearMap
        (Coalgebra.comul (R := k) a) = 0
      apply (TensorProduct.congr e₀.toLinearEquiv e₀.toLinearEquiv).injective
      rw [map_zero]
      change (TensorProduct.map e₀.toLinearMap e₀.toLinearMap ∘ₗ
        TensorProduct.map (Ideal.Quotient.mkₐ k I₀).toLinearMap (Ideal.Quotient.mkₐ k I₀).toLinearMap)
        (Coalgebra.comul (R := k) a) = 0
      have hcomp2 : TensorProduct.map e₀.toLinearMap e₀.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I₀).toLinearMap (Ideal.Quotient.mkₐ k I₀).toLinearMap =
          TensorProduct.map (Ideal.Quotient.mkₐ k p₀).toLinearMap (Ideal.Quotient.mkₐ k p₀).toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap := by
        apply TensorProduct.ext'; intro x y; rfl
      rw [hcomp2, LinearMap.comp_apply]; exact h1
    · change Ideal.Quotient.mk I (HopfAlgebra.antipode k a) ∈ p₀
      rw [← HopfAlgebra.Quotient.antipode_mk]
      exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
  have hdom : IsDomain (A ⧸ I₀) := by
    have _ : IsDomain ((A ⧸ I) ⧸ p₀) := (Ideal.Quotient.isDomain_iff_prime p₀).mpr hp₀_prime
    exact Function.Injective.isDomain e₀.toRingEquiv.toRingHom e₀.injective
  have hle : I ≤ I₀ := fun a ha => by
    change Ideal.Quotient.mk I a ∈ p₀
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact p₀.zero_mem
  have hdim : algDim (A ⧸ I₀) = algDim (A ⧸ I) := by
    rw [algDim_eq_of_ringEquiv e₀.toRingEquiv, algDim_quotient_identityComponentIdeal]
  refine ⟨hhopf, hdom, hle, hdim, fun J hIJ hJprime hJker => ?_⟩
  let qJ : Ideal (A ⧸ I) := Ideal.map (Ideal.Quotient.mk I) J
  have hqJ_prime : qJ.IsPrime := by
    have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ J := by rw [Ideal.mk_ker]; exact hIJ
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hqJ_ker : qJ ≤ RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ I)).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) = 0
    rw [Bialgebra.Quotient.counit_mk]; exact hJker ha
  obtain ⟨p₁, hp₁_min, hp₁_le⟩ := Ideal.exists_minimalPrimes_le (J := qJ) bot_le
  have hp₁_eq : p₁ = p₀ := eq_identityComponentIdeal_of_mem_minimalPrimes k (A ⧸ I) hp₁_min (hp₁_le.trans hqJ_ker)
  intro a ha
  have hmem : Ideal.Quotient.mk I a ∈ qJ := hp₁_le (hp₁_eq ▸ ha)
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
  obtain ⟨b, hb, hba⟩ := hmem
  have hsub : b - a ∈ I := Ideal.Quotient.eq.mp hba
  have ha_eq : a = b - (b - a) := by ring
  rw [ha_eq]
  exact J.sub_mem hb (hIJ hsub)

/-- **Connectedness and dimension of the pullback of a connected closed subgroup along a quotient
with connected kernel**:
given a surjective quotient `π : Spec A ↠ Spec Ā` (`incl : Ā →ₐc[k] A`) with connected kernel
`Z₀ = Spec (A ⧸ I_Z)` and a connected closed subgroup `H̄ = Spec (Ā ⧸ I_H̄)`, the reduced pullback
`I_H := (Ideal.map incl I_H̄).radical` is a prime Hopf ideal (`IsDomain (A ⧸ I_H)`) cutting out
`{g | π(g) ∈ H̄(k)}` with `algDim (A ⧸ I_H) = algDim (A ⧸ I_Z) + algDim (Ā ⧸ I_H̄)`. -/
theorem pullback_connected_of_connected_kernel {A Abar : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [CommRing Abar] [IsDomain Abar] [HopfAlgebra k Abar] [Algebra.FiniteType k Abar]
    (incl : Abar →ₐc[k] A)
    (hπ_surj : Function.Surjective (kPointsPullHom (k := k) incl))
    (I_Z : Ideal A) [I_Z.IsHopfIdeal k] [IsDomain (A ⧸ I_Z)]
    (hπ_ker : ∀ g : WithConv (A →ₐ[k] k), kPointsPullHom (k := k) incl g = 1 ↔ KillsIdeal k A I_Z g)
    (I_Hbar : Ideal Abar) [I_Hbar.IsHopfIdeal k] [IsDomain (Abar ⧸ I_Hbar)] :
    let I_H := (Ideal.map incl.toAlgHom.toRingHom I_Hbar).radical
    I_H.IsHopfIdeal k ∧
    IsDomain (A ⧸ I_H) ∧
    (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_H g ↔
      KillsIdeal k Abar I_Hbar (kPointsPullHom (k := k) incl g)) ∧
    algDim (A ⧸ I_H) = algDim (A ⧸ I_Z) + algDim (Abar ⧸ I_Hbar) := by
  classical
  intro I_H
  let I_raw : Ideal A := Ideal.map incl.toAlgHom.toRingHom I_Hbar
  have hraw_hopf : I_raw.IsHopfIdeal k := by
    refine isHopfIdeal_of_forall_subgroup k A I_raw fun T _ _ => ?_
    let pullT : WithConv (A →ₐ[k] T) →* WithConv (Abar →ₐ[k] T) :=
      { toFun := fun g => WithConv.toConv (g.ofConv.comp incl.toAlgHom)
        map_one' := by
          apply WithConv.ext; apply AlgHom.ext; intro b
          change algebraMap k T (Coalgebra.counit (R := k) (incl b)) =
            algebraMap k T (Coalgebra.counit (R := k) b)
          exact congrArg (algebraMap k T) (LinearMap.congr_fun incl.counit_comp b)
        map_mul' := fun g₁ g₂ => by
          apply WithConv.ext; apply AlgHom.ext; intro b
          have h1 := LinearMap.congr_fun incl.map_comp_comul b
          simp only [LinearMap.comp_apply] at h1
          change (TensorProduct.map incl.toLinearMap incl.toLinearMap) (Coalgebra.comul (R := k) b) =
            Coalgebra.comul (R := k) (incl b) at h1
          change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
            (Coalgebra.comul (R := k) (incl b))) =
            (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (g₁.ofConv.comp incl.toAlgHom)
              (g₂.ofConv.comp incl.toAlgHom)) (Coalgebra.comul (R := k) b))
          rw [← h1]
          have h2 : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
              (TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap ∘ₗ
                TensorProduct.map incl.toLinearMap incl.toLinearMap) =
              (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                TensorProduct.map (g₁.ofConv.comp incl.toAlgHom).toLinearMap
                  (g₂.ofConv.comp incl.toAlgHom).toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) b) }
    let subH : Subgroup (WithConv (Abar →ₐ[k] T)) :=
      { carrier := { y | KillsIdeal k Abar I_Hbar y }
        one_mem' := fun b hb => by
          change algebraMap k T (Coalgebra.counit (R := k) b) = 0
          rw [Submodule.IsCoideal.counit_eq_zero (I := I_Hbar.restrictScalars k) hb, map_zero]
        mul_mem' := fun {y₁ y₂} hy₁ hy₂ => killsIdeal_mul_of_isHopfIdeal I_Hbar hy₁ hy₂
        inv_mem' := fun {y} hy b hb => by
          change y.ofConv (HopfAlgebra.antipode k b) = 0
          exact hy _ (Ideal.IsHopfIdeal.antipode_mem (R := k) hb) }
    refine ⟨subH.comap pullT, fun g => ?_⟩
    change KillsIdeal k Abar I_Hbar (pullT g) ↔ KillsIdeal k A I_raw g
    constructor
    · intro hg a ha
      have hle : I_raw ≤ RingHom.ker g.ofConv.toRingHom :=
        Ideal.map_le_iff_le_comap.mpr (fun b hb => hg b hb)
      exact hle ha
    · intro hg b hb
      exact hg (incl b) (Ideal.mem_map_of_mem incl.toAlgHom.toRingHom hb)
  have _ : I_H.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_raw
  have _ : _root_.IsReduced (A ⧸ I_H) := by
    rw [isReduced_iff]; intro x ⟨r, hr⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have ha : a ∈ I_raw.radical.radical := ⟨r, hr⟩
    rwa [Ideal.radical_idem] at ha
  have _ : Algebra.FiniteType k (A ⧸ I_H) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (Abar ⧸ I_Hbar) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Hbar) Ideal.Quotient.mk_surjective
  have hkills : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_H g ↔ KillsIdeal k Abar I_Hbar (kPointsPullHom (k := k) incl g) := by
    intro g
    constructor
    · intro hg b hb
      exact hg (incl b) (Ideal.le_radical (Ideal.mem_map_of_mem incl.toAlgHom.toRingHom hb))
    · intro hg a ⟨n, hn⟩
      have hle : I_raw ≤ RingHom.ker g.ofConv.toRingHom :=
        Ideal.map_le_iff_le_comap.mpr (fun b hb => hg b hb)
      have h0 : a ^ n ∈ RingHom.ker g.ofConv.toRingHom := hle hn
      change g.ofConv (a ^ n) = 0 at h0
      rw [map_pow] at h0
      exact eq_zero_of_pow_eq_zero h0
  -- Identity component `I₀` of `A ⧸ I_H`.
  let p₀ := identityComponentIdeal k (A ⧸ I_H)
  let I₀ := p₀.comap (Ideal.Quotient.mk I_H)
  have ⟨hI₀_hopf, hI₀_dom, hIH_le_I₀, _, hI₀_le_of_prime⟩ :=
    identityComponentPull_properties (k := k) I_H
  have _ : Algebra.FiniteType k (A ⧸ I₀) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I₀) Ideal.Quotient.mk_surjective
  -- `I_H ≤ I_Z` and therefore `I₀ ≤ I_Z`.
  have hIH_le_IZ : I_H ≤ I_Z := by
    have hraw_le : I_raw ≤ I_Z := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      -- `incl b` vanishes at every `k`-point of `A ⧸ I_Z`, hence is nilpotent mod `I_Z`, hence `∈ I_Z`.
      have _ : Algebra.FiniteType k (A ⧸ I_Z) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Z) Ideal.Quotient.mk_surjective
      have hnil : IsNilpotent (Ideal.Quotient.mk I_Z (incl b)) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
        let g : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_Z))
        have hgZ : KillsIdeal k A I_Z g := fun x hx => by
          change f (Ideal.Quotient.mk I_Z x) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
        have hg1 : kPointsPullHom (k := k) incl g = 1 := (hπ_ker g).mpr hgZ
        have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hg1) b
        change f (Ideal.Quotient.mk I_Z (incl b)) = Coalgebra.counit (R := k) b at h1
        rw [h1]
        exact Submodule.IsCoideal.counit_eq_zero (I := I_Hbar.restrictScalars k) hb
      change incl b ∈ I_Z
      exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
    have hrad := Ideal.radical_mono hraw_le
    rwa [((Ideal.Quotient.isDomain_iff_prime I_Z).mp inferInstance).radical] at hrad
  have hI₀_le_IZ : I₀ ≤ I_Z := by
    refine hI₀_le_of_prime I_Z hIH_le_IZ ((Ideal.Quotient.isDomain_iff_prime I_Z).mp inferInstance) ?_
    intro a ha
    exact Submodule.IsCoideal.counit_eq_zero (I := I_Z.restrictScalars k) ha
  -- Build the induced bialgebra hom `φ₀ : (Abar ⧸ I_Hbar) →ₐc[k] (A ⧸ I₀)` and prove `ker φ₀ = ⊥`.
  have hmap_le : I_Hbar ≤ RingHom.ker ((Ideal.Quotient.mk I₀).comp incl.toAlgHom.toRingHom) := fun b hb => by
    change Ideal.Quotient.mk I₀ (incl b) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIH_le_I₀ (Ideal.le_radical (Ideal.mem_map_of_mem incl.toAlgHom.toRingHom hb)))
  let φ₀_alg : (Abar ⧸ I_Hbar) →ₐ[k] (A ⧸ I₀) :=
    Ideal.Quotient.liftₐ I_Hbar ((Ideal.Quotient.mkₐ k I₀).comp incl.toAlgHom) hmap_le
  let φ₀ : (Abar ⧸ I_Hbar) →ₐc[k] (A ⧸ I₀) :=
    { __ := φ₀_alg
      map_smul' := map_smul φ₀_alg
      counit_comp := by
        apply LinearMap.ext; intro x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk I₀ (incl b)) =
          Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Hbar b)
        rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        exact LinearMap.congr_fun incl.counit_comp b
      map_comp_comul := by
        apply LinearMap.ext; intro x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp only [LinearMap.comp_apply]
        change TensorProduct.map φ₀_alg.toLinearMap φ₀_alg.toLinearMap
          (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_Hbar b)) =
          Coalgebra.comul (R := k) (Ideal.Quotient.mk I₀ (incl b))
        rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have h1 := LinearMap.congr_fun incl.map_comp_comul b
        simp only [LinearMap.comp_apply] at h1
        change TensorProduct.map incl.toLinearMap incl.toLinearMap (Coalgebra.comul (R := k) b) =
          Coalgebra.comul (R := k) (incl b) at h1
        rw [← h1]
        have h2 : TensorProduct.map φ₀_alg.toLinearMap φ₀_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_Hbar).toLinearMap (Ideal.Quotient.mkₐ k I_Hbar).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I₀).toLinearMap (Ideal.Quotient.mkₐ k I₀).toLinearMap ∘ₗ
            TensorProduct.map incl.toLinearMap incl.toLinearMap := by
          apply TensorProduct.ext'; intro b₁ b₂; rfl
        exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) b) }
  have hφ₀_inj : Function.Injective φ₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    -- Cover `H(k)` by finitely many cosets of `H°(k)` using `finite_quotient_identityComponent`.
    have hfin_q := finite_quotient_identityComponent (k := k) (A := A ⧸ I_H)
    have _ : Fintype (Points (Spec[k] (A ⧸ I_H)) (baseSpec k) ⧸
        (identityComponent k (A ⧸ I_H)).pointsSubgroup (baseSpec k)) := Fintype.ofFinite _
    choose rep hrep using fun q : Points (Spec[k] (A ⧸ I_H)) (baseSpec k) ⧸
        (identityComponent k (A ⧸ I_H)).pointsSubgroup (baseSpec k) => Quotient.exists_rep q
    -- For each coset `q`, push `rep q` to a `k`-point `r q` of `Abar ⧸ I_Hbar`.
    let repH : _ → WithConv ((Abar ⧸ I_Hbar) →ₐ[k] k) := fun q =>
      let u := affinePointsEquiv.symm (rep q)
      let g : WithConv (A →ₐ[k] k) := WithConv.toConv (u.ofConv.comp (Ideal.Quotient.mkₐ k I_H))
      have hgH : KillsIdeal k A I_H g := fun a ha => by
        change u.ofConv (Ideal.Quotient.mk I_H a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
      WithConv.toConv (Ideal.Quotient.liftₐ I_Hbar (kPointsPullHom (k := k) incl g).ofConv ((hkills g).mp hgH))
    -- The product `∏ q, leftTransAlgHom (repH q)⁻¹ x` vanishes at every `k`-point of `Abar ⧸ I_Hbar`.
    let prodX : Abar ⧸ I_Hbar := ∏ q, leftTransAlgHom (repH q)⁻¹ x
    have hprod_nil : IsNilpotent prodX := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun y_alg => ?_
      let y : WithConv ((Abar ⧸ I_Hbar) →ₐ[k] k) := WithConv.toConv y_alg
      let yAbar : WithConv (Abar →ₐ[k] k) := WithConv.toConv (y.ofConv.comp (Ideal.Quotient.mkₐ k I_Hbar))
      have hyAbar : KillsIdeal k Abar I_Hbar yAbar := fun b hb => by
        change y.ofConv (Ideal.Quotient.mk I_Hbar b) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
      obtain ⟨g, hg_eq⟩ := hπ_surj yAbar
      have hgH : KillsIdeal k A I_H g := (hkills g).mpr (hg_eq.symm ▸ hyAbar)
      let u : WithConv ((A ⧸ I_H) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_H g.ofConv hgH)
      let pt := affinePointsEquiv u
      let q₀ : Points (Spec[k] (A ⧸ I_H)) (baseSpec k) ⧸
          (identityComponent k (A ⧸ I_H)).pointsSubgroup (baseSpec k) := QuotientGroup.mk pt
      have hsame : QuotientGroup.mk (rep q₀) = QuotientGroup.mk pt := hrep q₀
      rw [QuotientGroup.eq] at hsame
      have hkill_p₀ : KillsIdeal k (A ⧸ I_H) p₀ ((affinePointsEquiv.symm (rep q₀))⁻¹ * u) := by
        have hmem := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff p₀ _).mp hsame
        intro z hz
        have h1 := hmem z hz
        change (affinePointsEquiv.symm ((rep q₀)⁻¹ * pt)).ofConv z = 0 at h1
        have hsymm : affinePointsEquiv.symm ((rep q₀)⁻¹ * pt) = (affinePointsEquiv.symm (rep q₀))⁻¹ * u := by
          rw [map_mul, map_inv, affinePointsEquiv.symm_apply_apply]
        rwa [hsymm] at h1
      -- Show `y_alg (leftTransAlgHom (repH q₀)⁻¹ x) = 0`.
      dsimp only [prodX]
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
      have h1 := AlgHom.congr_fun (comp_leftTransAlgHom (k := k) (A := Abar ⧸ I_Hbar) y (repH q₀)⁻¹) x
      change y.ofConv (leftTransAlgHom (repH q₀)⁻¹ x) = ((repH q₀)⁻¹ * y).ofConv x at h1
      change y.ofConv (leftTransAlgHom (repH q₀)⁻¹ x) = 0
      rw [h1]
      -- Identify `(repH q₀)⁻¹ * y` with the pushforward along `φ₀` of the point of `A ⧸ I₀`.
      let w0 : WithConv ((A ⧸ I₀) →ₐ[k] k) := WithConv.toConv
        (Ideal.Quotient.liftₐ I₀
          (((affinePointsEquiv.symm (rep q₀))⁻¹ * u).ofConv.comp (Ideal.Quotient.mkₐ k I_H))
          (fun a ha => hkill_p₀ (Ideal.Quotient.mk I_H a) ha))
      have hw0_eq : kPointsPullHom (k := k) φ₀ w0 = (repH q₀)⁻¹ * y := by
        -- Compare on generators `Ideal.Quotient.mk I_Hbar b`.
        let pullH : WithConv ((A ⧸ I_H) →ₐ[k] k) →* WithConv (A →ₐ[k] k) :=
          kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H)
        let pullHbar : WithConv ((Abar ⧸ I_Hbar) →ₐ[k] k) →* WithConv (Abar →ₐ[k] k) :=
          kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Hbar)
        have hinj_Hb : Function.Injective pullHbar := by
          intro v₁ v₂ h12
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
          exact AlgHom.congr_fun (congrArg WithConv.ofConv h12) b
        apply hinj_Hb
        rw [map_mul, map_inv]
        have hLHS : pullHbar (kPointsPullHom (k := k) φ₀ w0) =
            kPointsPullHom (k := k) incl (pullH ((affinePointsEquiv.symm (rep q₀))⁻¹ * u)) := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro b; rfl
        rw [hLHS, map_mul, map_inv, map_mul, map_inv]
        congr 1
      rw [← hw0_eq]
      change w0.ofConv (φ₀ x) = 0
      rw [hx, map_zero]
    have hprod0 : prodX = 0 := hprod_nil.eq_zero
    obtain ⟨q, _, hqx⟩ := Finset.prod_eq_zero_iff.mp hprod0
    exact (leftTransAlgEquiv (repH q)⁻¹).injective (hqx.trans (map_zero _).symm)
  -- Therefore `φ₀` induces a surjection `H°(k) ↠ H̄(k)`.
  have hφ₀_surj : Function.Surjective (kPointsPullHom (k := k) φ₀) :=
    kPointsPullHom_surjective_of_injective φ₀ hφ₀_inj
  -- Conclude `H(k) = H°(k)`, hence `I_H = I₀`, hence `IsDomain (A ⧸ I_H)`.
  have hI₀_eq_IH : I₀ = I_H := by
    apply le_antisymm
    · intro a ha
      -- Show `Ideal.Quotient.mk I_H a` vanishes at every `k`-point of `A ⧸ I_H`.
      have hnil : IsNilpotent (Ideal.Quotient.mk I_H a) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun u_alg => ?_
        let g : WithConv (A →ₐ[k] k) := WithConv.toConv (u_alg.comp (Ideal.Quotient.mkₐ k I_H))
        have hgH : KillsIdeal k A I_H g := fun x hx => by
          change u_alg (Ideal.Quotient.mk I_H x) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
        let y : WithConv ((Abar ⧸ I_Hbar) →ₐ[k] k) := WithConv.toConv
          (Ideal.Quotient.liftₐ I_Hbar (kPointsPullHom (k := k) incl g).ofConv ((hkills g).mp hgH))
        obtain ⟨w, hw⟩ := hφ₀_surj y
        let g₀ : WithConv (A →ₐ[k] k) := WithConv.toConv (w.ofConv.comp (Ideal.Quotient.mkₐ k I₀))
        have hg₀_I₀ : KillsIdeal k A I₀ g₀ := fun x hx => by
          change w.ofConv (Ideal.Quotient.mk I₀ x) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
        have hsame_img : kPointsPullHom (k := k) incl g₀ = kPointsPullHom (k := k) incl g := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hw) (Ideal.Quotient.mk I_Hbar b)
          exact h1
        have hker_mem : kPointsPullHom (k := k) incl (g₀⁻¹ * g) = 1 := by
          rw [map_mul, map_inv, hsame_img, inv_mul_cancel]
        have hdiff_Z : KillsIdeal k A I_Z (g₀⁻¹ * g) := (hπ_ker _).mp hker_mem
        have hdiff_I₀ : KillsIdeal k A I₀ (g₀⁻¹ * g) := fun x hx => hdiff_Z x (hI₀_le_IZ hx)
        have hg_I₀ : KillsIdeal k A I₀ g := by
          have hg_eq : g = g₀ * (g₀⁻¹ * g) := by group
          rw [hg_eq]
          exact killsIdeal_mul_of_isHopfIdeal I₀ hg₀_I₀ hdiff_I₀
        exact hg_I₀ a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ hnil)
    · exact hIH_le_I₀
  have hIH_dom : IsDomain (A ⧸ I_H) := hI₀_eq_IH ▸ hI₀_dom
  -- Dimension formula: `algDim (A ⧸ I_H) = algDim (A ⧸ I_Z) + algDim (Abar ⧸ I_Hbar)`.
  have hdim_H : algDim (A ⧸ I_H) = algDim (A ⧸ I_Z) + algDim (Abar ⧸ I_Hbar) := by
    let K := Ideal.map φ₀.toAlgHom.toRingHom (RingHom.ker (Bialgebra.counitAlgHom k (Abar ⧸ I_Hbar)).toRingHom)
    have hsum := algDim_eq_algDim_ker_add_algDim_image (k := k) φ₀
    change algDim ((A ⧸ I₀) ⧸ K) + algDim ((Abar ⧸ I_Hbar) ⧸ RingHom.ker φ₀.toAlgHom.toRingHom) =
      algDim (A ⧸ I₀) at hsum
    have hker_bot : RingHom.ker φ₀.toAlgHom.toRingHom = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp hφ₀_inj
    have hdim_im : algDim ((Abar ⧸ I_Hbar) ⧸ RingHom.ker φ₀.toAlgHom.toRingHom) = algDim (Abar ⧸ I_Hbar) := by
      rw [hker_bot]; exact algDim_eq_of_ringEquiv (RingEquiv.quotientBot _)
    -- Show `K.radical = Ideal.map (Ideal.Quotient.mk I₀) I_Z`, so `algDim ((A ⧸ I₀) ⧸ K) = algDim (A ⧸ I_Z)`.
    let K_pull : Ideal A := K.comap (Ideal.Quotient.mk I₀)
    have hKpull_rad : K_pull.radical = I_Z := by
      apply le_antisymm
      · have hle : K_pull ≤ I_Z := by
          intro a ha
          have _ : Algebra.FiniteType k (A ⧸ I_Z) :=
            Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Z) Ideal.Quotient.mk_surjective
          have hnil : IsNilpotent (Ideal.Quotient.mk I_Z a) := by
            refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
            let g : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_Z))
            have hgZ : KillsIdeal k A I_Z g := fun x hx => by
              change f (Ideal.Quotient.mk I_Z x) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
            have hgI₀ : KillsIdeal k A I₀ g := fun x hx => hgZ x (hI₀_le_IZ hx)
            let w : WithConv ((A ⧸ I₀) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I₀ g.ofConv hgI₀)
            have hwK : KillsIdeal k (A ⧸ I₀) K w := by
              intro y hy
              change y ∈ RingHom.ker w.ofConv.toRingHom
              refine Ideal.map_le_iff_le_comap.mpr (fun z hz => ?_) hy
              obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
              change g.ofConv (incl b) = 0
              have hg1 : kPointsPullHom (k := k) incl g = 1 := (hπ_ker g).mpr hgZ
              have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hg1) b
              change g.ofConv (incl b) = Coalgebra.counit (R := k) b at h1
              rw [h1]
              have hε : Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Hbar b) = 0 := hz
              rwa [Bialgebra.Quotient.counit_mk] at hε
            exact hwK (Ideal.Quotient.mk I₀ a) ha
          exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
        have hrad := Ideal.radical_mono hle
        rwa [((Ideal.Quotient.isDomain_iff_prime I_Z).mp inferInstance).radical] at hrad
      · intro a ha
        have _ : Algebra.FiniteType k ((A ⧸ I₀) ⧸ K) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k K) Ideal.Quotient.mk_surjective
        have hnil : IsNilpotent (Ideal.Quotient.mk K (Ideal.Quotient.mk I₀ a)) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
          let g : WithConv (A →ₐ[k] k) := WithConv.toConv
            ((f.comp (Ideal.Quotient.mkₐ k K)).comp (Ideal.Quotient.mkₐ k I₀))
          have hg1 : kPointsPullHom (k := k) incl g = 1 := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
            let b₀ : Abar ⧸ I_Hbar :=
              Ideal.Quotient.mk I_Hbar b - algebraMap k (Abar ⧸ I_Hbar) (Coalgebra.counit (R := k) b)
            have hb₀ : b₀ ∈ RingHom.ker (Bialgebra.counitAlgHom k (Abar ⧸ I_Hbar)).toRingHom := by
              change Coalgebra.counit (R := k) b₀ = 0
              dsimp only [b₀]
              rw [map_sub, Bialgebra.Quotient.counit_mk, Bialgebra.counit_algebraMap, sub_self]
            have hmemK : φ₀ b₀ ∈ K := Ideal.mem_map_of_mem φ₀.toAlgHom.toRingHom hb₀
            have h0 : f (Ideal.Quotient.mk K (φ₀ b₀)) = 0 := by
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmemK, map_zero]
            have hφb₀ : φ₀ b₀ = Ideal.Quotient.mk I₀ (incl b) - algebraMap k (A ⧸ I₀) (Coalgebra.counit (R := k) b) := by
              dsimp only [b₀]; rw [map_sub]; congr 1; exact AlgHom.commutes φ₀.toAlgHom _
            rw [hφb₀, map_sub, map_sub] at h0
            change f (Ideal.Quotient.mk K (Ideal.Quotient.mk I₀ (incl b))) -
              f (algebraMap k ((A ⧸ I₀) ⧸ K) (Coalgebra.counit (R := k) b)) = 0 at h0
            rw [AlgHom.commutes] at h0
            exact sub_eq_zero.mp h0
          exact ((hπ_ker g).mp hg1) a ha
        obtain ⟨n, hn⟩ := hnil
        rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
        exact ⟨n, hn⟩
    let eK : (A ⧸ K_pull) ≃+* ((A ⧸ I₀) ⧸ K) :=
      RingEquiv.ofBijective
        (Ideal.Quotient.lift K_pull ((Ideal.Quotient.mk K).comp (Ideal.Quotient.mk I₀))
          (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
        intro x y h
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply Ideal.Quotient.eq.mpr
        change Ideal.Quotient.mk I₀ (a - b) ∈ K
        rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
        intro z
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk K_pull a, rfl⟩⟩
    have hdim_K : algDim ((A ⧸ I₀) ⧸ K) = algDim (A ⧸ I_Z) := by
      rw [← algDim_eq_of_ringEquiv eK, ← algDim_quotient_radical K_pull, hKpull_rad]
    rw [hdim_K, hdim_im, hI₀_eq_IH] at hsum
    exact hsum.symm
  exact ⟨inferInstance, hIH_dom, hkills, hdim_H⟩

/-- Every `k`-point of a split torus closed subgroup `T = Spec (A ⧸ I_T)` is semisimple in `G = Spec A`. -/
lemma isSemisimplePoint_of_killsIdeal_isTorus {A : Type u} [CommRing A] [HopfAlgebra k A]
    (I_T : Ideal A) [I_T.IsHopfIdeal k]
    (hT : IsTorus k (Spec[k] (A ⧸ I_T)))
    {g : WithConv (A →ₐ[k] k)} (hg : KillsIdeal k A I_T g) :
    IsSemisimplePoint g := by
  obtain ⟨r, ⟨eT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  let φ : A →ₐc[k] DiagHopf k (DiagM.{u} r) := eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)
  let x : WithConv (DiagHopf k (DiagM.{u} r) →ₐ[k] k) := WithConv.toConv
    ((Ideal.Quotient.liftₐ I_T g.ofConv hg).comp eT.symm.toAlgEquiv.toAlgHom)
  have hx_ss : IsSemisimplePoint x := isSemisimplePoint_diagHopf x
  have hg_eq : g = kPointsPullHom (k := k) φ x := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change g.ofConv a = (Ideal.Quotient.liftₐ I_T g.ofConv hg) (eT.symm (eT (Ideal.Quotient.mk I_T a)))
    rw [eT.symm_apply_apply]; rfl
  rw [hg_eq]
  exact isSemisimplePoint_kPointsPullHom φ hx_ss

/-- **Torus rank bound and maximality characterisation in a connected solvable group `B = Spec A`**:
for any torus `T = Spec (A ⧸ I_T)` in `B` and any split torus quotient `(Q, incl)` with kernel
`B_u`:
1. `algDim (A ⧸ I_T) ≤ algDim Q = algDim A - algDim (A ⧸ unipotentPartIdeal k A)`.
2. If `algDim (A ⧸ I_T) = algDim Q`, then `T(k) → Q(k)` is **bijective**, `B(k) = T(k) · B_u(k)`,
   and every semisimple element `s ∈ B(k)` commuting with `T(k)` lies in `T(k)`. -/
theorem torus_rank_bound_and_bijection_of_solvable {A Q : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [CommRing Q] [IsDomain Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]
    (incl : Q →ₐc[k] A)
    (hπ_ker : ∀ g : WithConv (A →ₐ[k] k), kPointsPullHom (k := k) incl g = 1 ↔ IsUnipotentPoint g)
    (I_T : Ideal A) [I_T.IsHopfIdeal k]
    (hT : IsTorus k (Spec[k] (A ⧸ I_T))) :
    algDim (A ⧸ I_T) ≤ algDim Q ∧
    (algDim (A ⧸ I_T) = algDim Q →
      (∀ y : WithConv (Q →ₐ[k] k), ∃! t : WithConv (A →ₐ[k] k),
        KillsIdeal k A I_T t ∧ kPointsPullHom (k := k) incl t = y) ∧
      (∀ s : WithConv (A →ₐ[k] k), IsSemisimplePoint s →
        (∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t → s * t = t * s) →
        KillsIdeal k A I_T s)) := by
  obtain ⟨r, ⟨eT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  have hT_dom : IsDomain (A ⧸ I_T) :=
    Function.Injective.isDomain eT.toAlgEquiv.toRingEquiv.toRingHom eT.injective
  have _ : Algebra.FiniteType k (A ⧸ I_T) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_T) Ideal.Quotient.mk_surjective
  let mkT : A →ₐc[k] (A ⧸ I_T) := Bialgebra.Quotient.mkBialgHom I_T
  let φ : Q →ₐc[k] (A ⧸ I_T) := mkT.comp incl
  let K : Ideal (A ⧸ I_T) := Ideal.map φ.toAlgHom.toRingHom
    (RingHom.ker (Bialgebra.counitAlgHom k Q).toRingHom)
  have hdim_sum := algDim_eq_algDim_ker_add_algDim_image (k := k) φ
  change algDim ((A ⧸ I_T) ⧸ K) + algDim (Q ⧸ RingHom.ker φ.toAlgHom.toRingHom) =
    algDim (A ⧸ I_T) at hdim_sum
  -- Every `k`-point of `(A ⧸ I_T) ⧸ K` is both semisimple and unipotent, hence `= 1`, so `algDim ((A ⧸ I_T) ⧸ K) = 0`.
  have hK_dim0 : algDim ((A ⧸ I_T) ⧸ K) = 0 := by
    have _ : Algebra.FiniteType k ((A ⧸ I_T) ⧸ K) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k K) Ideal.Quotient.mk_surjective
    have hK_rad_eq : K.radical = RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ I_T)).toRingHom := by
      apply le_antisymm
      · have hK_le : K ≤ RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ I_T)).toRingHom := by
          rw [Ideal.map_le_iff_le_comap]; intro q hq
          change Coalgebra.counit (R := k) (φ q) = 0
          exact (LinearMap.congr_fun φ.counit_comp q).trans hq
        have hmax : (RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ I_T)).toRingHom).IsPrime := by
          rw [← Ideal.Quotient.isDomain_iff_prime]
          have he : ((A ⧸ I_T) ⧸ RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ I_T)).toRingHom) ≃+* k :=
            RingEquiv.ofBijective
              (Ideal.Quotient.lift _ (Bialgebra.counitAlgHom k (A ⧸ I_T)).toRingHom (fun _ h => h)) ⟨by
              intro x y h
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
              obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
              apply Ideal.Quotient.eq.mpr
              change Coalgebra.counit (R := k) (a - b) = 0
              rw [map_sub, sub_eq_zero]; exact h, fun c => ⟨Ideal.Quotient.mk _ (algebraMap k _ c), by
                change Coalgebra.counit (R := k) (algebraMap k (A ⧸ I_T) c) = c
                exact Bialgebra.counit_algebraMap c⟩⟩
          exact Function.Injective.isDomain he.toRingHom he.injective
        have hrad := Ideal.radical_mono hK_le
        rwa [hmax.radical] at hrad
      · intro x hx
        have hnil : IsNilpotent (Ideal.Quotient.mk K x) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
          let u : WithConv ((A ⧸ I_T) →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k K))
          let g : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) mkT u
          have hgT : KillsIdeal k A I_T g := fun a ha => by
            change u.ofConv (Ideal.Quotient.mk I_T a) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
          have hg_ss : IsSemisimplePoint g := isSemisimplePoint_of_killsIdeal_isTorus I_T hT hgT
          have hg_unip : IsUnipotentPoint g := by
            rw [← hπ_ker g]
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
            let q₀ : Q := q - algebraMap k Q (Coalgebra.counit (R := k) q)
            have hq₀ : q₀ ∈ RingHom.ker (Bialgebra.counitAlgHom k Q).toRingHom := by
              change Coalgebra.counit (R := k) q₀ = 0
              dsimp only [q₀]; rw [map_sub, Bialgebra.counit_algebraMap, sub_self]
            have hmemK : φ q₀ ∈ K := Ideal.mem_map_of_mem φ.toAlgHom.toRingHom hq₀
            have h0 : u.ofConv (φ q₀) = 0 := by
              change f (Ideal.Quotient.mk K (φ q₀)) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmemK, map_zero]
            have hφq₀ : φ q₀ = φ q - algebraMap k (A ⧸ I_T) (Coalgebra.counit (R := k) q) := by
              dsimp only [q₀]; rw [map_sub]; congr 1; exact AlgHom.commutes φ.toAlgHom _
            rw [hφq₀, map_sub, AlgHom.commutes] at h0
            exact sub_eq_zero.mp h0
          have hg1 : g = 1 := by
            have huniq := jordan_unique hg_ss isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm
            rw [← hg_unip] at huniq
            exact huniq.2.symm
          have hu1 : u = 1 := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hg1) a
            change u.ofConv (Ideal.Quotient.mk I_T a) = Coalgebra.counit (R := k) a at h1
            rw [h1]
            exact (Bialgebra.Quotient.counit_mk I_T a).symm
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hu1) x
          change f (Ideal.Quotient.mk K x) = Coalgebra.counit (R := k) x at h1
          rw [h1]; exact hx
        obtain ⟨n, hn⟩ := hnil
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
        exact ⟨n, hn⟩
    rw [← algDim_quotient_radical K, hK_rad_eq]
    have he : ((A ⧸ I_T) ⧸ RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ I_T)).toRingHom) ≃+* k :=
      RingEquiv.ofBijective
        (Ideal.Quotient.lift _ (Bialgebra.counitAlgHom k (A ⧸ I_T)).toRingHom (fun _ h => h)) ⟨by
        intro x y h
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply Ideal.Quotient.eq.mpr
        change Coalgebra.counit (R := k) (a - b) = 0
        rw [map_sub, sub_eq_zero]; exact h, fun c => ⟨Ideal.Quotient.mk _ (algebraMap k _ c), by
          change Coalgebra.counit (R := k) (algebraMap k (A ⧸ I_T) c) = c
          exact Bialgebra.counit_algebraMap c⟩⟩
    rw [algDim_eq_of_ringEquiv he]
    exact (algDim_eq_zero_iff_moduleFinite (k := k) (A := k)).mpr inferInstance
  rw [hK_dim0, zero_add] at hdim_sum
  have hker_ne_top : RingHom.ker φ.toAlgHom.toRingHom ≠ ⊤ := by
    intro htop
    have h1 : (1 : Q) ∈ RingHom.ker φ.toAlgHom.toRingHom := htop ▸ Submodule.mem_top
    have h10 : (1 : A ⧸ I_T) = 0 := by simp [RingHom.mem_ker] at h1
    exact one_ne_zero h10
  have hle : algDim (A ⧸ I_T) ≤ algDim Q := by
    rw [← hdim_sum]; exact algDim_quotient_le (k := k) _ hker_ne_top
  refine ⟨hle, fun heq => ?_⟩
  have hker_bot : RingHom.ker φ.toAlgHom.toRingHom = ⊥ :=
    eq_bot_of_algDim_quotient_eq (k := k) hker_ne_top (hdim_sum.trans heq)
  have hφ_inj : Function.Injective φ := (RingHom.injective_iff_ker_eq_bot _).mpr hker_bot
  have hφ_surj : Function.Surjective (kPointsPullHom (k := k) φ) :=
    kPointsPullHom_surjective_of_injective φ hφ_inj
  have hbij : ∀ y : WithConv (Q →ₐ[k] k), ∃! t : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_T t ∧ kPointsPullHom (k := k) incl t = y := by
    intro y
    obtain ⟨u, hu⟩ := hφ_surj y
    let t : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) mkT u
    refine ⟨t, ⟨fun a ha => by
      change u.ofConv (Ideal.Quotient.mk I_T a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero], hu⟩, ?_⟩
    rintro t' ⟨ht'T, ht'eq⟩
    have ht_eq : kPointsPullHom (k := k) incl t = y := hu
    have hdiff_ker : kPointsPullHom (k := k) incl (t⁻¹ * t') = 1 := by
      rw [map_mul, map_inv, ht'eq, ht_eq, inv_mul_cancel]
    have hdiff_unip : IsUnipotentPoint (t⁻¹ * t') := (hπ_ker _).mp hdiff_ker
    have hdiff_T : KillsIdeal k A I_T (t⁻¹ * t') := by
      let u' : WithConv ((A ⧸ I_T) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_T t'.ofConv ht'T)
      have heq_mul : t⁻¹ * t' = kPointsPullHom (k := k) mkT (u⁻¹ * u') := by
        rw [map_mul, map_inv]; congr 1
      rw [heq_mul]
      intro a ha
      change (u⁻¹ * u').ofConv (Ideal.Quotient.mk I_T a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hdiff_ss : IsSemisimplePoint (t⁻¹ * t') :=
      isSemisimplePoint_of_killsIdeal_isTorus I_T hT hdiff_T
    have hdiff1 : t⁻¹ * t' = 1 := by
      have huniq := jordan_unique hdiff_ss isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm
      rw [← hdiff_unip] at huniq
      exact huniq.2.symm
    exact (eq_of_inv_mul_eq_one hdiff1).symm
  refine ⟨hbij, fun s hs hcomm => ?_⟩
  obtain ⟨t, ⟨htT, ht_eq⟩, _⟩ := hbij (kPointsPullHom (k := k) incl s)
  let u := t⁻¹ * s
  have hu_unip : IsUnipotentPoint u := (hπ_ker u).mp (by
    dsimp only [u]; rw [map_mul, map_inv, ht_eq, inv_mul_cancel])
  have ht_ss : IsSemisimplePoint t := isSemisimplePoint_of_killsIdeal_isTorus I_T hT htT
  have htu_comm : Commute t u := by
    change t * (t⁻¹ * s) = (t⁻¹ * s) * t
    calc t * (t⁻¹ * s) = s := by group
      _ = t⁻¹ * (t * s) := by group
      _ = t⁻¹ * (s * t) := by rw [hcomm t htT]
      _ = (t⁻¹ * s) * t := by group
  have hs_dec : s = t * u := by dsimp only [u]; group
  have huniq := jordan_unique ht_ss hu_unip htu_comm hs_dec
  have hu1 : u = 1 := by
    have huniq2 := jordan_unique hs isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm
    rw [huniq.2, ← huniq2.2]
  have hst : s = t := by rw [hs_dec, hu1, mul_one]
  exact hst ▸ htT

/-- **Case 1 reduction helper** for a connected solvable group `B = Spec A` whose unipotent part
`B_u` is non-commutative: `Z₀ := [B_u, B_u]` is a connected normal subgroup of `B` with
`1 ≤ algDim Z₀ < algDim B_u`, and the quotient `B̄ = B / Z₀` is connected solvable with
`algDim B̄ < algDim B` and the same torus rank `algDim B̄ - algDim B̄_u = algDim B - algDim B_u`. -/
lemma noncomm_unipotent_quotient_reduction {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (hBu_nc : ¬∀ u₁ u₂ : WithConv (A →ₐ[k] k), IsUnipotentPoint u₁ → IsUnipotentPoint u₂ →
      u₁ * u₂ = u₂ * u₁) :
    ∃ (I_Z0 : Ideal A) (_ : I_Z0.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_Z0))
      (Abar : Type u) (_ : CommRing Abar) (_ : IsDomain Abar) (_ : HopfAlgebra k Abar)
      (_ : Algebra.FiniteType k Abar) (incl : Abar →ₐc[k] A),
      Function.Injective incl ∧
      Function.Surjective (kPointsPullHom (k := k) incl) ∧
      (∀ g : WithConv (A →ₐ[k] k), kPointsPullHom (k := k) incl g = 1 ↔ KillsIdeal k A I_Z0 g) ∧
      Group.IsSolvable (WithConv (Abar →ₐ[k] k)) ∧
      (∀ z : WithConv (A →ₐ[k] k), KillsIdeal k A I_Z0 z → IsUnipotentPoint z) ∧
      0 < algDim (A ⧸ I_Z0) ∧
      algDim (A ⧸ I_Z0) < algDim (A ⧸ unipotentPartIdeal k A) ∧
      algDim Abar < algDim A ∧
      algDim (A ⧸ I_Z0) + algDim Abar = algDim A ∧
      algDim Abar - algDim (Abar ⧸ unipotentPartIdeal k Abar) =
        algDim A - algDim (A ⧸ unipotentPartIdeal k A) := by
  classical
  have ⟨hIu_hopf, _, hIu_kills, hIu_mul, hIu_inv, hIu_conj, _⟩ :=
    unipotentPartIdeal_properties_of_solvable (k := k) (A := A) hsolv
  have hIu_dom : IsDomain (A ⧸ unipotentPartIdeal k A) :=
    isDomain_unipotentPartIdeal_of_solvable hsolv
  let Iu := unipotentPartIdeal k A
  have _ : Algebra.FiniteType k (A ⧸ Iu) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iu) Ideal.Quotient.mk_surjective
  -- Define `I_Z0` as the pullback of `vanishingIdeal k (A ⧸ Iu) ⁅⊤, ⊤⁆`.
  let ΓU : Subgroup (WithConv ((A ⧸ Iu) →ₐ[k] k)) :=
    ⁅(⊤ : Subgroup (WithConv ((A ⧸ Iu) →ₐ[k] k))), ⊤⁆
  let JΓ : Ideal (A ⧸ Iu) := vanishingIdeal k (A ⧸ Iu) ΓU
  have _ : JΓ.IsHopfIdeal k := isHopfIdeal_vanishingIdeal k (A ⧸ Iu) ΓU
  have ⟨hJΓ_dom, hJΓ_closed⟩ := derivedSubgroup_connected_closed (k := k) (A := A ⧸ Iu)
  let I_Z0 : Ideal A := JΓ.comap (Ideal.Quotient.mk Iu)
  let eZ0 : (A ⧸ I_Z0) ≃ₐ[k] ((A ⧸ Iu) ⧸ JΓ) :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ I_Z0 ((Ideal.Quotient.mkₐ k JΓ).comp (Ideal.Quotient.mkₐ k Iu))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
      intro x y h
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      change Ideal.Quotient.mk Iu (a - b) ∈ JΓ
      rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk I_Z0 a, rfl⟩⟩
  have _ : I_Z0.IsHopfIdeal k := by
    refine
      { counit_eq_zero := fun a ha => ?_
        map_mkQ_comul_eq_zero := fun a ha => ?_
        antipode_mem := fun a ha => ?_ }
    · have h1 := Submodule.IsCoideal.counit_eq_zero (I := JΓ.restrictScalars k) ha
      rwa [Bialgebra.Quotient.counit_mk] at h1
    · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := JΓ.restrictScalars k) ha
      change TensorProduct.map (Ideal.Quotient.mkₐ k JΓ).toLinearMap (Ideal.Quotient.mkₐ k JΓ).toLinearMap
        (Coalgebra.comul (R := k) (Ideal.Quotient.mk Iu a)) = 0 at h1
      rw [Bialgebra.Quotient.comul_mk] at h1
      change TensorProduct.map (Ideal.Quotient.mkₐ k I_Z0).toLinearMap (Ideal.Quotient.mkₐ k I_Z0).toLinearMap
        (Coalgebra.comul (R := k) a) = 0
      apply (TensorProduct.congr eZ0.toLinearEquiv eZ0.toLinearEquiv).injective
      rw [map_zero]
      change (TensorProduct.map eZ0.toLinearMap eZ0.toLinearMap ∘ₗ
        TensorProduct.map (Ideal.Quotient.mkₐ k I_Z0).toLinearMap (Ideal.Quotient.mkₐ k I_Z0).toLinearMap)
        (Coalgebra.comul (R := k) a) = 0
      have hcomp2 : TensorProduct.map eZ0.toLinearMap eZ0.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I_Z0).toLinearMap (Ideal.Quotient.mkₐ k I_Z0).toLinearMap =
          TensorProduct.map (Ideal.Quotient.mkₐ k JΓ).toLinearMap (Ideal.Quotient.mkₐ k JΓ).toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k Iu).toLinearMap (Ideal.Quotient.mkₐ k Iu).toLinearMap := by
        apply TensorProduct.ext'; intro x y; rfl
      rw [hcomp2, LinearMap.comp_apply]; exact h1
    · change Ideal.Quotient.mk Iu (HopfAlgebra.antipode k a) ∈ JΓ
      rw [← HopfAlgebra.Quotient.antipode_mk]
      exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
  have _ : IsDomain (A ⧸ I_Z0) :=
    Function.Injective.isDomain eZ0.toRingEquiv.toRingHom eZ0.injective
  have _ : Algebra.FiniteType k (A ⧸ I_Z0) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Z0) Ideal.Quotient.mk_surjective
  have hIu_le_Z0 : Iu ≤ I_Z0 := fun a ha => by
    change Ideal.Quotient.mk Iu a ∈ JΓ
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact JΓ.zero_mem
  have hZ0_unip : ∀ z : WithConv (A →ₐ[k] k), KillsIdeal k A I_Z0 z → IsUnipotentPoint z :=
    fun z hz => (hIu_kills z).mp fun a ha => hz a (hIu_le_Z0 ha)
  -- Non-commutativity of `B_u` gives `0 < algDim (A ⧸ I_Z0)`; solvability of `B_u` gives `algDim (A ⧸ I_Z0) < algDim (A ⧸ Iu)`.
  push Not at hBu_nc
  obtain ⟨u₁, u₂, hu₁, hu₂, hne⟩ := hBu_nc
  let x₁ : WithConv ((A ⧸ Iu) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ Iu u₁.ofConv ((hIu_kills u₁).mpr hu₁))
  let x₂ : WithConv ((A ⧸ Iu) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ Iu u₂.ofConv ((hIu_kills u₂).mpr hu₂))
  have hx_ne : ⁅x₁, x₂⁆ ≠ 1 := by
    intro h1
    apply hne
    let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom Iu)
    have h1' : emb ⁅x₁, x₂⁆ = 1 := by rw [h1, map_one]
    have hcomm_emb : emb ⁅x₁, x₂⁆ = ⁅u₁, u₂⁆ := by
      rw [commutatorElement_def, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
      have he1 : emb x₁ = u₁ := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
      have he2 : emb x₂ = u₂ := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
      rw [he1, he2]
    rw [hcomm_emb, commutatorElement_def] at h1'
    calc u₁ * u₂ = (u₁ * u₂ * u₁⁻¹ * u₂⁻¹) * (u₂ * u₁) := by group
      _ = 1 * (u₂ * u₁) := by rw [h1']
      _ = u₂ * u₁ := one_mul _
  have hZ0_pos : 0 < algDim (A ⧸ I_Z0) := by
    rw [algDim_eq_of_ringEquiv eZ0.toRingEquiv]
    by_contra h0
    have hdim0 : algDim ((A ⧸ Iu) ⧸ JΓ) = 0 := Nat.eq_zero_of_not_pos h0
    have _ : Algebra.FiniteType k ((A ⧸ Iu) ⧸ JΓ) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k JΓ) Ideal.Quotient.mk_surjective
    have hmem : ⁅x₁, x₂⁆ ∈ ΓU := Subgroup.commutator_mem_commutator (Subgroup.mem_top x₁) (Subgroup.mem_top x₂)
    let pt : WithConv (((A ⧸ Iu) ⧸ JΓ) →ₐ[k] k) := WithConv.toConv
      (Ideal.Quotient.liftₐ JΓ ⁅x₁, x₂⁆.ofConv ((hJΓ_closed _).mpr hmem))
    have hpt1 : pt = 1 := eq_one_of_algDim_eq_zero_of_isDomain hdim0 pt
    apply hx_ne
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro y
    have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hpt1) (Ideal.Quotient.mk JΓ y)
    change ⁅x₁, x₂⁆.ofConv y = Coalgebra.counit (R := k) (Ideal.Quotient.mk JΓ y) at h1
    rwa [Bialgebra.Quotient.counit_mk] at h1
  have hU_solv : Group.IsSolvable (WithConv ((A ⧸ Iu) →ₐ[k] k)) := by
    let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom Iu)
    have hinj : Function.Injective emb := by
      intro y₁ y₂ h12
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact AlgHom.congr_fun (congrArg WithConv.ofConv h12) a
    exact Group.isSolvable_of_isSolvable_injective hinj
  have hZ0_lt_Iu : algDim (A ⧸ I_Z0) < algDim (A ⧸ Iu) := by
    rw [algDim_eq_of_ringEquiv eZ0.toRingEquiv]
    have hJΓ_ne_bot : JΓ ≠ ⊥ := by
      intro hbot
      have htop : ΓU = ⊤ := by
        rw [eq_top_iff]; intro y _
        exact (hJΓ_closed y).mp (fun z hz => by
          change z ∈ JΓ at hz; rw [hbot, Ideal.mem_bot] at hz; rw [hz, map_zero])
      have hder_top : ∀ n : ℕ, Subgroup.derivedSeries (WithConv ((A ⧸ Iu) →ₐ[k] k)) n = ⊤ := by
        intro n; induction n with
        | zero => exact Subgroup.derivedSeries_zero _
        | succ n ihn => rw [Subgroup.derivedSeries_succ, ihn]; exact htop
      obtain ⟨n, hn⟩ := hU_solv.1
      rw [hder_top n] at hn
      exact hx_ne (Subgroup.mem_bot.mp (hn ▸ Subgroup.mem_top ⁅x₁, x₂⁆))
    exact algDim_quotient_lt_of_ne_bot (k := k) hJΓ_ne_bot
      ((Ideal.Quotient.isDomain_iff_prime JΓ).mp hJΓ_dom).ne_top
  -- Normality of `I_Z0` in `B(k)` (conjugating by `g` induces an automorphism of `B_u`, preserving `ΓU`).
  have hZ0_norm : ∀ g h : WithConv (A →ₐ[k] k), KillsIdeal k A I_Z0 h → KillsIdeal k A I_Z0 (g * h * g⁻¹) := by
    intro g h hh
    have hu_h : IsUnipotentPoint h := hZ0_unip h hh
    have hu_ghg : IsUnipotentPoint (g * h * g⁻¹) := hIu_conj g h hu_h
    let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom Iu)
    have hinj_emb : Function.Injective emb := by
      intro y₁ y₂ h12
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact AlgHom.congr_fun (congrArg WithConv.ofConv h12) a
    let hU : WithConv ((A ⧸ Iu) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ Iu h.ofConv ((hIu_kills h).mpr hu_h))
    let conjFun : WithConv ((A ⧸ Iu) →ₐ[k] k) → WithConv ((A ⧸ Iu) →ₐ[k] k) := fun x =>
      WithConv.toConv (Ideal.Quotient.liftₐ Iu (g * emb x * g⁻¹).ofConv
        ((hIu_kills _).mpr (hIu_conj g (emb x) ((hIu_kills _).mp fun a ha => by
          change x.ofConv (Ideal.Quotient.mk Iu a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]))))
    have hconjFun_emb : ∀ x, emb (conjFun x) = g * emb x * g⁻¹ := fun x => by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
    let conjU : WithConv ((A ⧸ Iu) →ₐ[k] k) →* WithConv ((A ⧸ Iu) →ₐ[k] k) :=
      { toFun := conjFun
        map_one' := by
          apply hinj_emb; rw [hconjFun_emb, map_one, mul_one, mul_inv_cancel]
        map_mul' := fun x₁ x₂ => by
          apply hinj_emb; rw [hconjFun_emb, map_mul, map_mul, hconjFun_emb, hconjFun_emb]; group }
    have hhU_mem : hU ∈ ΓU := (hJΓ_closed hU).mp fun z hz => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact hh a hz
    have hconj_mem : conjU hU ∈ ΓU := by
      have hle : ΓU.map conjU ≤ ΓU := by
        rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
        intro a _ b _
        show conjU ⁅a, b⁆ ∈ ΓU
        rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      exact hle ⟨hU, hhU_mem, rfl⟩
    intro a ha
    have h1 := (hJΓ_closed (conjU hU)).mpr hconj_mem (Ideal.Quotient.mk Iu a) ha
    change (g * emb hU * g⁻¹).ofConv a = 0 at h1
    have hemb : emb hU = h := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rfl
    rwa [hemb] at h1
  -- Form the quotient `Abar = B / Z₀`.
  obtain ⟨Abar, _, _, _, _, incl, hincl_inj, hπ_surj, hπ_ker, hdim_sum⟩ :=
    exists_affine_quotient_of_normal (k := k) (A := A) I_Z0 hZ0_norm
  have hAbar_dom : IsDomain Abar := Function.Injective.isDomain incl.toAlgHom.toRingHom hincl_inj
  have hπ_surj' : Function.Surjective (kPointsPullHom (k := k) incl) := hπ_surj
  have hAbar_solv : Group.IsSolvable (WithConv (Abar →ₐ[k] k)) :=
    Group.isSolvable_of_surjective hπ_surj'
  have hdim_eq : algDim (A ⧸ I_Z0) + algDim Abar = algDim A := hdim_sum
  have hAbar_lt : algDim Abar < algDim A := by omega
  -- Show `algDim (Abar ⧸ unipotentPartIdeal k Abar) + algDim (A ⧸ I_Z0) = algDim (A ⧸ Iu)`.
  have ⟨hIuBar_hopf, _, hIuBar_kills, _, _, _, _⟩ :=
    unipotentPartIdeal_properties_of_solvable (k := k) (A := Abar) hAbar_solv
  have hIuBar_dom : IsDomain (Abar ⧸ unipotentPartIdeal k Abar) :=
    isDomain_unipotentPartIdeal_of_solvable hAbar_solv
  let IuBar := unipotentPartIdeal k Abar
  have ⟨_, _, hpull_kills, hpull_dim⟩ :=
    pullback_connected_of_connected_kernel incl hπ_surj' I_Z0 hπ_ker IuBar
  -- Show the pullback of `IuBar` equals `Iu` (both radical with the exact same `k`-points: `u` unipotent ↔ `π(u)` unipotent).
  have hpull_eq_Iu : (Ideal.map incl.toAlgHom.toRingHom IuBar).radical = Iu := by
    have hsame_pts : ∀ g : WithConv (A →ₐ[k] k),
        IsUnipotentPoint (kPointsPullHom (k := k) incl g) ↔ IsUnipotentPoint g := by
      intro g
      constructor
      · intro hgu
        have hgs_ker : kPointsPullHom (k := k) incl (jordanSemisimple g) = 1 := by
          have h1 := (jordan_map_bialgHom incl g).1
          have h2 : jordanSemisimple (kPointsPullHom (k := k) incl g) = 1 := by
            have huniq := jordan_unique isSemisimplePoint_one hgu (Commute.one_left _) (one_mul _).symm
            exact huniq.1.symm
          exact h1.symm.trans h2
        have hgs_unip : IsUnipotentPoint (jordanSemisimple g) := hZ0_unip _ ((hπ_ker _).mp hgs_ker)
        have hgs1 : jordanSemisimple g = 1 := by
          have huniq := jordan_unique (isSemisimplePoint_jordanSemisimple g) isUnipotentPoint_one
            (Commute.one_right _) (mul_one _).symm
          rw [← hgs_unip] at huniq
          exact huniq.2.symm
        show g = jordanUnipotent g
        have hmul := jordan_mul g
        rwa [hgs1, one_mul] at hmul
      · intro hg
        exact isUnipotentPoint_kPointsPullHom incl hg
    let I_pull := (Ideal.map incl.toAlgHom.toRingHom IuBar).radical
    have _ : _root_.IsReduced (A ⧸ I_pull) := by
      rw [isReduced_iff]; intro x ⟨r, hr⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have ha : a ∈ (Ideal.map incl.toAlgHom.toRingHom IuBar).radical.radical := ⟨r, hr⟩
      rwa [Ideal.radical_idem] at ha
    have _ : Algebra.FiniteType k (A ⧸ I_pull) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_pull) Ideal.Quotient.mk_surjective
    apply le_antisymm
    · intro a ha g hg
      exact ((hpull_kills g).mpr ((hIuBar_kills _).mpr ((hsame_pts g).mpr hg))) a ha
    · intro a ha
      have hnil : IsNilpotent (Ideal.Quotient.mk I_pull a) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
        let g : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_pull))
        have hg_pull : KillsIdeal k A I_pull g := fun x hx => by
          change f (Ideal.Quotient.mk I_pull x) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
        have hg_u : IsUnipotentPoint g := (hsame_pts g).mp ((hIuBar_kills _).mp ((hpull_kills g).mp hg_pull))
        exact ha g hg_u
      exact Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ hnil)
  rw [hpull_eq_Iu] at hpull_dim
  have hrank_eq : algDim Abar - algDim (Abar ⧸ IuBar) = algDim A - algDim (A ⧸ Iu) := by omega
  exact ⟨I_Z0, inferInstance, inferInstance, Abar, inferInstance, hAbar_dom, inferInstance,
    inferInstance, incl, hincl_inj, hπ_surj', hπ_ker, hAbar_solv, hZ0_unip, hZ0_pos,
    hZ0_lt_Iu, hAbar_lt, hdim_eq, hrank_eq⟩

end SolvableToriHelpers

end GroupScheme

end AlgebraicGeometry
