/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Borel.ConjugateUnion

/-!
# Borel Subgroups, Conjugacy of Maximal Tori, and the Covering Theorem

This file establishes the foundational structure theorems for connected linear algebraic groups
`G = Spec A` (`[IsDomain A]`, `[HopfAlgebra k A]`, `[Algebra.FiniteType k A]`) over an
algebraically closed field `k = k̄`, following Borel (*Linear Algebraic Groups*, Ch. III–IV),
Humphreys (*Linear Algebraic Groups*, Ch. VIII), and Springer (*Linear Algebraic Groups*, Ch. 6):

1. **Flag variety `ℱ(V)`** embedded in `ℙ(⨂_{d=1}^{n-1} Λ^d V)` via explicit Segre `2 × 2` minors
   and incidence/decomposability minors of the wedge map `v ↦ (v ∧ ω_d, v ∧ ω_{d+1})`. Every point
   of `ℱ(V)(k)` corresponds to a complete flag `0 ⊂ W₁ ⊂ … ⊂ W_{n-1} ⊂ k^n` and has a solvable
   stabiliser in `GL_n(k)`.
2. **Closed Orbit Lemma**: any rational `G`-action on a nonempty projective Zariski-closed subset
   `Z ⊆ ℙ(k^m)` has a Zariski-closed orbit (attained at a point maximising stabiliser dimension).
3. **Existence and Conjugacy of Borel Subgroups** (`exists_borelIdeal_and_conjugate_le`,
   `borelIdeals_conjugate`): every connected solvable closed subgroup of `G` is conjugate into
   any Borel subgroup `B`.
4. **Theorem (1) — Conjugacy of Maximal Tori** (`maximalTori_conjugate`,
   `maximalTori_conjugate_closedSubgroupScheme`): any two maximal tori of `G` are `G(k)`-conjugate.
5. **Projective quotient `G/B`**, the unipotence criterion (`isUnipotent_of_trivial_maximalTorus`),
   the **Covering Theorem** (`exists_conj_mem_borel`: `G(k) = ⋃_{g ∈ G(k)} g B(k) g⁻¹`), and
   **Theorem (2)** (`exists_maximalTorus_mem_of_isSemisimple`: every semisimple element of `G(k)`
   lies in a maximal torus of `G`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped MonoidalCategory MonObj TensorProduct Matrix

universe u

namespace AlgebraicGeometry

namespace GroupScheme

section CoveringTheoremAndSemisimpleInTorus

open scoped HomogeneousIdeal

attribute [local instance] instGradedAlgebraMvPolynomialHomogeneous

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### The Covering Theorem, Theorem (2), and Theorem (1) (`ClosedSubgroupScheme`) -/

/-- For any torus `I_T` of a connected linear algebraic group `G = Spec A` and any element
`t₀ ∈ G(k)`, the intersection of `T(k)` with the `G(k)`-conjugacy class of `t₀` is **finite**. -/
lemma finite_torus_inter_conjugacyClass {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsTorus k (Spec[k] (A ⧸ I_T)))
    (t₀ : WithConv (A →ₐ[k] k)) :
    { t : WithConv (A →ₐ[k] k) | KillsIdeal k A I_T t ∧
      ∃ g : WithConv (A →ₐ[k] k), g⁻¹ * t₀ * g = t }.Finite := by
  classical
  -- Faithful finite-dimensional comodule `W` containing a generating set of `A`.
  obtain ⟨Sgen, hSgen⟩ := (inferInstance : Algebra.FiniteType k A).out
  obtain ⟨W, hWfin, hSW⟩ := (regularComodule k A).exists_fg_subcomodule_containing Sgen
  have _ : FiniteDimensional k W.toSubmodule := hWfin
  have hfaith : Function.Injective W.toComodule.toAutHom := by
    intro g₁ g₂ h12
    have h1 : W.toComodule.toAutHom (g₁⁻¹ * g₂) = 1 := by
      rw [map_mul, map_inv, h12, inv_mul_cancel]
    exact eq_of_inv_mul_eq_one (eq_one_of_toAutHom_eq_one_on_generating hSgen W hSW h1)
  obtain ⟨r, ⟨eT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hT
  have hT_comm : ∀ t₁ t₂ : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_T t₁ → KillsIdeal k A I_T t₂ → t₁ * t₂ = t₂ * t₁ := by
    intro t₁ t₂ ht₁ ht₂
    let f₁ : WithConv (DiagHopf k (DiagM r) →ₐ[k] k) :=
      WithConv.toConv ((Ideal.Quotient.liftₐ I_T t₁.ofConv (fun a ha => ht₁ a ha)).comp eT.symm.toAlgEquiv.toAlgHom)
    let f₂ : WithConv (DiagHopf k (DiagM r) →ₐ[k] k) :=
      WithConv.toConv ((Ideal.Quotient.liftₐ I_T t₂.ofConv (fun a ha => ht₂ a ha)).comp eT.symm.toAlgEquiv.toAlgHom)
    have h1eq : kPointsPullHom (k := k) (eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)) f₁ = t₁ := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      change (Ideal.Quotient.liftₐ I_T t₁.ofConv (fun x hx => ht₁ x hx)) (eT.symm (eT (Ideal.Quotient.mk I_T a))) = t₁.ofConv a
      rw [eT.symm_apply_apply]; rfl
    have h2eq : kPointsPullHom (k := k) (eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)) f₂ = t₂ := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      change (Ideal.Quotient.liftₐ I_T t₂.ofConv (fun x hx => ht₂ x hx)) (eT.symm (eT (Ideal.Quotient.mk I_T a))) = t₂.ofConv a
      rw [eT.symm_apply_apply]; rfl
    rw [← h1eq, ← h2eq, ← map_mul, ← map_mul, mul_comm f₁ f₂]
  have hT_ss : ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t → IsSemisimplePoint t := by
    intro t ht
    let f : WithConv (DiagHopf k (DiagM r) →ₐ[k] k) :=
      WithConv.toConv ((Ideal.Quotient.liftₐ I_T t.ofConv (fun a ha => ht a ha)).comp eT.symm.toAlgEquiv.toAlgHom)
    have hfeq : kPointsPullHom (k := k) (eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)) f = t := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      change (Ideal.Quotient.liftₐ I_T t.ofConv (fun x hx => ht x hx)) (eT.symm (eT (Ideal.Quotient.mk I_T a))) = t.ofConv a
      rw [eT.symm_apply_apply]; rfl
    rw [← hfeq]
    exact isSemisimplePoint_kPointsPullHom _ (isSemisimplePoint_diagHopf f)
  -- Simultaneous eigenbasis `b` of `W` for all `t ∈ T(k)`.
  let SEnd : Set (Module.End k W.toSubmodule) :=
    { f | ∃ t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t ∧ f = (W.toComodule.toAutHom t).toLinearMap }
  have hSEnd_ss : ∀ f ∈ SEnd, f.IsSemisimple := by
    rintro _ ⟨t, ht, rfl⟩
    exact (isSemisimplePoint_iff_of_faithful W.toComodule hfaith t).mp (hT_ss t ht)
  have hSEnd_comm : ∀ f₁ ∈ SEnd, ∀ f₂ ∈ SEnd, Commute f₁ f₂ := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    apply LinearMap.ext; intro v
    change W.toComodule.toAutHom t₁ (W.toComodule.toAutHom t₂ v) =
      W.toComodule.toAutHom t₂ (W.toComodule.toAutHom t₁ v)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hT_comm t₁ t₂ ht₁ ht₂]
  obtain ⟨b, hb⟩ := exists_simultaneous_eigenbasis_of_commute SEnd hSEnd_ss hSEnd_comm
  let n := Module.finrank k W.toSubmodule
  -- Characteristic polynomial `P₀` of `W.toComodule.toAutHom t₀`.
  let P₀ : Polynomial k := (W.toComodule.toAutHom t₀).toLinearMap.charpoly
  have hP₀_ne : P₀ ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  let R : Finset k := P₀.roots.toFinset
  let eigFun : WithConv (A →ₐ[k] k) → (Fin n → k) := fun t i =>
    b.repr (W.toComodule.toAutHom t (b i)) i
  let Target : Set (Fin n → k) := { v | ∀ i : Fin n, v i ∈ R }
  have hTarget_fin : Target.Finite := by
    have : Target = Set.pi Set.univ (fun _ : Fin n => (R : Set k)) := by
      ext v; simp [Target]
    rw [this]
    exact Set.Finite.pi fun _ => R.finite_toSet
  have hmaps : Set.MapsTo eigFun
      { t | KillsIdeal k A I_T t ∧ ∃ g : WithConv (A →ₐ[k] k), g⁻¹ * t₀ * g = t } Target := by
    rintro t ⟨ht, g, rfl⟩ i
    obtain ⟨c, hc⟩ := hb _ ⟨g⁻¹ * t₀ * g, ht, rfl⟩ i
    have heig : eigFun (g⁻¹ * t₀ * g) i = c := by
      dsimp only [eigFun]
      change b.repr ((W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap (b i)) i = c
      rw [hc, map_smul, smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same, mul_one]
    rw [heig]
    change c ∈ P₀.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP₀_ne, Polynomial.IsRoot.def]
    -- Show `charpoly (W(g⁻¹ t₀ g)) = charpoly (W(t₀)) = P₀` and `c` is a root of `charpoly (W(g⁻¹ t₀ g))`.
    have hconj_cp : (W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap.charpoly = P₀ := by
      have hconj : (W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap =
          (W.toComodule.toAutHom g).symm.conj (W.toComodule.toAutHom t₀).toLinearMap := by
        apply LinearMap.ext; intro v
        simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_symm]
        have hmul := map_mul W.toComodule.toAutHom (g⁻¹ * t₀) g
        have hmul2 := map_mul W.toComodule.toAutHom g⁻¹ t₀
        have hinv := map_inv W.toComodule.toAutHom g
        rw [hmul, hmul2, hinv]
        rfl
      rw [hconj, LinearEquiv.charpoly_conj]
    rw [← hconj_cp]
    -- `c` is an eigenvalue of `W(g⁻¹ t₀ g)` with nonzero eigenvector `b i`, so `aeval c (charpoly) = 0`.
    have haeval : Polynomial.aeval (W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap
        (W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap.charpoly = 0 :=
      LinearMap.aeval_self_charpoly _
    have hpoly_eig : ∀ (Q : Polynomial k),
        Polynomial.aeval (W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap Q (b i) =
          Polynomial.eval c Q • b i := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
      | monomial m a =>
        have hpow : ∀ m : ℕ, ((W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap ^ m) (b i) = c ^ m • b i := by
          intro m; induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ', mul_apply_eq_comp, ihm, map_smul, hc, smul_smul, pow_succ', mul_comm]
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, LinearMap.smul_apply, hpow m, smul_smul]
    have h0 : Polynomial.eval c (W.toComodule.toAutHom (g⁻¹ * t₀ * g)).toLinearMap.charpoly • b i = 0 := by
      rw [← hpoly_eig, haeval]; rfl
    exact (smul_eq_zero.mp h0).resolve_right (b.ne_zero i)
  have hinjOn : Set.InjOn eigFun
      { t | KillsIdeal k A I_T t ∧ ∃ g : WithConv (A →ₐ[k] k), g⁻¹ * t₀ * g = t } := by
    rintro t₁ ⟨ht₁, _⟩ t₂ ⟨ht₂, _⟩ heq
    apply hfaith
    apply LinearEquiv.toLinearMap_injective
    apply b.ext; intro i
    obtain ⟨c₁, hc₁⟩ := hb _ ⟨t₁, ht₁, rfl⟩ i
    obtain ⟨c₂, hc₂⟩ := hb _ ⟨t₂, ht₂, rfl⟩ i
    have h1 : eigFun t₁ i = c₁ := by
      dsimp only [eigFun]
      change b.repr ((W.toComodule.toAutHom t₁).toLinearMap (b i)) i = c₁
      rw [hc₁, map_smul, smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same, mul_one]
    have h2 : eigFun t₂ i = c₂ := by
      dsimp only [eigFun]
      change b.repr ((W.toComodule.toAutHom t₂).toLinearMap (b i)) i = c₂
      rw [hc₂, map_smul, smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same, mul_one]
    have hc12 : c₁ = c₂ := h1.symm.trans ((congrFun heq i).trans h2)
    change (W.toComodule.toAutHom t₁).toLinearMap (b i) = (W.toComodule.toAutHom t₂).toLinearMap (b i)
    rw [hc₁, hc₂, hc12]
  exact Set.Finite.of_finite_image (hTarget_fin.subset (Set.mapsTo_iff_image_subset.mp hmaps)) hinjOn

omit [IsAlgClosed k] in
private lemma killsIdeal_inv_of_isHopfIdeal {A T : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing T] [Algebra k T] (I : Ideal A) [I.IsHopfIdeal k]
    {g : WithConv (A →ₐ[k] T)} (hg : KillsIdeal k A I g) :
    KillsIdeal k A I g⁻¹ := by
  intro a ha
  change g.ofConv (HopfAlgebra.antipode k a) = 0
  exact hg _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)

/-- For any Hopf ideal `I` of `A` (with `A` finitely generated over `k = k̄`), letting `I₀` be the
pullback of `identityComponentIdeal k (A ⧸ I.radical)` to `A`, there is a finite set `F` of
`k`-points of `H = Spec (A ⧸ I)` such that every `k`-point `x` of `H` lies in `h * H°(k)` for
some `h ∈ F`. -/
lemma exists_finset_cosets_identityComponent {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I : Ideal A) [I.IsHopfIdeal k] :
    let I_rad := I.radical
    letI : I_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I
    let I₀ : Ideal A := (identityComponentIdeal k (A ⧸ I_rad)).comap (Ideal.Quotient.mk I_rad)
    ∃ F : Finset (WithConv (A →ₐ[k] k)),
      (∀ h ∈ F, KillsIdeal k A I h) ∧
      ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A I x →
        ∃ h ∈ F, KillsIdeal k A I₀ (h⁻¹ * x) := by
  classical
  let I_rad := I.radical
  have _ : I_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I
  let R := A ⧸ I_rad
  have _ : Algebra.FiniteType k R :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_rad) Ideal.Quotient.mk_surjective
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have _ : _root_.IsReduced R := by
    rw [isReduced_iff]; intro x ⟨r, hr⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical I ⟨r, hr⟩)
  let I₀ : Ideal A := (identityComponentIdeal k R).comap (Ideal.Quotient.mk I_rad)
  have hkill_rad : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A I x → KillsIdeal k A I_rad x := by
    intro x hx a ⟨r, hr⟩
    exact eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact hx _ hr)
  let liftR : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A I x → WithConv (R →ₐ[k] k) := fun x hx =>
    WithConv.toConv (Ideal.Quotient.liftₐ I_rad x.ofConv fun a ha => hkill_rad x hx a ha)
  have hlift_mul : ∀ (x y : WithConv (A →ₐ[k] k)) (hx : KillsIdeal k A I x) (hy : KillsIdeal k A I y),
      liftR (x * y) (killsIdeal_mul_of_isHopfIdeal I hx hy) = liftR x hx * liftR y hy := by
    intro x y hx hy
    have heq := map_mul (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_rad)) (liftR x hx) (liftR y hy)
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (AlgHom.congr_fun (congrArg WithConv.ofConv heq) a).symm
  have hlift_inv : ∀ (x : WithConv (A →ₐ[k] k)) (hx : KillsIdeal k A I x),
      liftR x⁻¹ (killsIdeal_inv_of_isHopfIdeal I hx) = (liftR x hx)⁻¹ := by
    intro x hx
    have heq := map_inv (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_rad)) (liftR x hx)
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact (AlgHom.congr_fun (congrArg WithConv.ofConv heq) a).symm
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  let Pset : Finset (Ideal R) := hfin.toFinset
  let hasPt : Ideal R → Prop := fun p =>
    ∃ h : WithConv (A →ₐ[k] k), ∃ hh : KillsIdeal k A I h,
      p ≤ RingHom.ker (liftR h hh).ofConv.toRingHom
  let pickPt : ∀ p ∈ Pset.filter hasPt, WithConv (A →ₐ[k] k) := fun p hp =>
    (Finset.mem_filter.mp hp).2.choose
  let F : Finset (WithConv (A →ₐ[k] k)) := (Pset.filter hasPt).attach.image fun p => pickPt p.1 p.2
  refine ⟨F, ?_, ?_⟩
  · intro h hh
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hh
    exact (Finset.mem_filter.mp hp).2.choose_spec.choose
  · intro x hx
    let xR := liftR x hx
    have hsurj_xR : Function.Surjective xR.ofConv.toRingHom :=
      fun c => ⟨algebraMap k R c, xR.ofConv.commutes c⟩
    have hker_prime : (RingHom.ker xR.ofConv.toRingHom).IsPrime := by
      rw [← Ideal.Quotient.isDomain_iff_prime]
      exact Function.Injective.isDomain
        (RingHom.quotientKerEquivOfSurjective hsurj_xR).toRingHom
        (RingHom.quotientKerEquivOfSurjective hsurj_xR).injective
    obtain ⟨p, hp_min, hp_le_x⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := RingHom.ker xR.ofConv.toRingHom) bot_le
    have hp_mem : p ∈ Pset.filter hasPt :=
      Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hp_min, ⟨x, hx, hp_le_x⟩⟩
    let h := pickPt p hp_mem
    have hh_spec := (Finset.mem_filter.mp hp_mem).2.choose_spec
    have hh_kill : KillsIdeal k A I h := hh_spec.choose
    have hp_le_h : p ≤ RingHom.ker (liftR h hh_kill).ofConv.toRingHom := hh_spec.choose_spec
    refine ⟨h, Finset.mem_image.mpr ⟨⟨p, hp_mem⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    -- Translate `p` by `leftTransAlgEquiv (liftR h hh_kill)⁻¹`.
    let hR := liftR h hh_kill
    let p' : Ideal R := Ideal.comap (leftTransAlgEquiv hR⁻¹).toRingHom p
    have hp'_min : p' ∈ minimalPrimes R :=
      (comap_mem_minimalPrimes_iff (leftTransAlgEquiv hR⁻¹).toRingEquiv p).mpr hp_min
    have hp'_counit : p' ≤ RingHom.ker (Bialgebra.counitAlgHom k R).toRingHom := by
      intro r hr
      have h1 : hR.ofConv (leftTransAlgHom hR⁻¹ r) = 0 := hp_le_h hr
      have h2 := AlgHom.congr_fun (comp_leftTransAlgHom hR hR⁻¹) r
      rw [inv_mul_cancel] at h2
      exact h2.symm.trans h1
    have hp'_eq : p' = identityComponentIdeal k R :=
      eq_identityComponentIdeal_of_mem_minimalPrimes k R hp'_min hp'_counit
    intro a ha
    have hmem_p' : Ideal.Quotient.mk I_rad a ∈ p' := hp'_eq ▸ ha
    have h1 : xR.ofConv (leftTransAlgHom hR⁻¹ (Ideal.Quotient.mk I_rad a)) = 0 := hp_le_x hmem_p'
    have h2 := AlgHom.congr_fun (comp_leftTransAlgHom xR hR⁻¹) (Ideal.Quotient.mk I_rad a)
    have h3 : (hR⁻¹ * xR).ofConv (Ideal.Quotient.mk I_rad a) = 0 := h2.symm.trans h1
    have hprod : liftR (h⁻¹ * x) (killsIdeal_mul_of_isHopfIdeal I (killsIdeal_inv_of_isHopfIdeal I hh_kill) hx) =
        hR⁻¹ * xR := by
      rw [hlift_mul h⁻¹ x (killsIdeal_inv_of_isHopfIdeal I hh_kill) hx, hlift_inv h hh_kill]
    have h4 := AlgHom.congr_fun (congrArg WithConv.ofConv hprod) (Ideal.Quotient.mk I_rad a)
    exact h4.trans h3

/-- For a diagonalisable subgroup `I_T` with equivalence `eT : (A ⧸ I_T) ≃ₐc[k] DiagHopf k M`,
let `φT := eT ∘ mk I_T` and let `S_wt` be a finite set of `T`-weights outside which all weight
projections `pdDiagWeightProj φT m` vanish on `PointDerivation k A`. If `t ∈ T(k)` satisfies
`χ_t(m) ≠ 1` for every nonzero `m ∈ S_wt` and `C_G(T)` is connected (`IsDomain (A ⧸ I_C)`), then
the identity component of `C_G(t)` equals `C_G(T)`. -/
lemma centraliserSet_identityComponent_eq_of_regular_torus {A M : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] [AddCommGroup M]
    (I_T : Ideal A) [I_T.IsHopfIdeal k]
    (eT : (A ⧸ I_T) ≃ₐc[k] DiagHopf k M)
    [IsDomain (A ⧸ centraliserIdeal k A I_T)]
    (S_wt : Finset M)
    (hS_wt : ∀ (D : PointDerivation k A) (m : M), m ∉ S_wt →
      pdDiagWeightProj (eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)) m D = 0)
    (t : WithConv (A →ₐ[k] k)) (ht : KillsIdeal k A I_T t)
    (ht_reg : ∀ m ∈ S_wt, m ≠ 0 →
      (Ideal.Quotient.liftₐ I_T t.ofConv (fun a ha => ht a ha))
        (eT.symm (AddMonoidAlgebra.single m (1 : k))) ≠ 1) :
    let I_Ct := centraliserSetIdeal k A {t}
    let I_Ct_rad := I_Ct.radical
    letI : I_Ct_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct
    (identityComponentIdeal k (A ⧸ I_Ct_rad)).comap (Ideal.Quotient.mk I_Ct_rad) =
      centraliserIdeal k A I_T := by
  classical
  let φT : A →ₐc[k] AddMonoidAlgebra k M := eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)
  let I_C : Ideal A := centraliserIdeal k A I_T
  let I_Ct : Ideal A := centraliserSetIdeal k A {t}
  let I_Ct_rad : Ideal A := I_Ct.radical
  have _ : I_Ct_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct
  have _ : _root_.IsReduced (A ⧸ I_Ct_rad) := by
    rw [isReduced_iff]; intro x ⟨r, hr⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical I_Ct ⟨r, hr⟩)
  have _ : Algebra.FiniteType k (A ⧸ I_Ct_rad) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Ct_rad) Ideal.Quotient.mk_surjective
  have ⟨hIC0_hopf, hIC0_dom, hrad_le_C0, _, hC0_le_of_prime⟩ :=
    identityComponentPull_properties (k := k) I_Ct_rad
  let I_C0 : Ideal A := (identityComponentIdeal k (A ⧸ I_Ct_rad)).comap (Ideal.Quotient.mk I_Ct_rad)
  have _ : Algebra.FiniteType k (A ⧸ I_C0) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C0) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (A ⧸ I_C) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C) Ideal.Quotient.mk_surjective
  -- Step 1: `I_C0 ≤ I_C` (since `C_G(T) ⊆ C_G(t)` and `C_G(T)` is connected).
  have hCt_le_C : I_Ct ≤ I_C := by
    intro a ha
    have hnil : IsNilpotent (Ideal.Quotient.mk I_C a) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => ?_
      let g : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp (Ideal.Quotient.mkₐ k I_C))
      have hg_C : KillsIdeal k A I_C g := fun x hx => by
        change ψ (Ideal.Quotient.mk I_C x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      have hg_Ct : KillsIdeal k A I_Ct g := by
        rw [killsIdeal_centraliserSetIdeal_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        have h1 := (killsIdeal_centraliserIdeal_iff k A I_T g).mp hg_C k (AlgHom.id k k) t ht
        simpa using h1
      exact hg_Ct a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
  have hIC0_le_IC : I_C0 ≤ I_C := by
    refine hC0_le_of_prime I_C ?_ ((Ideal.Quotient.isDomain_iff_prime I_C).mp inferInstance)
      (fun a ha => Submodule.IsCoideal.counit_eq_zero (I := I_C.restrictScalars k) ha)
    exact ((Ideal.Quotient.isDomain_iff_prime I_C).mp inferInstance).radical_le_iff.mpr hCt_le_C
  -- Step 2: `pointDerivationKill I_C0 ≤ pointDerivationKill I_C`.
  let tM : WithConv (AddMonoidAlgebra k M →ₐ[k] k) :=
    WithConv.toConv ((Ideal.Quotient.liftₐ I_T t.ofConv (fun a ha => ht a ha)).comp eT.symm.toAlgEquiv.toAlgHom)
  have htM_pull : kPointsPullHom (k := k) φT tM = t := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change (Ideal.Quotient.liftₐ I_T t.ofConv (fun a ha => ht a ha)) (eT.symm (eT (Ideal.Quotient.mk I_T a))) = t.ofConv a
    rw [eT.symm_apply_apply]; rfl
  let χ : M → k := fun m => tM.ofConv (AddMonoidAlgebra.single m 1)
  have hχ_mul : ∀ m₁ m₂ : M, χ (m₁ + m₂) = χ m₁ * χ m₂ := fun m₁ m₂ => by
    dsimp only [χ]
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  have hχ_zero : χ 0 = 1 := by
    dsimp only [χ]; exact map_one tM.ofConv
  let χHom : Multiplicative M →* DualNumber k :=
    { toFun := fun m => algebraMap k (DualNumber k) (χ (Multiplicative.toAdd m))
      map_one' := by simp [hχ_zero]
      map_mul' := fun x y => by simp [hχ_mul, map_mul] }
  let evχ : AddMonoidAlgebra (DualNumber k) M →ₐ[k] DualNumber k :=
    AddMonoidAlgebra.liftNCAlgHom (AlgHom.id k (DualNumber k)) χHom (fun _ _ => Commute.all _ _)
  have hevχ_single : ∀ (m : M) (c : DualNumber k),
      evχ (AddMonoidAlgebra.single m c) = algebraMap k (DualNumber k) (χ m) * c := fun m c => by
    change AddMonoidAlgebra.liftNC (AlgHom.id k (DualNumber k)).toLinearMap.toAddMonoidHom χHom
      (AddMonoidAlgebra.single m c) = _
    rw [AddMonoidAlgebra.liftNC_single]
    simp [χHom, mul_comm]
  have hkill_le : pointDerivationKill (k := k) I_C0 ≤ pointDerivationKill (k := k) I_C := by
    intro D hD
    have hvanish : ∀ m : M, m ≠ 0 → pdDiagWeightProj φT m D = 0 := by
      intro m hm0
      by_cases hmS : m ∈ S_wt
      · let gD : WithConv (A →ₐ[k] DualNumber k) := WithConv.toConv D.toDualAlgHom
        have hgD_kill : KillsIdeal k A I_Ct gD := fun a ha => by
          apply TrivSqZeroExt.ext
          · rw [D.toDualAlgHom_fst]
            exact Submodule.IsCoideal.counit_eq_zero (I := I_Ct.restrictScalars k) ha
          · rw [D.toDualAlgHom_snd]
            exact hD a (hrad_le_C0 (Ideal.le_radical ha))
        have hcomm_D := (killsIdeal_centraliserSetIdeal_iff k A {t} gD).mp hgD_kill t rfl
        let tD : WithConv (A →ₐ[k] DualNumber k) := convPost k A (Algebra.ofId k (DualNumber k)) t
        have htD_eq : WithConv.toConv ((Algebra.ofId k (DualNumber k)).comp t.ofConv) = tD := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rw [convPost_ofConv_apply]; rfl
        rw [htD_eq] at hcomm_D
        have hconj_eq : tD * gD * tD⁻¹ = gD :=
          (fun {G : Type u} [Group G] (a b : G) (h : a * b * a⁻¹ = b) =>
            show b * a * b⁻¹ = a by rw [← eq_mul_of_mul_inv_eq h, mul_inv_cancel_right])
            gD tD hcomm_D
        -- Identify `convPost k A evχ (diagOrbitHom (DualNumber k) φT gD) = tD * gD * tD⁻¹`.
        have hev_orb : convPost k A evχ (diagOrbitHom (DualNumber k) φT gD) = tD * gD * tD⁻¹ := by
          dsimp only [diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [map_mul, map_mul, map_inv]
          have h1 : convPost k A evχ (diagCharT (DualNumber k) φT) = tD := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
            rw [convPost_ofConv_apply, convPost_ofConv_apply, ← htM_pull]
            change evχ (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k (DualNumber k)) (φT a)) =
              algebraMap k (DualNumber k) (tM.ofConv (φT a))
            generalize φT a = f
            induction f using AddMonoidAlgebra.induction_linear with
            | zero => simp
            | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
            | single n r =>
              rw [AddMonoidAlgebra.mapAlgHom_single, hevχ_single]
              have hsr : AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : k) := by
                rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
              rw [hsr, map_smul, smul_eq_mul, map_mul]
              simp only [Algebra.ofId_apply, mul_comm, χ]
          rw [h1]
          refine congrArg (fun u => tD * u * tD⁻¹) ?_
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
          rw [convPost_ofConv_apply, convPost_ofConv_apply]
          change evχ (AddMonoidAlgebra.single (0 : M) (gD.ofConv a)) = gD.ofConv a
          rw [hevχ_single, hχ_zero, map_one, one_mul]
        ext a
        have horb_single : (diagOrbitHom (DualNumber k) φT gD).ofConv (diagConjCoeff φT m a) =
            AddMonoidAlgebra.single m (gD.ofConv (diagConjCoeff φT m a)) := by
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro n
          change ((diagOrbitHom (DualNumber k) φT gD).ofConv (diagConjCoeff φT m a)).coeff n =
            (AddMonoidAlgebra.single m (gD.ofConv (diagConjCoeff φT m a))).coeff n
          rw [diagOrbitHom_coeff, diagConjCoeff_comp, AddMonoidAlgebra.coeff_single]
          split_ifs with hmn
          · subst hmn; exact (Finsupp.single_eq_same).symm
          · rw [map_zero]; simp [Ne.symm hmn]
        have hval := congrArg (fun f : A →ₐ[k] DualNumber k =>
            TrivSqZeroExt.snd (f (diagConjCoeff φT m a)))
          (congrArg WithConv.ofConv (hev_orb.trans hconj_eq))
        rw [convPost_ofConv_apply, horb_single, hevχ_single] at hval
        change TrivSqZeroExt.snd (TrivSqZeroExt.inl (χ m) * gD.ofConv (diagConjCoeff φT m a)) =
          TrivSqZeroExt.snd (gD.ofConv (diagConjCoeff φT m a)) at hval
        simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
          smul_eq_mul, smul_zero, add_zero, gD, PointDerivation.toDualAlgHom_snd] at hval
        have hsub : (χ m - 1) * pdDiagWeightProj φT m D a = 0 := by
          rw [pdDiagWeightProj_apply]; linear_combination hval
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (ht_reg m hmS hm0))
      · exact hS_wt D m hmS
    have hD_eq : D = pdDiagWeightProj φT 0 D := by
      have hsum := pdDiagWeightProj_sum φT hS_wt D
      conv_lhs => rw [← hsum]
      by_cases h0 : (0 : M) ∈ S_wt
      · rw [Finset.sum_eq_single 0]
        · intro m _ hm0; exact hvanish m hm0
        · intro h; exact absurd h0 h
      · have h0' : pdDiagWeightProj φT 0 D = 0 := hS_wt D 0 h0
        rw [h0']
        exact Finset.sum_eq_zero fun m hm => hvanish m (fun h => h0 (h ▸ hm))
    rw [hD_eq]
    have hmem := pdDiagWeightProj_zero_mem_kill φT D
    have hI_eq : I_C = diagCentraliserIdeal k A φT := centraliserIdeal_eq_diagCentraliserIdeal I_T eT
    rwa [hI_eq]
  -- Step 3: Compare dimensions via `algDim_eq_finrank_pointDerivation` and conclude `I_C0 = I_C`.
  have hdimC0 := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I_C0)
  have hfinC : Module.Finite k (PointDerivation k (A ⧸ I_C)) := inferInstance
  have hdimC := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I_C)
  let eC0 := pointDerivationQuotEquiv (k := k) I_C0
  let eC := pointDerivationQuotEquiv (k := k) I_C
  have _ : Module.Finite k (pointDerivationKill (k := k) I_C) := Module.Finite.equiv eC
  have hdim_le : algDim (A ⧸ I_C0) ≤ algDim (A ⧸ I_C) := by
    rw [← hdimC0, ← hdimC, eC0.finrank_eq, eC.finrank_eq]
    exact Submodule.finrank_mono hkill_le
  by_contra hne
  have hlt : algDim (A ⧸ I_C) < algDim (A ⧸ I_C0) := by
    let Jbar : Ideal (A ⧸ I_C0) := Ideal.map (Ideal.Quotient.mk I_C0) I_C
    have hJbar_ne_bot : Jbar ≠ ⊥ := by
      intro hbot; apply hne; apply le_antisymm hIC0_le_IC
      intro a ha
      have h0 : Ideal.Quotient.mk I_C0 a = 0 := by
        have hm : Ideal.Quotient.mk I_C0 a ∈ Jbar := Ideal.mem_map_of_mem _ ha
        rw [hbot] at hm; exact Ideal.mem_bot.mp hm
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hJbar_ne_top : Jbar ≠ ⊤ := by
      intro htop
      have h1 : (1 : A ⧸ I_C0) ∈ Jbar := htop ▸ Submodule.mem_top
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
      obtain ⟨a, ha, ha1⟩ := h1
      have hsub : a - 1 ∈ I_C0 := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, ha1, sub_self])
      have h1C : (1 : A) ∈ I_C := by
        have := Ideal.sub_mem I_C ha (hIC0_le_IC hsub)
        simpa using this
      exact (Ideal.Quotient.nontrivial_iff.mp inferInstance) (Ideal.eq_top_of_isUnit_mem I_C h1C isUnit_one)
    have hdim_lt := algDim_quotient_lt_of_ne_bot (k := k) (A := A ⧸ I_C0) hJbar_ne_bot hJbar_ne_top
    have heq_alg : ((A ⧸ I_C0) ⧸ Jbar) ≃+* (A ⧸ I_C) :=
      DoubleQuot.quotQuotEquivQuotOfLE hIC0_le_IC
    rwa [algDim_eq_of_ringEquiv heq_alg] at hdim_lt
  omega

omit [IsAlgClosed k] in
/-- If a proper ideal `J` of a finitely generated `k`-algebra `A` contains a finite intersection
`⨅ w ∈ W, I w`, and every `A ⧸ I w` has dimension `≤ d`, then `algDim (A ⧸ J) ≤ d`. -/
private lemma algDim_quotient_le_of_finset_inf_le {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {α : Type*} (W : Finset α) (I : α → Ideal A) {J : Ideal A}
    (hJ_top : J ≠ ⊤) (hle : (⨅ w ∈ W, I w) ≤ J) (d : ℕ)
    (hdim : ∀ w ∈ W, algDim (A ⧸ I w) ≤ d) :
    algDim (A ⧸ J) ≤ d := by
  classical
  have _ : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_top
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hkrull : ringKrullDim (A ⧸ J) ≤ (d : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, Order.krullDim]
    refine iSup_le fun s => ?_
    have hp0 : (⨅ w ∈ W, I w) ≤ (s 0).1.asIdeal := hle.trans (s 0).2
    have hex : ∃ w ∈ W, I w ≤ (s 0).1.asIdeal := by
      have hprod : (∏ w ∈ W, I w) ≤ (s 0).1.asIdeal :=
        (Ideal.prod_le_inf).trans (by
          rw [Finset.inf_eq_iInf]; exact hp0)
      exact (s 0).1.isPrime.prod_le.mp hprod
    obtain ⟨w, hwW, hw_le⟩ := hex
    have hIw_top : I w ≠ ⊤ := fun htop => (s 0).1.isPrime.ne_top (top_le_iff.mp (htop ▸ hw_le))
    have _ : Nontrivial (A ⧸ I w) := Ideal.Quotient.nontrivial_iff.mpr hIw_top
    have _ : Algebra.FiniteType k (A ⧸ I w) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k (I w)) Ideal.Quotient.mk_surjective
    let s' : LTSeries (PrimeSpectrum.zeroLocus (I w : Set A)) :=
      { length := s.length
        toFun := fun j => ⟨(s j).1, hw_le.trans (s.monotone (Fin.zero_le j))⟩
        step := fun j => s.step j }
    have h1 : (s.length : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ I w) := by
      rw [ringKrullDim_quotient, Order.krullDim]
      exact le_iSup (fun p : LTSeries (PrimeSpectrum.zeroLocus (I w : Set A)) => (p.length : WithBot ℕ∞)) s'
    rw [ringKrullDim_eq_algDim (k := k) (A := A ⧸ I w)] at h1
    exact h1.trans (by exact_mod_cast hdim w hwW)
  rw [ringKrullDim_eq_algDim (k := k) (A := A ⧸ J)] at hkrull
  exact_mod_cast hkrull

/-- Helper for `exists_conj_mem_borel`: if `t₀, t' ∈ T(k)` satisfy `z'⁻¹ * t₀ * z' = t'` and
`C_G(t₀)° = C_G(T)` (with `C_G(T)` connected), then conjugating any `v ∈ C_G(t₀)°(k)` by `z'⁻¹`
lands in `C_G(T)(k)`. -/
private lemma conj_centraliserSet_identityComponent_mem_centraliser {A : Type u} [CommRing A]
    [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ centraliserIdeal k A I_T)]
    (t₀ t' z' v : WithConv (A →ₐ[k] k)) (ht'_T : KillsIdeal k A I_T t')
    (hz' : z'⁻¹ * t₀ * z' = t')
    (ht₀_cent :
      let I_Ct₀ := centraliserSetIdeal k A {t₀}
      let I_Ct₀_rad := I_Ct₀.radical
      letI : I_Ct₀_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct₀
      (identityComponentIdeal k (A ⧸ I_Ct₀_rad)).comap (Ideal.Quotient.mk I_Ct₀_rad) =
        centraliserIdeal k A I_T)
    (hv :
      let I_Ct₀ := centraliserSetIdeal k A {t₀}
      let I_Ct₀_rad := I_Ct₀.radical
      letI : I_Ct₀_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct₀
      KillsIdeal k A
        ((identityComponentIdeal k (A ⧸ I_Ct₀_rad)).comap (Ideal.Quotient.mk I_Ct₀_rad)) v) :
    KillsIdeal k A (centraliserIdeal k A I_T) (z'⁻¹ * v * z') := by
  classical
  let I_C : Ideal A := centraliserIdeal k A I_T
  let I_Ct₀ := centraliserSetIdeal k A {t₀}
  let I_Ct₀_rad := I_Ct₀.radical
  have _ : I_Ct₀_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct₀
  have _ : _root_.IsReduced (A ⧸ I_Ct₀_rad) := by
    rw [isReduced_iff]; intro q ⟨m, hm⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical I_Ct₀ ⟨m, hm⟩)
  have _ : Algebra.FiniteType k (A ⧸ I_Ct₀_rad) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Ct₀_rad) Ideal.Quotient.mk_surjective
  let I_Ct' := centraliserSetIdeal k A {t'}
  let I_Ct'_rad := I_Ct'.radical
  have _ : I_Ct'_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct'
  have _ : _root_.IsReduced (A ⧸ I_Ct'_rad) := by
    rw [isReduced_iff]; intro q ⟨m, hm⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical I_Ct' ⟨m, hm⟩)
  have _ : Algebra.FiniteType k (A ⧸ I_Ct'_rad) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Ct'_rad) Ideal.Quotient.mk_surjective
  have ⟨_, hICt'0_dom, _, _, hCt'0_le_of_prime⟩ :=
    identityComponentPull_properties (k := k) I_Ct'_rad
  let I_Ct₀_0 : Ideal A := (identityComponentIdeal k (A ⧸ I_Ct₀_rad)).comap (Ideal.Quotient.mk I_Ct₀_rad)
  let I_Ct'0 : Ideal A := (identityComponentIdeal k (A ⧸ I_Ct'_rad)).comap (Ideal.Quotient.mk I_Ct'_rad)
  have hconj_rad : Ideal.comap (conjAlgEquiv z'⁻¹).toRingHom I_Ct₀_rad = I_Ct'_rad := by
    have hiff : ∀ y : WithConv (A →ₐ[k] k),
        KillsIdeal k A I_Ct' y ↔ KillsIdeal k A I_Ct₀ (z' * y * z'⁻¹) := fun y => by
      rw [killsIdeal_centraliserSetIdeal_iff, killsIdeal_centraliserSetIdeal_iff]
      constructor
      · intro h w hw; rw [Set.mem_singleton_iff.mp hw]
        have ht'y : y * t' * y⁻¹ = t' := by simpa using h t' rfl
        rw [← hz'] at ht'y
        calc (z' * y * z'⁻¹) * WithConv.toConv ((Algebra.ofId k k).comp t₀.ofConv) * (z' * y * z'⁻¹)⁻¹
            = (z' * y * z'⁻¹) * t₀ * (z' * y * z'⁻¹)⁻¹ := by
                have hid : WithConv.toConv ((Algebra.ofId k k).comp t₀.ofConv) = t₀ := by
                  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
                rw [hid]
          _ = z' * (y * (z'⁻¹ * t₀ * z') * y⁻¹) * z'⁻¹ := by group
          _ = z' * (z'⁻¹ * t₀ * z') * z'⁻¹ := by rw [ht'y]
          _ = t₀ := by group
          _ = WithConv.toConv ((Algebra.ofId k k).comp t₀.ofConv) := by
                apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
      · intro h w hw; rw [Set.mem_singleton_iff.mp hw]
        have ht₀y : (z' * y * z'⁻¹) * t₀ * (z' * y * z'⁻¹)⁻¹ = t₀ := by
          have h1 := h t₀ rfl
          have hid : WithConv.toConv ((Algebra.ofId k k).comp t₀.ofConv) = t₀ := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
          simpa [hid] using h1
        have hid' : WithConv.toConv ((Algebra.ofId k k).comp t'.ofConv) = t' := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
        rw [hid', ← hz']
        calc y * (z'⁻¹ * t₀ * z') * y⁻¹
            = z'⁻¹ * ((z' * y * z'⁻¹) * t₀ * (z' * y * z'⁻¹)⁻¹) * z' := by group
          _ = z'⁻¹ * t₀ * z' := by rw [ht₀y]
    have hrad_iff : ∀ (I : Ideal A) (a : A), a ∈ I.radical ↔
        ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g → g.ofConv a = 0 := fun I a => by
      constructor
      · rintro ⟨m, hm⟩ g hg
        exact eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact hg _ hm)
      · intro hall
        have _ : Algebra.FiniteType k (A ⧸ I) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
        have hnil : IsNilpotent (Ideal.Quotient.mk I a) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
          let g : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k I))
          exact hall g fun w hw => by
            change φ (Ideal.Quotient.mk I w) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hw, map_zero]
        obtain ⟨m, hm⟩ := hnil
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
        exact ⟨m, hm⟩
    ext a
    change conjAlgEquiv z'⁻¹ a ∈ I_Ct₀_rad ↔ a ∈ I_Ct'_rad
    rw [hrad_iff I_Ct₀, hrad_iff I_Ct']
    constructor
    · intro hall y hy
      have h1 := AlgHom.congr_fun (comp_conjAlgEquiv (z' * y * z'⁻¹) z'⁻¹) a
      change (z' * y * z'⁻¹).ofConv (conjAlgEquiv z'⁻¹ a) = (z'⁻¹ * (z' * y * z'⁻¹) * z'⁻¹⁻¹).ofConv a at h1
      rw [show z'⁻¹ * (z' * y * z'⁻¹) * z'⁻¹⁻¹ = y by group] at h1
      exact h1.symm.trans (hall (z' * y * z'⁻¹) ((hiff y).mp hy))
    · intro hall w hw
      have h1 := AlgHom.congr_fun (comp_conjAlgEquiv w z'⁻¹) a
      change w.ofConv (conjAlgEquiv z'⁻¹ a) = (z'⁻¹ * w * z'⁻¹⁻¹).ofConv a at h1
      rw [inv_inv] at h1
      have hy : KillsIdeal k A I_Ct' (z'⁻¹ * w * z') :=
        (hiff (z'⁻¹ * w * z')).mpr (by simpa [mul_assoc] using hw)
      exact h1.trans (hall (z'⁻¹ * w * z') hy)
  let e_rad : (A ⧸ I_Ct'_rad) ≃+* (A ⧸ I_Ct₀_rad) :=
    Ideal.quotientEquiv I_Ct'_rad I_Ct₀_rad (conjAlgEquiv z'⁻¹).toRingEquiv
      (by rw [← hconj_rad]; exact (Ideal.map_comap_of_surjective _ (conjAlgEquiv z'⁻¹).surjective I_Ct₀_rad).symm)
  have hconj_0 : Ideal.comap (conjAlgEquiv z'⁻¹).toRingHom I_Ct₀_0 = I_Ct'0 := by
    let p' : Ideal (A ⧸ I_Ct'_rad) := Ideal.comap e_rad.toRingHom (identityComponentIdeal k (A ⧸ I_Ct₀_rad))
    have hp'_min : p' ∈ minimalPrimes (A ⧸ I_Ct'_rad) := by
      have h0_min := identityComponentIdeal_mem_minimalPrimes k (A ⧸ I_Ct₀_rad)
      have _ : (identityComponentIdeal k (A ⧸ I_Ct₀_rad)).IsPrime := h0_min.1.1
      refine ⟨⟨Ideal.comap_isPrime _ e_rad.toRingHom, bot_le⟩, fun r hr hrle => ?_⟩
      have _ : r.IsPrime := hr.1
      let r' : Ideal (A ⧸ I_Ct₀_rad) := Ideal.comap e_rad.symm.toRingHom r
      have hr'_le : r' ≤ identityComponentIdeal k (A ⧸ I_Ct₀_rad) := fun x hx => by
        have h1 : e_rad (e_rad.symm x) ∈ identityComponentIdeal k (A ⧸ I_Ct₀_rad) := hrle hx
        rwa [e_rad.apply_symm_apply] at h1
      have h0_le : identityComponentIdeal k (A ⧸ I_Ct₀_rad) ≤ r' :=
        h0_min.2 ⟨Ideal.comap_isPrime r e_rad.symm.toRingHom, bot_le⟩ hr'_le
      intro x hx
      have h1 : e_rad.symm (e_rad x) ∈ r := h0_le hx
      rwa [e_rad.symm_apply_apply] at h1
    have hp'_counit : p' ≤ RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ I_Ct'_rad)).toRingHom := by
      intro q hq
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have h1 : Coalgebra.counit (R := k) (e_rad (Ideal.Quotient.mk I_Ct'_rad a)) = 0 :=
        Submodule.IsCoideal.counit_eq_zero
          (I := (identityComponentIdeal k (A ⧸ I_Ct₀_rad)).restrictScalars k) hq
      change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Ct₀_rad (conjAlgEquiv z'⁻¹ a)) = 0 at h1
      rw [Bialgebra.Quotient.counit_mk] at h1
      have hc := LinearMap.congr_fun (conjBialgEquiv z'⁻¹).toBialgHom.counit_comp a
      change Coalgebra.counit (R := k) (conjAlgEquiv z'⁻¹ a) = Coalgebra.counit (R := k) a at hc
      change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_Ct'_rad a) = 0
      rw [Bialgebra.Quotient.counit_mk, ← hc, h1]
    have hp'_eq : p' = identityComponentIdeal k (A ⧸ I_Ct'_rad) :=
      eq_identityComponentIdeal_of_mem_minimalPrimes k (A ⧸ I_Ct'_rad) hp'_min hp'_counit
    ext a
    change Ideal.Quotient.mk I_Ct₀_rad (conjAlgEquiv z'⁻¹ a) ∈ identityComponentIdeal k (A ⧸ I_Ct₀_rad) ↔
      Ideal.Quotient.mk I_Ct'_rad a ∈ identityComponentIdeal k (A ⧸ I_Ct'_rad)
    rw [← hp'_eq]; rfl
  have hICt'0_le_IC : I_Ct'0 ≤ I_C := by
    have hCt'_le_C : I_Ct' ≤ I_C := by
      intro a ha
      have _ : Algebra.FiniteType k (A ⧸ I_C) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C) Ideal.Quotient.mk_surjective
      have hnil : IsNilpotent (Ideal.Quotient.mk I_C a) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => ?_
        let w : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp (Ideal.Quotient.mkₐ k I_C))
        have hw_C : KillsIdeal k A I_C w := fun u hu => by
          change ψ (Ideal.Quotient.mk I_C u) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hu, map_zero]
        have hw_Ct' : KillsIdeal k A I_Ct' w := by
          rw [killsIdeal_centraliserSetIdeal_iff]
          intro y hy; rw [Set.mem_singleton_iff.mp hy]
          have hid' : WithConv.toConv ((Algebra.ofId k k).comp t'.ofConv) = t' := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro u; rfl
          rw [hid']
          simpa using (killsIdeal_centraliserIdeal_iff k A I_T w).mp hw_C k (AlgHom.id k k) t' ht'_T
        exact hw_Ct' a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
    exact hCt'0_le_of_prime I_C
      (((Ideal.Quotient.isDomain_iff_prime I_C).mp inferInstance).radical_le_iff.mpr hCt'_le_C)
      ((Ideal.Quotient.isDomain_iff_prime I_C).mp inferInstance)
      (fun a ha => Submodule.IsCoideal.counit_eq_zero (I := I_C.restrictScalars k) ha)
  have hICt'0_eq_IC : I_Ct'0 = I_C := by
    have hdim_eq : algDim (A ⧸ I_Ct'0) = algDim (A ⧸ I_C) := by
      have heq_ring : (A ⧸ I_Ct'0) ≃+* (A ⧸ I_Ct₀_0) :=
        Ideal.quotientEquiv I_Ct'0 I_Ct₀_0 (conjAlgEquiv z'⁻¹).toRingEquiv
          (by rw [← hconj_0]; exact (Ideal.map_comap_of_surjective _ (conjAlgEquiv z'⁻¹).surjective I_Ct₀_0).symm)
      rw [algDim_eq_of_ringEquiv heq_ring, show I_Ct₀_0 = I_C from ht₀_cent]
    by_contra hne
    have _ : Algebra.FiniteType k (A ⧸ I_Ct'0) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Ct'0) Ideal.Quotient.mk_surjective
    let Jbar : Ideal (A ⧸ I_Ct'0) := Ideal.map (Ideal.Quotient.mk I_Ct'0) I_C
    have hJb_ne_bot : Jbar ≠ ⊥ := by
      intro hbot; apply hne; apply le_antisymm hICt'0_le_IC
      intro a ha
      have hm : Ideal.Quotient.mk I_Ct'0 a ∈ Jbar := Ideal.mem_map_of_mem _ ha
      rw [hbot] at hm; exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hm)
    have hJb_ne_top : Jbar ≠ ⊤ := by
      intro htop
      have h1 : (1 : A ⧸ I_Ct'0) ∈ Jbar := htop ▸ Submodule.mem_top
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
      obtain ⟨a, ha, ha1⟩ := h1
      have hsub : a - 1 ∈ I_Ct'0 := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, ha1, sub_self])
      exact (Ideal.Quotient.nontrivial_iff.mp inferInstance)
        (Ideal.eq_top_of_isUnit_mem I_C (by simpa using Ideal.sub_mem I_C ha (hICt'0_le_IC hsub)) isUnit_one)
    have hlt := algDim_quotient_lt_of_ne_bot (k := k) (A := A ⧸ I_Ct'0) hJb_ne_bot hJb_ne_top
    rw [algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hICt'0_le_IC)] at hlt
    omega
  change KillsIdeal k A I_C (z'⁻¹ * v * z')
  rw [← hICt'0_eq_IC, ← hconj_0]
  intro a ha
  have h1 := AlgHom.congr_fun (comp_conjAlgEquiv v z'⁻¹) a
  change v.ofConv (conjAlgEquiv z'⁻¹ a) = (z'⁻¹ * v * z'⁻¹⁻¹).ofConv a at h1
  rw [inv_inv] at h1
  exact h1.symm.trans (hv (conjAlgEquiv z'⁻¹ a) ha)

/-- **A maximal torus of `G` contained in `H` is a maximal torus of `H`**, for closed subgroups `T ≤ H` of `G` given by
the ideals `I_B₀ ≤ I`. -/
lemma exists_isTorus_map_mk_of_maximal {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (I_B₀ : Ideal A) [I_B₀.IsHopfIdeal k] (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hle : I_B₀ ≤ I) (hTI : IsMaxTorusIdeal k A I) :
    ∃ (_ : (Ideal.map (Ideal.Quotient.mk I_B₀) I).IsHopfIdeal k)
      (_ : IsDomain ((A ⧸ I_B₀) ⧸ Ideal.map (Ideal.Quotient.mk I_B₀) I)),
      IsTorus k (Spec[k] ((A ⧸ I_B₀) ⧸ Ideal.map (Ideal.Quotient.mk I_B₀) I)) ∧
      (∀ (K : Ideal (A ⧸ I_B₀)) [K.IsHopfIdeal k] [IsDomain ((A ⧸ I_B₀) ⧸ K)],
        IsTorus k (Spec[k] ((A ⧸ I_B₀) ⧸ K)) → K ≤ Ideal.map (Ideal.Quotient.mk I_B₀) I →
          K = Ideal.map (Ideal.Quotient.mk I_B₀) I) := by
  let B₀ := A ⧸ I_B₀
  have _ : Algebra.FiniteType k B₀ :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B₀) Ideal.Quotient.mk_surjective
  let J : Ideal B₀ := Ideal.map (Ideal.Quotient.mk I_B₀) I
  let π_alg : B₀ →ₐ[k] (A ⧸ I) := Ideal.Quotient.factorₐ k hle
  let π : B₀ →ₐc[k] (A ⧸ I) :=
    { __ := π_alg
      map_smul' := map_smul π_alg
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) =
          Coalgebra.counit (R := k) (Ideal.Quotient.mk I_B₀ a)
        rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        change TensorProduct.map π_alg.toLinearMap π_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_B₀ a)) =
          Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)
        rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map π_alg.toLinearMap π_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_B₀).toLinearMap (Ideal.Quotient.mkₐ k I_B₀).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
  have hkerJ : RingHom.ker π.toAlgHom.toRingHom = J := by
    ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk I a = 0 ↔ Ideal.Quotient.mk I_B₀ a ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · intro ha; exact ⟨a, ha, rfl⟩
    · rintro ⟨a', ha', heq⟩
      have hsub : a - a' ∈ I_B₀ := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, heq, sub_self])
      simpa using Ideal.add_mem I (hle hsub) ha'
  have hJ_hopf : J.IsHopfIdeal k := hkerJ ▸ isHopfIdeal_ker_bialgHom π
  let eJ_alg : (B₀ ⧸ J) ≃ₐ[k] (A ⧸ I) :=
    (Ideal.quotientEquivAlgOfEq k hkerJ.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := π.toAlgHom) (Ideal.Quotient.factor_surjective hle))
  have hJ_dom : IsDomain (B₀ ⧸ J) := Function.Injective.isDomain eJ_alg.toRingHom eJ_alg.injective
  let eJ : (B₀ ⧸ J) ≃ₐc[k] (A ⧸ I) :=
    { __ := eJ_alg
      map_smul' := map_smul eJ_alg
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) =
          Coalgebra.counit (R := k) (Ideal.Quotient.mk J (Ideal.Quotient.mk I_B₀ a))
        rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp only [LinearMap.comp_apply]
        change TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk J (Ideal.Quotient.mk I_B₀ a))) =
          Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)
        rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_B₀).toLinearMap (Ideal.Quotient.mkₐ k I_B₀).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
  obtain ⟨rI, ⟨eDI⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hTI.isTorus
  refine ⟨hJ_hopf, hJ_dom,
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eJ.trans eDI)), ?_⟩
  intro K _ _ hKT hK_le
  let KA : Ideal A := Ideal.comap (Ideal.Quotient.mk I_B₀) K
  let φK : A →ₐc[k] (B₀ ⧸ K) := (Bialgebra.Quotient.mkBialgHom K).comp (Bialgebra.Quotient.mkBialgHom I_B₀)
  have hkerKA : RingHom.ker φK.toAlgHom.toRingHom = KA := by ext a; exact Ideal.Quotient.eq_zero_iff_mem
  have hKA_hopf : KA.IsHopfIdeal k := hkerKA ▸ isHopfIdeal_ker_bialgHom φK
  let eKA_alg : (A ⧸ KA) ≃ₐ[k] (B₀ ⧸ K) :=
    (Ideal.quotientEquivAlgOfEq k hkerKA.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := φK.toAlgHom)
        (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
  have hKA_dom : IsDomain (A ⧸ KA) := Function.Injective.isDomain eKA_alg.toRingHom eKA_alg.injective
  let eKA : (A ⧸ KA) ≃ₐc[k] (B₀ ⧸ K) :=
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
  obtain ⟨rK, ⟨eDK⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hKT
  have hKA_tor : IsTorus k (Spec[k] (A ⧸ KA)) :=
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eKA.trans eDK))
  have hKA_le : KA ≤ I := fun a ha => by
    have h1 : Ideal.Quotient.mk I_B₀ a ∈ J := hK_le ha
    rw [← hkerJ] at h1; exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  have hKA_eq : KA = I := hTI.forall_eq KA hKA_tor hKA_le
  apply le_antisymm hK_le
  intro z hz; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk I_B₀ a ∈ J at hz
  rw [← hkerJ] at hz
  have ha : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw [← hKA_eq] at ha; exact ha

/-- An affine algebraic group has a maximal torus. -/
lemma exists_isTorus_maximal (A : Type u) [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A] :
    ∃ (I_T : Ideal A) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_T)), IsTorus k (Spec[k] (A ⧸ I_T)) ∧
      ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        IsTorus k (Spec[k] (A ⧸ J)) → J ≤ I_T → J = I_T := by
  let I_triv : Ideal A := RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom
  have htriv_hopf : I_triv.IsHopfIdeal k := isHopfIdeal_ker_bialgHom (Bialgebra.counitBialgHom k A)
  have hcounit_surj : Function.Surjective (Bialgebra.counitAlgHom k A) :=
    fun c => ⟨algebraMap k A c, (Bialgebra.counitAlgHom k A).commutes c⟩
  have htriv_dom : IsDomain (A ⧸ I_triv) :=
    Function.Injective.isDomain
      (Ideal.quotientKerAlgEquivOfSurjective (f := Bialgebra.counitAlgHom k A) hcounit_surj).toRingHom
      (Ideal.quotientKerAlgEquivOfSurjective (f := Bialgebra.counitAlgHom k A) hcounit_surj).injective
  have htriv_tor : IsTorus k (Spec[k] (A ⧸ I_triv)) := by
    rw [isTorus_iff_isSplitTorus_of_isAlgClosed]
    let e0_alg : (A ⧸ I_triv) ≃ₐ[k] DiagHopf k (DiagM 0) :=
      (Ideal.quotientKerAlgEquivOfSurjective (f := Bialgebra.counitAlgHom k A) hcounit_surj).trans
        { toFun := fun c => AddMonoidAlgebra.single 0 c
          invFun := fun f => f.coeff 0
          left_inv := fun c => by simp
          right_inv := fun f => by
            apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
            have hm0 : m = 0 := ULift.ext (funext fun i => i.elim0)
            subst hm0
            change (AddMonoidAlgebra.single (0 : DiagM 0) (f.coeff 0)).coeff 0 = f.coeff 0
            simp [AddMonoidAlgebra.coeff_single]
          map_mul' := fun x y => by rw [AddMonoidAlgebra.single_mul_single, add_zero]
          map_add' := fun x y => by rw [AddMonoidAlgebra.single_add]
          map_smul' := fun c x => by simp }
    let e0 : (A ⧸ I_triv) ≃ₐc[k] DiagHopf k (DiagM 0) :=
      { __ := e0_alg
        map_smul' := map_smul e0_alg
        counit_comp := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Coalgebra.counit (R := k) (AddMonoidAlgebra.single (0 : DiagM 0) (Coalgebra.counit (R := k) a)) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk I_triv a)
          rw [AddMonoidAlgebra.counit_single, Bialgebra.Quotient.counit_mk]; rfl
        map_comp_comul := by
          apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          simp only [LinearMap.comp_apply]
          have ha_eq : Ideal.Quotient.mk I_triv a = algebraMap k (A ⧸ I_triv) (Coalgebra.counit (R := k) a) := by
            apply e0_alg.injective
            rw [AlgEquiv.commutes]
            rfl
          rw [ha_eq, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul,
            Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
          change Coalgebra.counit (R := k) a • (e0_alg 1 ⊗ₜ[k] e0_alg 1) =
            Coalgebra.comul (R := k) (Coalgebra.counit (R := k) a • e0_alg 1)
          rw [map_smul, map_one, Bialgebra.comul_one, Algebra.TensorProduct.one_def] }
    exact isSplitTorus_of_bialgEquiv_diagM e0
  obtain ⟨I_T, hT_hopf, hT_dom, hT_tor, _, hT_max⟩ := exists_maximalTorus_le I_triv htriv_tor
  exact ⟨I_T, hT_hopf, hT_dom, hT_tor, hT_max⟩

/-- **Borel Covering Theorem**: for every Borel subgroup `I_B` of a connected linear algebraic
group `G = Spec A` over an algebraically closed field `k`, every `k`-point `g ∈ G(k)` is
`G(k)`-conjugate into `B(k)`. -/
theorem exists_conj_mem_borel {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_B : Ideal A) (hB : IsBorelIdeal k A I_B)
    (g : WithConv (A →ₐ[k] k)) :
    ∃ h : WithConv (A →ₐ[k] k), KillsIdeal k A I_B (h⁻¹ * g * h) := by
  classical
  -- Step 1: Pick a maximal torus `I_T`, then a Borel `I_B₀` containing `C_G(T)` (which is connected solvable).
  obtain ⟨I_T, hT_hopf, hT_dom, hT_tor, hT_max⟩ := exists_isTorus_maximal (k := k) A
  let I_C : Ideal A := centraliserIdeal k A I_T
  have ⟨hC_dom, hC_solv⟩ := centraliser_maximalTorus_solvable I_T ((isMaxTorusIdeal_iff _).2 ⟨hT_tor, hT_max⟩)
  obtain ⟨I_B₀, hB₀, hB₀_le_C⟩ := exists_borelIdeal_le_of_solvable I_C hC_solv
  -- By `borelIdeals_conjugate`, it suffices to prove every `g` is conjugate into `I_B₀`.
  suffices hsuff : ∀ g' : WithConv (A →ₐ[k] k),
      ∃ h : WithConv (A →ₐ[k] k), KillsIdeal k A I_B₀ (h⁻¹ * g' * h) by
    obtain ⟨x, hx_eq⟩ := borelIdeals_conjugate hB₀ hB
    obtain ⟨h, hh⟩ := hsuff g
    refine ⟨h * x⁻¹, ?_⟩
    have hconj : (h * x⁻¹)⁻¹ * g * (h * x⁻¹) = x * (h⁻¹ * g * h) * x⁻¹ := by group
    rw [hconj, ← hx_eq]
    intro a ha
    have h1 := AlgHom.congr_fun (comp_conjAlgEquiv (h⁻¹ * g * h) x) a
    change (h⁻¹ * g * h).ofConv (conjAlgEquiv x a) = (x * (h⁻¹ * g * h) * x⁻¹).ofConv a at h1
    rw [← h1]
    exact hh (conjAlgEquiv x a) ha
  -- Step 2: Set up `B := A ⧸ I_B₀`, its maximal torus `J_T`, and its torus quotient `Q_B = B / B_u`.
  have hB₀_hopf : I_B₀.IsHopfIdeal k := hB₀.1
  have hB₀_dom : IsDomain (A ⧸ I_B₀) := hB₀.2.1
  have hB₀_solv : Group.IsSolvable (WithConv ((A ⧸ I_B₀) →ₐ[k] k)) := hB₀.2.2.1
  let B := A ⧸ I_B₀
  have _ : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B₀) Ideal.Quotient.mk_surjective
  obtain ⟨r, ⟨eT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hT_tor
  have hC_le_T : I_C ≤ I_T := by
    intro a ha
    have hnil : IsNilpotent (Ideal.Quotient.mk I_T a) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => ?_
      let t : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp (Ideal.Quotient.mkₐ k I_T))
      have ht : KillsIdeal k A I_T t := fun x hx => by
        change ψ (Ideal.Quotient.mk I_T x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      have ht_C : KillsIdeal k A I_C t := by
        rw [killsIdeal_centraliserIdeal_iff]
        intro T' _ _ α h hh
        -- Both `α ∘ t` and `h` kill `I_T`, and `A ⧸ I_T ≃ DiagHopf k (DiagM r)` is cocommutative.
        let ft : WithConv (DiagHopf k (DiagM r) →ₐ[k] T') :=
          WithConv.toConv ((α.comp (Ideal.Quotient.liftₐ I_T t.ofConv (fun x hx => ht x hx))).comp eT.symm.toAlgEquiv.toAlgHom)
        let fh : WithConv (DiagHopf k (DiagM r) →ₐ[k] T') :=
          WithConv.toConv ((Ideal.Quotient.liftₐ I_T h.ofConv (fun x hx => hh x hx)).comp eT.symm.toAlgEquiv.toAlgHom)
        let φ_T : A →ₐc[k] DiagHopf k (DiagM r) := eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)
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
        have ht_eq : WithConv.toConv (α.comp t.ofConv) =
            WithConv.toConv (ft.ofConv.comp φ_T.toAlgHom) := by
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
  have hB₀_le_T : I_B₀ ≤ I_T := hB₀_le_C.trans hC_le_T
  let J_T : Ideal B := Ideal.map (Ideal.Quotient.mk I_B₀) I_T
  let π_BT_alg : B →ₐ[k] (A ⧸ I_T) :=
    Ideal.Quotient.liftₐ I_B₀ (Ideal.Quotient.mkₐ k I_T) fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hB₀_le_T ha)
  let π_BT : B →ₐc[k] (A ⧸ I_T) :=
    { __ := π_BT_alg
      map_smul' := map_smul π_BT_alg
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a) =
          Coalgebra.counit (R := k) (Ideal.Quotient.mk I_B₀ a)
        rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        change TensorProduct.map π_BT_alg.toLinearMap π_BT_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_B₀ a)) =
          Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)
        rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map π_BT_alg.toLinearMap π_BT_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_B₀).toLinearMap (Ideal.Quotient.mkₐ k I_B₀).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
  have hker_πBT : RingHom.ker π_BT.toAlgHom.toRingHom = J_T := by
    ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk I_T a = 0 ↔ Ideal.Quotient.mk I_B₀ a ∈ J_T
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro ha; exact Ideal.mem_map_of_mem _ ha
    · rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      rintro ⟨a', ha', haeq⟩
      have hsub : a - a' ∈ I_B₀ := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, haeq, sub_self])
      simpa using Ideal.add_mem I_T (hB₀_le_T hsub) ha'
  have hJT_hopf : J_T.IsHopfIdeal k := hker_πBT ▸ isHopfIdeal_ker_bialgHom π_BT
  have hπBT_surj : Function.Surjective π_BT := fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I_B₀ a, rfl⟩
  let eJT_alg : (B ⧸ J_T) ≃ₐ[k] (A ⧸ I_T) :=
    (Ideal.quotientEquivAlgOfEq k hker_πBT.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := π_BT.toAlgHom) hπBT_surj)
  have hJT_dom : IsDomain (B ⧸ J_T) :=
    Function.Injective.isDomain eJT_alg.toRingHom eJT_alg.injective
  let eJT : (B ⧸ J_T) ≃ₐc[k] (A ⧸ I_T) :=
    { __ := eJT_alg
      map_smul' := map_smul eJT_alg
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Coalgebra.counit (R := k) (π_BT b) = Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T b)
        rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun π_BT.counit_comp b
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        change TensorProduct.map eJT_alg.toLinearMap eJT_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk J_T b)) =
          Coalgebra.comul (R := k) (π_BT b)
        rw [Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map eJT_alg.toLinearMap eJT_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap =
            TensorProduct.map π_BT.toLinearMap π_BT.toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact (LinearMap.congr_fun hc (Coalgebra.comul (R := k) b)).trans
          (LinearMap.congr_fun π_BT.map_comp_comul b) }
  have hJT_tor : IsTorus k (Spec[k] (B ⧸ J_T)) :=
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eJT.trans eT))
  obtain ⟨_, _, _, hJT_max⟩ := exists_isTorus_map_mk_of_maximal I_B₀ I_T hB₀_le_T ((isMaxTorusIdeal_iff _).2 ⟨hT_tor, hT_max⟩)
  -- Step 3: Build the regular-torus function `f_B ∈ Q_B` (`inclQ f_B ≠ 0` in `B`).
  obtain ⟨_, Q_B, _, _, _, _, inclQ, hinclQ_inj, hQ_split, _, _, hQ_ker, hQ_dim_sum⟩ :=
    isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (A := B) hB₀_solv
  have hQ_tor : IsTorus k (Spec[k] Q_B) :=
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hQ_split
  obtain ⟨rQ, ⟨eQ⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hQ_tor
  have hJT_dim_eq_Q : algDim (B ⧸ J_T) = algDim Q_B := by
    obtain ⟨J₁, _, _, hJ₁_split, _, hJ₁_dim⟩ :=
      exists_maximalTorus_mem_of_solvable_semisimple (A := B) hB₀_solv 1 isSemisimplePoint_one
    have hJ₁_tor : IsTorus k (Spec[k] (B ⧸ J₁)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJ₁_split
    have hJ₁_max : ∀ (K : Ideal B) [K.IsHopfIdeal k] [IsDomain (B ⧸ K)],
        IsTorus k (Spec[k] (B ⧸ K)) → K ≤ J₁ → K = J₁ := by
      intro K _ _ hKT hKle
      have hK_le_Q := (torus_rank_bound_and_bijection_of_solvable inclQ
        (fun b => hQ_ker b) K hKT).1
      have hJ₁_eq_Q : algDim (B ⧸ J₁) = algDim Q_B := by omega
      by_contra hne
      have hlt : algDim (B ⧸ J₁) < algDim (B ⧸ K) := by
        let Jbar : Ideal (B ⧸ K) := Ideal.map (Ideal.Quotient.mk K) J₁
        have hJb_ne_bot : Jbar ≠ ⊥ := by
          intro hbot; apply hne; apply le_antisymm hKle
          intro b hb
          have hm : Ideal.Quotient.mk K b ∈ Jbar := Ideal.mem_map_of_mem _ hb
          rw [hbot] at hm; exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hm)
        have hJb_ne_top : Jbar ≠ ⊤ := by
          intro htop
          have h1 : (1 : B ⧸ K) ∈ Jbar := htop ▸ Submodule.mem_top
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
          obtain ⟨b, hb, hb1⟩ := h1
          have hsub : b - 1 ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, hb1, sub_self])
          exact (Ideal.Quotient.nontrivial_iff.mp inferInstance)
            (Ideal.eq_top_of_isUnit_mem J₁ (by simpa using Ideal.sub_mem J₁ hb (hKle hsub)) isUnit_one)
        have _ : Algebra.FiniteType k (B ⧸ K) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k K) Ideal.Quotient.mk_surjective
        have hdim_lt := algDim_quotient_lt_of_ne_bot (k := k) (A := B ⧸ K) hJb_ne_bot hJb_ne_top
        rwa [algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hKle)] at hdim_lt
      omega
    obtain ⟨c, hc_eq⟩ := maximalTori_conjugate J₁ ((isMaxTorusIdeal_iff _).2 ⟨hJ₁_tor, hJ₁_max⟩) J_T ((isMaxTorusIdeal_iff _).2 ⟨hJT_tor, hJT_max⟩)
    have heq_ring : (B ⧸ J₁) ≃+* (B ⧸ J_T) := by
      rw [← hc_eq]
      exact Ideal.quotientEquiv (Ideal.comap (conjAlgEquiv c).toRingHom J_T) J_T
        (conjAlgEquiv c).toRingEquiv
        (Ideal.map_comap_of_surjective _ (conjAlgEquiv c).surjective J_T).symm
    rw [← algDim_eq_of_ringEquiv heq_ring, hJ₁_dim]; omega
  -- Induce the `ℤ`-linear map `L : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ)` from `Q_B ⟶ A ⧸ I_T`.
  have hrQ_eq : rQ = r := by
    have h1 : algDim (DiagHopf k (DiagM rQ)) = rQ := algDim_diagHopf_diagM rQ
    have h2 : algDim (DiagHopf k (DiagM r)) = r := algDim_diagHopf_diagM r
    rw [← h1, ← h2, ← algDim_eq_of_ringEquiv eQ.toAlgEquiv.toRingEquiv,
      ← algDim_eq_of_ringEquiv eT.toAlgEquiv.toRingEquiv,
      ← algDim_eq_of_ringEquiv eJT.toAlgEquiv.toRingEquiv, hJT_dim_eq_Q]
  subst rQ
  let ψ_QT : DiagHopf k (DiagM r) →ₐc[k] DiagHopf k (DiagM r) :=
    (eT.toBialgHom.comp π_BT).comp (inclQ.comp eQ.symm.toBialgHom)
  have hψ_gl : ∀ m : DiagM r, ∃ m' : DiagM r,
      ψ_QT (AddMonoidAlgebra.single m (1 : k)) = AddMonoidAlgebra.single m' (1 : k) := fun m => by
    have hgl : IsGroupLikeElem k (ψ_QT (AddMonoidAlgebra.single m (1 : k))) :=
      { counit_eq_one :=
          (LinearMap.congr_fun ψ_QT.counit_comp (AddMonoidAlgebra.single m (1 : k))).trans
            (AddMonoidAlgebra.counit_single m (1 : k))
        comul_eq_tmul_self :=
          (LinearMap.congr_fun ψ_QT.map_comp_comul (AddMonoidAlgebra.single m (1 : k))).symm.trans (by
            change TensorProduct.map ψ_QT.toLinearMap ψ_QT.toLinearMap
              (Coalgebra.comul (R := k) (AddMonoidAlgebra.single m (1 : k))) = _
            rw [AddMonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
              TensorProduct.map_tmul, TensorProduct.map_tmul]; rfl) }
    exact eq_single_one_of_isGroupLikeElem k _ hgl
  let L_fun : DiagM r → DiagM r := fun m => (hψ_gl m).choose
  have hL_spec : ∀ m : DiagM r,
      ψ_QT (AddMonoidAlgebra.single m (1 : k)) = AddMonoidAlgebra.single (L_fun m) (1 : k) :=
    fun m => (hψ_gl m).choose_spec
  have hL_add : ∀ m₁ m₂ : DiagM r, L_fun (m₁ + m₂) = L_fun m₁ + L_fun m₂ := fun m₁ m₂ => by
    have hprod : AddMonoidAlgebra.single m₁ (1 : k) * AddMonoidAlgebra.single m₂ (1 : k) =
        AddMonoidAlgebra.single (m₁ + m₂) (1 : k) := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
    have h1 : AddMonoidAlgebra.single (L_fun (m₁ + m₂)) (1 : k) =
        AddMonoidAlgebra.single (L_fun m₁ + L_fun m₂) (1 : k) := by
      rw [← hL_spec (m₁ + m₂), ← hprod, map_mul, hL_spec m₁, hL_spec m₂,
        AddMonoidAlgebra.single_mul_single, one_mul]
    have h2 := congrArg (fun f : DiagHopf k (DiagM r) => f.coeff (L_fun (m₁ + m₂))) h1
    by_contra hne
    simp [AddMonoidAlgebra.coeff_single, Ne.symm hne] at h2
  have hL_inj : Function.Injective L_fun := by
    have hbij := (torus_rank_bound_and_bijection_of_solvable inclQ (fun b => hQ_ker b) J_T hJT_tor).2 hJT_dim_eq_Q |>.1
    intro m₁ m₂ hm
    have hψ_eq : ψ_QT (AddMonoidAlgebra.single m₁ (1 : k) - AddMonoidAlgebra.single m₂ (1 : k)) = 0 := by
      rw [map_sub, hL_spec m₁, hL_spec m₂, hm, sub_self]
    have hnil : IsNilpotent (AddMonoidAlgebra.single m₁ (1 : k) - AddMonoidAlgebra.single m₂ (1 : k)) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun α => ?_
      let yQ : WithConv (Q_B →ₐ[k] k) := WithConv.toConv (α.comp eQ.toAlgEquiv.toAlgHom)
      obtain ⟨tB, ⟨htB_JT, htB_Q⟩, _⟩ := hbij yQ
      let tT : WithConv (DiagHopf k (DiagM r) →ₐ[k] k) :=
        WithConv.toConv ((Ideal.Quotient.liftₐ J_T tB.ofConv (fun b hb => htB_JT b hb)).comp
          (eJT.trans eT).symm.toAlgEquiv.toAlgHom)
      have hpull_eq : tT.ofConv.comp ψ_QT.toAlgHom = α := by
        apply AlgHom.ext; intro x
        have hq := AlgHom.congr_fun (congrArg WithConv.ofConv htB_Q) (eQ.symm x)
        change tB.ofConv (inclQ (eQ.symm x)) = α (eQ (eQ.symm x)) at hq
        rw [eQ.apply_symm_apply] at hq
        rw [← hq]
        change (Ideal.Quotient.liftₐ J_T tB.ofConv (fun b hb => htB_JT b hb))
          ((eJT.trans eT).symm (eT (π_BT (inclQ (eQ.symm x))))) = _
        have heq_e : (eJT.trans eT).symm (eT (π_BT (inclQ (eQ.symm x)))) =
            Ideal.Quotient.mk J_T (inclQ (eQ.symm x)) := by
          apply (eJT.trans eT).toAlgEquiv.injective
          change (eJT.trans eT) ((eJT.trans eT).symm (eT (π_BT (inclQ (eQ.symm x))))) = _
          rw [(eJT.trans eT).apply_symm_apply]; rfl
        rw [heq_e]; rfl
      have h0 : α (AddMonoidAlgebra.single m₁ (1 : k) - AddMonoidAlgebra.single m₂ (1 : k)) =
          tT.ofConv (ψ_QT (AddMonoidAlgebra.single m₁ (1 : k) - AddMonoidAlgebra.single m₂ (1 : k))) := by
        rw [← hpull_eq]; rfl
      rw [h0, hψ_eq, map_zero]
    have h0 := sub_eq_zero.mp hnil.eq_zero
    have h2 := congrArg (fun f : DiagHopf k (DiagM r) => f.coeff m₁) h0
    by_contra hne
    simp [AddMonoidAlgebra.coeff_single, Ne.symm hne] at h2
  -- Represent `L_fun` as an `r × r` integer matrix `matL` with `det matL ≠ 0`, and use `matL.adjugate`.
  let L_Z : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun v => (L_fun (ULift.up v)).down
        map_zero' := by
          have h0 := hL_add 0 0; rw [add_zero] at h0
          have h0' : L_fun 0 = 0 := add_eq_left.mp h0.symm
          exact congrArg ULift.down h0'
        map_add' := fun u v => congrArg ULift.down (hL_add (ULift.up u) (ULift.up v)) }
  have hLZ_inj : Function.Injective L_Z := fun u v huv => by
    have h1 : L_fun (ULift.up u) = L_fun (ULift.up v) := ULift.ext huv
    exact congrArg ULift.down (hL_inj h1)
  let matL : Matrix (Fin r) (Fin r) ℤ := LinearMap.toMatrix' L_Z
  have hdet_ne : matL.det ≠ 0 := by
    intro hdet0
    let matQ : Matrix (Fin r) (Fin r) ℚ := matL.map (Int.castRingHom ℚ)
    have hdetQ : matQ.det = 0 := by
      change ((Int.castRingHom ℚ).mapMatrix matL).det = 0
      rw [← RingHom.map_det, hdet0, map_zero]
    have hnot_inj : ¬ Function.Injective matQ.mulVec := by
      intro hinj
      let eQ_lin : (Fin r → ℚ) ≃ₗ[ℚ] (Fin r → ℚ) :=
        LinearEquiv.ofBijective (Matrix.mulVecLin matQ) ⟨hinj, LinearMap.surjective_of_injective hinj⟩
      let matInv : Matrix (Fin r) (Fin r) ℚ := LinearMap.toMatrix' eQ_lin.symm.toLinearMap
      have hmul1 : matInv * matQ = 1 := by
        have hmatQ : LinearMap.toMatrix' (Matrix.mulVecLin matQ) = matQ := Matrix.toMatrix'_mulVecLin matQ
        dsimp only [matInv]
        rw [← hmatQ, ← LinearMap.toMatrix'_comp]
        have hcomp : eQ_lin.symm.toLinearMap.comp (Matrix.mulVecLin matQ) = LinearMap.id := by
          apply LinearMap.ext; intro v; exact eQ_lin.symm_apply_apply v
        rw [hcomp, LinearMap.toMatrix'_id]
      have h1 := congrArg Matrix.det hmul1
      rw [Matrix.det_mul, Matrix.det_one, hdetQ, mul_zero] at h1
      exact zero_ne_one h1
    have hex_q : ∃ v : Fin r → ℚ, v ≠ 0 ∧ matQ.mulVec v = 0 := by
      by_contra hall; push Not at hall
      apply hnot_inj
      intro u w huw
      by_contra hne
      exact hall (u - w) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, huw, sub_self])
    obtain ⟨v, hv_ne, hv_0⟩ := hex_q
    let D_den : ℕ := ∏ i : Fin r, (v i).den
    have hD_pos : 0 < D_den := Finset.prod_pos fun i _ => (v i).pos
    let vZ : Fin r → ℤ := fun i => (v i).num * ((D_den / (v i).den : ℕ) : ℤ)
    have hvZ_cast : ∀ i : Fin r, ((vZ i : ℤ) : ℚ) = (D_den : ℚ) * v i := fun i => by
      have hdvd : (v i).den ∣ D_den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hden_ne : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).den_nz
      dsimp only [vZ]
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]
      conv_rhs => rw [← Rat.num_div_den (v i)]
      field_simp [hden_ne]
    have hvZ_ne : vZ ≠ 0 := by
      intro h0; apply hv_ne; ext i
      have h1 := hvZ_cast i
      rw [congrFun h0 i, Pi.zero_apply, Int.cast_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
    have hvZ_ker : L_Z vZ = 0 := by
      ext i
      have hcast : ((L_Z vZ i : ℤ) : ℚ) = 0 := by
        have h1 : L_Z vZ = matL.mulVec vZ := by
          simp [matL, LinearMap.toMatrix'_mulVec]
        rw [h1]
        simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hvZ_cast]
        have h2 : ∑ j : Fin r, (matL i j : ℚ) * ((D_den : ℚ) * v j) =
            (D_den : ℚ) * (matQ.mulVec v i) := by
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          simp [matQ]; ring
        rw [h2, congrFun hv_0 i, Pi.zero_apply, mul_zero]
      exact Int.cast_eq_zero.mp hcast
    exact hvZ_ne (hLZ_inj (hvZ_ker.trans (map_zero L_Z).symm))
  let d_det : ℤ := matL.det
  let L_adj : DiagM r → DiagM r := fun m => ULift.up (matL.adjugate.mulVec m.down)
  have hL_adj_eq : ∀ m : DiagM r, L_fun (L_adj m) = d_det • m := fun m => by
    apply ULift.ext
    change L_Z (matL.adjugate.mulVec m.down) = d_det • m.down
    have h1 : L_Z (matL.adjugate.mulVec m.down) = (matL * matL.adjugate).mulVec m.down := by
      rw [← Matrix.mulVec_mulVec]
      exact (LinearMap.toMatrix'_mulVec L_Z (matL.adjugate.mulVec m.down)).symm
    rw [h1, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  -- Pick the finite weight set `S_wt` of `T` on `PointDerivation k A` and define `f_B ∈ Q_B`.
  let φT : A →ₐc[k] AddMonoidAlgebra k (DiagM r) := eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)
  obtain ⟨S_wt, hS_wt⟩ := exists_finset_pdDiagWeightProj_eq_zero φT
  let f_Q : Q_B := ∏ m ∈ S_wt.erase 0, (eQ.symm (AddMonoidAlgebra.single (L_adj m) (1 : k)) - 1)
  have hf_Q_ne : f_Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro m hm h0
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hLadj_ne : L_adj m ≠ 0 := by
      intro hzero
      have h1 := hL_adj_eq m
      rw [hzero] at h1
      have hL0 : L_fun 0 = 0 := by
        have h := hL_add 0 0; rw [add_zero] at h; exact add_eq_left.mp h.symm
      rw [hL0] at h1
      exact hm0 ((smul_eq_zero.mp h1.symm).resolve_left hdet_ne)
    have h1 : eQ.symm (AddMonoidAlgebra.single (L_adj m) (1 : k)) = eQ.symm 1 := by
      rw [map_one]; exact sub_eq_zero.mp h0
    have h2 := eQ.symm.injective h1
    have h3 := congrArg (fun f : DiagHopf k (DiagM r) => f.coeff (L_adj m)) h2
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      AddMonoidAlgebra.one_def, Finsupp.single_eq_of_ne hLadj_ne] at h3
    exact one_ne_zero h3
  let f_B : B := inclQ f_Q
  have hf_B_ne : f_B ≠ 0 := fun h => hf_Q_ne (hinclQ_inj (h.trans (map_zero inclQ).symm))
  -- Key regularity property: for any `b ∈ B(k)` with `b(f_B) ≠ 0`, `b_s` is `B`-conjugate to `t₀ ∈ T(k)`
  -- satisfying `centraliserSet_identityComponent_eq_of_regular_torus`.
  have hreg_of_fB : ∀ (bB : WithConv (B →ₐ[k] k)), bB.ofConv f_B ≠ 0 →
      ∃ (cB : WithConv (B →ₐ[k] k)) (t₀ : WithConv (A →ₐ[k] k)),
        KillsIdeal k A I_T t₀ ∧
        kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) (cB⁻¹ * jordanSemisimple bB * cB) = t₀ ∧
        (let I_Ct := centraliserSetIdeal k A {t₀}
         let I_Ct_rad := I_Ct.radical
         letI : I_Ct_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) I_Ct
         (identityComponentIdeal k (A ⧸ I_Ct_rad)).comap (Ideal.Quotient.mk I_Ct_rad) = I_C) := by
    intro bB hbB
    let bsB := jordanSemisimple bB
    let buB := jordanUnipotent bB
    have hbu_Q : kPointsPullHom (k := k) inclQ buB = 1 :=
      (hQ_ker buB).mpr (isUnipotentPoint_jordanUnipotent bB)
    have hbs_Q : kPointsPullHom (k := k) inclQ bsB = kPointsPullHom (k := k) inclQ bB := by
      have hmul : bB = bsB * buB := jordan_mul bB
      conv_rhs => rw [hmul, map_mul, hbu_Q, mul_one]
    obtain ⟨J', _, _, hJ'_split, hbs_J', hJ'_dim⟩ :=
      exists_maximalTorus_mem_of_solvable_semisimple (A := B) hB₀_solv bsB (isSemisimplePoint_jordanSemisimple bB)
    have hJ'_tor : IsTorus k (Spec[k] (B ⧸ J')) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJ'_split
    have hJ'_max : ∀ (K : Ideal B) [K.IsHopfIdeal k] [IsDomain (B ⧸ K)],
        IsTorus k (Spec[k] (B ⧸ K)) → K ≤ J' → K = J' := by
      intro K _ _ hKT hKle
      have hK_le_Q := (torus_rank_bound_and_bijection_of_solvable inclQ (fun b => hQ_ker b) K hKT).1
      have hJ'_eq_Q : algDim (B ⧸ J') = algDim Q_B := by omega
      by_contra hne
      have hlt : algDim (B ⧸ J') < algDim (B ⧸ K) := by
        let Jbar : Ideal (B ⧸ K) := Ideal.map (Ideal.Quotient.mk K) J'
        have hJb_ne_bot : Jbar ≠ ⊥ := by
          intro hbot; apply hne; apply le_antisymm hKle
          intro b hb
          have hm : Ideal.Quotient.mk K b ∈ Jbar := Ideal.mem_map_of_mem _ hb
          rw [hbot] at hm; exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hm)
        have hJb_ne_top : Jbar ≠ ⊤ := by
          intro htop
          have h1 : (1 : B ⧸ K) ∈ Jbar := htop ▸ Submodule.mem_top
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
          obtain ⟨b, hb, hb1⟩ := h1
          have hsub : b - 1 ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, hb1, sub_self])
          exact (Ideal.Quotient.nontrivial_iff.mp inferInstance)
            (Ideal.eq_top_of_isUnit_mem J' (by simpa using Ideal.sub_mem J' hb (hKle hsub)) isUnit_one)
        have _ : Algebra.FiniteType k (B ⧸ K) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k K) Ideal.Quotient.mk_surjective
        have hdim_lt := algDim_quotient_lt_of_ne_bot (k := k) (A := B ⧸ K) hJb_ne_bot hJb_ne_top
        rwa [algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hKle)] at hdim_lt
      omega
    obtain ⟨cB, hcB_eq⟩ := maximalTori_conjugate J' ((isMaxTorusIdeal_iff _).2 ⟨hJ'_tor, hJ'_max⟩) J_T ((isMaxTorusIdeal_iff _).2 ⟨hJT_tor, hJT_max⟩)
    let t₀B : WithConv (B →ₐ[k] k) := cB⁻¹ * bsB * cB
    have ht₀B_JT : KillsIdeal k B J_T t₀B :=
      ((conj_hopfIdeal_properties cB J_T).2.2.2.1 bsB).mp (hcB_eq ▸ hbs_J')
    let t₀ : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) t₀B
    have ht₀_T : KillsIdeal k A I_T t₀ := fun a ha =>
      ht₀B_JT (Ideal.Quotient.mk I_B₀ a) (Ideal.mem_map_of_mem _ ha)
    -- `t₀B` has the same image in the abelian group `Q_B(k)` as `bB`, so `t₀B(f_B) = bB(f_B) ≠ 0`.
    have ht₀B_Q : kPointsPullHom (k := k) inclQ t₀B = kPointsPullHom (k := k) inclQ bB := by
      dsimp only [t₀B]
      rw [map_mul, map_mul, map_inv, ← hbs_Q]
      -- `Q_B(k) ≃ DiagHopf k (DiagM r)(k)` is abelian.
      have hQ_comm : ∀ u v : WithConv (Q_B →ₐ[k] k), u * v = v * u := fun u v => by
        let pu := kPointsPullHom (k := k) eQ.symm.toBialgHom u
        let pv := kPointsPullHom (k := k) eQ.symm.toBialgHom v
        have h1 := map_mul (kPointsPullHom (k := k) eQ.toBialgHom) pu pv
        have h2 := map_mul (kPointsPullHom (k := k) eQ.toBialgHom) pv pu
        have hu : kPointsPullHom (k := k) eQ.toBialgHom pu = u := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
          change u.ofConv (eQ.symm (eQ q)) = u.ofConv q; rw [eQ.symm_apply_apply]
        have hv : kPointsPullHom (k := k) eQ.toBialgHom pv = v := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
          change v.ofConv (eQ.symm (eQ q)) = v.ofConv q; rw [eQ.symm_apply_apply]
        rw [← hu, ← hv, ← h1, ← h2, mul_comm pu pv]
      rw [hQ_comm _ (kPointsPullHom (k := k) inclQ bsB), mul_assoc, inv_mul_cancel, mul_one]
    have ht₀B_fB : t₀B.ofConv f_B ≠ 0 := by
      have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv ht₀B_Q) f_Q
      exact h1.symm ▸ hbB
    refine ⟨cB, t₀, ht₀_T, rfl, ?_⟩
    refine centraliserSet_identityComponent_eq_of_regular_torus I_T eT S_wt hS_wt t₀ ht₀_T ?_
    intro m hmS hm0 hχ1
    apply ht₀B_fB
    change t₀B.ofConv (inclQ (∏ m' ∈ S_wt.erase 0, (eQ.symm (AddMonoidAlgebra.single (L_adj m') (1 : k)) - 1))) = 0
    rw [map_prod, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hm0, hmS⟩) ?_
    rw [map_sub, map_sub, map_one, map_one, sub_eq_zero]
    -- Compute `t₀B (inclQ (eQ.symm (single (L_adj m) 1))) = (χ_t₀ m)^d_det = 1^d_det = 1`.
    have hval_T : t₀B.ofConv (inclQ (eQ.symm (AddMonoidAlgebra.single (L_adj m) (1 : k)))) =
        (Ideal.Quotient.liftₐ I_T t₀.ofConv (fun a ha => ht₀_T a ha))
          (eT.symm (AddMonoidAlgebra.single (d_det • m) (1 : k))) := by
      rw [← hL_adj_eq m, ← hL_spec (L_adj m)]
      change t₀B.ofConv (inclQ (eQ.symm (AddMonoidAlgebra.single (L_adj m) (1 : k)))) =
        (Ideal.Quotient.liftₐ I_T t₀.ofConv _) (eT.symm (eT (π_BT (inclQ (eQ.symm (AddMonoidAlgebra.single (L_adj m) (1 : k)))))))
      rw [eT.symm_apply_apply]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (inclQ (eQ.symm (AddMonoidAlgebra.single (L_adj m) (1 : k))))
      rw [← ha]; rfl
    rw [hval_T]
    let tT_hom : DiagHopf k (DiagM r) →ₐ[k] k :=
      (Ideal.Quotient.liftₐ I_T t₀.ofConv (fun a ha => ht₀_T a ha)).comp eT.symm.toAlgEquiv.toAlgHom
    have hpow : ∀ n : ℤ, tT_hom (AddMonoidAlgebra.single (n • m) (1 : k)) = 1 := fun n => by
      have hsingle_1 : tT_hom (AddMonoidAlgebra.single m (1 : k)) = 1 := hχ1
      have hsingle_neg : tT_hom (AddMonoidAlgebra.single (-m) (1 : k)) = 1 := by
        have hprod : AddMonoidAlgebra.single m (1 : k) * AddMonoidAlgebra.single (-m) (1 : k) = 1 := by
          rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl
        have := congrArg tT_hom hprod
        rw [map_mul, map_one, hsingle_1, one_mul] at this
        exact this
      induction n using Int.induction_on with
      | zero => simp [zero_smul]; exact map_one tT_hom
      | succ j ih =>
        have hadd : ((j : ℤ) + 1) • m = (j : ℤ) • m + m := by rw [add_smul, one_smul]
        rw [hadd, ← one_mul (1 : k), ← AddMonoidAlgebra.single_mul_single, map_mul, ih, hsingle_1, mul_one]
      | pred j ih =>
        have hsub : (-(j : ℤ) - 1) • m = -(j : ℤ) • m + (-m) := by rw [sub_smul, one_smul, sub_eq_add_neg]
        rw [hsub, ← one_mul (1 : k), ← AddMonoidAlgebra.single_mul_single, map_mul, ih, hsingle_neg, mul_one]
    exact hpow d_det
  -- Step 4: Conjugation morphism `conjMap : A →ₐ[k] A ⊗[k] B`, apply `fiber_dimension_generic`, and prove `conjMap` is injective.
  let conjMap : A →ₐ[k] A ⊗[k] B :=
    (Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)).comp (conjCoact k A)
  have _ : IsDomain (A ⊗[k] B) := isDomain_tensorProduct_of_isAlgClosed (k := k) (A := A) (B := B)
  have _ : Algebra.FiniteType k (A ⊗[k] B) := algebraFiniteType_tensorProduct (k := k) (A := A) (B := B)
  let R_im : Subalgebra k (A ⊗[k] B) := conjMap.range
  have _ : IsDomain R_im := inferInstance
  have _ : Algebra.FiniteType k R_im :=
    Algebra.FiniteType.of_surjective conjMap.rangeRestrict conjMap.rangeRestrict_surjective
  obtain ⟨sR, hsR_ne, hfib⟩ := fiber_dimension_generic (k := k) (A := A ⊗[k] B) (B := R_im) R_im.val Subtype.val_injective
  have hsR_val_ne : sR.1 ≠ 0 := fun h => hsR_ne (Subtype.ext h)
  have htmul_ne : (1 : A) ⊗ₜ[k] f_B ≠ 0 := by
    intro h0
    have h1 := congrArg (Algebra.TensorProduct.lift ((Algebra.ofId k B).comp (Bialgebra.counitAlgHom k A)) (AlgHom.id k B)
      (fun _ _ => Commute.all _ _)) h0
    simp only [Algebra.TensorProduct.lift_tmul, map_one, AlgHom.id_apply, one_mul, map_zero] at h1
    exact hf_B_ne h1
  have hprod_ne : sR.1 * ((1 : A) ⊗ₜ[k] f_B) ≠ 0 := mul_ne_zero hsR_val_ne htmul_ne
  obtain ⟨ψ₀, hψ₀⟩ : ∃ ψ₀ : A ⊗[k] B →ₐ[k] k, ψ₀ (sR.1 * ((1 : A) ⊗ₜ[k] f_B)) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hprod_ne (isNilpotent_of_forall_algHom_eq_zero (k := k) hall).eq_zero
  rw [map_mul] at hψ₀
  let g₀ : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ₀.comp Algebra.TensorProduct.includeLeft)
  let b₀B : WithConv (B →ₐ[k] k) := WithConv.toConv (ψ₀.comp Algebra.TensorProduct.includeRight)
  have hb₀_fB : b₀B.ofConv f_B ≠ 0 := right_ne_zero_of_mul hψ₀
  have hyR_sR : (ψ₀.comp R_im.val) sR ≠ 0 := left_ne_zero_of_mul hψ₀
  have ⟨hIy_ne_top, hdim_fib⟩ := hfib (ψ₀.comp R_im.val) hyR_sR
  let Iy : Ideal (A ⊗[k] B) := Ideal.map R_im.val.toRingHom (RingHom.ker (ψ₀.comp R_im.val).toRingHom)
  let b₀A : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) b₀B
  let y₀ : WithConv (A →ₐ[k] k) := g₀ * b₀A * g₀⁻¹
  have hψ₀_μ : ψ₀.comp conjMap = y₀.ofConv := by
    apply AlgHom.ext; intro a
    have hlift : ψ₀ = Algebra.TensorProduct.lift g₀.ofConv b₀B.ofConv (fun _ _ => Commute.all _ _) := by
      apply Algebra.TensorProduct.ext'
      intro x y
      rw [Algebra.TensorProduct.lift_tmul]
      change ψ₀ (x ⊗ₜ[k] y) = ψ₀ (x ⊗ₜ[k] 1) * ψ₀ (1 ⊗ₜ[k] y)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [AlgHom.comp_apply]
    change ψ₀ ((Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) (conjCoact k A a)) = y₀.ofConv a
    rw [hlift]
    have hcomp_lift : (Algebra.TensorProduct.lift g₀.ofConv b₀B.ofConv (fun _ _ => Commute.all _ _)).comp
        (Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) =
        Algebra.TensorProduct.lift g₀.ofConv b₀A.ofConv (fun _ _ => Commute.all _ _) := by
      apply Algebra.TensorProduct.ext'; intro x y; rfl
    rw [← AlgHom.comp_apply, hcomp_lift, lift_conjCoact]
  -- Step 5: Project the reduced fiber `(A ⊗[k] B) ⧸ Iy.radical` onto `A ⧸ J_F` and show `algDim (A ⧸ J_F) ≤ algDim B`.
  let π₁ : A →ₐ[k] (A ⊗[k] B) ⧸ Iy.radical :=
    (Ideal.Quotient.mkₐ k Iy.radical).comp Algebra.TensorProduct.includeLeft
  have hπ₁_surj : Function.Surjective π₁ := by
    let conjY₀ : A →ₐ[k] A :=
      (Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp y₀.ofConv)
        (fun _ _ => Commute.all _ _)).comp (invConjCoact k A)
    have hconjY₀_eval : ∀ (x : WithConv (A →ₐ[k] k)) (a : A),
        x.ofConv (conjY₀ a) = (x⁻¹ * y₀ * x).ofConv a := fun x a => by
      have hc : x.ofConv.comp conjY₀ =
          (Algebra.TensorProduct.lift x.ofConv y₀.ofConv (fun _ _ => Commute.all _ _)).comp (invConjCoact k A) := by
        apply AlgHom.ext; intro u
        have hcomp : x.ofConv.comp (Algebra.TensorProduct.lift (AlgHom.id k A)
            ((Algebra.ofId k A).comp y₀.ofConv) (fun _ _ => Commute.all _ _)) =
            Algebra.TensorProduct.lift x.ofConv y₀.ofConv (fun _ _ => Commute.all _ _) := by
          apply Algebra.TensorProduct.ext'; intro v w
          simp [Algebra.ofId_apply, AlgHom.commutes]
        exact AlgHom.congr_fun hcomp (invConjCoact k A u)
      rw [← AlgHom.comp_apply, hc, AlgHom.comp_apply, lift_invConjCoact]
    have hmem_rad : ∀ a : A, (1 : A) ⊗ₜ[k] Ideal.Quotient.mk I_B₀ a - (conjY₀ a) ⊗ₜ[k] (1 : B) ∈ Iy.radical := by
      intro a
      -- By Nullstellensatz on `(A ⊗[k] B) ⧸ Iy.radical` (reduced), check every `k`-point killing `Iy`.
      have _ : Algebra.FiniteType k ((A ⊗[k] B) ⧸ Iy) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iy) Ideal.Quotient.mk_surjective
      have hnil : IsNilpotent (Ideal.Quotient.mk Iy ((1 : A) ⊗ₜ[k] Ideal.Quotient.mk I_B₀ a - (conjY₀ a) ⊗ₜ[k] (1 : B))) :=
        isNilpotent_of_forall_algHom_eq_zero (k := k) (A := (A ⊗[k] B) ⧸ Iy) fun φ => by
        let ψ : A ⊗[k] B →ₐ[k] k := φ.comp (Ideal.Quotient.mkₐ k Iy)
        have hψ_Iy : ∀ z ∈ Iy, ψ z = 0 := fun z hz => by
          change φ (Ideal.Quotient.mk Iy z) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]
        let x : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp Algebra.TensorProduct.includeLeft)
        let b'B : WithConv (B →ₐ[k] k) := WithConv.toConv (ψ.comp Algebra.TensorProduct.includeRight)
        let b'A : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) b'B
        have hψ_μ : ψ.comp conjMap = y₀.ofConv := by
          apply AlgHom.ext; intro u
          have hmem : conjMap u - algebraMap k (A ⊗[k] B) (y₀.ofConv u) ∈ Iy := by
            have h1 : (⟨conjMap u, ⟨u, rfl⟩⟩ : R_im) - algebraMap k R_im (y₀.ofConv u) ∈
                RingHom.ker (ψ₀.comp R_im.val).toRingHom := by
              rw [RingHom.mem_ker]
              change ψ₀ (conjMap u - algebraMap k (A ⊗[k] B) (y₀.ofConv u)) = 0
              rw [map_sub, AlgHom.commutes]
              change ψ₀ (conjMap u) - y₀.ofConv u = 0
              rw [← AlgHom.comp_apply, hψ₀_μ, sub_self]
            exact Ideal.mem_map_of_mem _ h1
          have h0 := hψ_Iy _ hmem
          rw [map_sub, AlgHom.commutes, sub_eq_zero] at h0
          exact h0
        have hconj_eq : x * b'A * x⁻¹ = y₀ := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro u
          have hlift : ψ = Algebra.TensorProduct.lift x.ofConv b'B.ofConv (fun _ _ => Commute.all _ _) := by
            apply Algebra.TensorProduct.ext'; intro v w
            rw [Algebra.TensorProduct.lift_tmul]
            change ψ (v ⊗ₜ[k] w) = ψ (v ⊗ₜ[k] 1) * ψ (1 ⊗ₜ[k] w)
            rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have h1 := AlgHom.congr_fun hψ_μ u
          rw [AlgHom.comp_apply] at h1
          rw [← h1]
          change (x * b'A * x⁻¹).ofConv u = ψ ((Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) (conjCoact k A u))
          rw [hlift]
          have hcomp_lift : (Algebra.TensorProduct.lift x.ofConv b'B.ofConv (fun _ _ => Commute.all _ _)).comp
              (Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) =
              Algebra.TensorProduct.lift x.ofConv b'A.ofConv (fun _ _ => Commute.all _ _) := by
            apply Algebra.TensorProduct.ext'; intro v w; rfl
          rw [← AlgHom.comp_apply, hcomp_lift, lift_conjCoact]
        have hb'_eq : b'A = x⁻¹ * y₀ * x := by rw [← hconj_eq]; group
        change ψ ((1 : A) ⊗ₜ[k] Ideal.Quotient.mk I_B₀ a - (conjY₀ a) ⊗ₜ[k] (1 : B)) = 0
        rw [map_sub, sub_eq_zero]
        have hL : ψ ((1 : A) ⊗ₜ[k] Ideal.Quotient.mk I_B₀ a) = b'A.ofConv a := rfl
        have hR : ψ ((conjY₀ a) ⊗ₜ[k] (1 : B)) = x.ofConv (conjY₀ a) := rfl
        rw [hL, hR, hconjY₀_eval, hb'_eq]
      obtain ⟨m, hm⟩ := hnil
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
      exact ⟨m, hm⟩
    intro z
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨a₁, ha₁⟩ := h₁; obtain ⟨a₂, ha₂⟩ := h₂
      exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, map_add]⟩
    | tmul a b =>
      obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective b
      refine ⟨a * conjY₀ a', ?_⟩
      change Ideal.Quotient.mk Iy.radical ((a * conjY₀ a') ⊗ₜ[k] (1 : B)) =
        Ideal.Quotient.mk Iy.radical (a ⊗ₜ[k] Ideal.Quotient.mk I_B₀ a')
      rw [Ideal.Quotient.eq]
      have hdiff : (a * conjY₀ a') ⊗ₜ[k] (1 : B) - a ⊗ₜ[k] Ideal.Quotient.mk I_B₀ a' =
          (a ⊗ₜ[k] (1 : B)) * ((conjY₀ a') ⊗ₜ[k] (1 : B) - (1 : A) ⊗ₜ[k] Ideal.Quotient.mk I_B₀ a') := by
        rw [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, mul_one, one_mul]
      rw [hdiff]
      exact Ideal.mul_mem_left _ _ (by simpa using Submodule.neg_mem _ (hmem_rad a'))
  let J_F : Ideal A := RingHom.ker π₁.toRingHom
  have hJF_eq : ((A ⧸ J_F) ≃+* ((A ⊗[k] B) ⧸ Iy.radical)) :=
    (Ideal.quotientKerAlgEquivOfSurjective (f := π₁) hπ₁_surj).toRingEquiv
  have hJF_ne_top : J_F ≠ ⊤ := by
    intro htop
    have : Subsingleton ((A ⊗[k] B) ⧸ Iy.radical) := by
      have h1 : Subsingleton (A ⧸ J_F) := by
        rw [htop]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
      exact hJF_eq.symm.injective.subsingleton
    have hrad_top : Iy.radical = ⊤ := Ideal.Quotient.subsingleton_iff.mp this
    have h1 : (1 : A ⊗[k] B) ∈ Iy.radical := hrad_top ▸ Submodule.mem_top
    obtain ⟨m, hm⟩ := h1
    rw [one_pow] at hm
    exact hIy_ne_top (Ideal.eq_top_of_isUnit_mem Iy hm isUnit_one)
  -- Show that every `x ∈ G(k)` killing `J_F` lies in a finite union of left cosets `w * B₀(k)`.
  obtain ⟨cB₀, t₀, ht₀_T, ht₀_eq, ht₀_cent⟩ := hreg_of_fB b₀B hb₀_fB
  let c₀ : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) cB₀
  have hy₀s_eq : jordanSemisimple y₀ = (g₀ * c₀) * t₀ * (g₀ * c₀)⁻¹ := by
    have hb₀s : jordanSemisimple b₀A = c₀ * t₀ * c₀⁻¹ := by
      have hm := (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom I_B₀) b₀B).1
      change jordanSemisimple b₀A = kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) (jordanSemisimple b₀B) at hm
      have ht := congrArg (fun u => c₀ * u * c₀⁻¹) ht₀_eq
      dsimp only [c₀] at ht ⊢
      rw [← map_inv, ← map_mul, ← map_mul] at ht
      have hsimp : cB₀ * (cB₀⁻¹ * jordanSemisimple b₀B * cB₀) * cB₀⁻¹ = jordanSemisimple b₀B := by group
      rw [hsimp] at ht
      exact hm.trans ht
    have hconj_ss : jordanSemisimple (g₀ * b₀A * g₀⁻¹) = g₀ * jordanSemisimple b₀A * g₀⁻¹ := by
      have hm := (jordan_map_bialgHom (conjBialgEquiv g₀).toBialgHom b₀A).1
      have hpull : ∀ x : WithConv (A →ₐ[k] k),
          WithConv.toConv (x.ofConv.comp (conjBialgEquiv g₀).toBialgHom.toAlgHom) = g₀ * x * g₀⁻¹ := fun x => by
        apply WithConv.ofConv_injective; exact comp_conjAlgEquiv x g₀
      rw [hpull, hpull] at hm
      exact hm
    rw [hconj_ss, hb₀s]; group
  -- Finite set of `T(k)` elements conjugate to `t₀` in `G(k)`.
  have hfin_T : { t' : WithConv (A →ₐ[k] k) | KillsIdeal k A I_T t' ∧
      ∃ z : WithConv (A →ₐ[k] k), z⁻¹ * t₀ * z = t' }.Finite :=
    finite_torus_inter_conjugacyClass I_T hT_tor t₀
  let T_conj : Finset (WithConv (A →ₐ[k] k)) := hfin_T.toFinset
  let zWit : ∀ t' ∈ T_conj, WithConv (A →ₐ[k] k) := fun t' ht' =>
    (hfin_T.mem_toFinset.mp ht').2.choose
  have hzWit_spec : ∀ (t' : WithConv (A →ₐ[k] k)) (ht' : t' ∈ T_conj),
      (zWit t' ht')⁻¹ * t₀ * (zWit t' ht') = t' := fun t' ht' =>
    (hfin_T.mem_toFinset.mp ht').2.choose_spec
  obtain ⟨F_Ct, hFCt_mem, hFCt_coset⟩ := exists_finset_cosets_identityComponent (k := k) (centraliserSetIdeal k A {t₀})
  let W : Finset (WithConv (A →ₐ[k] k)) :=
    F_Ct.biUnion fun f => T_conj.attach.image fun t' => g₀ * c₀ * f * zWit t'.1 t'.2
  have hJF_cover : ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A J_F x →
      ∃ w ∈ W, KillsIdeal k A I_B₀ (w⁻¹ * x) := by
    intro x hx_JF
    let ψ_x : A ⊗[k] B →ₐ[k] k :=
      ((Ideal.Quotient.liftₐ J_F x.ofConv fun a ha => hx_JF a ha).comp
        (Ideal.quotientKerAlgEquivOfSurjective (f := π₁) hπ₁_surj).symm.toAlgHom).comp
        (Ideal.Quotient.mkₐ k Iy.radical)
    have hψx_x : ψ_x.comp Algebra.TensorProduct.includeLeft = x.ofConv := by
      apply AlgHom.ext; intro a
      change (Ideal.Quotient.liftₐ J_F x.ofConv (fun u hu => hx_JF u hu))
        ((Ideal.quotientKerAlgEquivOfSurjective (f := π₁) hπ₁_surj).symm (π₁ a)) = x.ofConv a
      have h1 : (Ideal.quotientKerAlgEquivOfSurjective (f := π₁) hπ₁_surj).symm (π₁ a) =
          Ideal.Quotient.mk J_F a := by
        apply (Ideal.quotientKerAlgEquivOfSurjective (f := π₁) hπ₁_surj).injective
        rw [AlgEquiv.apply_symm_apply]; rfl
      rw [h1]; rfl
    let b'B : WithConv (B →ₐ[k] k) := WithConv.toConv (ψ_x.comp Algebra.TensorProduct.includeRight)
    let b'A : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) b'B
    have hb'_eq : x⁻¹ * y₀ * x = b'A := by
      have hψx_Iy : ∀ z ∈ Iy, ψ_x z = 0 := fun z hz => by
        change (Ideal.Quotient.liftₐ J_F x.ofConv (fun u hu => hx_JF u hu))
          ((Ideal.quotientKerAlgEquivOfSurjective (f := π₁) hπ₁_surj).symm (Ideal.Quotient.mk Iy.radical z)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical hz), map_zero]
        exact map_zero _
      have hψx_μ : ψ_x.comp conjMap = y₀.ofConv := by
        apply AlgHom.ext; intro u
        have hmem : conjMap u - algebraMap k (A ⊗[k] B) (y₀.ofConv u) ∈ Iy := by
          have h1 : (⟨conjMap u, ⟨u, rfl⟩⟩ : R_im) - algebraMap k R_im (y₀.ofConv u) ∈
              RingHom.ker (ψ₀.comp R_im.val).toRingHom := by
            rw [RingHom.mem_ker]
            change ψ₀ (conjMap u - algebraMap k (A ⊗[k] B) (y₀.ofConv u)) = 0
            rw [map_sub, AlgHom.commutes]
            change ψ₀ (conjMap u) - y₀.ofConv u = 0
            rw [← AlgHom.comp_apply, hψ₀_μ, sub_self]
          exact Ideal.mem_map_of_mem _ h1
        have h0 := hψx_Iy _ hmem
        rw [map_sub, AlgHom.commutes, sub_eq_zero] at h0
        exact h0
      have hconj_eq : x * b'A * x⁻¹ = y₀ := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro u
        have hlift : ψ_x = Algebra.TensorProduct.lift x.ofConv b'B.ofConv (fun _ _ => Commute.all _ _) := by
          apply Algebra.TensorProduct.ext'; intro v w
          rw [Algebra.TensorProduct.lift_tmul, ← AlgHom.congr_fun hψx_x v]
          change ψ_x (v ⊗ₜ[k] w) = ψ_x (v ⊗ₜ[k] 1) * ψ_x (1 ⊗ₜ[k] w)
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have h1 := AlgHom.congr_fun hψx_μ u
        rw [AlgHom.comp_apply] at h1
        rw [← h1]
        change (x * b'A * x⁻¹).ofConv u = ψ_x ((Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) (conjCoact k A u))
        rw [hlift]
        have hcomp_lift : (Algebra.TensorProduct.lift x.ofConv b'B.ofConv (fun _ _ => Commute.all _ _)).comp
            (Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) =
            Algebra.TensorProduct.lift x.ofConv b'A.ofConv (fun _ _ => Commute.all _ _) := by
          apply Algebra.TensorProduct.ext'; intro v w; rfl
        rw [← AlgHom.comp_apply, hcomp_lift, lift_conjCoact]
      rw [← hconj_eq]; group
    -- Conjugate `(b'B)_s` inside `B₀` into `T`.
    let b'sB := jordanSemisimple b'B
    obtain ⟨J'', _, _, hJ''_split, hb's_J'', hJ''_dim⟩ :=
      exists_maximalTorus_mem_of_solvable_semisimple (A := B) hB₀_solv b'sB (isSemisimplePoint_jordanSemisimple b'B)
    have hJ''_tor : IsTorus k (Spec[k] (B ⧸ J'')) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJ''_split
    have hJ''_max : ∀ (K : Ideal B) [K.IsHopfIdeal k] [IsDomain (B ⧸ K)],
        IsTorus k (Spec[k] (B ⧸ K)) → K ≤ J'' → K = J'' := by
      intro K _ _ hKT hKle
      have hK_le_Q := (torus_rank_bound_and_bijection_of_solvable inclQ (fun b => hQ_ker b) K hKT).1
      have hJ''_eq_Q : algDim (B ⧸ J'') = algDim Q_B := by omega
      by_contra hne
      have hlt : algDim (B ⧸ J'') < algDim (B ⧸ K) := by
        let Jbar : Ideal (B ⧸ K) := Ideal.map (Ideal.Quotient.mk K) J''
        have hJb_ne_bot : Jbar ≠ ⊥ := by
          intro hbot; apply hne; apply le_antisymm hKle
          intro b hb
          have hm : Ideal.Quotient.mk K b ∈ Jbar := Ideal.mem_map_of_mem _ hb
          rw [hbot] at hm; exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hm)
        have hJb_ne_top : Jbar ≠ ⊤ := by
          intro htop
          have h1 : (1 : B ⧸ K) ∈ Jbar := htop ▸ Submodule.mem_top
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
          obtain ⟨b, hb, hb1⟩ := h1
          have hsub : b - 1 ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, hb1, sub_self])
          exact (Ideal.Quotient.nontrivial_iff.mp inferInstance)
            (Ideal.eq_top_of_isUnit_mem J'' (by simpa using Ideal.sub_mem J'' hb (hKle hsub)) isUnit_one)
        have _ : Algebra.FiniteType k (B ⧸ K) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k K) Ideal.Quotient.mk_surjective
        have hdim_lt := algDim_quotient_lt_of_ne_bot (k := k) (A := B ⧸ K) hJb_ne_bot hJb_ne_top
        rwa [algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hKle)] at hdim_lt
      omega
    obtain ⟨dB, hdB_eq⟩ := maximalTori_conjugate J'' ((isMaxTorusIdeal_iff _).2 ⟨hJ''_tor, hJ''_max⟩) J_T ((isMaxTorusIdeal_iff _).2 ⟨hJT_tor, hJT_max⟩)
    let t'B : WithConv (B →ₐ[k] k) := dB⁻¹ * b'sB * dB
    have ht'B_JT : KillsIdeal k B J_T t'B :=
      ((conj_hopfIdeal_properties dB J_T).2.2.2.1 b'sB).mp (hdB_eq ▸ hb's_J'')
    let dA : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) dB
    let t' : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) t'B
    have ht'_T : KillsIdeal k A I_T t' := fun a ha => ht'B_JT (Ideal.Quotient.mk I_B₀ a) (Ideal.mem_map_of_mem _ ha)
    have hdA_B₀ : KillsIdeal k A I_B₀ dA := fun a ha => by
      change dB.ofConv (Ideal.Quotient.mk I_B₀ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    -- Show `t' = (g₀ * c₀)⁻¹ * x * dA` conjugates `t₀` to `t'`.
    have ht'_conj : ((g₀ * c₀)⁻¹ * x * dA)⁻¹ * t₀ * ((g₀ * c₀)⁻¹ * x * dA) = t' := by
      have hb's_eq : jordanSemisimple b'A = x⁻¹ * jordanSemisimple y₀ * x := by
        have hm := (jordan_map_bialgHom (conjBialgEquiv x⁻¹).toBialgHom y₀).1
        have hpull : ∀ w : WithConv (A →ₐ[k] k),
            WithConv.toConv (w.ofConv.comp (conjBialgEquiv x⁻¹).toBialgHom.toAlgHom) = x⁻¹ * w * x := fun w => by
          have h1 := comp_conjAlgEquiv w x⁻¹
          rw [inv_inv] at h1
          exact WithConv.ofConv_injective h1
        rw [hpull, hpull, hb'_eq] at hm
        exact hm
      have hm' := (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom I_B₀) b'B).1
      change jordanSemisimple b'A = kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) b'sB at hm'
      have ht'eq : t' = dA⁻¹ * jordanSemisimple b'A * dA := by
        dsimp only [t', t'B, dA]
        rw [map_mul, map_mul, map_inv, ← hm']
      rw [ht'eq, hb's_eq, hy₀s_eq]; group
    have ht'_mem : t' ∈ T_conj := hfin_T.mem_toFinset.mpr ⟨ht'_T, ⟨(g₀ * c₀)⁻¹ * x * dA, ht'_conj⟩⟩
    -- Therefore `u := (g₀ * c₀)⁻¹ * x * dA * (zWit t' ht'_mem)⁻¹` lies in `C_G(t₀)(k)`.
    let z' := zWit t' ht'_mem
    let u : WithConv (A →ₐ[k] k) := (g₀ * c₀)⁻¹ * x * dA * z'⁻¹
    have hu_Ct : KillsIdeal k A (centraliserSetIdeal k A {t₀}) u := by
      rw [killsIdeal_centraliserSetIdeal_iff]
      intro y hy; rw [Set.mem_singleton_iff.mp hy]
      have hid : WithConv.toConv ((Algebra.ofId k k).comp t₀.ofConv) = t₀ := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
      rw [hid]
      have hz' := hzWit_spec t' ht'_mem
      calc u * t₀ * u⁻¹
          = (g₀ * c₀)⁻¹ * x * dA * (z'⁻¹ * t₀ * z') * ((g₀ * c₀)⁻¹ * x * dA)⁻¹ := by dsimp only [u]; group
        _ = (g₀ * c₀)⁻¹ * x * dA * t' * ((g₀ * c₀)⁻¹ * x * dA)⁻¹ := by rw [hz']
        _ = t₀ := by rw [← ht'_conj]; group
    obtain ⟨f, hf_F, hf_C0⟩ := hFCt_coset u hu_Ct
    -- Show `z'⁻¹ * (f⁻¹ * u) * z'` lies in `C_G(T)(k)` (because `z'` conjugates `C_G(t₀)°` to `C_G(t')° = C_G(T)`).
    have hz'fu_C : KillsIdeal k A I_C (z'⁻¹ * (f⁻¹ * u) * z') :=
      conj_centraliserSet_identityComponent_mem_centraliser I_T t₀ t' z' (f⁻¹ * u)
        ht'_T (hzWit_spec t' ht'_mem) ht₀_cent hf_C0
    refine ⟨g₀ * c₀ * f * z',
      Finset.mem_biUnion.mpr ⟨f, hf_F, Finset.mem_image.mpr ⟨⟨t', ht'_mem⟩, Finset.mem_attach _ _, rfl⟩⟩, ?_⟩
    have hprod : (g₀ * c₀ * f * z')⁻¹ * x = (z'⁻¹ * (f⁻¹ * u) * z') * dA⁻¹ := by
      dsimp only [u]; group
    rw [hprod]
    exact killsIdeal_mul_of_isHopfIdeal I_B₀ (fun a ha => hz'fu_C a (hB₀_le_C ha))
      (killsIdeal_inv_of_isHopfIdeal I_B₀ hdA_B₀)
  -- Conclude `⨅ w ∈ W, I_w ≤ J_F`, hence `algDim (A ⧸ J_F) ≤ algDim B`.
  let I_w : WithConv (A →ₐ[k] k) → Ideal A := fun w => Ideal.comap (leftTransAlgEquiv w).toRingHom I_B₀
  have hinf_le : (⨅ w ∈ W, I_w w) ≤ J_F := by
    intro a ha
    have hnil : IsNilpotent (Ideal.Quotient.mk J_F a) := by
      have _ : Algebra.FiniteType k (A ⧸ J_F) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J_F) Ideal.Quotient.mk_surjective
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let x : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k J_F))
      have hx_JF : KillsIdeal k A J_F x := fun u hu => by
        change φ (Ideal.Quotient.mk J_F u) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hu, map_zero]
      obtain ⟨w, hwW, hwx⟩ := hJF_cover x hx_JF
      have ha_w : a ∈ I_w w := (Ideal.mem_iInf.mp ha w |> fun h => Ideal.mem_iInf.mp h hwW)
      have h1 := AlgHom.congr_fun (comp_leftTransAlgHom (w⁻¹ * x) w) a
      rw [mul_inv_cancel_left] at h1
      exact h1.symm.trans (hwx (leftTransAlgHom w a) ha_w)
    have hJF_red : _root_.IsReduced (A ⧸ J_F) := by
      have hrad_red : _root_.IsReduced ((A ⊗[k] B) ⧸ Iy.radical) := by
        rw [isReduced_iff]; intro q ⟨m, hm⟩
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical Iy ⟨m, hm⟩)
      rw [isReduced_iff]; intro q hq
      exact hJF_eq.injective ((hq.map hJF_eq.toRingHom).eq_zero.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
  have hJF_dim_le : algDim (A ⧸ J_F) ≤ algDim B := by
    refine algDim_quotient_le_of_finset_inf_le (k := k) W I_w hJF_ne_top hinf_le (algDim B) fun w _ => ?_
    have heq : (A ⧸ I_w w) ≃+* B :=
      Ideal.quotientEquiv (I_w w) I_B₀ (leftTransAlgEquiv w).toRingEquiv
        (Ideal.map_comap_of_surjective _ (leftTransAlgEquiv w).surjective I_B₀).symm
    exact le_of_eq (algDim_eq_of_ringEquiv heq)
  -- Step 6: Dimension comparison forces `ker conjMap = ⊥`, so `conjMap` is injective.
  have hμ_inj : Function.Injective conjMap := by
    have hdim_tens : algDim (A ⊗[k] B) = algDim A + algDim B :=
      algDim_tensorProduct (k := k) (A := A) (B := B)
    have hdim_Iy : algDim ((A ⊗[k] B) ⧸ Iy) = algDim (A ⧸ J_F) := by
      rw [← algDim_quotient_radical Iy, ← algDim_eq_of_ringEquiv hJF_eq]
    have hdim_fib' : algDim (A ⊗[k] B) = algDim R_im + algDim ((A ⊗[k] B) ⧸ Iy) := hdim_fib
    have hdim_R_ge : algDim A ≤ algDim R_im := by omega
    change Function.Injective conjMap.toRingHom
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hker_ne
    have hker_ne_top : RingHom.ker conjMap.toRingHom ≠ ⊤ := by
      intro htop
      have h1 : (1 : A) ∈ RingHom.ker conjMap.toRingHom := htop ▸ Submodule.mem_top
      rw [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
    have hlt := algDim_quotient_lt_of_ne_bot (k := k) (A := A) hker_ne hker_ne_top
    have hker_eq : RingHom.ker conjMap.toRingHom = RingHom.ker conjMap.rangeRestrict.toRingHom := by
      ext a; simp [RingHom.mem_ker, Subtype.ext_iff]
    have heq_R : (A ⧸ RingHom.ker conjMap.toRingHom) ≃+* R_im :=
      ((Ideal.quotientEquivAlgOfEq k hker_eq).trans
        (Ideal.quotientKerAlgEquivOfSurjective (f := conjMap.rangeRestrict) conjMap.rangeRestrict_surjective)).toRingEquiv
    have hdim_ker : algDim (A ⧸ RingHom.ker conjMap.toRingHom) = algDim R_im :=
      algDim_eq_of_ringEquiv (A := A ⧸ RingHom.ker conjMap.toRingHom) (B := R_im) heq_R
    change algDim (A ⧸ RingHom.ker conjMap.toRingHom) < algDim A at hlt
    rw [hdim_ker] at hlt
    omega
  -- Step 7: Apply `exists_basicOpen_subset_range_algHom` + `forall_exists_conj_mem_borel_of_basicOpen`.
  obtain ⟨f_nz, hf_nz, hlift_open⟩ := exists_basicOpen_subset_range_algHom conjMap hμ_inj
  exact forall_exists_conj_mem_borel_of_basicOpen I_B₀ hB₀ hf_nz fun g' hg' => by
    obtain ⟨ψ, hψ⟩ := hlift_open g'.ofConv hg'
    let h : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp Algebra.TensorProduct.includeLeft)
    let bB : WithConv (B →ₐ[k] k) := WithConv.toConv (ψ.comp Algebra.TensorProduct.includeRight)
    let bA : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₀) bB
    have hbA_B₀ : KillsIdeal k A I_B₀ bA := fun a ha => by
      change bB.ofConv (Ideal.Quotient.mk I_B₀ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hconj_g : h * bA * h⁻¹ = g' := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      have hlift : ψ = Algebra.TensorProduct.lift h.ofConv bB.ofConv (fun _ _ => Commute.all _ _) := by
        apply Algebra.TensorProduct.ext'; intro v w
        rw [Algebra.TensorProduct.lift_tmul]
        change ψ (v ⊗ₜ[k] w) = ψ (v ⊗ₜ[k] 1) * ψ (1 ⊗ₜ[k] w)
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have h1 := AlgHom.congr_fun hψ a
      rw [← h1, AlgHom.comp_apply]
      change (h * bA * h⁻¹).ofConv a = ψ ((Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) (conjCoact k A a))
      rw [hlift]
      have hcomp_lift : (Algebra.TensorProduct.lift h.ofConv bB.ofConv (fun _ _ => Commute.all _ _)).comp
          (Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k I_B₀)) =
          Algebra.TensorProduct.lift h.ofConv bA.ofConv (fun _ _ => Commute.all _ _) := by
        apply Algebra.TensorProduct.ext'; intro v w; rfl
      rw [← AlgHom.comp_apply, hcomp_lift, lift_conjCoact]
    refine ⟨h, ?_⟩
    rw [← hconj_g, show h⁻¹ * (h * bA * h⁻¹) * h = bA by group]
    exact hbA_B₀

/-- **Theorem (2) — Every semisimple element of a connected linear algebraic group lies in a
maximal torus**: for any connected linear algebraic group `G = Spec A` over an algebraically closed
field `k` and any semisimple element `s ∈ G(k)`, there exists a maximal torus `I_T` of `G` with
`KillsIdeal k A I_T s`. -/
theorem exists_maximalTorus_mem_of_isSemisimple {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (s : WithConv (A →ₐ[k] k)) (hs : IsSemisimplePoint s) :
    ∃ (I_T : Ideal A) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_T)),
      IsTorus k (Spec[k] (A ⧸ I_T)) ∧
      KillsIdeal k A I_T s ∧
      ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        IsTorus k (Spec[k] (A ⧸ J)) → J ≤ I_T → J = I_T := by
  classical
  -- Pick a Borel `I_B` (containing `1`) and conjugate `s` into `B(k)` via `exists_conj_mem_borel`.
  let I_triv : Ideal A := RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom
  have htriv_hopf : I_triv.IsHopfIdeal k := isHopfIdeal_ker_bialgHom (Bialgebra.counitBialgHom k A)
  have hcounit_surj : Function.Surjective (Bialgebra.counitAlgHom k A) :=
    fun c => ⟨algebraMap k A c, (Bialgebra.counitAlgHom k A).commutes c⟩
  have htriv_dom : IsDomain (A ⧸ I_triv) :=
    Function.Injective.isDomain
      (Ideal.quotientKerAlgEquivOfSurjective (f := Bialgebra.counitAlgHom k A) hcounit_surj).toRingHom
      (Ideal.quotientKerAlgEquivOfSurjective (f := Bialgebra.counitAlgHom k A) hcounit_surj).injective
  have htriv_solv : Group.IsSolvable (WithConv ((A ⧸ I_triv) →ₐ[k] k)) := by
    have _ : Subsingleton (WithConv ((A ⧸ I_triv) →ₐ[k] k)) := ⟨fun f g => by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      have ha : Ideal.Quotient.mk I_triv a = algebraMap k (A ⧸ I_triv) (Coalgebra.counit (R := k) a) := by
        change Ideal.Quotient.mk I_triv a = Ideal.Quotient.mk I_triv (algebraMap k A (Coalgebra.counit (R := k) a))
        rw [Ideal.Quotient.eq]
        change Coalgebra.counit (R := k) (a - algebraMap k A (Coalgebra.counit (R := k) a)) = 0
        rw [map_sub, Bialgebra.counit_algebraMap, sub_self]
      rw [ha, AlgHom.commutes, AlgHom.commutes]⟩
    exact Group.isSolvable_of_comm (fun a b => Subsingleton.elim _ _)
  obtain ⟨I_B, hB, _⟩ := exists_borelIdeal_le_of_solvable I_triv htriv_solv
  have hB_hopf : I_B.IsHopfIdeal k := hB.1
  have hB_dom : IsDomain (A ⧸ I_B) := hB.2.1
  have hB_solv : Group.IsSolvable (WithConv ((A ⧸ I_B) →ₐ[k] k)) := hB.2.2.1
  obtain ⟨h, hh⟩ := exists_conj_mem_borel I_B hB s
  let s' : WithConv (A →ₐ[k] k) := h⁻¹ * s * h
  have hs'_ss : IsSemisimplePoint s' := by
    have h1 := isSemisimplePoint_kPointsPullHom (conjBialgEquiv h⁻¹).toBialgHom hs
    have heq : kPointsPullHom (k := k) (conjBialgEquiv h⁻¹).toBialgHom s = s' := by
      have h2 := comp_conjAlgEquiv s h⁻¹
      rw [inv_inv] at h2
      exact WithConv.ofConv_injective h2
    rwa [heq] at h1
  let s'B : WithConv ((A ⧸ I_B) →ₐ[k] k) :=
    WithConv.toConv (Ideal.Quotient.liftₐ I_B s'.ofConv fun a ha => hh a ha)
  have _ : Algebra.FiniteType k (A ⧸ I_B) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B) Ideal.Quotient.mk_surjective
  have hs'B_ss : IsSemisimplePoint s'B := by
    have hpull : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) s'B = s' := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
    have hm := (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom I_B) s'B).1
    have h1 : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) (jordanSemisimple s'B) =
        kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) s'B := by
      change WithConv.toConv ((jordanSemisimple s'B).ofConv.comp (Bialgebra.Quotient.mkBialgHom I_B).toAlgHom) = _
      rw [← hm]
      change jordanSemisimple (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) s'B) = _
      rw [hpull]
      exact hs'_ss.symm
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (AlgHom.congr_fun (congrArg WithConv.ofConv h1) a).symm
  obtain ⟨J_T, _, _, hJT_split, hs'B_JT, _⟩ :=
    exists_maximalTorus_mem_of_solvable_semisimple (A := A ⧸ I_B) hB_solv s'B hs'B_ss
  -- Pull `J_T` back to a torus `I_S` of `A` containing `s'`, enlarge to a maximal torus `I_T₀`, and conjugate by `h`.
  let I_S : Ideal A := Ideal.comap (Ideal.Quotient.mk I_B) J_T
  let φS : A →ₐc[k] ((A ⧸ I_B) ⧸ J_T) :=
    (Bialgebra.Quotient.mkBialgHom J_T).comp (Bialgebra.Quotient.mkBialgHom I_B)
  have hkerS : RingHom.ker φS.toAlgHom.toRingHom = I_S := by ext a; exact Ideal.Quotient.eq_zero_iff_mem
  have hIS_hopf : I_S.IsHopfIdeal k := hkerS ▸ isHopfIdeal_ker_bialgHom φS
  let eS_alg : (A ⧸ I_S) ≃ₐ[k] ((A ⧸ I_B) ⧸ J_T) :=
    (Ideal.quotientEquivAlgOfEq k hkerS.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := φS.toAlgHom)
        (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
  have hIS_dom : IsDomain (A ⧸ I_S) := Function.Injective.isDomain eS_alg.toRingHom eS_alg.injective
  let eS : (A ⧸ I_S) ≃ₐc[k] ((A ⧸ I_B) ⧸ J_T) :=
    { __ := eS_alg
      map_smul' := map_smul eS_alg
      counit_comp := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Coalgebra.counit (R := k) (φS a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk I_S a)
        rw [Bialgebra.Quotient.counit_mk]; exact LinearMap.congr_fun φS.counit_comp a
      map_comp_comul := by
        apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        simp only [LinearMap.comp_apply]
        change TensorProduct.map eS_alg.toLinearMap eS_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_S a)) = Coalgebra.comul (R := k) (φS a)
        rw [Bialgebra.Quotient.comul_mk]
        have hc : TensorProduct.map eS_alg.toLinearMap eS_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_S).toLinearMap (Ideal.Quotient.mkₐ k I_S).toLinearMap =
            TensorProduct.map φS.toLinearMap φS.toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        change (TensorProduct.map eS_alg.toLinearMap eS_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_S).toLinearMap (Ideal.Quotient.mkₐ k I_S).toLinearMap)
              (Coalgebra.comul (R := k) a) = _
        rw [hc]
        exact LinearMap.congr_fun φS.map_comp_comul a }
  obtain ⟨rS, ⟨eDS⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k)
    ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJT_split)
  have hIS_tor : IsTorus k (Spec[k] (A ⧸ I_S)) :=
    (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eS.trans eDS))
  obtain ⟨I_T₀, hT₀_hopf, hT₀_dom, hT₀_tor, hT₀_le, hT₀_max⟩ := exists_maximalTorus_le I_S hIS_tor
  have hs'_T₀ : KillsIdeal k A I_T₀ s' := fun a ha => hs'B_JT (Ideal.Quotient.mk I_B a) (hT₀_le ha)
  -- Conjugate `I_T₀` by `h` (`I_T := comap (conjAlgEquiv h) I_T₀`): `KillsIdeal I_T s ↔ KillsIdeal I_T₀ (h⁻¹ * s * h)`.
  obtain ⟨hIT_hopf, hIT_dom, _, hIT_kills, _, hIT_tor_imp⟩ := conj_hopfIdeal_properties h I_T₀
  let I_T : Ideal A := Ideal.comap (conjAlgEquiv h).toRingHom I_T₀
  refine ⟨I_T, hIT_hopf, hIT_dom, hIT_tor_imp hT₀_tor, (hIT_kills s).mpr hs'_T₀, ?_⟩
  intro J _ _ hJ_tor hJ_le
  obtain ⟨hJ₀_hopf, hJ₀_dom, _, _, _, hJ₀_tor_imp⟩ := conj_hopfIdeal_properties h⁻¹ J
  let J₀ : Ideal A := Ideal.comap (conjAlgEquiv h⁻¹).toRingHom J
  have hJ₀_le : J₀ ≤ I_T₀ := fun a ha => by
    have h1 := hJ_le ha
    change conjAlgEquiv h (conjAlgEquiv h⁻¹ a) ∈ I_T₀ at h1
    rwa [conjAlgEquiv_apply_inv] at h1
  have hJ₀_eq : J₀ = I_T₀ := hT₀_max J₀ (hJ₀_tor_imp hJ_tor) hJ₀_le
  apply le_antisymm hJ_le
  intro a ha
  have h1 : conjAlgEquiv h a ∈ J₀ := hJ₀_eq.symm ▸ ha
  change conjAlgEquiv h⁻¹ (conjAlgEquiv h a) ∈ J at h1
  rwa [conjAlgEquiv_inv_apply] at h1

/-! ### Theorem (1) in `ClosedSubgroupScheme` Form -/

omit [IsAlgClosed k] in
/-- Helper: mutually contained closed subgroup schemes of `Spec A` over `k` have isomorphic
group-scheme carriers and identical `T`-point subgroups. -/
lemma closedSubgroupScheme_iso_of_le_and_le {A : Type u} [CommRing A] [HopfAlgebra k A]
    {H₁ H₂ : ClosedSubgroupScheme (Spec[k] A)}
    (h12 : H₁ ≤ H₂) (h21 : H₂ ≤ H₁) :
    ∃ (e : H₁.carrier ≅ H₂.carrier), IsMonHom e.hom ∧ IsMonHom e.inv ∧
      (∀ T, H₁.pointsSubgroup T = H₂.pointsSubgroup T) := by
  let e : H₁.carrier ≅ H₂.carrier :=
    { hom := ClosedSubgroupScheme.factor h12
      inv := ClosedSubgroupScheme.factor h21
      hom_inv_id := by
        have : Mono H₁.incl.left := inferInstance
        ext1; apply (cancel_mono H₁.incl.left).mp
        simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
        have h1 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h21)
        have h2 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h12)
        rw [Over.comp_left] at h1 h2
        rw [h1, h2]
      inv_hom_id := by
        have : Mono H₂.incl.left := inferInstance
        ext1; apply (cancel_mono H₂.incl.left).mp
        simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
        have h1 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h12)
        have h2 := congrArg Over.Hom.left (ClosedSubgroupScheme.factor_comp_incl h21)
        rw [Over.comp_left] at h1 h2
        rw [h1, h2] }
  refine ⟨e, inferInstance, inferInstance, fun T => ?_⟩
  ext p; constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q ≫ e.hom, ?_⟩
    change (q ≫ e.hom) ≫ H₂.incl = q ≫ H₁.incl
    rw [Category.assoc, ClosedSubgroupScheme.factor_comp_incl h12]
  · rintro ⟨q, rfl⟩
    refine ⟨q ≫ e.inv, ?_⟩
    change (q ≫ e.inv) ≫ H₁.incl = q ≫ H₂.incl
    rw [Category.assoc, ClosedSubgroupScheme.factor_comp_incl h21]

/-- **Theorem (1) (`ClosedSubgroupScheme` form)**: in any connected affine algebraic group
`G = Spec A` over an algebraically closed field `k`, any two maximal tori `T₁, T₂` (as
`ClosedSubgroupScheme`s) are conjugate by a `k`-point `g ∈ G(k)`, both on `k`-points and
scheme-theoretically (`T₂.incl` equals `T₁.incl ≫ conjBy g` up to isomorphism of carriers). -/
theorem maximalTori_conjugate_closedSubgroupScheme {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (T₁ T₂ : ClosedSubgroupScheme (Spec[k] A))
    (hT₁ : T₁.IsMaximalTorus k) (hT₂ : T₂.IsMaximalTorus k) :
    ∃ g : Points (Spec[k] A) (baseSpec k),
      (∀ x : Points (Spec[k] A) (baseSpec k),
        x ∈ T₂.pointsSubgroup (baseSpec k) ↔ g⁻¹ * x * g ∈ T₁.pointsSubgroup (baseSpec k)) ∧
      (∀ (T : Over (Spec ↧k)) (x : Points (Spec[k] A) T),
        x ∈ T₂.pointsSubgroup T ↔
          x ≫ conjBy (mapPoints (Spec[k] A) (baseSpecIsoUnit k).inv g⁻¹) ∈
            T₁.pointsSubgroup T) := by
  classical
  -- Extract Hopf ideals `I₁, I₂` with `T_i ≃ ofHopfIdeal k A I_i` and transfer maximal-torus property.
  have hto_ideal : ∀ (T : ClosedSubgroupScheme (Spec[k] A)),
      T.IsMaximalTorus k →
      ∃ (I : Ideal A) (_ : I.IsHopfIdeal k) (_ : IsDomain (A ⧸ I)),
        IsTorus k (Spec[k] (A ⧸ I)) ∧
        (∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
          IsTorus k (Spec[k] (A ⧸ J)) → J ≤ I → J = I) ∧
        (∀ S, T.pointsSubgroup S = (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup S) := by
    intro T ⟨hT_tor, hT_max⟩
    obtain ⟨I, hI_hopf, hTI, hIT⟩ := ClosedSubgroupScheme.exists_ofHopfIdeal_equiv T
    obtain ⟨e, he_hom, he_inv, hpts⟩ := closedSubgroupScheme_iso_of_le_and_le hTI hIT
    have hI_split : IsSplitTorus k (Spec[k] (A ⧸ I)) := by
      obtain ⟨r, eT, heT⟩ := (isTorus_iff_isSplitTorus_of_isAlgClosed T.carrier).mp hT_tor
      have : IsMonHom eT.hom := heT
      refine ⟨r, e.symm ≪≫ eT, ?_⟩
      change IsMonHom (e.inv ≫ eT.hom); infer_instance
    have hI_tor : IsTorus k (Spec[k] (A ⧸ I)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hI_split
    obtain ⟨r, ⟨eD⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hI_tor
    have hI_dom : IsDomain (A ⧸ I) :=
      Function.Injective.isDomain eD.toAlgEquiv.toRingEquiv.toRingHom eD.injective
    refine ⟨I, hI_hopf, hI_dom, hI_tor, ?_, hpts⟩
    intro J _ _ hJ_tor hJ_le
    have hT_le_J : T ≤ ClosedSubgroupScheme.ofHopfIdeal k A J :=
      hTI.trans ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I J).mpr hJ_le)
    have hJ_le_T : ClosedSubgroupScheme.ofHopfIdeal k A J ≤ T :=
      hT_max (ClosedSubgroupScheme.ofHopfIdeal k A J) hJ_tor hT_le_J
    have hI_le_J : I ≤ J :=
      (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff J I).mp (hJ_le_T.trans hTI)
    exact le_antisymm hJ_le hI_le_J
  obtain ⟨I₁, hI₁_hopf, hI₁_dom, hI₁_tor, hI₁_max, hpts₁⟩ := hto_ideal T₁ hT₁
  obtain ⟨I₂, hI₂_hopf, hI₂_dom, hI₂_tor, hI₂_max, hpts₂⟩ := hto_ideal T₂ hT₂
  obtain ⟨gA, hgA⟩ := maximalTori_conjugate I₂ ((isMaxTorusIdeal_iff _).2 ⟨hI₂_tor, hI₂_max⟩) I₁ ((isMaxTorusIdeal_iff _).2 ⟨hI₁_tor, hI₁_max⟩)
  let g : Points (Spec[k] A) (baseSpec k) :=
    affinePointsEquiv (R := k) (A := A) (T := k) gA
  let gInvU : kPoints (Spec[k] A) :=
    mapPoints (Spec[k] A) (baseSpecIsoUnit k).inv g⁻¹
  have htoUnit_gInv : CartesianMonoidalCategory.toUnit (baseSpec k) ≫ gInvU = g⁻¹ := by
    have h1 : CartesianMonoidalCategory.toUnit (baseSpec k) = (baseSpecIsoUnit k).hom :=
      Subsingleton.elim _ _
    dsimp only [gInvU, mapPoints, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [h1, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hconj_left : (conjBy gInvU).left = Spec.map (CommRingCat.ofHom (conjAlgEquiv gA⁻¹).toRingHom) := by
    rw [← specMap_comorph (conjBy gInvU)]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    have hnil : IsNilpotent (comorph (conjBy gInvU) a - conjAlgEquiv gA⁻¹ a) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
      let xA : WithConv (A →ₐ[k] k) := WithConv.toConv φ
      let x : Points (Spec[k] A) (baseSpec k) :=
        affinePointsEquiv (R := k) (A := A) (T := k) xA
      have h1 : x ≫ conjBy gInvU = affinePointsEquiv (R := k) (A := A) (T := k) (gA⁻¹ * xA * gA) := by
        rw [comp_conjBy, htoUnit_gInv, inv_inv]
        have hg_inv : g⁻¹ = affinePointsEquiv (R := k) (A := A) (T := k) gA⁻¹ :=
          (map_inv (affinePointsEquiv (R := k) (A := A) (T := k)) gA).symm
        rw [hg_inv, ← map_mul, ← map_mul]
      have h2 : (x ≫ conjBy gInvU).left =
          Spec.map (CommRingCat.ofHom (xA.ofConv.comp (comorph (conjBy gInvU)).toAlgHom).toRingHom) := by
        rw [Over.comp_left, ← specMap_comorph (conjBy gInvU)]
        change Spec.map (CommRingCat.ofHom xA.ofConv.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (comorph (conjBy gInvU)).toAlgHom.toRingHom) = _
        rw [← Spec.map_comp]; rfl
      have h3 : (affinePointsEquiv (R := k) (A := A) (T := k) (gA⁻¹ * xA * gA)).left =
          Spec.map (CommRingCat.ofHom (gA⁻¹ * xA * gA).ofConv.toRingHom) := rfl
      have h4 : Spec.map (CommRingCat.ofHom (xA.ofConv.comp (comorph (conjBy gInvU)).toAlgHom).toRingHom) =
          Spec.map (CommRingCat.ofHom (gA⁻¹ * xA * gA).ofConv.toRingHom) :=
        h2.symm.trans ((congrArg Over.Hom.left h1).trans h3)
      have h5 := congrArg (fun f => (Spec.preimage f).hom a) h4
      rw [Spec.preimage_map, Spec.preimage_map] at h5
      have h6 := AlgHom.congr_fun (comp_conjAlgEquiv xA gA⁻¹) a
      rw [inv_inv] at h6
      rw [map_sub, sub_eq_zero]
      exact h5.trans h6.symm
    exact sub_eq_zero.mp hnil.eq_zero
  have hcomp_conj : ∀ (T : Over (Spec ↧k)) (x : Points (Spec[k] A) T),
      x ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I₂).pointsSubgroup T ↔
        x ≫ conjBy gInvU ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I₁).pointsSubgroup T := by
    intro T x
    rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_iff,
      ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_iff, ← hgA]
    have hpull_conj : ∀ a : A,
        ClosedSubgroupScheme.sectionsPullback (ClosedSubgroupScheme.affineLeft (x ≫ conjBy gInvU)) a =
          ClosedSubgroupScheme.sectionsPullback (ClosedSubgroupScheme.affineLeft x) (conjAlgEquiv gA⁻¹ a) := fun a => by
      have hleft : ClosedSubgroupScheme.affineLeft (x ≫ conjBy gInvU) =
          ClosedSubgroupScheme.affineLeft x ≫ Spec.map (CommRingCat.ofHom (conjAlgEquiv gA⁻¹).toRingHom) := by
        change (x ≫ conjBy gInvU).left = x.left ≫ _
        rw [Over.comp_left, hconj_left]
      rw [hleft, ClosedSubgroupScheme.sectionsPullback_comp_map]
      rfl
    constructor
    · intro h a ha
      rw [hpull_conj a]
      refine h (conjAlgEquiv gA⁻¹ a) ?_
      change conjAlgEquiv gA (conjAlgEquiv gA⁻¹ a) ∈ I₁
      rwa [conjAlgEquiv_apply_inv]
    · intro h a ha
      have h1 := h (conjAlgEquiv gA a) ha
      rw [hpull_conj, conjAlgEquiv_inv_apply] at h1
      exact h1
  refine ⟨g, fun x => ?_, fun T x => ?_⟩
  · rw [hpts₂, hpts₁, hcomp_conj (baseSpec k) x]
    have hx_conj : x ≫ conjBy gInvU = g⁻¹ * x * g := by
      rw [comp_conjBy, htoUnit_gInv, inv_inv]
    rw [hx_conj]
  · rw [hpts₂, hpts₁, hcomp_conj T x]

/-- **Theorem (1) (`ClosedSubgroupScheme.IsMaximalSplitTorus` form)**: over `k = k̄`, any two
maximal split tori `T₁, T₂` of a connected affine algebraic group `G = Spec A` are conjugate. -/
theorem maximalSplitTori_conjugate_closedSubgroupScheme {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (T₁ T₂ : ClosedSubgroupScheme (Spec[k] A))
    (hT₁ : T₁.IsMaximalSplitTorus k) (hT₂ : T₂.IsMaximalSplitTorus k) :
    ∃ g : Points (Spec[k] A) (baseSpec k),
      (∀ x : Points (Spec[k] A) (baseSpec k),
        x ∈ T₂.pointsSubgroup (baseSpec k) ↔ g⁻¹ * x * g ∈ T₁.pointsSubgroup (baseSpec k)) ∧
      (∀ (T : Over (Spec ↧k)) (x : Points (Spec[k] A) T),
        x ∈ T₂.pointsSubgroup T ↔
          x ≫ conjBy (mapPoints (Spec[k] A) (baseSpecIsoUnit k).inv g⁻¹) ∈
            T₁.pointsSubgroup T) :=
  maximalTori_conjugate_closedSubgroupScheme T₁ T₂
    ((ClosedSubgroupScheme.isMaximalTorus_iff_isMaximalSplitTorus T₁).mpr hT₁)
    ((ClosedSubgroupScheme.isMaximalTorus_iff_isMaximalSplitTorus T₂).mpr hT₂)

end CoveringTheoremAndSemisimpleInTorus

end GroupScheme
end AlgebraicGeometry
