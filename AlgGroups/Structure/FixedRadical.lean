import AlgGroups.Structure.SemisimpleAut

/-!
# The unipotent radical of `(G^σ)°` lies in every `σ`-stable Borel subgroup

`k` is an algebraically closed field, `G = Spec A` a connected affine algebraic group and `e` a
bialgebra automorphism of `A` with `(e^*)ⁿ = id` on `G(k)`, `(n : k) ≠ 0`; `σ = e`.

* `exists_monoidHom_units_extend`, `exists_monoidHom_twist`: homomorphisms to `kˣ` extend from
  subgroups, and a twisted form.
* `killsIdeal_unipotentRadicalIdeal_pullPts`, `killsIdeal_fixedRadicalIdeal_conj`: the unipotent
  radical is stable under automorphisms; `R_u((G^σ)°)(k)` is normalised by `G(k)^σ`.
* `exists_twist_comodule`, `exists_linCut_twist`: the twist `τ^σ` of a representation, and the
  direct sum `τ ⊕ τ^σ`, in which the condition `τ(σ^* g) w = τ(g) w` is linear.
* `exists_unipotent_twist_eq`: vanishing of `H¹(⟨σ⟩, B_u(k))` for a stable connected solvable `B`.
* `exists_fixed_conj_into_stable_borel`: a connected solvable subgroup fixed pointwise by `σ` is
  conjugate into a given `σ`-stable Borel subgroup by a `σ`-fixed element of `G(k)`.
* `fixedRadicalInStableBorels_of_hasInvariantEigenReps`: `FixedRadicalInStableBorels k σ`, given
  `HasInvariantEigenReps k σ I_B` for every `σ`-stable Borel subgroup.

The hypothesis `HasInvariantEigenReps` (finitely many representations with `B`-eigenvectors of
`σ`-invariant character detecting the trivial class of `H¹(⟨σ⟩, B(k))`) is proved for `G` reductive
in `AlgGroups.Structure.InvariantEigenReps`.

Reference: R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80
(1968), §§7–8.
-/

universe u


theorem zpow_surj_units (k : Type u) [Field k] [IsAlgClosed k] {n : ℤ} (hn : n ≠ 0) (a : kˣ) :
    ∃ b : kˣ, b ^ n = a := by
  have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) hpos
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hpos.ne'] at hz
    exact a.ne_zero hz.symm
  let u : kˣ := Units.mk0 z hz0
  have hu : u ^ n.natAbs = a := Units.ext (by simpa [u] using hz)
  rcases Int.natAbs_eq n with h | h
  · exact ⟨u, by rw [h, zpow_natCast] at *; simpa [← h] using hu⟩
  · refine ⟨u⁻¹, ?_⟩
    have : n = -(n.natAbs : ℤ) := h
    rw [this, zpow_neg, zpow_natCast, inv_pow, inv_inv, hu]

noncomputable instance divAddUnits (k : Type u) [Field k] [IsAlgClosed k] :
    IsDivisibleBy (Additive kˣ) ℤ :=
  AddCommGroup.isDivisibleBy_of_zsmul_top_eq (Additive kˣ) (fun {n} hn => by
    rw [eq_top_iff]
    intro a _
    obtain ⟨b, hb⟩ := zpow_surj_units k hn (Additive.toMul a)
    exact ⟨Additive.ofMul b, trivial, by simpa using congrArg Additive.ofMul hb⟩)

theorem exists_addHom_extend {X A : Type u} [AddCommGroup X] [AddCommGroup A] [IsDivisibleBy A ℤ]
    (M : AddSubgroup X) (g : M →+ A) : ∃ G : X →+ A, ∀ x : M, G x = g x := by
  haveI : IsDivisibleBy A ℕ := ⟨fun a {n} hn => by
    obtain ⟨m, hm⟩ := IsDivisibleBy.exists_div (α := ℤ) a (n := (n : ℤ)) (by exact_mod_cast hn)
    exact ⟨m, by simpa using hm⟩⟩
  obtain ⟨G, hG⟩ := (Module.Baer.of_isDivisibleBy A).extension_property_addMonoidHom
    M.subtype M.subtype_injective g
  exact ⟨G, fun x => DFunLike.congr_fun hG x⟩

theorem exists_monoidHom_units_extend (k : Type u) [Field k] [IsAlgClosed k] {X : Type u}
    [AddCommGroup X] (M : AddSubgroup X) (f : Multiplicative M →* kˣ) :
    ∃ F : Multiplicative X →* kˣ, ∀ x : M, F (Multiplicative.ofAdd (x : X)) = f (Multiplicative.ofAdd x) := by
  let g : M →+ Additive kˣ :=
    { toFun := fun x => Additive.ofMul (f (Multiplicative.ofAdd x))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  obtain ⟨G, hG⟩ := exists_addHom_extend M g
  refine ⟨{ toFun := fun x => Additive.toMul (G (Multiplicative.toAdd x))
            map_one' := by simp
            map_mul' := fun x y => by simp }, fun x => ?_⟩
  exact congrArg Additive.toMul (hG x)

theorem exists_monoidHom_twist (k : Type u) [Field k] [IsAlgClosed k] {X : Type u} [AddCommGroup X]
    (X' : AddSubgroup X) (θ : X →+ X) (hθ : ∀ x ∈ X', θ x ∈ X') (t : Multiplicative X →* kˣ)
    (ht : ∀ x ∈ X', θ x = x → t (Multiplicative.ofAdd x) = 1) :
    ∃ s : Multiplicative X →* kˣ, ∀ x ∈ X',
      t (Multiplicative.ofAdd x) = s (Multiplicative.ofAdd (θ x)) / s (Multiplicative.ofAdd x) := by
  let tA : X →+ Additive kˣ :=
    { toFun := fun x => Additive.ofMul (t (Multiplicative.ofAdd x))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  let φ : X' →+ X := (θ - AddMonoidHom.id X).comp X'.subtype
  let ψ : X' →+ φ.range := φ.rangeRestrict
  have hψ : Function.Surjective ψ := φ.rangeRestrict_surjective
  have hker : ψ.ker ≤ (tA.comp X'.subtype).ker := by
    intro x hx
    have h1 : φ x = 0 := by
      have := congrArg Subtype.val (show ψ x = 0 from hx)
      simpa [ψ] using this
    have h2 : θ (x : X) = x := by
      have : θ (x : X) - x = 0 := by simpa [φ] using h1
      exact sub_eq_zero.mp this
    have := ht x x.2 h2
    show tA (x : X) = 0
    exact congrArg Additive.ofMul this
  let t' : φ.range →+ Additive kˣ := (AddMonoidHom.liftOfSurjective ψ hψ) ⟨tA.comp X'.subtype, hker⟩
  have ht' : ∀ x : X', t' (ψ x) = tA x := fun x => by simp [t']
  obtain ⟨G, hG⟩ := exists_addHom_extend φ.range t'
  refine ⟨{ toFun := fun x => Additive.toMul (G (Multiplicative.toAdd x))
            map_one' := by simp
            map_mul' := fun x y => by simp }, fun x hx => ?_⟩
  have hx' : (ψ ⟨x, hx⟩ : X) = θ x - x := rfl
  have e : G (θ x) - G x = tA x := by
    have h1 := hG (ψ ⟨x, hx⟩)
    rw [ht', hx', map_sub] at h1
    exact h1
  show t (Multiplicative.ofAdd x) = Additive.toMul (G (θ x)) / Additive.toMul (G x)
  have := congrArg Additive.toMul e
  simpa [div_eq_iff_eq_mul, sub_eq_iff_eq_add, tA] using this.symm


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

attribute [local instance] finiteType_quotient


/-- Key step: the unipotent radical ideal is contained in its preimage under any bialgebra
automorphism. -/
lemma unipotentRadicalIdeal_le_comap_bialgEquiv {C : Type u} [CommRing C] [HopfAlgebra k C]
    [Algebra.FiniteType k C] [_root_.IsReduced C] (ε : C ≃ₐc[k] C) :
    unipotentRadicalIdeal k C ≤ Ideal.comap (ε : C →+* C) (unipotentRadicalIdeal k C) := by
  obtain ⟨hdom, hnorm, hunip, hmax⟩ := unipotentRadical_spec (k := k) (A := C)
  obtain ⟨hJ, ⟨eq⟩⟩ := comap_bialgEquiv_spec ε (unipotentRadicalIdeal k C)
  have hdomJ : IsDomain (C ⧸ Ideal.comap (ε : C →+* C) (unipotentRadicalIdeal k C)) :=
    Function.Injective.isDomain eq.toAlgEquiv.toRingEquiv.toRingHom eq.toAlgEquiv.injective
  have hredJ : _root_.IsReduced (C ⧸ Ideal.comap (ε : C →+* C) (unipotentRadicalIdeal k C)) := inferInstance
  have hnormJ : (ClosedSubgroupScheme.ofHopfIdeal k C (Ideal.comap (ε : C →+* C) (unipotentRadicalIdeal k C))).IsNormal := by
    apply isNormal_ofHopfIdeal_of_conj
    intro g x hx
    rw [killsIdeal_comap_bialgEquiv_iff] at hx ⊢
    have h := killsIdeal_conj_of_isNormal (unipotentRadicalIdeal k C) hnorm (pullPts ε.symm.toBialgHom k g) hx
    simpa [map_mul, map_inv] using h
  have hunipJ : IsUnipotent k (ClosedSubgroupScheme.ofHopfIdeal k C (Ideal.comap (ε : C →+* C) (unipotentRadicalIdeal k C))).carrier := by
    have hV : IsUnipotent k ((Spec ↧(C ⧸ unipotentRadicalIdeal k C)).asOver (Spec ↧k)) := hunip
    have : IsClosedImmersion (ofBialgHom eq.symm.toBialgHom).left :=
      isClosedImmersion_ofBialgHom_of_surjective _ eq.symm.surjective
    have hW : IsUnipotent k ((Spec ↧(C ⧸ Ideal.comap (ε : C →+* C) (unipotentRadicalIdeal k C))).asOver (Spec ↧k)) :=
      isUnipotent_of_closedImmersion (ofBialgHom eq.symm.toBialgHom) hV
    exact hW
  have hle := hmax (Ideal.comap (ε : C →+* C) (unipotentRadicalIdeal k C)) hdomJ hnormJ hunipJ
  exact (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mp hle

/-- (1) The unipotent radical is stable under bialgebra automorphisms. -/
theorem killsIdeal_unipotentRadicalIdeal_pullPts {C : Type u} [CommRing C] [HopfAlgebra k C]
    [Algebra.FiniteType k C] [_root_.IsReduced C] (ε : C ≃ₐc[k] C) {x : WithConv (C →ₐ[k] k)}
    (hx : KillsIdeal k C (unipotentRadicalIdeal k C) x) :
    KillsIdeal k C (unipotentRadicalIdeal k C) (pullPts ε.toBialgHom k x) := by
  have h1 := unipotentRadicalIdeal_le_comap_bialgEquiv ε
  have h2 : Ideal.comap (ε.symm : C →+* C) (unipotentRadicalIdeal k C) ≤ unipotentRadicalIdeal k C := by
    intro a ha
    have := h1 (show ε.symm a ∈ unipotentRadicalIdeal k C from ha)
    simpa using this
  have h3 := killsIdeal_comap_bialgEquiv_iff ε.symm (unipotentRadicalIdeal k C) x
  have h4 : KillsIdeal k C (Ideal.comap (ε.symm : C →+* C) (unipotentRadicalIdeal k C)) x :=
    fun a ha => hx a (h2 ha)
  have h5 := h3.mp h4
  exact h5

section Two

variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- Conjugation by a `σ`-fixed point preserves the `k`-points of `(G^σ)°`. -/
lemma killsIdeal_fixedIdentityIdeal_conj (σ : A →ₐc[k] A) (l : WithConv (A →ₐ[k] k))
    (hl : pullPts σ k l = l) {x : WithConv (A →ₐ[k] k)}
    (hx : KillsIdeal k A (fixedIdentityIdeal σ) x) :
    KillsIdeal k A (fixedIdentityIdeal σ) (l * x * l⁻¹) := by
  have hxP : KillsIdeal k A (fixedPointsIdeal σ) x := fun a ha =>
    hx a (fixedPointsIdeal_le_fixedIdentityIdeal σ ha)
  have hlP : KillsIdeal k A (fixedPointsIdeal σ) l := (killsIdeal_fixedPointsIdeal_iff σ l).mpr hl
  obtain ⟨x', rfl⟩ := exists_kPointsPullHom_mk_eq (fixedPointsIdeal σ) hxP
  obtain ⟨l', rfl⟩ := exists_kPointsPullHom_mk_eq (fixedPointsIdeal σ) hlP
  have hx' : ∀ b ∈ identityComponentIdeal k (A ⧸ fixedPointsIdeal σ), x'.ofConv b = 0 := by
    intro b hb
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact hx c hb
  rw [← map_mul, ← map_inv, ← map_mul]
  intro a ha
  change (l' * x' * l'⁻¹).ofConv (Ideal.Quotient.mk (fixedPointsIdeal σ) a) = 0
  rw [← comp_conjAlgEquiv]
  apply hx'
  have : Ideal.Quotient.mk (fixedPointsIdeal σ) a ∈
      Ideal.comap (conjAlgEquiv l').toRingHom (identityComponentIdeal k (A ⧸ fixedPointsIdeal σ)) := by
    rw [comap_conjAlgEquiv_identityComponentIdeal]; exact ha
  exact this

/-- (2) `R_u((G^σ)°)(k)` is stable under conjugation by `σ`-fixed points of `G(k)`. -/
theorem killsIdeal_fixedRadicalIdeal_conj (σ : A →ₐc[k] A) (l : WithConv (A →ₐ[k] k))
    (hl : pullPts σ k l = l) {u : WithConv (A →ₐ[k] k)}
    (hu : KillsIdeal k A (fixedRadicalIdeal σ) u) :
    KillsIdeal k A (fixedRadicalIdeal σ) (l * u * l⁻¹) := by
  set F := fixedIdentityIdeal σ with hF
  let y : A ≃ₐc[k] A := conjBialgEquiv l
  have hyp : ∀ z, pullPts y.toBialgHom k z = l * z * l⁻¹ := fun z =>
    pullPts_conjBialgEquiv l z
  have hlinv : pullPts σ k l⁻¹ = l⁻¹ := by rw [map_inv, hl]
  have hker : Ideal.comap (y : A →+* A) F = F := by
    apply le_antisymm
    · apply le_of_forall_killsIdeal (k := k)
      intro x hx a ha
      have hx' : KillsIdeal k A F (l⁻¹ * x * l⁻¹⁻¹) :=
        killsIdeal_fixedIdentityIdeal_conj σ l⁻¹ hlinv hx
      have hxe : pullPts y.toBialgHom k (l⁻¹ * x * l⁻¹⁻¹) = x := by
        rw [hyp]; group
      have := hx' (y a) ha
      rw [← hxe]
      exact this
    · obtain ⟨hJ, ⟨eq⟩⟩ := comap_bialgEquiv_spec y F
      have hdomJ : IsDomain (A ⧸ Ideal.comap (y : A →+* A) F) :=
        Function.Injective.isDomain eq.toAlgEquiv.toRingEquiv.toRingHom eq.toAlgEquiv.injective
      have : _root_.IsReduced (A ⧸ Ideal.comap (y : A →+* A) F) := inferInstance
      apply le_of_forall_killsIdeal (k := k)
      intro x hx
      rw [killsIdeal_comap_bialgEquiv_iff] at hx
      have h1 := killsIdeal_fixedIdentityIdeal_conj σ l hl hx
      have hxe : l * pullPts y.symm.toBialgHom k x * l⁻¹ = x := by
        rw [← hyp]
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        change x.ofConv (y.symm (y a)) = x.ofConv a
        rw [y.symm_apply_apply]
      rw [hxe] at h1
      exact h1
  have hsurj : Function.Surjective
      (((Bialgebra.Quotient.mkBialgHom (R := k) F).comp y.toBialgHom : A →ₐc[k] (A ⧸ F))) :=
    Ideal.Quotient.mk_surjective.comp y.surjective
  have hker' : RingHom.ker
      (((Bialgebra.Quotient.mkBialgHom (R := k) F).comp y.toBialgHom : A →ₐc[k] (A ⧸ F)).toAlgHom.toRingHom) =
      F := by
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem.trans (Ideal.ext_iff.mp hker a)
  let ε : (A ⧸ F) ≃ₐc[k] (A ⧸ F) := quotBialgEquivOfKerEq _ hsurj F hker'
  have hε : ∀ a, ε (Ideal.Quotient.mk F a) = Ideal.Quotient.mk F (y a) := fun a => rfl
  have huF : KillsIdeal k A F u := fun a ha =>
    hu a (by
      show Ideal.Quotient.mk F a ∈ unipotentRadicalIdeal k (A ⧸ F)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact zero_mem _)
  obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq F huF
  have hxR : KillsIdeal k (A ⧸ F) (unipotentRadicalIdeal k (A ⧸ F)) x := by
    intro b hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact hu a hb
  have h2 := killsIdeal_unipotentRadicalIdeal_pullPts ε hxR
  have hpt : l * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) F) x * l⁻¹ =
      kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) F)
        (pullPts ε.toBialgHom k x) := by
    rw [← hyp]
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    exact (congrArg x.ofConv (hε a).symm)
  rw [hpt]
  intro a ha
  exact h2 (Ideal.Quotient.mk F a) ha
end Two




omit [IsAlgClosed k] in
/-- (1) The twist of a representation by a bialgebra endomorphism. -/
theorem exists_twist_comodule {A : Type u} [CommRing A] [HopfAlgebra k A] {m : ℕ}
    (τ : Comodule k A (Fin m → k)) (σ : A →ₐc[k] A) :
    ∃ τ' : Comodule k A (Fin m → k), ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k),
      τ'.toAutHom g v = τ.toAutHom (pullPts σ k g) v :=
  ⟨comoduleMap τ σ, fun g v => comoduleMap_toAutHom τ σ g v⟩

/-- Block-diagonal matrix comodule. -/
noncomputable def blockDiagComodule {A : Type u} [CommRing A] [HopfAlgebra k A]
    {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (C : Matrix κ κ A) (D : Matrix ν ν A)
    (hC1 : ∀ i j, Coalgebra.counit (R := k) (C i j) = (1 : Matrix κ κ k) i j)
    (hC2 : ∀ i j, Coalgebra.comul (R := k) (C i j) = ∑ l : κ, C i l ⊗ₜ[k] C l j)
    (hD1 : ∀ i j, Coalgebra.counit (R := k) (D i j) = (1 : Matrix ν ν k) i j)
    (hD2 : ∀ i j, Coalgebra.comul (R := k) (D i j) = ∑ l : ν, D i l ⊗ₜ[k] D l j) :
    Comodule k A ((κ ⊕ ν) → k) :=
  comoduleOfMatrix (Matrix.fromBlocks C 0 0 D)
    (by
      rintro (i | i) (j | j)
      · simpa [Matrix.one_apply] using hC1 i j
      · simp
      · simp
      · simpa [Matrix.one_apply] using hD1 i j)
    (by
      rintro (i | i) (j | j)
      · simpa [Fintype.sum_sum_type] using hC2 i j
      · simp [Fintype.sum_sum_type]
      · simp [Fintype.sum_sum_type]
      · simpa [Fintype.sum_sum_type] using hD2 i j)

omit [IsAlgClosed k] in
lemma blockDiagComodule_toAutHom_apply {A : Type u} [CommRing A] [HopfAlgebra k A]
    {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (C : Matrix κ κ A) (D : Matrix ν ν A)
    (hC1 : ∀ i j, Coalgebra.counit (R := k) (C i j) = (1 : Matrix κ κ k) i j)
    (hC2 : ∀ i j, Coalgebra.comul (R := k) (C i j) = ∑ l : κ, C i l ⊗ₜ[k] C l j)
    (hD1 : ∀ i j, Coalgebra.counit (R := k) (D i j) = (1 : Matrix ν ν k) i j)
    (hD2 : ∀ i j, Coalgebra.comul (R := k) (D i j) = ∑ l : ν, D i l ⊗ₜ[k] D l j)
    (g : WithConv (A →ₐ[k] k)) (x : κ → k) (y : ν → k) :
    (blockDiagComodule C D hC1 hC2 hD1 hD2).toAutHom g (Sum.elim x y) =
      Sum.elim (fun i => ∑ j, g.ofConv (C i j) * x j)
        (fun i => ∑ j, g.ofConv (D i j) * y j) := by
  ext (i | i)
  · rw [blockDiagComodule, comoduleOfMatrix_toAutHom_apply]
    simp [Fintype.sum_sum_type]
  · rw [blockDiagComodule, comoduleOfMatrix_toAutHom_apply]
    simp [Fintype.sum_sum_type]

omit [IsAlgClosed k] in
lemma toAutHom_apply_matrixCoeff {A : Type u} [CommRing A] [HopfAlgebra k A]
    {κ : Type} [Fintype κ] [DecidableEq κ] (σ : Comodule k A (κ → k))
    (g : WithConv (A →ₐ[k] k)) (y : κ → k) (i : κ) :
    σ.toAutHom g y i = ∑ j, g.ofConv (σ.matrixCoeff (Pi.basisFun k κ) i j) * y j := by
  have hbj : ∀ j : κ, σ.toAutHom g (Pi.basisFun k κ j) =
      ∑ l : κ, g.ofConv (σ.matrixCoeff (Pi.basisFun k κ) l j) • Pi.basisFun k κ l := by
    intro j
    change (TensorProduct.rid k _) (g.ofConv.toLinearMap.lTensor _
      (σ.coact (Pi.basisFun k κ j))) = _
    rw [σ.coact_basis (Pi.basisFun k κ) j, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [TensorProduct.rid_tmul]
  have hv : y = ∑ j : κ, y j • Pi.basisFun k κ j := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum, Finset.sum_apply]
  simp_rw [map_smul, hbj]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

omit [IsAlgClosed k] in
lemma comoduleFin_toAutHom_equiv {A : Type u} [CommRing A] [HopfAlgebra k A]
    {κ : Type} [Fintype κ] [DecidableEq κ] (σ : Comodule k A (κ → k))
    (g : WithConv (A →ₐ[k] k)) (x : κ → k) (i : κ) :
    (comoduleFin σ).toAutHom g
      (fun j => x ((Fintype.equivFin κ).symm j)) (Fintype.equivFin κ i) =
      σ.toAutHom g x i := by
  rw [comoduleFin_toAutHom_apply, toAutHom_apply_matrixCoeff]
  simp_rw [Equiv.symm_apply_apply]
  exact Equiv.sum_comp (Fintype.equivFin κ).symm
    (fun j => g.ofConv (σ.matrixCoeff (Pi.basisFun k κ) i j) * x j)

omit [IsAlgClosed k] in
/-- (2) Direct sum `ρ = τ ⊕ τ^σ` with the vector `v = (w, w)`. -/
theorem exists_linCut_twist {A : Type u} [CommRing A] [HopfAlgebra k A] {m : ℕ}
    (τ : Comodule k A (Fin m → k)) (w : Fin m → k) (hw : w ≠ 0) (σ : A →ₐc[k] A) :
    ∃ (m' : ℕ) (ρ : Comodule k A (Fin m' → k)) (v : Fin m' → k), v ≠ 0 ∧
      (∀ (g : WithConv (A →ₐ[k] k)) (c : k), τ.toAutHom g w = c • w →
        τ.toAutHom (pullPts σ k g) w = c • w → ρ.toAutHom g v = c • v) ∧
      LinCut ρ v {g | τ.toAutHom (pullPts σ k g) w = τ.toAutHom g w} := by
  classical
  let b := Pi.basisFun k (Fin m)
  let C : Matrix (Fin m) (Fin m) A := Matrix.of fun i j => τ.matrixCoeff b i j
  let D : Matrix (Fin m) (Fin m) A := Matrix.of fun i j => σ (τ.matrixCoeff b i j)
  have hC1 : ∀ i j, Coalgebra.counit (R := k) (C i j) = (1 : Matrix (Fin m) (Fin m) k) i j := by
    intro i j
    simp only [C, Matrix.of_apply]
    rw [τ.counit_matrixCoeff b i j, Matrix.one_apply]
  have hC2 : ∀ i j, Coalgebra.comul (R := k) (C i j) = ∑ l, C i l ⊗ₜ[k] C l j := by
    intro i j
    simp only [C, Matrix.of_apply]
    exact τ.comul_matrixCoeff b i j
  have hD1 : ∀ i j, Coalgebra.counit (R := k) (D i j) = (1 : Matrix (Fin m) (Fin m) k) i j := by
    intro i j
    simp only [D, Matrix.of_apply]
    have h1 := LinearMap.congr_fun σ.counit_comp (τ.matrixCoeff b i j)
    simp only [LinearMap.comp_apply] at h1
    change Coalgebra.counit (R := k) (σ (τ.matrixCoeff b i j)) =
      Coalgebra.counit (R := k) (τ.matrixCoeff b i j) at h1
    rw [h1, τ.counit_matrixCoeff b i j, Matrix.one_apply]
  have hD2 : ∀ i j, Coalgebra.comul (R := k) (D i j) = ∑ l, D i l ⊗ₜ[k] D l j := by
    intro i j
    simp only [D, Matrix.of_apply]
    have h1 := LinearMap.congr_fun σ.map_comp_comul (τ.matrixCoeff b i j)
    simp only [LinearMap.comp_apply] at h1
    change TensorProduct.map σ.toLinearMap σ.toLinearMap
      (Coalgebra.comul (R := k) (τ.matrixCoeff b i j)) =
      Coalgebra.comul (R := k) (σ (τ.matrixCoeff b i j)) at h1
    rw [← h1, τ.comul_matrixCoeff b i j, map_sum]
    exact Finset.sum_congr rfl fun l _ => rfl
  let ρ0 := blockDiagComodule C D hC1 hC2 hD1 hD2
  let e := Fintype.equivFin (Fin m ⊕ Fin m)
  let x : Fin m ⊕ Fin m → k := Sum.elim w w
  have hτ : ∀ (g : WithConv (A →ₐ[k] k)) (y : Fin m → k) (i : Fin m),
      τ.toAutHom g y i = ∑ j, g.ofConv (C i j) * y j :=
    fun g y i => toAutHom_apply_matrixCoeff τ g y i
  have hσ : ∀ (g : WithConv (A →ₐ[k] k)) (y : Fin m → k) (i : Fin m),
      τ.toAutHom (pullPts σ k g) y i = ∑ j, g.ofConv (D i j) * y j := by
    intro g y i
    rw [hτ]
    rfl
  have hρ : ∀ (g : WithConv (A →ₐ[k] k)) (i : Fin m ⊕ Fin m),
      (comoduleFin ρ0).toAutHom g (fun j => x (e.symm j)) (e i) =
        Sum.elim (τ.toAutHom g w) (τ.toAutHom (pullPts σ k g) w) i := by
    intro g i
    rw [comoduleFin_toAutHom_equiv ρ0 g x i]
    have := blockDiagComodule_toAutHom_apply C D hC1 hC2 hD1 hD2 g w w
    change ρ0.toAutHom g (Sum.elim w w) i = _
    rw [this]
    rcases i with i | i
    · simp [hτ]
    · simp [hσ]
  have hρ' : ∀ (g : WithConv (A →ₐ[k] k)) (u : Fin (Fintype.card (Fin m ⊕ Fin m)) → k)
      (i : Fin m ⊕ Fin m), u = (fun j => x (e.symm j)) →
      (comoduleFin ρ0).toAutHom g u (e i) =
        Sum.elim (τ.toAutHom g w) (τ.toAutHom (pullPts σ k g) w) i := by
    rintro g u i rfl; exact hρ g i
  refine ⟨_, comoduleFin ρ0, fun j => x (e.symm j), ?_, ?_, ?_⟩
  · intro h
    apply hw
    ext i
    have := congrFun h (e (Sum.inl i))
    simpa [x] using this
  · intro g c h1 h2
    ext j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [hρ g i]
    rcases i with i | i
    · simp [h1, x]
    · simp [h2, x]
  · refine ⟨Set.range fun i : Fin m =>
      (LinearMap.proj (R := k) (φ := fun _ : Fin (Fintype.card (Fin m ⊕ Fin m)) => k)
        (e (Sum.inl i)) - LinearMap.proj (R := k)
        (φ := fun _ : Fin (Fintype.card (Fin m ⊕ Fin m)) => k) (e (Sum.inr i))), fun g => ?_⟩
    simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      LinearMap.sub_apply, LinearMap.coe_proj, Function.eval, Set.mem_ofPred_eq]
    constructor
    · intro h
      funext i
      have := h i
      rw [hρ g (Sum.inl i), hρ g (Sum.inr i)] at this
      simp at this
      exact (sub_eq_zero.mp this).symm
    · intro h i
      rw [hρ g (Sum.inl i), hρ g (Sum.inr i), h]
      simp



/-! ### The unipotent radical of `(G^σ)°` lies in every stable Borel subgroup -/

section FixedRadical

open NilpotentH1

lemma nrm_one_left {U : Type*} [Group U] (σ : U →* U) (j : ℕ) : nrm σ (1 : U) j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [nrm, ih, map_one, mul_one]

variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

omit [IsDomain A] in
/-- **Vanishing of `H¹` for the unipotent part of a stable connected solvable subgroup.** Let `B`
be a connected solvable subgroup of `G` with `e^*(B(k)) = B(k)`, where `(e^*)ⁿ = id` and
`(n : k) ≠ 0`. A unipotent `x ∈ B(k)` with `x e^*(x) ⋯ (e^*)ⁿ⁻¹(x) = 1` is `w⁻¹ e^*(w)` for a
unipotent `w ∈ B(k)`. -/
theorem exists_unipotent_twist_eq (e : A ≃ₐc[k] A) {n : ℕ} (hn : 0 < n) (hnk : (n : k) ≠ 0)
    (hen : ∀ g : WithConv (A →ₐ[k] k), (pullPts e.toBialgHom k)^[n] g = g)
    {I_B : Ideal A} [I_B.IsHopfIdeal k] [IsDomain (A ⧸ I_B)]
    (hB_solv : Group.IsSolvable (WithConv ((A ⧸ I_B) →ₐ[k] k)))
    (hσB : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B (pullPts e.toBialgHom k g) ↔ KillsIdeal k A I_B g)
    {x : WithConv (A →ₐ[k] k)} (hxB : KillsIdeal k A I_B x) (hxu : IsUnipotentPoint x)
    (hx : nrm (pullPts e.toBialgHom k) x n = 1) :
    ∃ w : WithConv (A →ₐ[k] k), KillsIdeal k A I_B w ∧ IsUnipotentPoint w ∧
      x = w⁻¹ * pullPts e.toBialgHom k w := by
  set s : WithConv (A →ₐ[k] k) →* WithConv (A →ₐ[k] k) := pullPts e.toBialgHom k with hs
  obtain ⟨hU_hopf, hU_red, hU_k, _, _, _, _⟩ :=
    unipotentPartIdeal_properties_of_solvable (k := k) (A := A ⧸ I_B) hB_solv
  have hU_unip := isUnipotent_unipotentPartIdeal_of_solvable (k := k) (A := A ⧸ I_B) hB_solv
  obtain ⟨hU_nil, hU_pow⟩ := isNilpotent_and_pow_bijective_kPoints_quotient
    (unipotentPartIdeal k (A ⧸ I_B)) hU_unip hnk
  let p₁ := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I_B)
  let p₂ := kPointsPullHom (k := k)
    (Bialgebra.Quotient.mkBialgHom (R := k) (unipotentPartIdeal k (A ⧸ I_B)))
  let inc : WithConv (((A ⧸ I_B) ⧸ unipotentPartIdeal k (A ⧸ I_B)) →ₐ[k] k) →*
      WithConv (A →ₐ[k] k) := p₁.comp p₂
  have hinc : Function.Injective inc :=
    (kPointsPullHom_mk_injective I_B).comp (kPointsPullHom_mk_injective _)
  have hincB : ∀ u, KillsIdeal k A I_B (inc u) := fun u => killsIdeal_kPointsPullHom_mk I_B _
  have hincu : ∀ u, IsUnipotentPoint (inc u) := fun u =>
    isUnipotentPoint_kPointsPullHom _ ((hU_k _).mp (killsIdeal_kPointsPullHom_mk _ u))
  have hrange : ∀ x, KillsIdeal k A I_B x → IsUnipotentPoint x → x ∈ inc.range := by
    intro x hx hxu
    obtain ⟨x', rfl⟩ := exists_kPointsPullHom_mk_eq I_B hx
    have hx'u : IsUnipotentPoint x' :=
      isUnipotentPoint_of_kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) I_B)
        Ideal.Quotient.mk_surjective hxu
    obtain ⟨x'', rfl⟩ := exists_kPointsPullHom_mk_eq _ ((hU_k x').mpr hx'u)
    exact ⟨x'', rfl⟩
  obtain ⟨σ, hσ⟩ := exists_restrict_of_injective inc hinc s fun u =>
    hrange _ ((hσB _).mpr (hincB u)) (isUnipotentPoint_kPointsPullHom e.toBialgHom (hincu u))
  have hσiter : ∀ (j : ℕ) u, inc (σ^[j] u) = s^[j] (inc u) := by
    intro j
    induction j with
    | zero => intro u; rfl
    | succ j ih => intro u; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hσ, ih]
  have hσn : ∀ u, σ^[n] u = u := fun u => hinc (by rw [hσiter, hen])
  obtain ⟨u₀, rfl⟩ := hrange x hxB hxu
  have hnrm1 : nrm σ u₀ n = 1 := by
    apply hinc
    rw [map_one, nrm_map inc σ s hσ u₀ n]
    exact hx
  obtain ⟨w, hw⟩ := core hn _ hU_pow σ hσn u₀ hnrm1
  exact ⟨inc w, hincB w, hincu w, by rw [hw, map_mul, map_inv, hσ]⟩

variable (k) in
/-- **Invariant eigenvectors detecting the trivial class.** There are finitely many
representations `τ j` of `G` with nonzero vectors `w j` such that `B(k)` stabilises each line
`k · w j` with a `σ`-invariant character, and such that any `x ∈ G(k)` fixing every `w j` lies in
`B(k)` and is `σ`-conjugate under `B(k)` to a unipotent element. -/
def HasInvariantEigenReps (σ : A →ₐc[k] A) (I_B : Ideal A) : Prop :=
  ∃ (M : ℕ) (N : Fin M → ℕ) (τ : ∀ j, Comodule k A (Fin (N j) → k)) (w : ∀ j, Fin (N j) → k),
    (∀ j, w j ≠ 0) ∧
    (∀ j (g : WithConv (A →ₐ[k] k)), KillsIdeal k A I_B g → ∃ c : k, c ≠ 0 ∧
      (τ j).toAutHom g (w j) = c • w j ∧ (τ j).toAutHom (pullPts σ k g) (w j) = c • w j) ∧
    (∀ x : WithConv (A →ₐ[k] k), (∀ j, (τ j).toAutHom x (w j) = w j) →
      KillsIdeal k A I_B x ∧ ∃ s : WithConv (A →ₐ[k] k), KillsIdeal k A I_B s ∧
        IsUnipotentPoint (s⁻¹ * x * pullPts σ k s))

/-- The form of `exists_linCut_twist` used below. -/
def LinCutTwistProperty (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] : Prop :=
  ∀ {m : ℕ} (τ : Comodule k A (Fin m → k)) (w : Fin m → k), w ≠ 0 → ∀ σ : A →ₐc[k] A,
    ∃ (m' : ℕ) (ρ : Comodule k A (Fin m' → k)) (v : Fin m' → k), v ≠ 0 ∧
      (∀ (g : WithConv (A →ₐ[k] k)) (c : k), τ.toAutHom g w = c • w →
        τ.toAutHom (pullPts σ k g) w = c • w → ρ.toAutHom g v = c • v) ∧
      LinCut ρ v {g | τ.toAutHom (pullPts σ k g) w = τ.toAutHom g w}

/-- **A connected solvable subgroup fixed by `σ` is conjugate into a stable Borel subgroup by a
`σ`-fixed element.** -/
theorem exists_fixed_conj_into_stable_borel (hLC : LinCutTwistProperty k A)
    (e : A ≃ₐc[k] A) {n : ℕ} (hn : 0 < n) (hnk : (n : k) ≠ 0)
    (hen : ∀ g : WithConv (A →ₐ[k] k), (pullPts e.toBialgHom k)^[n] g = g)
    {I_B : Ideal A} (hB : IsBorelIdeal k A I_B)
    (hσB : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B (pullPts e.toBialgHom k g) ↔ KillsIdeal k A I_B g)
    (hD : HasInvariantEigenReps k e.toBialgHom I_B)
    (I_Q : Ideal A) [I_Q.IsHopfIdeal k] [IsDomain (A ⧸ I_Q)]
    (hQ_solv : Group.IsSolvable (WithConv ((A ⧸ I_Q) →ₐ[k] k)))
    (hQfix : ∀ q : WithConv (A →ₐ[k] k), KillsIdeal k A I_Q q →
      pullPts e.toBialgHom k q = q) :
    ∃ l : WithConv (A →ₐ[k] k), pullPts e.toBialgHom k l = l ∧
      ∀ q, KillsIdeal k A I_Q q → KillsIdeal k A I_B (l⁻¹ * q * l) := by
  classical
  obtain ⟨hB_hopf, hB_dom, hB_solv, _⟩ := id hB
  set s : WithConv (A →ₐ[k] k) →* WithConv (A →ₐ[k] k) := pullPts e.toBialgHom k with hs
  obtain ⟨M, N, τ, w, hw, hinv, hdet⟩ := hD
  -- a representation with a line whose stabiliser is `B`
  obtain ⟨n0, N0, τ0, w0, hw0, hstab0, _⟩ := exists_eigen_reps_detecting_unipotent I_B hB_solv
  obtain ⟨m0, ρ0, v0, hv0, hstabB0, _⟩ :=
    exists_exact_rep_linCut I_B τ0 w0 hw0 hstab0 ∅ (fun s hs => absurd hs (Set.notMem_empty s))
  -- tensor it with the direct sums `τ j ⊕ (τ j)^σ`
  have hfam : ∀ j : ℕ, j ≤ M →
      ∃ (m : ℕ) (ρ₁ : Comodule k A (Fin m → k)) (w₀ : Fin m → k), w₀ ≠ 0 ∧
        (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ₁ w₀) ∧
        LinCut ρ₁ w₀ {g | ∀ d : Fin M, d.1 < j →
          (τ d).toAutHom (s g) (w d) = (τ d).toAutHom g (w d)} := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨m0, ρ0, v0, hv0, hstabB0, ?_⟩
      convert linCut_univ ρ0 v0 using 1
      ext g; simp
    | succ j ih =>
      intro hj
      obtain ⟨m, ρ₁, w₀, h1, h2, h3⟩ := ih (by omega)
      let d₀ : Fin M := ⟨j, by omega⟩
      obtain ⟨m', ρ', v', hv', hstab', hcut'⟩ := hLC (τ d₀) (w d₀) (hw d₀) e.toBialgHom
      refine ⟨m * m', tensorComoduleFin ρ₁ ρ', tensorVecFin w₀ v',
        tensorVecFin_ne_zero h1 hv', fun g => ?_, ?_⟩
      · rw [stabLineSubgroup_tensorVecFin ρ₁ ρ' h1 hv', Subgroup.mem_inf]
        refine ⟨fun hg => ⟨(h2 g).mp hg, ?_⟩, fun hg => (h2 g).mpr hg.1⟩
        obtain ⟨c, hc, hc1, hc2⟩ := hinv d₀ g hg
        exact ⟨c, hc, hstab' g c hc1 hc2⟩
      · convert linCut_tensor ρ₁ ρ' h1 hv' h3 hcut' using 1
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · intro h
          exact ⟨fun d hd => h d (by omega), h d₀ (Nat.lt_succ_self j)⟩
        · rintro ⟨ha, hb⟩ d hd
          rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | heq
          · exact ha d hlt
          · obtain rfl : d = d₀ := Fin.ext heq
            exact hb
  obtain ⟨m, ρ₁, w₀, hw₀, hstab₁, hcut₁⟩ := hfam M le_rfl
  obtain ⟨mF, _, ρF, v₀, hv₀, hstabX, hO⟩ :=
    exists_closed_orbit_tensor_with_borel I_B hB ρ₁ w₀ hw₀ hstab₁
  let ρX := tensorComoduleFin ρF ρ₁
  let u := tensorVecFin v₀ w₀
  let 𝒢 : Set (WithConv (A →ₐ[k] k)) := {g | ∀ d : Fin M, d.1 < M →
    (τ d).toAutHom (s g) (w d) = (τ d).toAutHom g (w d)}
  have hcut : LinCut ρX u 𝒢 := by
    have h := linCut_tensor ρF ρ₁ hv₀ hw₀ (linCut_univ ρF v₀) hcut₁
    rwa [Set.univ_inter] at h
  have h1 : (1 : WithConv (A →ₐ[k] k)) ∈ 𝒢 := fun d _ => by rw [map_one]
  have hZ := isProjectiveClosed_of_linCut ρX u hcut h1 hO
  have hT : ∀ d (a b : WithConv (A →ₐ[k] k)) (v : Fin (N d) → k),
      (τ d).toAutHom (a * b) v = (τ d).toAutHom a ((τ d).toAutHom b v) := fun d a b v => by
    rw [map_mul]; rfl
  have hX : ∀ (a b : WithConv (A →ₐ[k] k)) (v : Fin (mF * m) → k),
      ρX.toAutHom (a * b) v = ρX.toAutHom a (ρX.toAutHom b v) := fun a b v => by
    rw [map_mul]; rfl
  have h𝒢 : ∀ q, KillsIdeal k A I_Q q → ∀ g ∈ 𝒢, q * g ∈ 𝒢 := by
    intro q hq g hg d hd
    rw [map_mul, hQfix q hq, hT, hg d hd, ← hT]
  let σc : Comodule k (A ⧸ I_Q) (Fin (mF * m) → k) :=
    comoduleMap ρX (Bialgebra.Quotient.mkBialgHom I_Q)
  have hσc : ∀ (y : WithConv ((A ⧸ I_Q) →ₐ[k] k)) (v : Fin (mF * m) → k), σc.toAutHom y v =
      ρX.toAutHom (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Q) y) v :=
    fun y v => comoduleMap_toAutHom ρX _ y v
  have hZinv : ∀ (y : WithConv ((A ⧸ I_Q) →ₐ[k] k)) (x : Fin (mF * m) → k),
      x ∈ {x | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ g ∈ 𝒢 ∧ x = c • ρX.toAutHom g u} →
      σc.toAutHom y x ∈
        {x | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ g ∈ 𝒢 ∧ x = c • ρX.toAutHom g u} := by
    rintro y x ⟨c, g, hc, hg, rfl⟩
    refine ⟨c, kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Q) y * g, hc,
      h𝒢 _ (killsIdeal_kPointsPullHom_mk I_Q y) g hg, ?_⟩
    rw [hσc, map_smul, hX]
  obtain ⟨x, ⟨c, g, hc, hg, rfl⟩, hfix⟩ := borel_fixed_point hQ_solv σc hZ hZinv
  have hgQ : ∀ q, KillsIdeal k A I_Q q → KillsIdeal k A I_B (g⁻¹ * q * g) := by
    intro q hq
    obtain ⟨y, hy⟩ := exists_kPointsPullHom_mk_eq I_Q hq
    obtain ⟨c', hc', h⟩ := hfix y
    rw [hσc, hy, map_smul] at h
    have h2 : ρX.toAutHom q (ρX.toAutHom g u) = c' • ρX.toAutHom g u :=
      smul_right_injective _ hc (by
        change c • ρX.toAutHom q (ρX.toAutHom g u) = c • c' • ρX.toAutHom g u
        rw [h, smul_comm])
    refine (hstabX _).mpr ⟨c', hc', ?_⟩
    change ρX.toAutHom (g⁻¹ * q * g) u = c' • u
    rw [mul_assoc, hX, hX, h2, map_smul, ← hX, inv_mul_cancel, map_one]; rfl
  -- the class of `g⁻¹ σ(g)` is trivial
  have hxfix : ∀ j, (τ j).toAutHom (g⁻¹ * s g) (w j) = w j := by
    intro j
    rw [hT, hg j j.2, ← hT, inv_mul_cancel, map_one]; rfl
  obtain ⟨hxB, s₀, hs₀B, hyu⟩ := hdet _ hxfix
  have hmemB : ∀ x, KillsIdeal k A I_B x ↔ x ∈ killSubgroup (k := k) I_B :=
    fun x => (mem_killSubgroup_iff I_B x).symm
  have hyB : KillsIdeal k A I_B (s₀⁻¹ * (g⁻¹ * s g) * s s₀) := by
    have h3 := (hσB s₀).mpr hs₀B
    rw [hmemB] at hxB hs₀B h3 ⊢
    exact mul_mem (mul_mem (inv_mem hs₀B) hxB) h3
  have hy_eq : s₀⁻¹ * (g⁻¹ * s g) * s s₀ = (g * s₀)⁻¹ * 1 * (s (g * s₀)⁻¹)⁻¹ := by
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_one]
    group
  have hynrm : nrm s (s₀⁻¹ * (g⁻¹ * s g) * s s₀) n = 1 := by
    rw [hy_eq, nrm_twist, nrm_one_left, hen]
    group
  obtain ⟨w₂, hw₂B, -, hw₂⟩ := exists_unipotent_twist_eq e hn hnk hen hB_solv hσB hyB hyu hynrm
  refine ⟨g * s₀ * w₂⁻¹, ?_, fun q hq => ?_⟩
  · have h4 : s (g * s₀) = g * s₀ * (w₂⁻¹ * s w₂) := by
      rw [← hw₂, map_mul]; group
    rw [map_mul, h4, map_inv]; group
  · have h5 : (g * s₀ * w₂⁻¹)⁻¹ * q * (g * s₀ * w₂⁻¹) =
        (w₂ * s₀⁻¹) * (g⁻¹ * q * g) * (w₂ * s₀⁻¹)⁻¹ := by group
    rw [h5]
    have h6 := hgQ q hq
    rw [hmemB] at h6 hw₂B hs₀B ⊢
    exact mul_mem (mul_mem (mul_mem hw₂B (inv_mem hs₀B)) h6) (inv_mem (mul_mem hw₂B (inv_mem hs₀B)))

/-- **`R_u((G^σ)°)` lies in every `σ`-stable Borel subgroup** (Steinberg 1968, §8), given the
representations of `HasInvariantEigenReps`. -/
theorem killsIdeal_stable_borel_of_fixedRadical (hLC : LinCutTwistProperty k A)
    (hC : ∀ (σ : A →ₐc[k] A) (l : WithConv (A →ₐ[k] k)), pullPts σ k l = l →
      ∀ u : WithConv (A →ₐ[k] k), KillsIdeal k A (fixedRadicalIdeal σ) u →
        KillsIdeal k A (fixedRadicalIdeal σ) (l * u * l⁻¹))
    (e : A ≃ₐc[k] A) {n : ℕ} (hn : 0 < n) (hnk : (n : k) ≠ 0)
    (hen : ∀ g : WithConv (A →ₐ[k] k), (pullPts e.toBialgHom k)^[n] g = g)
    {I_B : Ideal A} (hB : IsBorelIdeal k A I_B)
    (hσB : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B (pullPts e.toBialgHom k g) ↔ KillsIdeal k A I_B g)
    (hD : HasInvariantEigenReps k e.toBialgHom I_B)
    (u : WithConv (A →ₐ[k] k))
    (hu : KillsIdeal k A (fixedRadicalIdeal e.toBialgHom) u) : KillsIdeal k A I_B u := by
  obtain ⟨hB_hopf, hB_dom, hB_solv, _⟩ := id hB
  set σ : A →ₐc[k] A := e.toBialgHom with hσdef
  -- a Borel subgroup `Q` of `H = (G^σ)°`; it contains `R_u(H)`
  obtain ⟨I₁, hI₁⟩ := exists_isMaxTorusIdeal (k := k) (A ⧸ fixedIdentityIdeal σ)
  have _ := hI₁.isHopfIdeal
  have _ := hI₁.isDomain
  obtain ⟨J, hJ, -⟩ := exists_borelIdeal_le_of_solvable (k := k) I₁ (torus_solvable I₁ hI₁.isTorus)
  obtain ⟨hJ_hopf, hJ_dom, hJ_solv, _⟩ := id hJ
  obtain ⟨hV_dom, hV_normal, hV_unip, _⟩ :=
    unipotentRadical_spec (k := k) (A := A ⧸ fixedIdentityIdeal σ)
  have hV_solv : Group.IsSolvable (WithConv (((A ⧸ fixedIdentityIdeal σ) ⧸
      unipotentRadicalIdeal k (A ⧸ fixedIdentityIdeal σ)) →ₐ[k] k)) :=
    isSolvable_of_isUnipotent hV_unip
  have hJV : J ≤ unipotentRadicalIdeal k (A ⧸ fixedIdentityIdeal σ) :=
    isBorelIdeal_le_of_isNormal _ hV_solv hV_normal J hJ
  obtain ⟨hQ_hopf, eQ, -⟩ := comap_mk_hopfIdeal_properties (k := k) (fixedIdentityIdeal σ) J
  have hQ_dom : IsDomain (A ⧸ Ideal.comap (Ideal.Quotient.mk (fixedIdentityIdeal σ)) J) :=
    Function.Injective.isDomain eQ.toAlgEquiv.toRingEquiv.toRingHom eQ.toAlgEquiv.injective
  have hQ_solv := isSolvable_of_bialgEquiv eQ hJ_solv
  have hQV : Ideal.comap (Ideal.Quotient.mk (fixedIdentityIdeal σ)) J ≤ fixedRadicalIdeal σ :=
    Ideal.comap_mono hJV
  have hQfix : ∀ q : WithConv (A →ₐ[k] k),
      KillsIdeal k A (Ideal.comap (Ideal.Quotient.mk (fixedIdentityIdeal σ)) J) q →
        pullPts σ k q = q := fun q hq =>
    pullPts_eq_of_killsIdeal_fixedIdentityIdeal σ fun a ha =>
      hq a (show Ideal.Quotient.mk (fixedIdentityIdeal σ) a ∈ J by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact zero_mem _)
  obtain ⟨l, hl, hlQ⟩ := exists_fixed_conj_into_stable_borel hLC e hn hnk hen hB hσB hD _
    hQ_solv hQfix
  have h1 := hlQ _ fun a ha => hC σ l hl u hu a (hQV ha)
  have e1 : l⁻¹ * (l * u * l⁻¹) * l = u := by group
  rwa [e1] at h1

end FixedRadical

section Conclusion

variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **`FixedRadicalInStableBorels`**, given `HasInvariantEigenReps` for every stable Borel
subgroup. -/
theorem fixedRadicalInStableBorels_of_hasInvariantEigenReps
    (e : A ≃ₐc[k] A) {n : ℕ} (hn : 0 < n) (hnk : (n : k) ≠ 0)
    (hen : ∀ g : WithConv (A →ₐ[k] k), (pullPts e.toBialgHom k)^[n] g = g)
    (hD : ∀ I_B : Ideal A, IsBorelIdeal k A I_B →
      (∀ g : WithConv (A →ₐ[k] k),
        KillsIdeal k A I_B (pullPts e.toBialgHom k g) ↔ KillsIdeal k A I_B g) →
      HasInvariantEigenReps k e.toBialgHom I_B) :
    FixedRadicalInStableBorels k e.toBialgHom := fun I_B hB hσB u hu =>
  killsIdeal_stable_borel_of_fixedRadical
    (fun τ w hw σ => exists_linCut_twist τ w hw σ)
    (fun σ l hl u hu => killsIdeal_fixedRadicalIdeal_conj σ l hl hu)
    e hn hnk hen hB hσB (hD I_B hB hσB) u hu

end Conclusion

end GroupScheme
end AlgebraicGeometry

