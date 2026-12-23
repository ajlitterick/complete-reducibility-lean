/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Borel.FixedPointDimOne

/-!
# The Borel fixed point theorem and the Lie–Kolchin theorem

This file proves the foundational structure theorems for connected solvable linear algebraic groups
over an algebraically closed field `k = k̄` (in arbitrary characteristic):

1. **1-dimensional Borel Fixed Point Theorem** (`borel_fixed_point_dim_one`, in `FixedPointDimOne`):
   A connected 1-dimensional linear algebraic group `G = Spec A` (`[IsDomain A]`, `algDim A = 1`)
   acting on a nonempty Zariski-closed projective subset `Z ⊆ ℙ(k^m)` has a fixed point.
   Proved completely algebraically via the finite nonempty `G(k)`-invariant set `V_∞(A)` of
   valuation rings of `K = Frac(A)` over `k` not containing `A`, avoiding any scheme-theoretic
   valuative criterion of properness.

2. **Inductive Borel Fixed Point Theorem** (`borel_fixed_point`):
   Every connected solvable linear algebraic group `G = Spec A` (`[IsDomain A]`,
   `[IsSolvable (WithConv (A →ₐ[k] k))]`) acting on a nonempty Zariski-closed projective subset
   `Z ⊆ ℙ(k^m)` has a fixed point.

3. **Lie–Kolchin Theorem** (`lie_kolchin_common_eigenvector`, `lie_kolchin_upperTriangular_basis`):
   Every finite-dimensional representation of a connected solvable linear algebraic group over
   `k = k̄` admits a simultaneous upper-triangularizing basis.

The structure of connected solvable groups is in `AlgGroups.Structure.Tori.SolvableConjugacy`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped TensorProduct Matrix

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Inductive Borel Fixed Point Theorem and Lie–Kolchin Theorem -/

section InductiveBorel

open scoped commutatorElement MonObj

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- If `A` is a finitely generated integral domain over `k = k̄` with `algDim A = 0`, then `Spec A`
has only one `k`-point, so every `g : WithConv (A →ₐ[k] k)` equals `1`. -/
lemma eq_one_of_algDim_eq_zero_of_isDomain {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (hdim : algDim A = 0) (g : WithConv (A →ₐ[k] k)) : g = 1 := by
  have hfin : Module.Finite k A := (algDim_eq_zero_iff_moduleFinite (k := k) (A := A)).mp hdim
  have halg : Algebra.IsIntegral k A := Algebra.IsIntegral.of_finite k A
  have hsurj : Function.Surjective (algebraMap k A) := by
    intro a
    obtain ⟨p, hp_mon, hpa⟩ := halg.isIntegral a
    have hsplit := (IsAlgClosed.splits p).eq_prod_roots
    have hprod : (p.roots.map fun r => a - algebraMap k A r).prod = 0 := by
      have h1 : Polynomial.aeval a p =
          algebraMap k A p.leadingCoeff * (p.roots.map fun r => a - algebraMap k A r).prod := by
        conv_lhs => rw [hsplit]
        rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
        congr 1
        refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
        simp
      rw [hp_mon.leadingCoeff, map_one, one_mul] at h1
      rw [← h1]
      exact hpa
    obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
    exact ⟨r, (sub_eq_zero.mp hr).symm⟩
  apply WithConv.ofConv_injective
  apply AlgHom.ext; intro a
  obtain ⟨r, rfl⟩ := hsurj a
  change g.ofConv (algebraMap k A r) = (Bialgebra.counitAlgHom k A) (algebraMap k A r)
  rw [AlgHom.commutes, AlgHom.commutes]

/-- Pushforward of a matrix comodule along a bialgebra homomorphism `f : A →ₐc[k] B`. -/
noncomputable def comoduleMap {A B : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] {m : ℕ}
    (ρ : Comodule k A (Fin m → k)) (f : A →ₐc[k] B) : Comodule k B (Fin m → k) :=
  let b := Pi.basisFun k (Fin m)
  comoduleOfMatrix (Matrix.of fun i j => f (ρ.matrixCoeff b i j))
    (fun i j => by
      change Coalgebra.counit (R := k) (f (ρ.matrixCoeff b i j)) = (1 : Matrix (Fin m) (Fin m) k) i j
      have h1 := LinearMap.congr_fun f.counit_comp (ρ.matrixCoeff b i j)
      simp only [LinearMap.comp_apply] at h1
      change Coalgebra.counit (R := k) (f (ρ.matrixCoeff b i j)) =
        Coalgebra.counit (R := k) (ρ.matrixCoeff b i j) at h1
      rw [h1, ρ.counit_matrixCoeff b i j, Matrix.one_apply])
    (fun i j => by
      change Coalgebra.comul (R := k) (f (ρ.matrixCoeff b i j)) = _
      have h1 := LinearMap.congr_fun f.map_comp_comul (ρ.matrixCoeff b i j)
      simp only [LinearMap.comp_apply] at h1
      change TensorProduct.map f.toLinearMap f.toLinearMap
        (Coalgebra.comul (R := k) (ρ.matrixCoeff b i j)) =
        Coalgebra.comul (R := k) (f (ρ.matrixCoeff b i j)) at h1
      rw [← h1, ρ.comul_matrixCoeff b i j, map_sum]
      refine Finset.sum_congr rfl fun l _ => rfl)

omit [IsAlgClosed k] in
lemma comoduleMap_toAutHom {A B : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] {m : ℕ}
    (ρ : Comodule k A (Fin m → k)) (f : A →ₐc[k] B)
    (h : WithConv (B →ₐ[k] k)) (v : Fin m → k) :
    (comoduleMap ρ f).toAutHom h v =
      ρ.toAutHom (WithConv.toConv (h.ofConv.comp f.toAlgHom)) v := by
  ext i
  rw [comoduleMap, comoduleOfMatrix_toAutHom_apply]
  let b := Pi.basisFun k (Fin m)
  have hv_sum : v = ∑ j : Fin m, v j • b j := by
    ext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · simp [b]
    · intro j _ hjl; simp [b, hjl.symm]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  conv_rhs => rw [hv_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hcoeff : ρ.toAutHom (WithConv.toConv (h.ofConv.comp f.toAlgHom)) (b j) i =
      h.ofConv (f (ρ.matrixCoeff b i j)) := by
    change (TensorProduct.rid k (Fin m → k))
      ((h.ofConv.comp f.toAlgHom).toLinearMap.lTensor (Fin m → k) (ρ.coact (b j))) i = _
    rw [ρ.coact_basis b j, map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [b, TensorProduct.rid_tmul]
    · intro l _ hli; simp [b, TensorProduct.rid_tmul, hli.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hcoeff, mul_comm]; rfl

/-- Given a subcomodule `W` of `ρ : Comodule k A V` with a basis `bW : Module.Basis (Fin d) k W`,
build the corresponding `A`-comodule on `Fin d → k` whose action agrees with `W.toComodule` via `bW.equivFun`. -/
noncomputable def subcomoduleCoords {A V : Type u} [CommRing A] [HopfAlgebra k A]
    [AddCommGroup V] [Module k V] {d : ℕ}
    {ρ : Comodule k A V} (W : ρ.Subcomodule) (bW : Module.Basis (Fin d) k W.toSubmodule) :
    Comodule k A (Fin d → k) :=
  comoduleOfMatrix (Matrix.of fun i j => W.toComodule.matrixCoeff bW i j)
    (fun i j => by
      change Coalgebra.counit (R := k) (W.toComodule.matrixCoeff bW i j) = _
      rw [W.toComodule.counit_matrixCoeff bW i j, Matrix.one_apply])
    (fun i j => by
      change Coalgebra.comul (R := k) (W.toComodule.matrixCoeff bW i j) = _
      exact W.toComodule.comul_matrixCoeff bW i j)

omit [IsAlgClosed k] in
lemma subcomoduleCoords_toAutHom {A V : Type u} [CommRing A] [HopfAlgebra k A]
    [AddCommGroup V] [Module k V] {d : ℕ}
    {ρ : Comodule k A V} (W : ρ.Subcomodule) (bW : Module.Basis (Fin d) k W.toSubmodule)
    (g : WithConv (A →ₐ[k] k)) (x : Fin d → k) :
    ((bW.equivFun.symm ((subcomoduleCoords W bW).toAutHom g x) : W.toSubmodule) : V) =
      ρ.toAutHom g ((bW.equivFun.symm x : W.toSubmodule) : V) := by
  have hW_aut : ∀ w : W.toSubmodule, (W.toComodule.toAutHom g w : V) = ρ.toAutHom g w.1 := by
    intro w
    have hco := W.toComodule_coact w
    have hm : W.toSubmodule.subtype ∘ₗ (TensorProduct.rid k W.toSubmodule).toLinearMap ∘ₗ
          g.ofConv.toLinearMap.lTensor W.toSubmodule =
        (TensorProduct.rid k V).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor V ∘ₗ
          W.toSubmodule.subtype.rTensor A := by
      apply TensorProduct.ext'; intro u a; simp [TensorProduct.rid_tmul]
    have h1 := LinearMap.congr_fun hm (W.toComodule.coact w)
    simp only [LinearMap.comp_apply, hco] at h1
    exact h1
  rw [← hW_aut]
  congr 1
  apply bW.equivFun.injective
  rw [bW.equivFun.apply_symm_apply]
  ext i
  rw [subcomoduleCoords, comoduleOfMatrix_toAutHom_apply]
  have hx_sum : bW.equivFun.symm x = ∑ j : Fin d, x j • bW j := by
    apply bW.equivFun.injective
    rw [bW.equivFun.apply_symm_apply, map_sum]
    ext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · simp
    · intro j _ hjl; simp [hjl.symm]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  rw [hx_sum, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  have hcoeff : bW.equivFun (W.toComodule.toAutHom g (bW j)) i =
      g.ofConv (W.toComodule.matrixCoeff bW i j) := by
    change bW.repr (TensorProduct.rid k W.toSubmodule
      (g.ofConv.toLinearMap.lTensor W.toSubmodule (W.toComodule.coact (bW j)))) i = _
    rw [W.toComodule.coact_basis bW j, map_sum, map_sum, map_sum, _root_.sum_apply,
      Finset.sum_eq_single i]
    · simp [TensorProduct.rid_tmul]
    · intro l _ hli; simp [TensorProduct.rid_tmul, hli.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hcoeff, mul_comm]; rfl

/-- **Connectedness and Zariski-closedness of the derived subgroup** `[G, G]` for any connected
smooth affine group `G = Spec A` over `k = k̄` (Borel, *Linear Algebraic Groups*, Prop. 2.3). -/
theorem derivedSubgroup_connected_closed {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] :
    let Γ : Subgroup (WithConv (A →ₐ[k] k)) := ⁅(⊤ : Subgroup (WithConv (A →ₐ[k] k))), ⊤⁆
    IsDomain (A ⧸ vanishingIdeal k A Γ) ∧
    (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (vanishingIdeal k A Γ) g ↔ g ∈ Γ) := by
  intro Γ
  -- Right translation `R_h : A →ₐ[k] A` satisfying `g (R_h a) = (g * h) a`.
  let rightTrans (h : WithConv (A →ₐ[k] k)) : A →ₐ[k] A :=
    (Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp h.ofConv)
      (fun _ _ => Commute.all _ _)).comp (Bialgebra.comulAlgHom k A)
  have hright_eval : ∀ (g h : WithConv (A →ₐ[k] k)) (a : A),
      g.ofConv (rightTrans h a) = (g * h).ofConv a := by
    intro g h a
    change g.ofConv ((Algebra.TensorProduct.lift (AlgHom.id k A)
      ((Algebra.ofId k A).comp h.ofConv) (fun _ _ => Commute.all _ _))
      (Coalgebra.comul (R := k) a)) = _
    rw [AlgHom.convMul_def]
    have hcomp : g.ofConv.comp (Algebra.TensorProduct.lift (AlgHom.id k A)
        ((Algebra.ofId k A).comp h.ofConv) (fun _ _ => Commute.all _ _)) =
      (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map g.ofConv h.ofConv) := by
      apply Algebra.TensorProduct.ext'
      intro a₁ a₂
      simp [Algebra.TensorProduct.lift_tmul, AlgHom.commutes]
    exact AlgHom.congr_fun hcomp (Coalgebra.comul (R := k) a)
  -- Commutator morphism `commHom h : A →ₐ[k] A` inducing `g ↦ g * h * g⁻¹ * h⁻¹ = ⁅g, h⁆`.
  let commHom (h : WithConv (A →ₐ[k] k)) : A →ₐ[k] A :=
    (Algebra.TensorProduct.lmul' k).comp
      ((Algebra.TensorProduct.map (rightTrans h)
        ((HopfAlgebra.antipodeAlgHom k A).comp (rightTrans h⁻¹))).comp
        (Bialgebra.comulAlgHom k A))
  have hcomm_eval : ∀ (g h : WithConv (A →ₐ[k] k)),
      WithConv.toConv (g.ofConv.comp (commHom h)) = ⁅g, h⁆ := by
    intro g h
    apply WithConv.ofConv_injective
    apply AlgHom.ext; intro a
    have hcomm_eq : ⁅g, h⁆ = (g * h) * (g⁻¹ * h⁻¹) := by
      rw [commutatorElement_def]; group
    rw [hcomm_eq]
    change g.ofConv ((Algebra.TensorProduct.lmul' k)
      ((Algebra.TensorProduct.map (rightTrans h)
        ((HopfAlgebra.antipodeAlgHom k A).comp (rightTrans h⁻¹)))
        (Coalgebra.comul (R := k) a))) = ((g * h) * (g⁻¹ * h⁻¹)).ofConv a
    rw [AlgHom.convMul_def]
    have hcomp : g.ofConv.comp ((Algebra.TensorProduct.lmul' k).comp
        (Algebra.TensorProduct.map (rightTrans h)
          ((HopfAlgebra.antipodeAlgHom k A).comp (rightTrans h⁻¹)))) =
        (Algebra.TensorProduct.lmul' k).comp
          (Algebra.TensorProduct.map (g * h).ofConv (g⁻¹ * h⁻¹).ofConv) := by
      apply Algebra.TensorProduct.ext'
      intro a₁ a₂
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.lmul'_apply_tmul, map_mul, hright_eval]
      congr 1
      change g.ofConv (HopfAlgebra.antipode k (rightTrans h⁻¹ a₂)) = (g⁻¹ * h⁻¹).ofConv a₂
      have hinv : g.ofConv (HopfAlgebra.antipode k (rightTrans h⁻¹ a₂)) = g⁻¹.ofConv (rightTrans h⁻¹ a₂) := rfl
      rw [hinv, hright_eval]
    exact AlgHom.congr_fun hcomp (Coalgebra.comul (R := k) a)
  have hone : ∀ h : WithConv (A →ₐ[k] k),
      ∃ x : A →ₐ[k] k, x.comp (commHom h) = Bialgebra.counitAlgHom k A := by
    intro h
    refine ⟨Bialgebra.counitAlgHom k A, ?_⟩
    have h1 := hcomm_eval 1 h
    rw [commutatorElement_one_left] at h1
    exact congrArg WithConv.ofConv h1
  have hgen := subgroup_generated_by_irreducibles (k := k) (A := A)
    (Idx := WithConv (A →ₐ[k] k)) (fun _ => A) commHom hone
  -- Show the generated subgroup equals `Γ = ⁅⊤, ⊤⁆`.
  have hΓ_eq : Subgroup.closure {g : WithConv (A →ₐ[k] k) |
      ∃ (h : WithConv (A →ₐ[k] k)) (x : A →ₐ[k] k), g = WithConv.toConv (x.comp (commHom h))} = Γ := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨h, x, rfl⟩
      rw [show WithConv.toConv (x.comp (commHom h)) = ⁅WithConv.toConv x, h⁆ from
        hcomm_eval (WithConv.toConv x) h]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    · rw [Subgroup.commutator_le]
      intro g _ h _
      exact Subgroup.subset_closure ⟨h, g.ofConv, (hcomm_eval g h).symm⟩
  rw [hΓ_eq] at hgen
  refine ⟨hgen.1, fun g => ⟨fun hg => ?_, fun hg a ha => ha g hg⟩⟩
  refine hgen.2 g ?_
  rw [zariskiClosure, ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
  intro a ha
  have hpre : (Spec.preimage (ClosedSubgroupScheme.affineLeft (affinePointsEquiv g))).hom = g.ofConv.toRingHom :=
    congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom g.ofConv.toRingHom))
  rw [hpre]
  exact hg a ha

omit [IsAlgClosed k] in
/-- Eigenvectors for pairwise distinct characters `χ : Fin r → (H →* kˣ)` are linearly independent. -/
private lemma linearIndependent_eigenvectors_of_distinct_chars {H V : Type*} [Group H]
    [AddCommGroup V] [Module k V] (ρ : H →* (V ≃ₗ[k] V)) {r : ℕ}
    (χ : Fin r → (H →* kˣ)) (hχ_inj : Function.Injective χ)
    (v : Fin r → V) (hv_ne : ∀ i, v i ≠ 0)
    (hv_eig : ∀ i (h : H), ρ h (v i) = (χ i h : k) • v i) :
    LinearIndependent k v := by
  induction r with
  | zero => exact linearIndependent_empty_type
  | succ r ih =>
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Apply `ρ h - χ (Fin.last r) h • id` to `∑ i, c i • v i = 0`.
    have hkill : ∀ h : H, ∑ i : Fin r, (c i.castSucc * ((χ i.castSucc h : k) - (χ (Fin.last r) h : k))) • v i.castSucc = 0 := by
      intro h
      have h1 := congrArg (ρ h) hc
      rw [map_zero, map_sum] at h1
      have h2 := congrArg ((χ (Fin.last r) h : k) • ·) hc
      rw [smul_zero, Finset.smul_sum] at h2
      have hsub : (∑ i : Fin (r + 1), ρ h (c i • v i)) -
          ∑ i : Fin (r + 1), (χ (Fin.last r) h : k) • (c i • v i) = 0 := by
        rw [h1, h2, sub_self]
      rw [← Finset.sum_sub_distrib, Fin.sum_univ_castSucc] at hsub
      have hlast : ρ h (c (Fin.last r) • v (Fin.last r)) -
          (χ (Fin.last r) h : k) • (c (Fin.last r) • v (Fin.last r)) = 0 := by
        rw [map_smul, hv_eig, smul_smul, smul_smul, mul_comm, sub_self]
      rw [hlast, add_zero] at hsub
      refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans hsub
      rw [map_smul, hv_eig, smul_smul, smul_smul, ← sub_smul]
      congr 1; ring
    have hli_r : LinearIndependent k (fun i : Fin r => v i.castSucc) :=
      ih (fun i => χ i.castSucc) (fun i j h => Fin.castSucc_injective r (hχ_inj h))
        (fun i => v i.castSucc) (fun i => hv_ne i.castSucc) (fun i => hv_eig i.castSucc)
    have hc_cast : ∀ i : Fin r, c i.castSucc = 0 := by
      intro i
      have hne_char : χ i.castSucc ≠ χ (Fin.last r) :=
        fun h => (Fin.castSucc_lt_last i).ne (hχ_inj h)
      obtain ⟨h, hh⟩ : ∃ h : H, χ i.castSucc h ≠ χ (Fin.last r) h := by
        by_contra hall; push Not at hall
        exact hne_char (MonoidHom.ext hall)
      have hcoeff := Fintype.linearIndependent_iff.mp hli_r _ (hkill h) i
      exact (mul_eq_zero.mp hcoeff).resolve_right
        (sub_ne_zero.mpr fun heq => hh (Units.ext heq))
    intro i
    refine Fin.lastCases ?_ hc_cast i
    rw [Fin.sum_univ_castSucc] at hc
    have hsum0 : ∑ j : Fin r, c j.castSucc • v j.castSucc = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hc_cast j, zero_smul]
    rw [hsum0, zero_add] at hc
    exact (smul_eq_zero.mp hc).resolve_right (hv_ne (Fin.last r))

/-- **Rigidity of normal-subgroup eigencharacters**: if `G = Spec A` is connected (`[IsDomain A]`)
and `H ◁ G(k)` is a normal subgroup, then for any finite-dimensional comodule `ρ` and any
`H`-eigenvector `v₁ ≠ 0` with eigencharacter `χ : H →* kˣ`, `χ` is `G(k)`-conjugation-invariant:
`χ(g⁻¹ h g) = χ(h)` for all `g ∈ G(k)` and `h ∈ H`. Consequently the `χ`-eigenspace `V_χ` is
`G(k)`-invariant. -/
theorem character_conj_invariant_of_isDomain {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    {H : Subgroup (WithConv (A →ₐ[k] k))} [H.Normal] {m : ℕ}
    (ρ : Comodule k A (Fin m → k))
    (χ : H →* kˣ) {v₁ : Fin m → k} (hv₁_ne : v₁ ≠ 0)
    (hv₁_eig : ∀ h : H, ρ.toAutHom h.1 v₁ = (χ h : k) • v₁) :
    ∀ (g : WithConv (A →ₐ[k] k)) (h : H),
      χ ⟨g⁻¹ * h.1 * g, by simpa [inv_inv] using (‹H.Normal›).conj_mem h.1 h.2 g⁻¹⟩ = χ h := by
  classical
  -- Step 1: The set of eigencharacters `χ_g(h) = χ(g⁻¹ h g)` occurring on `k^m` is finite (≤ m).
  have hnorm_inv : ∀ (g : WithConv (A →ₐ[k] k)) (h : H), g⁻¹ * h.1 * g ∈ H := fun g h => by
    simpa [inv_inv] using (‹H.Normal›).conj_mem h.1 h.2 g⁻¹
  let conjChar (g : WithConv (A →ₐ[k] k)) : H →* kˣ :=
    { toFun := fun h => χ ⟨g⁻¹ * h.1 * g, hnorm_inv g h⟩
      map_one' := by
        have h1 : (⟨g⁻¹ * (1 : H).1 * g, hnorm_inv g 1⟩ : H) = 1 := by
          ext : 1; change g⁻¹ * 1 * g = 1; group
        rw [h1, map_one]
      map_mul' := fun h₁ h₂ => by
        have h1 : (⟨g⁻¹ * (h₁ * h₂).1 * g, hnorm_inv g (h₁ * h₂)⟩ : H) =
            ⟨g⁻¹ * h₁.1 * g, hnorm_inv g h₁⟩ * ⟨g⁻¹ * h₂.1 * g, hnorm_inv g h₂⟩ := by
          ext : 1; change g⁻¹ * (h₁.1 * h₂.1) * g = (g⁻¹ * h₁.1 * g) * (g⁻¹ * h₂.1 * g); group
        rw [h1, map_mul] }
  have hgv₁_eig : ∀ (g : WithConv (A →ₐ[k] k)) (h : H),
      ρ.toAutHom h.1 (ρ.toAutHom g v₁) = (conjChar g h : k) • ρ.toAutHom g v₁ := by
    intro g h
    have hconj : h.1 * g = g * (g⁻¹ * h.1 * g) := by group
    have hact : ρ.toAutHom h.1 (ρ.toAutHom g v₁) =
        ρ.toAutHom g (ρ.toAutHom (g⁻¹ * h.1 * g) v₁) := by
      rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp]
    rw [hact]
    have heig := hv₁_eig ⟨g⁻¹ * h.1 * g, hnorm_inv g h⟩
    change ρ.toAutHom g (ρ.toAutHom (g⁻¹ * h.1 * g) v₁) = _
    rw [heig, map_smul]; rfl
  let S_chars : Set (H →* kˣ) := Set.range conjChar
  have hS_fin : S_chars.Finite := by
    by_contra hinf
    have _ : Infinite S_chars := Set.infinite_coe_iff.mpr hinf
    let emb := Infinite.natEmbedding S_chars
    let ψ : Fin (m + 1) → (H →* kˣ) := fun i => (emb i.1).1
    have hψ_inj : Function.Injective ψ := fun i j h => Fin.ext (emb.injective (Subtype.ext h))
    choose g_of hg_of using fun i : Fin (m + 1) => (emb i.1).2
    let vecs : Fin (m + 1) → (Fin m → k) := fun i => ρ.toAutHom (g_of i) v₁
    have hli := linearIndependent_eigenvectors_of_distinct_chars
      (ρ.toAutHom.comp H.subtype) ψ hψ_inj vecs
      (fun i h0 => hv₁_ne ((ρ.toAutHom (g_of i)).injective (h0.trans (map_zero _).symm)))
      (fun i h => by
        change ρ.toAutHom h.1 (ρ.toAutHom (g_of i) v₁) = ((emb i.1).1 h : k) • ρ.toAutHom (g_of i) v₁
        rw [← hg_of i]; exact hgv₁_eig (g_of i) h)
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_pi] at hcard
    omega
  -- Step 2: For a fixed `h : H`, express `g ↦ (conjChar g h : k)` as a regular function `f_h ∈ A`.
  intro g₀ h
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, v₁ i₀ ≠ 0 := Function.ne_iff.mp hv₁_ne
  let b := Pi.basisFun k (Fin m)
  let rightTrans (x : WithConv (A →ₐ[k] k)) : A →ₐ[k] A :=
    (Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp x.ofConv)
      (fun _ _ => Commute.all _ _)).comp (Bialgebra.comulAlgHom k A)
  have hright_eval : ∀ (x y : WithConv (A →ₐ[k] k)) (a : A),
      x.ofConv (rightTrans y a) = (x * y).ofConv a := by
    intro x y a
    change x.ofConv ((Algebra.TensorProduct.lift (AlgHom.id k A)
      ((Algebra.ofId k A).comp y.ofConv) (fun _ _ => Commute.all _ _))
      (Coalgebra.comul (R := k) a)) = _
    rw [AlgHom.convMul_def]
    have hcomp : x.ofConv.comp (Algebra.TensorProduct.lift (AlgHom.id k A)
        ((Algebra.ofId k A).comp y.ofConv) (fun _ _ => Commute.all _ _)) =
      (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map x.ofConv y.ofConv) := by
      apply Algebra.TensorProduct.ext'
      intro a₁ a₂; simp [Algebra.TensorProduct.lift_tmul, AlgHom.commutes]
    exact AlgHom.congr_fun hcomp (Coalgebra.comul (R := k) a)
  -- Conjugation comorphism `conjHom h : A →ₐ[k] A` inducing `g ↦ g⁻¹ * h * g`.
  let conjHom : A →ₐ[k] A :=
    (Algebra.TensorProduct.lmul' k).comp
      ((Algebra.TensorProduct.map ((HopfAlgebra.antipodeAlgHom k A).comp (rightTrans h.1))
        (AlgHom.id k A)).comp (Bialgebra.comulAlgHom k A))
  have hconj_eval : ∀ (g : WithConv (A →ₐ[k] k)) (a : A),
      g.ofConv (conjHom a) = (g⁻¹ * h.1 * g).ofConv a := by
    intro g a
    change g.ofConv ((Algebra.TensorProduct.lmul' k)
      ((Algebra.TensorProduct.map ((HopfAlgebra.antipodeAlgHom k A).comp (rightTrans h.1))
        (AlgHom.id k A)) (Coalgebra.comul (R := k) a))) = ((g⁻¹ * h.1) * g).ofConv a
    rw [AlgHom.convMul_def]
    have hcomp : g.ofConv.comp ((Algebra.TensorProduct.lmul' k).comp
        (Algebra.TensorProduct.map ((HopfAlgebra.antipodeAlgHom k A).comp (rightTrans h.1))
          (AlgHom.id k A))) =
        (Algebra.TensorProduct.lmul' k).comp
          (Algebra.TensorProduct.map (g⁻¹ * h.1).ofConv g.ofConv) := by
      apply Algebra.TensorProduct.ext'
      intro a₁ a₂
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.lmul'_apply_tmul, map_mul, AlgHom.id_apply]
      congr 1
      change g.ofConv (HopfAlgebra.antipode k (rightTrans h.1 a₁)) = (g⁻¹ * h.1).ofConv a₁
      exact hright_eval g⁻¹ h.1 a₁
    exact AlgHom.congr_fun hcomp (Coalgebra.comul (R := k) a)
  let f_h : A := algebraMap k A (v₁ i₀)⁻¹ *
    ∑ j : Fin m, conjHom (ρ.matrixCoeff b i₀ j) * algebraMap k A (v₁ j)
  have hfh_eval : ∀ g : WithConv (A →ₐ[k] k), g.ofConv f_h = (conjChar g h : k) := by
    intro g
    dsimp only [f_h]
    rw [map_mul, AlgHom.commutes, map_sum]
    have hsum_eq : ∑ j : Fin m, g.ofConv (conjHom (ρ.matrixCoeff b i₀ j) * algebraMap k A (v₁ j)) =
        ρ.toAutHom (g⁻¹ * h.1 * g) v₁ i₀ := by
      have hv₁_sum : v₁ = ∑ j : Fin m, v₁ j • b j := by
        ext l
        rw [Finset.sum_apply, Finset.sum_eq_single l]
        · simp [b]
        · intro j _ hjl; simp [b, hjl.symm]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      conv_rhs => rw [hv₁_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, AlgHom.commutes, hconj_eval, map_smul, Pi.smul_apply, smul_eq_mul]
      have hcoeff : ρ.toAutHom (g⁻¹ * h.1 * g) (b j) i₀ =
          (g⁻¹ * h.1 * g).ofConv (ρ.matrixCoeff b i₀ j) := by
        change (TensorProduct.rid k (Fin m → k))
          ((g⁻¹ * h.1 * g).ofConv.toLinearMap.lTensor (Fin m → k) (ρ.coact (b j))) i₀ = _
        rw [ρ.coact_basis b j, map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single i₀]
        · simp [b, TensorProduct.rid_tmul]
        · intro l _ hli; simp [b, TensorProduct.rid_tmul, hli.symm]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      rw [hcoeff, mul_comm]; rfl
    rw [hsum_eq]
    have heig := congrFun (hv₁_eig ⟨g⁻¹ * h.1 * g, hnorm_inv g h⟩) i₀
    change ρ.toAutHom (g⁻¹ * h.1 * g) v₁ i₀ = (conjChar g h : k) * v₁ i₀ at heig
    rw [heig]
    change (v₁ i₀)⁻¹ * ((conjChar g h : k) * v₁ i₀) = (conjChar g h : k)
    field_simp [hi₀]
  -- Since `f_h(g)` lies in the finite set `S_vals = { (ψ h : k) | ψ ∈ S_chars }`, `f_h` is constant.
  let S_vals : Finset k := hS_fin.toFinset.image fun ψ => (ψ h : k)
  have hprod_zero : (∏ c ∈ S_vals, (f_h - algebraMap k A c)) = 0 := by
    refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun g0 => ?_).eq_zero
    let g : WithConv (A →ₐ[k] k) := WithConv.toConv g0
    change g.ofConv (∏ c ∈ S_vals, (f_h - algebraMap k A c)) = 0
    rw [map_prod]
    have hmem : (conjChar g h : k) ∈ S_vals :=
      Finset.mem_image.mpr ⟨conjChar g, hS_fin.mem_toFinset.mpr ⟨g, rfl⟩, rfl⟩
    refine Finset.prod_eq_zero hmem ?_
    rw [map_sub, AlgHom.commutes, hfh_eval g]; exact sub_self _
  rw [Finset.prod_eq_zero_iff] at hprod_zero
  obtain ⟨c, _, hc⟩ := hprod_zero
  have hfh_const : f_h = algebraMap k A c := sub_eq_zero.mp hc
  have h1 := hfh_eval 1
  have h2 := hfh_eval g₀
  rw [hfh_const, AlgHom.commutes] at h1 h2
  have h1' : (conjChar 1 h : k) = (χ h : k) := by
    congr 1
    change χ ⟨1⁻¹ * h.1 * 1, _⟩ = χ h
    congr 1; ext : 1; simp
  apply Units.ext
  change (conjChar g₀ h : k) = (χ h : k)
  rw [← h1', ← h1, ← h2]

/-- On the derived subgroup `Γ = ⁅G(k), G(k)⁆` of a connected group `G = Spec A`, any eigencharacter
`χ : Γ →* kˣ` occurring in a finite-dimensional comodule `ρ` is trivial (`χ = 1`). -/
private lemma character_trivial_of_derived {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] {m : ℕ}
    (ρ : Comodule k A (Fin m → k))
    (χ : (⁅(⊤ : Subgroup (WithConv (A →ₐ[k] k))), (⊤ : Subgroup (WithConv (A →ₐ[k] k)))⁆ :
      Subgroup (WithConv (A →ₐ[k] k))) →* kˣ)
    {v₁ : Fin m → k} (hv₁_ne : v₁ ≠ 0)
    (hv₁_eig : ∀ h : (⁅(⊤ : Subgroup (WithConv (A →ₐ[k] k))), (⊤ : Subgroup (WithConv (A →ₐ[k] k)))⁆ :
      Subgroup (WithConv (A →ₐ[k] k))),
      ρ.toAutHom h.1 v₁ = (χ h : k) • v₁) :
    ∀ h : (⁅(⊤ : Subgroup (WithConv (A →ₐ[k] k))), (⊤ : Subgroup (WithConv (A →ₐ[k] k)))⁆ :
      Subgroup (WithConv (A →ₐ[k] k))), χ h = 1 := by
  classical
  let Γ : Subgroup (WithConv (A →ₐ[k] k)) := ⁅(⊤ : Subgroup (WithConv (A →ₐ[k] k))), ⊤⁆
  let Vχ : Submodule k (Fin m → k) :=
    { carrier := { v | ∀ h : Γ, ρ.toAutHom h.1 v = (χ h : k) • v }
      zero_mem' := fun h => by rw [map_zero, smul_zero]
      add_mem' := fun {u v} hu hv h => by rw [map_add, hu h, hv h, smul_add]
      smul_mem' := fun c {v} hv h => by rw [map_smul, hv h, smul_comm] }
  have hVχ_inv : ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k), v ∈ Vχ → ρ.toAutHom g v ∈ Vχ := by
    intro g v hv h
    have hconj : h.1 * g = g * (g⁻¹ * h.1 * g) := by group
    have hact : ρ.toAutHom h.1 (ρ.toAutHom g v) =
        ρ.toAutHom g (ρ.toAutHom (g⁻¹ * h.1 * g) v) := by
      rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp]
    rw [hact]
    have hmem : g⁻¹ * h.1 * g ∈ Γ := by
      simpa [inv_inv] using (inferInstance : Γ.Normal).conj_mem h.1 h.2 g⁻¹
    have hv' := hv ⟨g⁻¹ * h.1 * g, hmem⟩
    change ρ.toAutHom g (ρ.toAutHom (g⁻¹ * h.1 * g) v) = _
    rw [hv', map_smul]
    have hchi_eq := character_conj_invariant_of_isDomain (k := k) (H := Γ) ρ χ hv₁_ne hv₁_eig g h
    rw [hchi_eq]
  have hVχ_nontriv : Nontrivial Vχ := ⟨⟨⟨v₁, hv₁_eig⟩, 0, fun h => hv₁_ne (congrArg Subtype.val h)⟩⟩
  let d := Module.finrank k Vχ
  have hd_pos : 0 < d := Module.finrank_pos
  let bW : Module.Basis (Fin d) k Vχ := Module.finBasis k Vχ
  -- The determinant homomorphism `detHom : G(k) →* kˣ` on `Vχ` kills every element of `Γ = ⁅⊤, ⊤⁆`.
  let restrictAut (g : WithConv (A →ₐ[k] k)) : Vχ ≃ₗ[k] Vχ :=
    { toFun := fun v => ⟨ρ.toAutHom g v.1, hVχ_inv g v.1 v.2⟩
      invFun := fun v => ⟨ρ.toAutHom g⁻¹ v.1, hVχ_inv g⁻¹ v.1 v.2⟩
      left_inv := fun v => Subtype.ext (by
        change ρ.toAutHom g⁻¹ (ρ.toAutHom g v.1) = v.1
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
      right_inv := fun v => Subtype.ext (by
        change ρ.toAutHom g (ρ.toAutHom g⁻¹ v.1) = v.1
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
      map_add' := fun u v => Subtype.ext (map_add _ _ _)
      map_smul' := fun c v => Subtype.ext (map_smul _ _ _) }
  let detHom : WithConv (A →ₐ[k] k) →* kˣ :=
    { toFun := fun g =>
        Units.mk0 (LinearMap.det (restrictAut g).toLinearMap) (by
          intro h0
          have h1 := LinearMap.det_comp (restrictAut g⁻¹).toLinearMap (restrictAut g).toLinearMap
          have hcomp : (restrictAut g⁻¹).toLinearMap.comp (restrictAut g).toLinearMap = LinearMap.id := by
            apply LinearMap.ext; intro v; exact (restrictAut g).left_inv v
          rw [hcomp, LinearMap.det_id, h0, mul_zero] at h1
          exact one_ne_zero h1)
      map_one' := by
        apply Units.ext
        change LinearMap.det (restrictAut 1).toLinearMap = 1
        have h1 : (restrictAut 1).toLinearMap = LinearMap.id := by
          apply LinearMap.ext; intro v; apply Subtype.ext
          change (ρ.toAutHom 1 v.1) = v.1; rw [map_one]; rfl
        rw [h1, LinearMap.det_id]
      map_mul' := fun g₁ g₂ => by
        apply Units.ext
        change LinearMap.det (restrictAut (g₁ * g₂)).toLinearMap =
          LinearMap.det (restrictAut g₁).toLinearMap * LinearMap.det (restrictAut g₂).toLinearMap
        have h1 : (restrictAut (g₁ * g₂)).toLinearMap =
            (restrictAut g₁).toLinearMap.comp (restrictAut g₂).toLinearMap := by
          apply LinearMap.ext; intro v; apply Subtype.ext
          change ρ.toAutHom (g₁ * g₂) v.1 = ρ.toAutHom g₁ (ρ.toAutHom g₂ v.1)
          rw [map_mul]; rfl
        rw [h1, LinearMap.det_comp] }
  have hdet_triv : ∀ h : Γ, detHom h.1 = 1 := by
    have hle : Γ ≤ detHom.ker := by
      rw [Subgroup.commutator_le]
      intro g₁ _ g₂ _
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
      rw [mul_right_comm (detHom g₁), mul_inv_cancel, one_mul, mul_inv_cancel]
    intro h; exact hle h.2
  -- Therefore `(χ h : k) ^ d = 1` for every `h : Γ`.
  have hpow_one : ∀ h : Γ, (χ h : k) ^ d = 1 := by
    intro h
    have h1 := congrArg Units.val (hdet_triv h)
    change LinearMap.det (restrictAut h.1).toLinearMap = 1 at h1
    have hscal : (restrictAut h.1).toLinearMap = (χ h : k) • LinearMap.id := by
      apply LinearMap.ext; intro v; apply Subtype.ext; exact v.2 h
    rw [hscal, LinearMap.det_smul, LinearMap.det_id, mul_one] at h1
    exact h1
  -- On the connected group `Spec (A ⧸ vanishingIdeal k A Γ)`, `h ↦ (χ h : k)` is a regular function
  -- `a_χ` satisfying `a_χ ^ d = 1`, hence constant `= 1`.
  let J := vanishingIdeal k A Γ
  have ⟨hdomJ, hclosedJ⟩ := derivedSubgroup_connected_closed (k := k) (A := A)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, v₁ i₀ ≠ 0 := Function.ne_iff.mp hv₁_ne
  let b := Pi.basisFun k (Fin m)
  let a_raw : A := algebraMap k A (v₁ i₀)⁻¹ *
    ∑ j : Fin m, ρ.matrixCoeff b i₀ j * algebraMap k A (v₁ j)
  let a_χ : A ⧸ J := Ideal.Quotient.mk J a_raw
  have haχ_eval : ∀ h : Γ, (Ideal.Quotient.liftₐ J h.1.ofConv (fun _ ha => ha h.1 h.2)) a_χ = (χ h : k) := by
    intro h
    change h.1.ofConv a_raw = (χ h : k)
    dsimp only [a_raw]
    rw [map_mul, AlgHom.commutes, map_sum]
    have hsum_eq : ∑ j : Fin m, h.1.ofConv (ρ.matrixCoeff b i₀ j * algebraMap k A (v₁ j)) =
        ρ.toAutHom h.1 v₁ i₀ := by
      have hv₁_sum : v₁ = ∑ j : Fin m, v₁ j • b j := by
        ext l
        rw [Finset.sum_apply, Finset.sum_eq_single l]
        · simp [b]
        · intro j _ hjl; simp [b, hjl.symm]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      conv_rhs => rw [hv₁_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, AlgHom.commutes, map_smul, Pi.smul_apply, smul_eq_mul]
      have hcoeff : ρ.toAutHom h.1 (b j) i₀ = h.1.ofConv (ρ.matrixCoeff b i₀ j) := by
        change (TensorProduct.rid k (Fin m → k))
          (h.1.ofConv.toLinearMap.lTensor (Fin m → k) (ρ.coact (b j))) i₀ = _
        rw [ρ.coact_basis b j, map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single i₀]
        · simp [b, TensorProduct.rid_tmul]
        · intro l _ hli; simp [b, TensorProduct.rid_tmul, hli.symm]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      rw [hcoeff, mul_comm]; rfl
    rw [hsum_eq, hv₁_eig h, Pi.smul_apply, smul_eq_mul]
    change (v₁ i₀)⁻¹ * ((χ h : k) * v₁ i₀) = (χ h : k)
    field_simp [hi₀]
  have haχ_pow : a_χ ^ d - 1 = 0 := by
    refine (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A ⧸ J) fun φ => ?_).eq_zero
    let g : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k J))
    have hg_mem : g ∈ Γ := (hclosedJ g).mp fun x hx => by
      change φ (Ideal.Quotient.mk J x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    have hφ_eq : φ = Ideal.Quotient.liftₐ J g.ofConv (fun _ ha => ha g hg_mem) := by
      apply AlgHom.ext; intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rfl
    rw [map_sub, map_pow, map_one, hφ_eq, haχ_eval ⟨g, hg_mem⟩, hpow_one ⟨g, hg_mem⟩, sub_self]
  -- Split `X ^ d - 1` over `k = k̄` to conclude `a_χ = 1` in the domain `A ⧸ J`.
  let P : Polynomial k := Polynomial.X ^ d - 1
  have hP_eval : Polynomial.aeval a_χ P = 0 := by
    simp [P, haχ_pow]
  have hP_mon : P.Monic := Polynomial.monic_X_pow_sub_C 1 hd_pos.ne'
  have hsplit := (IsAlgClosed.splits P).eq_prod_roots
  have hprod0 : (P.roots.map fun r => a_χ - algebraMap k (A ⧸ J) r).prod = 0 := by
    have h1 : Polynomial.aeval a_χ P =
        algebraMap k (A ⧸ J) P.leadingCoeff *
          (P.roots.map fun r => a_χ - algebraMap k (A ⧸ J) r).prod := by
      conv_lhs => rw [hsplit]
      rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
      congr 1
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
      simp
    rw [hP_mon.leadingCoeff, map_one, one_mul] at h1
    rw [← h1, hP_eval]
  obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
  have haχ_const : a_χ = algebraMap k (A ⧸ J) r := sub_eq_zero.mp hr
  have hr1 : r = 1 := by
    have h1 := haχ_eval 1
    rw [haχ_const, AlgHom.commutes, map_one] at h1
    exact h1
  intro h
  apply Units.ext
  have h2 := haχ_eval h
  rw [haχ_const, hr1, map_one, map_one] at h2
  exact h2.symm

/-- Every positive-dimensional connected unipotent group `G = Spec A` over `k = k̄` admits a
non-constant homomorphism to `𝔾_a`, yielding a connected normal unipotent closed subgroup `N ◁ G`
of dimension `algDim A - 1`. -/
private lemma exists_codim_one_normal_of_unipotent {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hunip : IsUnipotent k (Spec[k] A)) (hdim : 1 ≤ algDim A) :
    ∃ (J : Ideal A) (_ : J.IsHopfIdeal k),
      IsDomain (A ⧸ J) ∧
      algDim (A ⧸ J) = algDim A - 1 ∧
      (∀ g h : WithConv (A →ₐ[k] k), KillsIdeal k A J h → KillsIdeal k A J (g * h * g⁻¹)) := by
  classical
  -- Step 1: Embed `A` faithfully into a finite-dimensional comodule `W` and upper-unitriangularize.
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨W, hWfin, hSW⟩ := (regularComodule k A).exists_fg_subcomodule_containing S
  have hW_fd : FiniteDimensional k W.toSubmodule := hWfin
  let SAut : Set (W.toSubmodule ≃ₗ[k] W.toSubmodule) :=
    Set.range fun g : WithConv (A →ₐ[k] k) => W.toComodule.toAutHom g
  have hSAut_mul : ∀ f₁ ∈ SAut, ∀ f₂ ∈ SAut, f₁ * f₂ ∈ SAut := by
    rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
    exact ⟨g₁ * g₂, map_mul _ g₁ g₂⟩
  have hSAut_unip : ∀ f ∈ SAut, IsUnipotentElem f := by
    rintro _ ⟨g, rfl⟩
    have hg_unip : IsUnipotentPoint g :=
      (isUnipotent_iff_forall_isUnipotentPoint (k := k) (A := A)).mp hunip g
    rw [hg_unip]
    exact (jordan_comodule W.toComodule g).2.1
  obtain ⟨b, hb⟩ := kolchin_upperUnitriangular_basis SAut hSAut_mul hSAut_unip
  let n := Module.finrank k W.toSubmodule
  let c (i j : Fin n) : A := W.toComodule.matrixCoeff b i j
  -- Show `c i j = 0` for `i > j` and `c i i = 1` (by Nullstellensatz on the domain `A`).
  have hc_eval : ∀ (g : WithConv (A →ₐ[k] k)) (i j : Fin n),
      g.ofConv (c i j) = LinearMap.toMatrix b b (W.toComodule.toAutHom g).toLinearMap i j := by
    intro g i j
    rw [LinearMap.toMatrix_apply]
    change g.ofConv (W.toComodule.matrixCoeff b i j) =
      b.repr (TensorProduct.rid k W.toSubmodule
        (g.ofConv.toLinearMap.lTensor W.toSubmodule (W.toComodule.coact (b j)))) i
    rw [W.toComodule.coact_basis b j, map_sum, map_sum, map_sum, _root_.sum_apply,
      Finset.sum_eq_single i]
    · simp [TensorProduct.rid_tmul]
    · intro l _ hli; simp [TensorProduct.rid_tmul, hli.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hc_lower : ∀ i j : Fin n, j < i → c i j = 0 := by
    intro i j hji
    refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun g0 => ?_).eq_zero
    let g : WithConv (A →ₐ[k] k) := WithConv.toConv g0
    change g.ofConv (c i j) = 0
    rw [hc_eval]
    exact (hb _ ⟨g, rfl⟩).2 i j hji
  have hc_diag : ∀ i : Fin n, c i i = 1 := by
    intro i
    apply eq_of_sub_eq_zero
    refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun g0 => ?_).eq_zero
    let g : WithConv (A →ₐ[k] k) := WithConv.toConv g0
    change g.ofConv (c i i - 1) = 0
    rw [map_sub, map_one, hc_eval, (hb _ ⟨g, rfl⟩).1 i, sub_self]
  -- Show `∃ i j : Fin n, i < j ∧ c i j ≠ 0` (else `A = k`, contradicting `algDim A ≥ 1`).
  have hex_nz : ∃ i j : Fin n, i < j ∧ c i j ≠ 0 := by
    by_contra hall; push Not at hall
    have hc_scalar : ∀ i j : Fin n, ∃ r : k, c i j = algebraMap k A r := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact ⟨0, by rw [hall i j hij, map_zero]⟩
      · exact ⟨1, by rw [hc_diag i, map_one]⟩
      · exact ⟨0, by rw [hc_lower i j hji, map_zero]⟩
    -- Every `s ∈ S ⊆ W` is a `k`-linear combination of `c i j` via counit.
    have hA_scalar : ∀ a : A, ∃ r : k, a = algebraMap k A r := by
      have hS_sub : ∀ s ∈ S, ∃ r : k, s = algebraMap k A r := by
        intro s hs
        have hco : Coalgebra.comul (R := k) s =
            (W.toSubmodule.subtype.rTensor A) (W.toComodule.coact ⟨s, hSW s hs⟩) :=
          (W.toComodule_coact ⟨s, hSW s hs⟩).symm
        have hleft := congrArg ((TensorProduct.lid k A).toLinearMap ∘ₗ
          (Coalgebra.counit (R := k) (A := A)).rTensor A) hco
        simp only [LinearMap.comp_apply] at hleft
        have hlhs : (TensorProduct.lid k A).toLinearMap
            ((Coalgebra.counit (R := k) (A := A)).rTensor A (Coalgebra.comul (R := k) s)) = s := by
          have h1 := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := A)) s
          simp only [LinearMap.comp_apply] at h1
          rw [h1]; simp [TensorProduct.lid_tmul]
        rw [hlhs] at hleft
        have hdecomp : (⟨s, hSW s hs⟩ : W.toSubmodule) = ∑ j : Fin n, b.repr ⟨s, hSW s hs⟩ j • b j :=
          (b.sum_repr ⟨s, hSW s hs⟩).symm
        rw [hdecomp, map_sum, map_sum, map_sum, map_sum] at hleft
        have hterm : ∀ j : Fin n,
            (TensorProduct.lid k A).toLinearMap ((Coalgebra.counit (R := k) (A := A)).rTensor A
              ((W.toSubmodule.subtype.rTensor A) (W.toComodule.coact (b.repr ⟨s, hSW s hs⟩ j • b j)))) =
            ∑ i : Fin n, algebraMap k A (b.repr ⟨s, hSW s hs⟩ j * Coalgebra.counit (R := k) (b i).1) * c i j := by
          intro j
          rw [map_smul, W.toComodule.coact_basis b j, Finset.smul_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
            map_smul, map_smul]
          change (TensorProduct.lid k A)
            ((b.repr ⟨s, hSW s hs⟩ j * Coalgebra.counit (R := k) (b i).1) ⊗ₜ[k] c i j) = _
          rw [TensorProduct.lid_tmul, Algebra.smul_def]
        simp_rw [hterm] at hleft
        rw [hleft]
        refine ⟨∑ j : Fin n, ∑ i : Fin n,
          b.repr ⟨s, hSW s hs⟩ j * Coalgebra.counit (R := k) (b i).1 * (hc_scalar i j).choose, ?_⟩
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul (algebraMap k A) (_ * _) (hc_scalar i j).choose]
        exact congrArg (_ * ·) (hc_scalar i j).choose_spec
      intro a
      have ha : a ∈ Algebra.adjoin k (S : Set A) := hS.symm ▸ Algebra.mem_top
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
      · intro s hs; exact hS_sub s hs
      · intro r; exact ⟨r, rfl⟩
      · rintro _ _ _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩; exact ⟨r₁ + r₂, (map_add _ _ _).symm⟩
      · rintro _ _ _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩; exact ⟨r₁ * r₂, (map_mul _ _ _).symm⟩
    -- Then `Module.Finite k A`, so `algDim A = 0`, contradicting `1 ≤ algDim A`.
    have hfinA : Module.Finite k A := Module.finite_def.mpr ⟨{1}, by
      rw [eq_top_iff]; intro a _
      obtain ⟨r, rfl⟩ := hA_scalar a
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span (Finset.mem_singleton_self 1))⟩
    have hdim0 : algDim A = 0 := (algDim_eq_zero_iff_moduleFinite (k := k) (A := A)).mpr hfinA
    omega
  -- Step 2: Pick minimum positive offset `r = j.1 - i.1` with `c i j ≠ 0`.
  have hex_r : ∃ r : ℕ, 0 < r ∧ ∃ i j : Fin n, i.1 + r = j.1 ∧ c i j ≠ 0 := by
    obtain ⟨i, j, hij, hne⟩ := hex_nz
    exact ⟨j.1 - i.1, Nat.sub_pos_of_lt hij, i, j, Nat.add_sub_cancel' hij.le, hne⟩
  let r₀ := Nat.find hex_r
  have hr₀_spec := Nat.find_spec hex_r
  obtain ⟨hr₀_pos, i₀, j₀, hij₀, hu_ne⟩ := hr₀_spec
  let u : A := c i₀ j₀
  have hu_counit : Coalgebra.counit (R := k) u = 0 := by
    have hne : i₀ ≠ j₀ := fun h => by rw [h] at hij₀; omega
    dsimp only [u, c]
    rw [W.toComodule.counit_matrixCoeff b i₀ j₀, ite_eq_right (fun h => absurd h hne)]
  have hu_comul : Coalgebra.comul (R := k) u = u ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] u := by
    dsimp only [u, c]
    rw [W.toComodule.comul_matrixCoeff b i₀ j₀]
    have hne : i₀ ≠ j₀ := fun h => by rw [h] at hij₀; omega
    have hsum : ∑ l : Fin n, c i₀ l ⊗ₜ[k] c l j₀ =
        c i₀ i₀ ⊗ₜ[k] c i₀ j₀ + c i₀ j₀ ⊗ₜ[k] c j₀ j₀ := by
      have hsub : ({i₀, j₀} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne]
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        rcases lt_or_gt_of_ne hl.1 with hlt1 | hgt1
        · -- `l < i₀`: `c i₀ l = 0`
          rw [hc_lower i₀ l hlt1, TensorProduct.zero_tmul]
        · rcases lt_or_gt_of_ne hl.2 with hlt2 | hgt2
          · -- `i₀ < l < j₀`: `l.1 - i₀.1 < r₀`, so by minimality of `r₀`, `c i₀ l = 0`.
            have hlt_r : l.1 - i₀.1 < r₀ := by omega
            have hnot := Nat.find_min hex_r hlt_r
            have hcil0 : c i₀ l = 0 := by
              by_contra hnz
              exact hnot ⟨Nat.sub_pos_of_lt hgt1, i₀, l, Nat.add_sub_cancel' hgt1.le, hnz⟩
            rw [hcil0, TensorProduct.zero_tmul]
          · -- `j₀ < l`: `c l j₀ = 0`
            rw [hc_lower l j₀ hgt2, TensorProduct.tmul_zero]
    change ∑ l : Fin n, c i₀ l ⊗ₜ[k] c l j₀ = _
    rw [hsum, hc_diag i₀, hc_diag j₀, add_comm]
  -- Step 3: Build the bialgebra hom `ψ : GaHopf k →ₐc[k] A` sending `X ↦ u`.
  let ψ_alg : GaHopf k →ₐ[k] A := GaHopf.aeval k u
  have hψ_comul : (TensorProduct.map ψ_alg.toLinearMap ψ_alg.toLinearMap) ∘ₗ
      Coalgebra.comul (R := k) (A := GaHopf k) =
      Coalgebra.comul (R := k) (A := A) ∘ₗ ψ_alg.toLinearMap := by
    have hcomp_alg : (Algebra.TensorProduct.map ψ_alg ψ_alg).comp (Bialgebra.comulAlgHom k (GaHopf k)) =
        (Bialgebra.comulAlgHom k A).comp ψ_alg := by
      apply GaHopf.algHom_ext k
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, GaHopf.comul_X, map_add,
        Algebra.TensorProduct.map_tmul, map_one, ψ_alg, GaHopf.aeval_X]
      exact hu_comul.symm
    ext x; exact AlgHom.congr_fun hcomp_alg x
  have hψ_counit : Coalgebra.counit (R := k) (A := A) ∘ₗ ψ_alg.toLinearMap =
      Coalgebra.counit (R := k) (A := GaHopf k) := by
    have hcomp_alg : (Bialgebra.counitAlgHom k A).comp ψ_alg = Bialgebra.counitAlgHom k (GaHopf k) := by
      apply GaHopf.algHom_ext k
      simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, GaHopf.counit_X, ψ_alg,
        GaHopf.aeval_X]
      exact hu_counit
    ext x; exact AlgHom.congr_fun hcomp_alg x
  let ψ : GaHopf k →ₐc[k] A :=
    { __ := ψ_alg
      map_smul' := fun r x => map_smul ψ_alg r x
      map_comp_comul := hψ_comul
      counit_comp := hψ_counit }
  -- Step 4: `ψ` is injective (hence `algDim (GaHopf k ⧸ ker ψ) = 1`).
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    let q : Polynomial k := (GaHopf.equivPoly k).symm p
    have hq0 : q ≠ 0 := fun h => hp0 ((GaHopf.equivPoly k).symm.injective (h.trans (map_zero _).symm))
    have hqu : Polynomial.aeval u q = 0 := hp
    have hsplit := (IsAlgClosed.splits q).eq_prod_roots
    have hprod0 : (q.roots.map fun r => u - algebraMap k A r).prod = 0 := by
      have h1 : Polynomial.aeval u q =
          algebraMap k A q.leadingCoeff * (q.roots.map fun r => u - algebraMap k A r).prod := by
        conv_lhs => rw [hsplit]
        rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
        congr 1
        refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
        simp
      rw [hqu] at h1
      have hlc0 : algebraMap k A q.leadingCoeff ≠ 0 :=
        (map_ne_zero _).mpr (Polynomial.leadingCoeff_ne_zero.mpr hq0)
      exact (mul_eq_zero.mp h1.symm).resolve_left hlc0
    obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
    have hu_eq : u = algebraMap k A r := sub_eq_zero.mp hr
    have hr0 : r = 0 := by
      have h1 := congrArg (Bialgebra.counitAlgHom k A) hu_eq
      rw [AlgHom.commutes] at h1
      exact (hu_counit.symm.trans h1).symm
    rw [hr0, map_zero] at hu_eq
    exact hu_ne hu_eq
  -- Step 5: Compute the dimension of the kernel `K`, pass to `K.radical` and its identity component.
  let K : Ideal A := Ideal.map ψ.toAlgHom.toRingHom
    (RingHom.ker (Bialgebra.counitAlgHom k (GaHopf k)).toRingHom)
  have hker_bot : RingHom.ker ψ.toAlgHom.toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hψ_inj
  have hdim_Ga : algDim (GaHopf k ⧸ RingHom.ker ψ.toAlgHom.toRingHom) = 1 := by
    rw [hker_bot]
    have e1 : (GaHopf k ⧸ (⊥ : Ideal (GaHopf k))) ≃+* Polynomial k :=
      (RingEquiv.quotientBot (GaHopf k)).trans (GaHopf.equivPoly k).symm.toRingEquiv
    have e2 : Polynomial k ≃+* MvPolynomial (Fin 1) k :=
      { toFun := Polynomial.aeval (MvPolynomial.X (0 : Fin 1))
        invFun := MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X)
        left_inv := fun p => by
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp [hp, hq]
          | monomial n a => simp [Polynomial.C_mul_X_pow_eq_monomial]
        right_inv := fun f => by
          induction f using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp [hp, hq]
          | mul_X p i hp => fin_cases i; simp [hp]
        map_mul' := map_mul _
        map_add' := map_add _ }
    rw [algDim_eq_of_ringEquiv (e1.trans e2), algDim_mvPolynomial]
  have hft_Ga : Algebra.FiniteType k (GaHopf k) := by
    refine ⟨⟨{GaHopf.X k}, ?_⟩⟩
    rw [eq_top_iff]; intro x _
    let p : Polynomial k := (GaHopf.equivPoly k).symm x
    have hx : x = (GaHopf.equivPoly k) p := ((GaHopf.equivPoly k).apply_symm_apply x).symm
    rw [hx]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Finset.mem_singleton_self _)) n)
  have hdim_sum := algDim_eq_algDim_ker_add_algDim_image (k := k) ψ
  change algDim (A ⧸ K) + algDim (GaHopf k ⧸ RingHom.ker ψ.toAlgHom.toRingHom) = algDim A at hdim_sum
  rw [hdim_Ga] at hdim_sum
  have hdim_K : algDim (A ⧸ K) = algDim A - 1 := by omega
  have hK_span : K = Ideal.span {u} := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      change ψ p ∈ Ideal.span {u}
      let q : Polynomial k := (GaHopf.equivPoly k).symm p
      have hq0 : q.coeff 0 = 0 := by
        have h1 : Coalgebra.counit (R := k) p = 0 := hp
        have h2 : Coalgebra.counit (R := k) p = q.eval 0 := by
          change (GaHopf.aeval k (0 : k)) p = Polynomial.eval 0 q
          simp [GaHopf.aeval, q]
        rw [h2, ← Polynomial.coeff_zero_eq_eval_zero] at h1; exact h1
      obtain ⟨q₁, hq₁⟩ := Polynomial.X_dvd_iff.mpr hq0
      have hp_eq : p = GaHopf.X k * (GaHopf.equivPoly k) q₁ := by
        apply (GaHopf.equivPoly k).symm.injective
        change q = Polynomial.X * q₁; exact hq₁
      rw [hp_eq, map_mul, show ψ (GaHopf.X k) = u from GaHopf.aeval_X k u]
      rw [Ideal.mem_span_singleton]; exact ⟨_, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have hXker : GaHopf.X k ∈ RingHom.ker (Bialgebra.counitAlgHom k (GaHopf k)).toRingHom := by
        change Coalgebra.counit (R := k) (GaHopf.X k) = 0; simp
      have hmem := Ideal.mem_map_of_mem ψ.toAlgHom.toRingHom hXker
      rwa [show ψ.toAlgHom.toRingHom (GaHopf.X k) = u from GaHopf.aeval_X k u] at hmem
  have hK_hopf : K.IsHopfIdeal k := by
    rw [hK_span]
    refine
      { counit_eq_zero := fun x hx => ?_
        map_mkQ_comul_eq_zero := fun x hx => ?_
        antipode_mem := fun x hx => ?_ }
    · change x ∈ Ideal.span {u} at hx
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      change Coalgebra.counit (R := k) (u * a) = 0
      rw [Bialgebra.counit_mul, hu_counit, zero_mul]
    · change x ∈ Ideal.span {u} at hx
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      change TensorProduct.map (Ideal.Quotient.mkₐ k (Ideal.span {u})).toLinearMap
        (Ideal.Quotient.mkₐ k (Ideal.span {u})).toLinearMap (Coalgebra.comul (R := k) (u * a)) = 0
      rw [Bialgebra.comul_mul, hu_comul]
      have hmk_u : Ideal.Quotient.mk (Ideal.span {u}) u = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have hgen_zero : ∀ z : A ⊗[k] A,
          TensorProduct.map (Ideal.Quotient.mkₐ k (Ideal.span {u})).toLinearMap
            (Ideal.Quotient.mkₐ k (Ideal.span {u})).toLinearMap
            ((u ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] u) * z) = 0 := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul b₁ b₂ =>
          rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
          change (Ideal.Quotient.mk (Ideal.span {u}) (u * b₁)) ⊗ₜ[k]
              (Ideal.Quotient.mk (Ideal.span {u}) (1 * b₂)) +
            (Ideal.Quotient.mk (Ideal.span {u}) (1 * b₁)) ⊗ₜ[k]
              (Ideal.Quotient.mk (Ideal.span {u}) (u * b₂)) = 0
          rw [map_mul (Ideal.Quotient.mk _) u b₁, map_mul (Ideal.Quotient.mk _) u b₂,
            hmk_u, zero_mul, zero_mul, TensorProduct.zero_tmul,
            TensorProduct.tmul_zero, add_zero]
        | add y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, hy₁, hy₂, add_zero]
      exact hgen_zero (Coalgebra.comul (R := k) a)
    · rw [Ideal.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      rw [Ideal.mem_span_singleton]
      have hSu : HopfAlgebra.antipode k u = -u := by
        have h1 := LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := A)) u
        simp only [LinearMap.comp_apply, hu_comul, map_add, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, mul_one, hu_counit, map_zero] at h1
        rw [HopfAlgebra.antipode_one, one_mul] at h1
        exact eq_neg_of_add_eq_zero_left h1
      rw [HopfAlgebra.antipode_mul_antidistrib, hSu]
      exact ⟨-HopfAlgebra.antipode k a, by ring⟩
  -- Take `K_rad := K.radical` (reduced Hopf ideal) and its identity component `J`.
  let K_rad := K.radical
  have _ : K_rad.IsHopfIdeal k := isHopfIdeal_radical (k := k) (A := A) K
  have hred_Krad : _root_.IsReduced (A ⧸ K_rad) := by
    rw [isReduced_iff]
    intro z ⟨n, hzn⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hzn
    have ha_rad : a ∈ K.radical.radical := ⟨n, hzn⟩
    rw [Ideal.radical_idem] at ha_rad
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha_rad
  let p₀ : Ideal (A ⧸ K_rad) := identityComponentIdeal k (A ⧸ K_rad)
  have _ : p₀.IsHopfIdeal k := isHopfIdeal_identityComponentIdeal k (A ⧸ K_rad)
  have hp₀_prime : p₀.IsPrime := (identityComponentIdeal_mem_minimalPrimes k (A ⧸ K_rad)).1.1
  let J : Ideal A := p₀.comap (Ideal.Quotient.mk K_rad)
  let eJ_alg : (A ⧸ J) ≃ₐ[k] ((A ⧸ K_rad) ⧸ p₀) :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ k p₀).comp (Ideal.Quotient.mkₐ k K_rad))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
      intro x y h
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      change Ideal.Quotient.mk K_rad (a - b) ∈ p₀
      rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact h, by
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk J a, rfl⟩⟩
  have hJ_hopf : J.IsHopfIdeal k := by
    refine
      { counit_eq_zero := fun a ha => ?_
        map_mkQ_comul_eq_zero := fun a ha => ?_
        antipode_mem := fun a ha => ?_ }
    · have h1 := Submodule.IsCoideal.counit_eq_zero (I := p₀.restrictScalars k) ha
      rwa [Bialgebra.Quotient.counit_mk] at h1
    · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := p₀.restrictScalars k) ha
      change TensorProduct.map (Ideal.Quotient.mkₐ k p₀).toLinearMap (Ideal.Quotient.mkₐ k p₀).toLinearMap
        (Coalgebra.comul (R := k) (Ideal.Quotient.mk K_rad a)) = 0 at h1
      rw [Bialgebra.Quotient.comul_mk] at h1
      change TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap
        (Coalgebra.comul (R := k) a) = 0
      apply (TensorProduct.congr eJ_alg.toLinearEquiv eJ_alg.toLinearEquiv).injective
      rw [map_zero]
      change (TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap ∘ₗ
        TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap)
        (Coalgebra.comul (R := k) a) = 0
      have hcomp2 : TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap =
          TensorProduct.map (Ideal.Quotient.mkₐ k p₀).toLinearMap (Ideal.Quotient.mkₐ k p₀).toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k K_rad).toLinearMap (Ideal.Quotient.mkₐ k K_rad).toLinearMap := by
        apply TensorProduct.ext'; intro x y; rfl
      rw [hcomp2, LinearMap.comp_apply]; exact h1
    · change Ideal.Quotient.mk K_rad (HopfAlgebra.antipode k a) ∈ p₀
      rw [← HopfAlgebra.Quotient.antipode_mk]
      exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
  have eJ : (A ⧸ J) ≃+* ((A ⧸ K_rad) ⧸ p₀) := eJ_alg.toRingEquiv
  have hJ_dom : IsDomain (A ⧸ J) := by
    have _ : IsDomain ((A ⧸ K_rad) ⧸ p₀) := (Ideal.Quotient.isDomain_iff_prime p₀).mpr hp₀_prime
    exact Function.Injective.isDomain eJ.toRingHom eJ.injective
  have hJ_dim : algDim (A ⧸ J) = algDim A - 1 := by
    rw [algDim_eq_of_ringEquiv eJ, algDim_quotient_identityComponentIdeal,
      algDim_quotient_radical, hdim_K]
  -- Normality of `J`: `K` is normal (kernel of `ψ : G → 𝔾_a`), so conjugation fixes `K`, `K_rad`, and `p₀`.
  have hJ_norm : ∀ g h : WithConv (A →ₐ[k] k), KillsIdeal k A J h → KillsIdeal k A J (g * h * g⁻¹) := by
    intro g h hh
    have hK_norm_pt : ∀ (g₀ x : WithConv (A →ₐ[k] k)), KillsIdeal k A K_rad x →
        KillsIdeal k A K_rad (g₀ * x * g₀⁻¹) := by
      intro g₀ x hx a ha
      have huK : u ∈ K_rad := Ideal.le_radical (hK_span ▸ Ideal.subset_span rfl)
      have hxK : x.ofConv u = 0 := hx u huK
      have hconj_u : (g₀ * x * g₀⁻¹).ofConv u = 0 := by
        have hm : ∀ a₁ a₂ : WithConv (A →ₐ[k] k),
            WithConv.toConv ((a₁ * a₂).ofConv.comp ψ.toAlgHom) =
            WithConv.toConv (a₁.ofConv.comp ψ.toAlgHom) *
            WithConv.toConv (a₂.ofConv.comp ψ.toAlgHom) := fun a₁ a₂ => by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
          change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map a₁.ofConv a₂.ofConv)
            (Coalgebra.comul (R := k) (ψ z))) =
            (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (a₁.ofConv.comp ψ.toAlgHom)
              (a₂.ofConv.comp ψ.toAlgHom)) (Coalgebra.comul (R := k) z))
          have h1 := LinearMap.congr_fun ψ.map_comp_comul z
          simp only [LinearMap.comp_apply] at h1
          change TensorProduct.map ψ.toLinearMap ψ.toLinearMap (Coalgebra.comul (R := k) z) =
            Coalgebra.comul (R := k) (ψ z) at h1
          rw [← h1]
          have h2 : (Algebra.TensorProduct.lmul' k).comp
              ((Algebra.TensorProduct.map a₁.ofConv a₂.ofConv).comp
                (Algebra.TensorProduct.map ψ.toAlgHom ψ.toAlgHom)) =
              (Algebra.TensorProduct.lmul' k).comp
                (Algebra.TensorProduct.map (a₁.ofConv.comp ψ.toAlgHom) (a₂.ofConv.comp ψ.toAlgHom)) := by
            apply Algebra.TensorProduct.ext'; intro z₁ z₂; rfl
          exact AlgHom.congr_fun h2 (Coalgebra.comul (R := k) z)
        have hx1 : WithConv.toConv (x.ofConv.comp ψ.toAlgHom) = 1 := by
          apply WithConv.ofConv_injective; apply GaHopf.algHom_ext k
          change x.ofConv (ψ (GaHopf.X k)) = Coalgebra.counit (R := k) (GaHopf.X k)
          rw [show ψ (GaHopf.X k) = u from GaHopf.aeval_X k u, hxK, GaHopf.counit_X]
        have hmul : WithConv.toConv ((g₀ * x * g₀⁻¹).ofConv.comp ψ.toAlgHom) = 1 := by
          rw [hm, hm, hx1, mul_one, ← hm, mul_inv_cancel]
          apply WithConv.ofConv_injective; apply GaHopf.algHom_ext k
          change Coalgebra.counit (R := k) (ψ (GaHopf.X k)) = Coalgebra.counit (R := k) (GaHopf.X k)
          rw [show ψ (GaHopf.X k) = u from GaHopf.aeval_X k u, hu_counit, GaHopf.counit_X]
        have hX := AlgHom.congr_fun (congrArg WithConv.ofConv hmul) (GaHopf.X k)
        simpa [ψ, ψ_alg] using hX
      obtain ⟨m, hm⟩ := ha
      rw [hK_span, Ideal.mem_span_singleton] at hm
      obtain ⟨c, hc⟩ := hm
      exact eq_zero_of_pow_eq_zero (by rw [← map_pow, hc, map_mul, hconj_u, zero_mul])
    -- Build `conjA g₀ : A →ₐ[k] A` inducing `x ↦ g₀ * x * g₀⁻¹`.
    let mkConj (g₀ : WithConv (A →ₐ[k] k)) : A →ₐ[k] A :=
      (Algebra.TensorProduct.lift ((Algebra.ofId k A).comp g₀.ofConv)
        ((Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp g₀⁻¹.ofConv)
          (fun _ _ => Commute.all _ _)).comp (Bialgebra.comulAlgHom k A))
        (fun _ _ => Commute.all _ _)).comp (Bialgebra.comulAlgHom k A)
    have hmkConj_eval : ∀ (g₀ x : WithConv (A →ₐ[k] k)) (a : A),
        x.ofConv (mkConj g₀ a) = (g₀ * x * g₀⁻¹).ofConv a := by
      intro g₀ x a
      let rightGinv : A →ₐ[k] A :=
        (Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp g₀⁻¹.ofConv)
          (fun _ _ => Commute.all _ _)).comp (Bialgebra.comulAlgHom k A)
      have hrG : ∀ (y : WithConv (A →ₐ[k] k)) (b : A), y.ofConv (rightGinv b) = (y * g₀⁻¹).ofConv b := by
        intro y b
        change y.ofConv ((Algebra.TensorProduct.lift (AlgHom.id k A)
          ((Algebra.ofId k A).comp g₀⁻¹.ofConv) (fun _ _ => Commute.all _ _))
          (Coalgebra.comul (R := k) b)) = _
        rw [AlgHom.convMul_def]
        have hcomp : y.ofConv.comp (Algebra.TensorProduct.lift (AlgHom.id k A)
            ((Algebra.ofId k A).comp g₀⁻¹.ofConv) (fun _ _ => Commute.all _ _)) =
          (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map y.ofConv g₀⁻¹.ofConv) := by
          apply Algebra.TensorProduct.ext'; intro a₁ a₂
          simp [Algebra.TensorProduct.lift_tmul, AlgHom.commutes]
        exact AlgHom.congr_fun hcomp (Coalgebra.comul (R := k) b)
      have hcomp : x.ofConv.comp (Algebra.TensorProduct.lift ((Algebra.ofId k A).comp g₀.ofConv)
          rightGinv (fun _ _ => Commute.all _ _)) =
          (Algebra.TensorProduct.lmul' k).comp
            (Algebra.TensorProduct.map g₀.ofConv (x * g₀⁻¹).ofConv) := by
        apply Algebra.TensorProduct.ext'; intro a₁ a₂
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.lmul'_apply_tmul, map_mul, hrG]
        change x.ofConv (algebraMap k A (g₀.ofConv a₁)) * (x * g₀⁻¹).ofConv a₂ = _
        rw [AlgHom.commutes]; rfl
      have h1 := AlgHom.congr_fun hcomp (Coalgebra.comul (R := k) a)
      change x.ofConv (mkConj g₀ a) = (g₀ * (x * g₀⁻¹)).ofConv a at h1
      rw [h1, mul_assoc]
    have hmkConj_Krad : ∀ (g₀ : WithConv (A →ₐ[k] k)) (a : A), a ∈ K_rad → mkConj g₀ a ∈ K_rad := by
      intro g₀ a ha
      have hnil := isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A ⧸ K_rad)
        (a := Ideal.Quotient.mk K_rad (mkConj g₀ a)) fun φ => by
          let x : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k K_rad))
          have hxK : KillsIdeal k A K_rad x := fun y hy => by
            change φ (Ideal.Quotient.mk K_rad y) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy, map_zero]
          change x.ofConv (mkConj g₀ a) = 0
          rw [hmkConj_eval]
          exact hK_norm_pt g₀ x hxK a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
    let conjQ : (A ⧸ K_rad) →ₐ[k] (A ⧸ K_rad) :=
      Ideal.Quotient.liftₐ K_rad ((Ideal.Quotient.mkₐ k K_rad).comp (mkConj g))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hmkConj_Krad g a ha))
    let conjQ' : (A ⧸ K_rad) →ₐ[k] (A ⧸ K_rad) :=
      Ideal.Quotient.liftₐ K_rad ((Ideal.Quotient.mkₐ k K_rad).comp (mkConj g⁻¹))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hmkConj_Krad g⁻¹ a ha))
    have hLR : ∀ z : A ⧸ K_rad, conjQ' (conjQ z) = z := by
      intro z
      apply eq_of_sub_eq_zero
      refine (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A ⧸ K_rad) fun φ => ?_).eq_zero
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      let x : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k K_rad))
      rw [map_sub]
      change x.ofConv (mkConj g⁻¹ (mkConj g a)) - x.ofConv a = 0
      rw [hmkConj_eval, hmkConj_eval]
      have h1 : g * (g⁻¹ * x * g⁻¹⁻¹) * g⁻¹ = x := by group
      rw [h1, sub_self]
    have hRL : ∀ z : A ⧸ K_rad, conjQ (conjQ' z) = z := by
      intro z
      apply eq_of_sub_eq_zero
      refine (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A ⧸ K_rad) fun φ => ?_).eq_zero
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      let x : WithConv (A →ₐ[k] k) := WithConv.toConv (φ.comp (Ideal.Quotient.mkₐ k K_rad))
      rw [map_sub]
      change x.ofConv (mkConj g (mkConj g⁻¹ a)) - x.ofConv a = 0
      rw [hmkConj_eval, hmkConj_eval]
      have h1 : g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x := by group
      rw [h1, sub_self]
    let eQ : (A ⧸ K_rad) ≃+* (A ⧸ K_rad) :=
      RingEquiv.ofBijective conjQ.toRingHom
        ⟨Function.LeftInverse.injective hLR, Function.RightInverse.surjective hRL⟩
    have hcomap_min : p₀.comap eQ.toRingHom ∈ minimalPrimes (A ⧸ K_rad) := by
      have hp₀_min := identityComponentIdeal_mem_minimalPrimes k (A ⧸ K_rad)
      refine ⟨⟨hp₀_prime.comap eQ.toRingHom, bot_le⟩, fun q ⟨hq_prime, _⟩ hle => ?_⟩
      have hmap_prime : (q.map eQ.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv eQ
      have hmap_le : q.map eQ.toRingHom ≤ p₀ := by
        rw [Ideal.map_le_iff_le_comap]; exact hle
      have hp₀_le := hp₀_min.2 ⟨hmap_prime, bot_le⟩ hmap_le
      intro z hz
      have h1 : eQ z ∈ q.map eQ.toRingHom := hp₀_le hz
      obtain ⟨w, hw, hweq⟩ := (Ideal.mem_map_iff_of_surjective _ eQ.surjective).mp h1
      rwa [eQ.injective hweq] at hw
    have hcomap_le_ker : p₀.comap eQ.toRingHom ≤ RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ K_rad)).toRingHom := by
      intro z hz
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      have h1 : (Bialgebra.counitAlgHom k (A ⧸ K_rad)) (eQ (Ideal.Quotient.mk K_rad a)) = 0 :=
        identityComponentIdeal_le_ker_counit k (A ⧸ K_rad) hz
      change Coalgebra.counit (R := k) (mkConj g a) = 0 at h1
      have h2 : (1 : WithConv (A →ₐ[k] k)).ofConv (mkConj g a) = 0 := h1
      rw [hmkConj_eval, mul_one, mul_inv_cancel] at h2
      exact h2
    have hcomap_eq : p₀.comap eQ.toRingHom = p₀ :=
      eq_identityComponentIdeal_of_mem_minimalPrimes k (A ⧸ K_rad) hcomap_min hcomap_le_ker
    intro a ha
    have ha_comap : Ideal.Quotient.mk K_rad a ∈ p₀.comap eQ.toRingHom := by
      rw [hcomap_eq]; exact ha
    have hca_J : mkConj g a ∈ J := ha_comap
    rw [← hmkConj_eval g h a]
    exact hh (mkConj g a) hca_J
  exact ⟨J, hJ_hopf, hJ_dom, hJ_dim, hJ_norm⟩

/-- **Descending a Borel Fixed Point problem modulo a positive-dimensional normal subgroup acting
trivially on a `G(k)`-invariant subspace `W`**: forms the scheme-theoretic image `B = im(G → GL(W))`
of strictly smaller dimension (`algDim B < algDim A`) with `[IsDomain B]` and `IsSolvable (Spec B)(k)`. -/
private lemma borel_fixed_point_descend_trivial_normal {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] (hJ_pos : 0 < algDim (A ⧸ J))
    {m : ℕ} (ρ : Comodule k A (Fin m → k))
    {Z : Set (Fin m → k)} (hZ : IsProjectiveClosed Z)
    (hZ_inv : ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k), v ∈ Z → ρ.toAutHom g v ∈ Z)
    (W : Submodule k (Fin m → k))
    (hW_inv : ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k), v ∈ W → ρ.toAutHom g v ∈ W)
    (hW_triv : ∀ (h : WithConv (A →ₐ[k] k)), KillsIdeal k A J h → ∀ v ∈ W, ρ.toAutHom h v = v)
    (hWZ_ne : ∃ w : W, (w : Fin m → k) ∈ Z)
    (ih : ∀ (B : Type u) [CommRing B] [IsDomain B] [HopfAlgebra k B] [Algebra.FiniteType k B],
      algDim B < algDim A → Group.IsSolvable (WithConv (B →ₐ[k] k)) →
      ∀ {d : ℕ} (σ : Comodule k B (Fin d → k)) {Z' : Set (Fin d → k)},
        IsProjectiveClosed Z' →
        (∀ (g : WithConv (B →ₐ[k] k)) (v : Fin d → k), v ∈ Z' → σ.toAutHom g v ∈ Z') →
        ∃ v : Fin d → k, v ∈ Z' ∧
          ∀ g : WithConv (B →ₐ[k] k), ∃ c : k, c ≠ 0 ∧ σ.toAutHom g v = c • v) :
    ∃ v : Fin m → k, v ∈ Z ∧
      ∀ g : WithConv (A →ₐ[k] k), ∃ c : k, c ≠ 0 ∧ ρ.toAutHom g v = c • v := by
  classical
  let Wsub : ρ.Subcomodule :=
    { toSubmodule := W
      coact_mem := subcomodule_of_invariant_kPoints ρ W hW_inv }
  let d := Module.finrank k W
  let bW : Module.Basis (Fin d) k W := Module.finBasis k W
  let φ : GLHopf k (Fin d) →ₐc[k] A := Wsub.toComodule.glBialgHom bW
  let I : Ideal (GLHopf k (Fin d)) := RingHom.ker φ.toAlgHom.toRingHom
  have _ : I.IsHopfIdeal k := isHopfIdeal_ker_bialgHom φ
  let B := GLHopf k (Fin d) ⧸ I
  have _ : I.IsPrime := RingHom.ker_isPrime φ.toAlgHom.toRingHom
  have _ : IsDomain B := Ideal.Quotient.isDomain I
  let incl_alg : B →ₐ[k] A := Ideal.Quotient.liftₐ I φ.toAlgHom (fun _ h => h)
  let incl : B →ₐc[k] A :=
    { __ := incl_alg
      map_smul' := fun r x => map_smul incl_alg r x
      map_comp_comul := by
        apply LinearMap.ext; intro z
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        change TensorProduct.map incl_alg.toLinearMap incl_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I x)) =
          Coalgebra.comul (R := k) (φ x)
        rw [Bialgebra.Quotient.comul_mk]
        have hcomp : TensorProduct.map incl_alg.toLinearMap incl_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap =
            TensorProduct.map φ.toLinearMap φ.toLinearMap := by
          apply TensorProduct.ext'; intro a₁ a₂; rfl
        rw [← LinearMap.comp_apply, hcomp]
        exact LinearMap.congr_fun φ.map_comp_comul x
      counit_comp := by
        apply LinearMap.ext; intro z
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Coalgebra.counit (R := k) (φ x) = Coalgebra.counit (R := k) (Ideal.Quotient.mk I x)
        rw [Bialgebra.Quotient.counit_mk]
        exact LinearMap.congr_fun φ.counit_comp x }
  have hincl_inj : Function.Injective incl := by
    intro z₁ z₂ h
    obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
    obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
    apply Ideal.Quotient.eq.mpr
    change φ (x₁ - x₂) = 0
    rw [map_sub, sub_eq_zero]; exact h
  -- Surjectivity on `k`-points `G(k) ↠ (Spec B)(k)` via `image_pointsSubgroup_eq_imageClosure_of_isDomain`.
  let π_hom : WithConv (A →ₐ[k] k) →* WithConv (B →ₐ[k] k) :=
    { toFun := fun g => WithConv.toConv (g.ofConv.comp incl.toAlgHom)
      map_one' := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        exact LinearMap.congr_fun incl.counit_comp z
      map_mul' := fun g₁ g₂ => by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
          (Coalgebra.comul (R := k) (incl z))) =
          (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (g₁.ofConv.comp incl.toAlgHom)
            (g₂.ofConv.comp incl.toAlgHom)) (Coalgebra.comul (R := k) z))
        have h1 := LinearMap.congr_fun incl.map_comp_comul z
        simp only [LinearMap.comp_apply] at h1
        change TensorProduct.map incl.toLinearMap incl.toLinearMap (Coalgebra.comul (R := k) z) =
          Coalgebra.comul (R := k) (incl z) at h1
        rw [← h1]
        have h2 : (Algebra.TensorProduct.lmul' k).comp
            ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv).comp
              (Algebra.TensorProduct.map incl.toAlgHom incl.toAlgHom)) =
            (Algebra.TensorProduct.lmul' k).comp
              (Algebra.TensorProduct.map (g₁.ofConv.comp incl.toAlgHom) (g₂.ofConv.comp incl.toAlgHom)) := by
          apply Algebra.TensorProduct.ext'; intro a₁ a₂; rfl
        exact AlgHom.congr_fun h2 (Coalgebra.comul (R := k) z) }
  have hπ_surj : Function.Surjective π_hom := by
    intro y
    have hft_B : Algebra.FiniteType k B :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
    have him := image_pointsSubgroup_eq_imageClosure_of_isDomain (k := k) (ofBialgHom incl)
    have hcom : (comorph (ofBialgHom incl)).toAlgHom.toRingHom = incl.toAlgHom.toRingHom :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective (specMap_comorph (ofBialgHom incl)))
    have hker_bot : RingHom.ker (comorph (ofBialgHom incl)).toAlgHom.toRingHom = ⊥ := by
      rw [hcom]; exact (RingHom.injective_iff_ker_eq_bot _).mp hincl_inj
    have hy_mem : affinePointsEquiv y ∈ (ClosedSubgroupScheme.imageClosure (ofBialgHom incl)).pointsSubgroup (baseSpec k) := by
      rw [ClosedSubgroupScheme.imageClosure, ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff, hker_bot]
      intro b hb; rw [Ideal.mem_bot.mp hb, map_zero]
    rw [← him] at hy_mem
    obtain ⟨p, hp⟩ := hy_mem
    refine ⟨affinePointsEquiv.symm p, ?_⟩
    apply affinePointsEquiv.injective
    rw [← hp]
    ext1
    change Spec.map (CommRingCat.ofHom ((affinePointsEquiv.symm p).ofConv.comp incl.toAlgHom).toRingHom) =
      p.left ≫ (ofBialgHom incl).left
    rw [ofBialgHom_left]
    have hp_eq : p.left = Spec.map (CommRingCat.ofHom (affinePointsEquiv.symm p).ofConv.toRingHom) := by
      have := affinePointsEquiv.apply_symm_apply p
      exact (congrArg CommaMorphism.left this).symm
    rw [hp_eq]
    have hcomp : Spec.map (CommRingCat.ofHom ((affinePointsEquiv.symm p).ofConv.comp incl.toAlgHom).toRingHom) =
        Spec.map (CommRingCat.ofHom (affinePointsEquiv.symm p).ofConv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom incl.toAlgHom.toRingHom) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
    exact hcomp
  have hB_solv : Group.IsSolvable (WithConv (B →ₐ[k] k)) := Group.isSolvable_of_surjective hπ_surj
  -- Show `algDim B < algDim A`: every `k`-point of `A ⧸ J` kills `K = Ideal.map incl (ker ε_B)`.
  have hB_dim : algDim B < algDim A := by
    have hft_B : Algebra.FiniteType k B :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
    let K : Ideal A := Ideal.map incl.toAlgHom.toRingHom
      (RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom)
    have hdim_sum := algDim_eq_algDim_ker_add_algDim_image (k := k) incl
    change algDim (A ⧸ K) + algDim (B ⧸ RingHom.ker incl.toAlgHom.toRingHom) = algDim A at hdim_sum
    have hker_bot : RingHom.ker incl.toAlgHom.toRingHom = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp hincl_inj
    have hdim_B_eq : algDim (B ⧸ RingHom.ker incl.toAlgHom.toRingHom) = algDim B := by
      rw [hker_bot]; exact algDim_eq_of_ringEquiv (RingEquiv.quotientBot B)
    rw [hdim_B_eq] at hdim_sum
    -- Show `K ≤ J`: since `J` is prime (hence radical), check `a ∈ K → a` vanishes at every `k`-point of `A ⧸ J`.
    have hK_le_J : K ≤ J := by
      rw [Ideal.map_le_iff_le_comap]
      intro z hz
      have hnil := isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A ⧸ J)
        (a := Ideal.Quotient.mk J (incl z)) fun ψ => by
          let h : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp (Ideal.Quotient.mkₐ k J))
          have hhJ : KillsIdeal k A J h := fun a ha => by
            change ψ (Ideal.Quotient.mk J a) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
          have hπh : π_hom h = 1 := by
            apply WithConv.ofConv_injective
            apply AlgHom.ext; intro y
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
            change h.ofConv (φ x) = Coalgebra.counit (R := k) x
            have hcomp : h.ofConv.comp φ.toAlgHom = Bialgebra.counitAlgHom k (GLHopf k (Fin d)) := by
              have hgl : WithConv.toConv (h.ofConv.comp φ.toAlgHom) = 1 := by
                apply (GLHopf.pointsEquiv k k (Fin d)).injective
                rw [map_one]
                ext i j
                change h.ofConv (φ (glX k (Fin d) i j)) = (1 : Matrix (Fin d) (Fin d) k) i j
                rw [Wsub.toComodule.glBialgHom_glX bW i j]
                have hW_aut : (Wsub.toComodule.toAutHom h (bW j) : Fin m → k) = ρ.toAutHom h (bW j).1 := by
                  have hco := Wsub.toComodule_coact (bW j)
                  have hm : W.subtype ∘ₗ (TensorProduct.rid k W).toLinearMap ∘ₗ
                        h.ofConv.toLinearMap.lTensor W =
                      (TensorProduct.rid k (Fin m → k)).toLinearMap ∘ₗ
                        h.ofConv.toLinearMap.lTensor (Fin m → k) ∘ₗ W.subtype.rTensor A := by
                    apply TensorProduct.ext'; intro u a; simp [TensorProduct.rid_tmul]
                  have h1 := LinearMap.congr_fun hm (Wsub.toComodule.coact (bW j))
                  simp only [LinearMap.comp_apply] at h1
                  rw [hco] at h1
                  exact h1
                have htriv : Wsub.toComodule.toAutHom h (bW j) = bW j :=
                  Subtype.ext (hW_aut.trans (hW_triv h hhJ (bW j).1 (bW j).2))
                have hcoeff : bW.repr (Wsub.toComodule.toAutHom h (bW j)) i =
                    h.ofConv (Wsub.toComodule.matrixCoeff bW i j) := by
                  change bW.repr (TensorProduct.rid k W
                    (h.ofConv.toLinearMap.lTensor W (Wsub.toComodule.coact (bW j)))) i = _
                  rw [Wsub.toComodule.coact_basis bW j, map_sum, map_sum, map_sum,
                    _root_.sum_apply, Finset.sum_eq_single i]
                  · simp [TensorProduct.rid_tmul]
                  · intro l _ hli; simp [TensorProduct.rid_tmul, hli.symm]
                  · intro hi; exact absurd (Finset.mem_univ i) hi
                rw [← hcoeff, htriv, bW.repr_self, Finsupp.single_apply, Matrix.one_apply]
              exact congrArg WithConv.ofConv hgl
            exact AlgHom.congr_fun hcomp x
          change (π_hom h).ofConv z = 0
          rw [hπh]; exact hz
      exact Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero)
    have hle_dim : algDim (A ⧸ J) ≤ algDim (A ⧸ K) := by
      have _ : Nontrivial (A ⧸ J) := inferInstance
      have _ : Nontrivial (A ⧸ K) :=
        nontrivial_of_ne 1 0 fun h10 => one_ne_zero (α := A ⧸ J) (by
          have := congrArg (Ideal.Quotient.factor hK_le_J) h10
          rwa [map_one, map_zero] at this)
      rw [algDim_le_iff (k := k)]
      exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hK_le_J)
        (Ideal.Quotient.factor_surjective hK_le_J)
    omega
  -- Build the `B`-comodule `σ` on `Fin d → k` whose pullback along `incl` is `subcomoduleCoords Wsub bW`.
  let σ : Comodule k B (Fin d → k) :=
    comoduleOfMatrix (Matrix.of fun i j => Ideal.Quotient.mk I (glX k (Fin d) i j))
      (fun i j => by
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk I (glX k (Fin d) i j)) = _
        rw [Bialgebra.Quotient.counit_mk]; change glCounit k (Fin d) (glX k (Fin d) i j) = _
        simp [Matrix.one_apply])
      (fun i j => by
        change Coalgebra.comul (R := k) (Ideal.Quotient.mk I (glX k (Fin d) i j)) = _
        rw [Bialgebra.Quotient.comul_mk]
        change TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap
          (glComul k (Fin d) (glX k (Fin d) i j)) = _
        rw [glComul_glX, map_sum]; rfl)
  have hσ_act : ∀ (g : WithConv (A →ₐ[k] k)) (x : Fin d → k),
      σ.toAutHom (π_hom g) x = (subcomoduleCoords Wsub bW).toAutHom g x := by
    intro g x
    ext i
    rw [comoduleOfMatrix_toAutHom_apply, subcomoduleCoords, comoduleOfMatrix_toAutHom_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    change g.ofConv (φ (glX k (Fin d) i j)) = g.ofConv (Wsub.toComodule.matrixCoeff bW i j)
    rw [Wsub.toComodule.glBialgHom_glX bW i j]
  let Z' : Set (Fin d → k) := { x : Fin d → k | (bW.equivFun.symm x : Fin m → k) ∈ Z }
  have hZ' : IsProjectiveClosed Z' := isProjectiveClosed_restrict hZ bW hWZ_ne
  have hZ'_inv : ∀ (y : WithConv (B →ₐ[k] k)) (x : Fin d → k), x ∈ Z' → σ.toAutHom y x ∈ Z' := by
    intro y x hx
    obtain ⟨g, rfl⟩ := hπ_surj y
    change (bW.equivFun.symm (σ.toAutHom (π_hom g) x) : Fin m → k) ∈ Z
    rw [hσ_act g x, subcomoduleCoords_toAutHom Wsub bW g x]
    exact hZ_inv g _ hx
  have hft_B : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  obtain ⟨x_star, hx_star_mem, hx_star_eig⟩ := ih B hB_dim hB_solv σ hZ' hZ'_inv
  refine ⟨(bW.equivFun.symm x_star : Fin m → k), hx_star_mem, fun g => ?_⟩
  obtain ⟨c, hc0, hgx⟩ := hx_star_eig (π_hom g)
  refine ⟨c, hc0, ?_⟩
  rw [← subcomoduleCoords_toAutHom Wsub bW g x_star, ← hσ_act g x_star, hgx, map_smul,
    Submodule.coe_smul_of_tower]

/-- The Krull dimension of the coordinate ring `k[ℤ^s]` of a split torus of rank `s` is `s`. -/
theorem algDim_diagHopf_diagM (s : ℕ) : algDim (DiagHopf k (DiagM.{u} s)) = s := by
  have h0 : algDim (DiagHopf k (DiagM.{u} 0)) = 0 := by
    have e0 : DiagHopf k (DiagM.{u} 0) ≃+* k :=
      { toFun := fun f => f.coeff (0 : DiagM.{u} 0)
        invFun := fun r => AddMonoidAlgebra.single (0 : DiagM.{u} 0) r
        left_inv := fun f => by
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro v
          have hv : v = 0 := by apply ULift.ext; ext i; exact Fin.elim0 i
          subst hv; simp [AddMonoidAlgebra.coeff_single]
        right_inv := fun r => by simp [AddMonoidAlgebra.coeff_single]
        map_mul' := fun f g => by
          have h0_eq : ∀ v : DiagM.{u} 0, v = 0 := fun v => by apply ULift.ext; ext i; exact Fin.elim0 i
          have hrep : ∀ h : DiagHopf k (DiagM.{u} 0), h = AddMonoidAlgebra.single 0 (h.coeff 0) := by
            intro h; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro v
            rw [h0_eq v]; simp [AddMonoidAlgebra.coeff_single]
          conv_lhs => rw [hrep f, hrep g, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.coeff_single]
          simp
        map_add' := fun f g => DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f g) 0 }
    rw [algDim_eq_of_ringEquiv e0]
    exact (algDim_eq_zero_iff_moduleFinite (k := k) (A := k)).mpr inferInstance
  have h1 : algDim (DiagHopf k (DiagM.{u} 1)) = 1 := by
    let P := Polynomial k
    let D1 := DiagHopf k (DiagM.{u} 1)
    let e1 : DiagM.{u} 1 := ULift.up (fun _ => (1 : ℤ))
    let T : D1 := AddMonoidAlgebra.single e1 (1 : k)
    let Tinv : D1 := AddMonoidAlgebra.single (-e1) (1 : k)
    have hTTinv : T * Tinv = 1 := by
      dsimp only [T, Tinv]
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul, ← AddMonoidAlgebra.one_def]
    let φ : P →ₐ[k] D1 := Polynomial.aeval T
    have hφ_pow : ∀ n : ℕ, φ (Polynomial.X ^ n) = AddMonoidAlgebra.single ((n : ℤ) • e1) (1 : k) := by
      intro n; induction n with
      | zero =>
        rw [pow_zero, map_one, Nat.cast_zero, zero_smul, AddMonoidAlgebra.one_def]
      | succ n ihn =>
        rw [pow_succ, map_mul, ihn, show φ Polynomial.X = T from Polynomial.aeval_X T,
          AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro p hp
      ext n
      have hcoeff := congrArg (fun f : D1 => f.coeff ((n : ℤ) • e1)) hp
      rw [AddMonoidAlgebra.coeff_zero] at hcoeff
      have hpe : φ p = ∑ i ∈ p.support, p.coeff i • AddMonoidAlgebra.single ((i : ℤ) • e1) (1 : k) := by
        conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, Polynomial.aeval_C, hφ_pow, ← Algebra.smul_def]
      rw [hpe, AddMonoidAlgebra.coeff_sum] at hcoeff
      have hsingle : ∀ i : ℕ, (p.coeff i • AddMonoidAlgebra.single ((i : ℤ) • e1) (1 : k)).coeff ((n : ℤ) • e1) =
          if i = n then p.coeff i else 0 := by
        intro i
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, AddMonoidAlgebra.coeff_single]
        by_cases h : i = n
        · subst h; simp
        · have hne : (i : ℤ) • e1 ≠ (n : ℤ) • e1 := fun heq => h (by
            have h0 := congrArg (fun v : DiagM.{u} 1 => v.down 0) heq
            change (i : ℤ) * 1 = (n : ℤ) * 1 at h0
            rw [mul_one, mul_one] at h0
            exact Int.ofNat.inj h0)
          rw [Finsupp.single_eq_of_ne (Ne.symm hne), ite_eq_right (fun heq => absurd heq h)]
      rw [_root_.sum_apply] at hcoeff
      simp_rw [hsingle] at hcoeff
      change (∑ i ∈ p.support, if i = n then p.coeff i else 0) = 0 at hcoeff
      by_cases hn : n ∈ p.support
      · rw [Finset.sum_eq_single n] at hcoeff
        · simpa using hcoeff
        · intro i _ hin; rw [ite_eq_right (fun h => absurd h hin)]
        · intro h; exact absurd hn h
      · exact Polynomial.notMem_support_iff.mp hn
    let _ : Algebra P D1 := φ.toRingHom.toAlgebra
    have hloc : IsLocalization.Away (Polynomial.X : P) D1 := by
      rw [IsLocalization.Away, isLocalization_iff]
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨_, ⟨n, rfl⟩⟩
        change IsUnit (φ (Polynomial.X ^ n))
        rw [map_pow, show φ Polynomial.X = T from Polynomial.aeval_X T]
        exact IsUnit.pow n ⟨⟨T, Tinv, hTTinv, by rw [mul_comm, hTTinv]⟩, rfl⟩
      · intro z
        let supp : Finset (DiagM.{u} 1) := z.coeff.support
        let N : ℕ := supp.sup fun v => (v.down 0).natAbs
        have hNz_mem : (φ (Polynomial.X ^ N)) * z ∈ Set.range φ := by
          have hz_sum : z = ∑ v ∈ supp, z.coeff v • AddMonoidAlgebra.single v (1 : k) := by
            apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro w
            rw [AddMonoidAlgebra.coeff_sum]
            have hterm : ∀ v : DiagM.{u} 1,
                (z.coeff v • AddMonoidAlgebra.single v (1 : k)).coeff w = if v = w then z.coeff v else 0 := by
              intro v
              rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, AddMonoidAlgebra.coeff_single,
                Finsupp.single_apply]
              exact if_congr eq_comm rfl rfl
            change z.coeff w = (∑ v ∈ supp, (z.coeff v • AddMonoidAlgebra.single v (1 : k)).coeff) w
            rw [_root_.sum_apply]
            simp_rw [hterm]
            by_cases hw : w ∈ supp
            · rw [Finset.sum_eq_single w]
              · simp
              · intro v _ hvw; simp [hvw]
              · intro h; exact absurd hw h
            · rw [Finset.sum_eq_zero]
              · exact (Finsupp.notMem_support_iff.mp hw)
              · intro v hv; simp [show v ≠ w from fun h => hw (h ▸ hv)]
          rw [hz_sum, Finset.mul_sum]
          have hterm : ∀ v ∈ supp, ∃ p : P, φ p = φ (Polynomial.X ^ N) * (z.coeff v • AddMonoidAlgebra.single v (1 : k)) := by
            intro v hv
            have hle : (v.down 0).natAbs ≤ N := Finset.le_sup (f := fun v : DiagM.{u} 1 => (v.down 0).natAbs) hv
            let m : ℕ := ((N : ℤ) + v.down 0).toNat
            refine ⟨Polynomial.C (z.coeff v) * Polynomial.X ^ m, ?_⟩
            rw [map_mul, Polynomial.aeval_C, hφ_pow m, hφ_pow N, Algebra.smul_def,
              mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul, Algebra.smul_def]
            congr 2
            apply ULift.ext; ext i
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi
            change (m : ℤ) * 1 = (N : ℤ) * 1 + v.down 0
            have hnn : 0 ≤ (N : ℤ) + v.down 0 := by omega
            rw [mul_one, mul_one, Int.toNat_of_nonneg hnn]
          choose pv hpv using hterm
          refine ⟨∑ v ∈ supp.attach, pv v.1 v.2, ?_⟩
          rw [map_sum]
          rw [← Finset.sum_attach supp (fun v => φ (Polynomial.X ^ N) * (z.coeff v • AddMonoidAlgebra.single v (1 : k)))]
          exact Finset.sum_congr rfl fun v _ => hpv v.1 v.2
        obtain ⟨p, hp⟩ := hNz_mem
        exact ⟨⟨p, ⟨Polynomial.X ^ N, ⟨N, rfl⟩⟩⟩, by
          change z * φ (Polynomial.X ^ N) = φ p; rw [mul_comm]; exact hp.symm⟩
      · intro x y hxy
        exact ⟨1, by rw [OneMemClass.coe_one, one_mul, one_mul]; exact hφ_inj hxy⟩
    have hP_dim : algDim P = 1 := by
      have eP : P ≃+* MvPolynomial (Fin 1) k :=
        { toFun := Polynomial.aeval (MvPolynomial.X (0 : Fin 1))
          invFun := MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X)
          left_inv := fun p => by
            induction p using Polynomial.induction_on' with
            | add p q hp hq => simp [hp, hq]
            | monomial n a => simp [Polynomial.C_mul_X_pow_eq_monomial]
          right_inv := fun f => by
            induction f using MvPolynomial.induction_on with
            | C a => simp
            | add p q hp hq => simp [hp, hq]
            | mul_X p i hp => fin_cases i; simp [hp]
          map_mul' := map_mul _
          map_add' := map_add _ }
      rw [algDim_eq_of_ringEquiv eP, algDim_mvPolynomial]
    have eLoc : D1 ≃+* Localization.Away (Polynomial.X : P) :=
      (IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : P)) D1
        (Localization.Away (Polynomial.X : P))).toRingEquiv
    rw [algDim_eq_of_ringEquiv eLoc, algDim_localisation_away (k := k) (A := P) Polynomial.X_ne_zero, hP_dim]
  induction s with
  | zero => exact h0
  | succ s ihs =>
    let splitM : DiagM.{u} (s + 1) ≃+ DiagM.{u} 1 × DiagM.{u} s :=
      { toFun := fun v => (ULift.up (fun _ => v.down 0), ULift.up (fun i => v.down i.succ))
        invFun := fun p => ULift.up (Fin.cons (p.1.down 0) p.2.down)
        left_inv := fun v => by
          apply ULift.ext; ext j
          refine Fin.cases rfl (fun _ => rfl) j
        right_inv := fun p => by
          ext i
          · have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl
          · rfl
        map_add' := fun _ _ => rfl }
    let toTenHom : Multiplicative (DiagM.{u} 1 × DiagM.{u} s) →*
        DiagHopf k (DiagM.{u} 1) ⊗[k] DiagHopf k (DiagM.{u} s) :=
      { toFun := fun p =>
          AddMonoidAlgebra.single (Multiplicative.toAdd p).1 (1 : k) ⊗ₜ[k]
          AddMonoidAlgebra.single (Multiplicative.toAdd p).2 (1 : k)
        map_one' := by
          simp only [toAdd_one, Prod.fst_zero, Prod.snd_zero, ← AddMonoidAlgebra.one_def,
            Algebra.TensorProduct.one_def]
        map_mul' := fun a b => by
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Algebra.TensorProduct.tmul_mul_tmul,
            AddMonoidAlgebra.single_mul_single, one_mul] }
    let toTen : DiagHopf k (DiagM.{u} 1 × DiagM.{u} s) →ₐ[k]
        DiagHopf k (DiagM.{u} 1) ⊗[k] DiagHopf k (DiagM.{u} s) :=
      AddMonoidAlgebra.lift k _ _ toTenHom
    let fromTen : DiagHopf k (DiagM.{u} 1) ⊗[k] DiagHopf k (DiagM.{u} s) →ₐ[k]
        DiagHopf k (DiagM.{u} 1 × DiagM.{u} s) :=
      Algebra.TensorProduct.lift
        (AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inl (DiagM.{u} 1) (DiagM.{u} s)))
        (AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inr (DiagM.{u} 1) (DiagM.{u} s)))
        (fun _ _ => Commute.all _ _)
    have hLR : fromTen.comp toTen = AlgHom.id k _ := by
      apply AlgHom.ext; intro f
      induction f using AddMonoidAlgebra.induction_on with
      | of p =>
        change fromTen (toTen (AddMonoidAlgebra.single p (1 : k))) = AddMonoidAlgebra.single p (1 : k)
        have h1 : toTen (AddMonoidAlgebra.single p (1 : k)) =
            AddMonoidAlgebra.single p.1 (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single p.2 (1 : k) := by
          dsimp only [toTen]
          rw [AddMonoidAlgebra.lift_single, one_smul]; rfl
        rw [h1]
        simp only [fromTen, Algebra.TensorProduct.lift_tmul, AddMonoidAlgebra.mapDomainAlgHom_apply,
          AddMonoidAlgebra.mapDomain_single, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply,
          AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_zero, zero_add, one_mul]
      | add x y hx hy =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at hx hy ⊢
        rw [hx, hy]
      | smul r x hx =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, map_smul] at hx ⊢
        rw [hx]
    have hRL : toTen.comp fromTen = AlgHom.id k _ := by
      apply Algebra.TensorProduct.ext'
      intro f g
      induction f using AddMonoidAlgebra.induction_on with
      | of a =>
        induction g using AddMonoidAlgebra.induction_on with
        | of b =>
          change toTen (fromTen (AddMonoidAlgebra.single a (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single b (1 : k))) =
            AddMonoidAlgebra.single a (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single b (1 : k)
          have h1 : fromTen (AddMonoidAlgebra.single a (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single b (1 : k)) =
              AddMonoidAlgebra.single (a, b) (1 : k) := by
            simp only [fromTen, Algebra.TensorProduct.lift_tmul, AddMonoidAlgebra.mapDomainAlgHom_apply,
              AddMonoidAlgebra.mapDomain_single, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply,
              AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_zero, zero_add, one_mul]
          rw [h1]
          dsimp only [toTen]
          rw [AddMonoidAlgebra.lift_single, one_smul]; rfl
        | add y₁ y₂ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢
          rw [h₁, h₂]
        | smul r y hy =>
          simp only [TensorProduct.tmul_smul, map_smul] at hy ⊢
          rw [hy]
      | add x₁ x₂ h₁ h₂ =>
        simp only [TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢
        rw [h₁, h₂]
      | smul r x hx =>
        simp only [← TensorProduct.smul_tmul', map_smul] at hx ⊢
        rw [hx]
    let eTensor : DiagHopf k (DiagM.{u} (s + 1)) ≃ₐ[k]
        DiagHopf k (DiagM.{u} 1) ⊗[k] DiagHopf k (DiagM.{u} s) :=
      (AddMonoidAlgebra.domCongr k k splitM).trans (AlgEquiv.ofAlgHom toTen fromTen hRL hLR)
    rw [algDim_eq_of_ringEquiv eTensor.toRingEquiv, algDim_tensorProduct, h1, ihs, add_comm]

/-- **Borel Fixed Point Theorem**: Every connected solvable linear algebraic group `G = Spec A`
over an algebraically closed field `k = k̄` (`[IsDomain A]`, `[Algebra.FiniteType k A]`,
`IsSolvable (WithConv (A →ₐ[k] k))`) acting via a comodule `ρ : Comodule k A (Fin m → k)` on a
nonempty Zariski-closed projective subset `Z ⊆ ℙ(k^m)` has a fixed point: there exists `v ∈ Z`
whose line `k · v` is stabilised by every `g ∈ G(k)`. -/
theorem borel_fixed_point {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    {m : ℕ} (ρ : Comodule k A (Fin m → k))
    {Z : Set (Fin m → k)} (hZ : IsProjectiveClosed Z)
    (hZ_inv : ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k), v ∈ Z → ρ.toAutHom g v ∈ Z) :
    ∃ v : Fin m → k, v ∈ Z ∧
      ∀ g : WithConv (A →ₐ[k] k), ∃ c : k, c ≠ 0 ∧ ρ.toAutHom g v = c • v := by
  classical
  suffices h : ∀ (N : ℕ) (A : Type u) [CommRing A] [IsDomain A] [HopfAlgebra k A]
      [Algebra.FiniteType k A], algDim A = N → Group.IsSolvable (WithConv (A →ₐ[k] k)) →
      ∀ {m : ℕ} (ρ : Comodule k A (Fin m → k)) {Z : Set (Fin m → k)},
        IsProjectiveClosed Z →
        (∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k), v ∈ Z → ρ.toAutHom g v ∈ Z) →
        ∃ v : Fin m → k, v ∈ Z ∧
          ∀ g : WithConv (A →ₐ[k] k), ∃ c : k, c ≠ 0 ∧ ρ.toAutHom g v = c • v by
    exact h (algDim A) A rfl hsolv ρ hZ hZ_inv
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A _ _ _ _ hdim hsolv m ρ Z hZ hZ_inv
    by_cases hN0 : N = 0
    · obtain ⟨v₀, hv₀⟩ := hZ.nonempty
      refine ⟨v₀, hv₀, fun g => ⟨1, one_ne_zero, ?_⟩⟩
      rw [eq_one_of_algDim_eq_zero_of_isDomain (hdim.trans hN0) g, map_one, one_smul]; rfl
    by_cases hN1 : N = 1
    · exact borel_fixed_point_dim_one (hdim.trans hN1) ρ hZ hZ_inv
    have hN2 : 2 ≤ N := by omega
    have ih' : ∀ (B : Type u) [CommRing B] [IsDomain B] [HopfAlgebra k B] [Algebra.FiniteType k B],
        algDim B < algDim A → Group.IsSolvable (WithConv (B →ₐ[k] k)) →
        ∀ {d : ℕ} (σ : Comodule k B (Fin d → k)) {Z' : Set (Fin d → k)},
          IsProjectiveClosed Z' →
          (∀ (g : WithConv (B →ₐ[k] k)) (v : Fin d → k), v ∈ Z' → σ.toAutHom g v ∈ Z') →
          ∃ v : Fin d → k, v ∈ Z' ∧
            ∀ g : WithConv (B →ₐ[k] k), ∃ c : k, c ≠ 0 ∧ σ.toAutHom g v = c • v := by
      intro B _ _ _ _ hlt
      exact ih (algDim B) (hdim ▸ hlt) B rfl
    -- Split into Case 1 (non-commutative) vs Cases 2–3 (commutative).
    by_cases hcomm : ∀ g h : WithConv (A →ₐ[k] k), g * h = h * g
    · -- **Commutative cases (`algDim A ≥ 2`)**.
      -- Split Case 2 (unipotent) vs Case 3 (not unipotent).
      by_cases hunip : IsUnipotent k (Spec[k] A)
      · -- **Case 2: Commutative unipotent (`algDim A ≥ 2`)**.
        obtain ⟨J, hJ_hopf, hJ_dom, hJ_dim, _⟩ :=
          exists_codim_one_normal_of_unipotent (k := k) (A := A) hunip (by omega)
        have hJ_lt : algDim (A ⧸ J) < algDim A := by omega
        have hJ_pos : 0 < algDim (A ⧸ J) := by omega
        have hJ_ft : Algebra.FiniteType k (A ⧸ J) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
        let mkJ : A →ₐc[k] (A ⧸ J) := Bialgebra.Quotient.mkBialgHom J
        have hJ_solv : Group.IsSolvable (WithConv ((A ⧸ J) →ₐ[k] k)) := by
          let emb : WithConv ((A ⧸ J) →ₐ[k] k) →* WithConv (A →ₐ[k] k) :=
            { toFun := fun h => WithConv.toConv (h.ofConv.comp mkJ.toAlgHom)
              map_one' := by
                apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
                exact LinearMap.congr_fun mkJ.counit_comp a
              map_mul' := fun h₁ h₂ => by
                apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
                change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map h₁.ofConv h₂.ofConv)
                  (Coalgebra.comul (R := k) (mkJ a))) =
                  (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (h₁.ofConv.comp mkJ.toAlgHom)
                    (h₂.ofConv.comp mkJ.toAlgHom)) (Coalgebra.comul (R := k) a))
                have h1 := LinearMap.congr_fun mkJ.map_comp_comul a
                simp only [LinearMap.comp_apply] at h1
                change TensorProduct.map mkJ.toLinearMap mkJ.toLinearMap (Coalgebra.comul (R := k) a) =
                  Coalgebra.comul (R := k) (mkJ a) at h1
                rw [← h1]
                have h2 : (Algebra.TensorProduct.lmul' k).comp
                    ((Algebra.TensorProduct.map h₁.ofConv h₂.ofConv).comp
                      (Algebra.TensorProduct.map mkJ.toAlgHom mkJ.toAlgHom)) =
                    (Algebra.TensorProduct.lmul' k).comp
                      (Algebra.TensorProduct.map (h₁.ofConv.comp mkJ.toAlgHom)
                        (h₂.ofConv.comp mkJ.toAlgHom)) := by
                  apply Algebra.TensorProduct.ext'; intro a₁ a₂; rfl
                exact AlgHom.congr_fun h2 (Coalgebra.comul (R := k) a) }
          have hemb_inj : Function.Injective emb := by
            intro h₁ h₂ h
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact AlgHom.congr_fun (congrArg WithConv.ofConv h) a
          exact Group.isSolvable_of_isSolvable_injective hemb_inj
        -- Apply IH to `A ⧸ J`.
        obtain ⟨v₁, hv₁_Z, hv₁_eig⟩ := ih' (A ⧸ J) hJ_lt hJ_solv (comoduleMap ρ mkJ) hZ
          (fun h v hv => by rw [comoduleMap_toAutHom]; exact hZ_inv _ v hv)
        -- Since `G` is unipotent, every `n ∈ (Spec (A ⧸ J))(k)` has eigenvalue `1` on `v₁`.
        have hv₁_fixed : ∀ h : WithConv (A →ₐ[k] k), KillsIdeal k A J h → ρ.toAutHom h v₁ = v₁ := by
          intro h hhJ
          let h' : WithConv ((A ⧸ J) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ J h.ofConv hhJ)
          obtain ⟨c, _, hc⟩ := hv₁_eig h'
          rw [comoduleMap_toAutHom] at hc
          have hlift : WithConv.toConv (h'.ofConv.comp mkJ.toAlgHom) = h := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
          rw [hlift] at hc
          have hunip_h : IsUnipotentElem (ρ.toAutHom h) := by
            have hh_u : IsUnipotentPoint h :=
              (isUnipotent_iff_forall_isUnipotentPoint (k := k) (A := A)).mp hunip h
            rw [hh_u]; exact (jordan_comodule ρ h).2.1
          obtain ⟨r, hr⟩ := hunip_h
          have hpow : ∀ n : ℕ, (((ρ.toAutHom h).toLinearMap - 1) ^ n) v₁ = (c - 1) ^ n • v₁ := by
            intro n; induction n with
            | zero => simp
            | succ n ihn =>
              rw [pow_succ', mul_apply_eq_comp, ihn, map_smul, LinearMap.sub_apply,
                one_apply_eq_self, LinearEquiv.coe_toLinearMap, hc]
              rw [show c • v₁ - v₁ = (c - 1) • v₁ by rw [sub_smul, one_smul], smul_smul, ← pow_succ]
          have h0 : (c - 1) ^ r • v₁ = 0 := by
            rw [← hpow r, hr]; rfl
          have hc1 : c = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0).resolve_right (hZ.ne_zero v₁ hv₁_Z)))
          rwa [hc1, one_smul] at hc
        -- Let `W := { v | ∀ h killing J, ρ(h) v = v }`. Since `G` is commutative, `W` is `G(k)`-invariant.
        let W : Submodule k (Fin m → k) :=
          { carrier := { v | ∀ h : WithConv (A →ₐ[k] k), KillsIdeal k A J h → ρ.toAutHom h v = v }
            zero_mem' := fun h _ => map_zero _
            add_mem' := fun {u v} hu hv h hh => by rw [map_add, hu h hh, hv h hh]
            smul_mem' := fun c {v} hv h hh => by rw [map_smul, hv h hh] }
        have hW_inv : ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k), v ∈ W → ρ.toAutHom g v ∈ W := by
          intro g v hv h hh
          rw [← mul_apply_eq_comp, ← map_mul, hcomm h g, map_mul, mul_apply_eq_comp, hv h hh]
        exact borel_fixed_point_descend_trivial_normal hsolv J hJ_pos ρ hZ hZ_inv W hW_inv
          (fun h hh v hv => hv h hh) ⟨⟨v₁, hv₁_fixed⟩, hv₁_Z⟩ ih'
      · -- **Case 3: Commutative NON-unipotent (`algDim A ≥ 2`)**.
        obtain ⟨πs, πu, hπs, hπu, hred_s, hred_u, ⟨Q, _, _, ⟨eQ⟩⟩, hunip_u, ⟨eProd⟩⟩ :=
          comm_semisimple_unipotent_decomp (k := k) (A := A) hcomm
        let Is := RingHom.ker πs.toAlgHom.toRingHom
        let Iu := RingHom.ker πu.toAlgHom.toRingHom
        have _ : Is.IsHopfIdeal k := isHopfIdeal_ker_bialgHom πs
        have _ : Iu.IsHopfIdeal k := isHopfIdeal_ker_bialgHom πu
        have hft_s : Algebra.FiniteType k (A ⧸ Is) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Is) Ideal.Quotient.mk_surjective
        have hft_u : Algebra.FiniteType k (A ⧸ Iu) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iu) Ideal.Quotient.mk_surjective
        have hdom_prod : IsDomain ((A ⧸ Is) ⊗[k] (A ⧸ Iu)) :=
          Function.Injective.isDomain eProd.symm.toAlgEquiv.toRingHom eProd.symm.injective
        have hdom_s : IsDomain (A ⧸ Is) := by
          have hinj : Function.Injective (Algebra.TensorProduct.includeLeft (R := k) (S := k)
              (A := A ⧸ Is) (B := A ⧸ Iu)) := by
            intro x y h
            have h1 := congrArg ((TensorProduct.rid k (A ⧸ Is)).toLinearMap ∘ₗ
              (Coalgebra.counit (R := k) (A := A ⧸ Iu)).lTensor (A ⧸ Is)) h
            simpa [TensorProduct.rid_tmul] using h1
          exact Function.Injective.isDomain _ hinj
        have hdom_u : IsDomain (A ⧸ Iu) := by
          have hinj : Function.Injective (Algebra.TensorProduct.includeRight (R := k)
              (A := A ⧸ Is) (B := A ⧸ Iu)) := by
            intro x y h
            have h1 := congrArg ((TensorProduct.lid k (A ⧸ Iu)).toLinearMap ∘ₗ
              (Coalgebra.counit (R := k) (A := A ⧸ Is)).rTensor (A ⧸ Iu)) h
            simpa [TensorProduct.lid_tmul] using h1
          exact Function.Injective.isDomain _ hinj
        have hdim_sum : algDim A = algDim (A ⧸ Is) + algDim (A ⧸ Iu) := by
          rw [algDim_eq_of_ringEquiv eProd.toAlgEquiv.toRingEquiv, algDim_tensorProduct]
        have hdim_s_pos : 0 < algDim (A ⧸ Is) := by
          by_contra h0
          have hs0 : algDim (A ⧸ Is) = 0 := Nat.eq_zero_of_not_pos h0
          apply hunip
          rw [isUnipotent_iff_forall_isUnipotentPoint]
          intro g
          have hgs1 : jordanSemisimple g = 1 := by
            rw [← hπs g]
            let gs : WithConv ((A ⧸ Is) →ₐ[k] k) := WithConv.toConv
              (Ideal.Quotient.liftₐ Is (g.ofConv.comp πs.toAlgHom) (fun a ha => by
                change g.ofConv (πs a) = 0; rw [show πs a = 0 from ha, map_zero]))
            have hgs_eq : gs = 1 := eq_one_of_algDim_eq_zero_of_isDomain hs0 gs
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
            have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hgs_eq) (Ideal.Quotient.mk Is a)
            change g.ofConv (πs a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk Is a) at h1
            change g.ofConv (πs a) = Coalgebra.counit (R := k) a
            rwa [Bialgebra.Quotient.counit_mk] at h1
          have hg_eq : g = jordanUnipotent g := by
            have := jordan_mul g; rw [hgs1, one_mul] at this; exact this
          rw [hg_eq]; exact isUnipotentPoint_jordanUnipotent g
        -- Subcase 3a: `algDim (A ⧸ Is) < algDim A` (so both `A ⧸ Is` and `A ⧸ Iu` have dim `< algDim A`).
        -- Subcase 3b: `algDim (A ⧸ Is) = algDim A` (so `A ≃ₐc[k] DiagHopf k (DiagM r)` with `r ≥ 2`).
        by_cases hs_lt : algDim (A ⧸ Is) < algDim A
        · have hu_lt : algDim (A ⧸ Iu) < algDim A := by omega
          -- Both `A ⧸ Is` and `A ⧸ Iu` are commutative (quotients of commutative `A`).
          have hcomm_quot : ∀ (I : Ideal A) [I.IsHopfIdeal k],
              Group.IsSolvable (WithConv ((A ⧸ I) →ₐ[k] k)) := by
            intro I _
            have hcm : ∀ x y : WithConv ((A ⧸ I) →ₐ[k] k), x * y = y * x := by
              intro x y
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              have hxy := hcomm
                (WithConv.toConv (x.ofConv.comp (Ideal.Quotient.mkₐ k I)))
                (WithConv.toConv (y.ofConv.comp (Ideal.Quotient.mkₐ k I)))
              have hmk : ∀ p q : WithConv ((A ⧸ I) →ₐ[k] k),
                  (WithConv.toConv (p.ofConv.comp (Ideal.Quotient.mkₐ k I)) *
                   WithConv.toConv (q.ofConv.comp (Ideal.Quotient.mkₐ k I))).ofConv a =
                  (p * q).ofConv (Ideal.Quotient.mk I a) := fun p q => by
                rw [AlgHom.convMul_def, AlgHom.convMul_def]
                change _ = (Algebra.TensorProduct.lmul' k)
                  ((Algebra.TensorProduct.map p.ofConv q.ofConv)
                    (Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)))
                rw [Bialgebra.Quotient.comul_mk]
                have h2 : (Algebra.TensorProduct.lmul' k).comp
                    ((Algebra.TensorProduct.map p.ofConv q.ofConv).comp
                      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ k I))) =
                    (Algebra.TensorProduct.lmul' k).comp
                      (Algebra.TensorProduct.map (p.ofConv.comp (Ideal.Quotient.mkₐ k I))
                        (q.ofConv.comp (Ideal.Quotient.mkₐ k I))) := by
                  apply Algebra.TensorProduct.ext'; intro a₁ a₂; rfl
                exact (AlgHom.congr_fun h2 (Coalgebra.comul (R := k) a)).symm
              rw [← hmk x y, ← hmk y x, hxy]
            let _ : CommGroup (WithConv ((A ⧸ I) →ₐ[k] k)) := { mul_comm := hcm }
            exact inferInstance
          let mkIs : A →ₐc[k] (A ⧸ Is) := Bialgebra.Quotient.mkBialgHom Is
          let mkIu : A →ₐc[k] (A ⧸ Iu) := Bialgebra.Quotient.mkBialgHom Iu
          -- Apply IH to `A ⧸ Is`.
          obtain ⟨v₁, hv₁_Z, hv₁_eig⟩ := ih' (A ⧸ Is) hs_lt (hcomm_quot Is) (comoduleMap ρ mkIs) hZ
            (fun h v hv => by rw [comoduleMap_toAutHom]; exact hZ_inv _ v hv)
          choose c₁ hc₁_ne hv₁_eq using hv₁_eig
          -- Define the `A ⧸ Is`-eigenspace `W`.
          let W : Submodule k (Fin m → k) :=
            { carrier := { v | ∀ h : WithConv ((A ⧸ Is) →ₐ[k] k),
                (comoduleMap ρ mkIs).toAutHom h v = c₁ h • v }
              zero_mem' := fun h => by rw [map_zero, smul_zero]
              add_mem' := fun {u v} hu hv h => by rw [map_add, hu h, hv h, smul_add]
              smul_mem' := fun a {v} hv h => by rw [map_smul, hv h, smul_comm] }
          have hW_inv : ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k), v ∈ W → ρ.toAutHom g v ∈ W := by
            intro g v hv h
            rw [comoduleMap_toAutHom, ← mul_apply_eq_comp, ← map_mul, hcomm _ g, map_mul,
              mul_apply_eq_comp, ← comoduleMap_toAutHom, hv h, map_smul]
          let Wsub : ρ.Subcomodule :=
            { toSubmodule := W
              coact_mem := subcomodule_of_invariant_kPoints ρ W hW_inv }
          let d := Module.finrank k W
          let bW : Module.Basis (Fin d) k W := Module.finBasis k W
          let σ_u : Comodule k (A ⧸ Iu) (Fin d → k) := comoduleMap (subcomoduleCoords Wsub bW) mkIu
          let Z' : Set (Fin d → k) := { x : Fin d → k | (bW.equivFun.symm x : Fin m → k) ∈ Z }
          have hZ' : IsProjectiveClosed Z' := isProjectiveClosed_restrict hZ bW ⟨⟨v₁, hv₁_eq⟩, hv₁_Z⟩
          have hZ'_inv : ∀ (h : WithConv ((A ⧸ Iu) →ₐ[k] k)) (x : Fin d → k), x ∈ Z' → σ_u.toAutHom h x ∈ Z' := by
            intro h x hx
            change (bW.equivFun.symm (σ_u.toAutHom h x) : Fin m → k) ∈ Z
            rw [comoduleMap_toAutHom]
            have hact := subcomoduleCoords_toAutHom Wsub bW (WithConv.toConv (h.ofConv.comp mkIu.toAlgHom)) x
            exact hact.symm ▸ hZ_inv _ _ hx
          obtain ⟨x_star, hx_star_mem, hx_star_eig⟩ := ih' (A ⧸ Iu) hu_lt (hcomm_quot Iu) σ_u hZ' hZ'_inv
          let v_star : Fin m → k := (bW.equivFun.symm x_star : Fin m → k)
          refine ⟨v_star, hx_star_mem, fun g => ?_⟩
          -- Decompose `g = jordanSemisimple g * jordanUnipotent g`.
          let hs : WithConv ((A ⧸ Is) →ₐ[k] k) := WithConv.toConv
            (Ideal.Quotient.liftₐ Is (g.ofConv.comp πs.toAlgHom) (fun a ha => by
              change g.ofConv (πs a) = 0; rw [show πs a = 0 from ha, map_zero]))
          let hu : WithConv ((A ⧸ Iu) →ₐ[k] k) := WithConv.toConv
            (Ideal.Quotient.liftₐ Iu (g.ofConv.comp πu.toAlgHom) (fun a ha => by
              change g.ofConv (πu a) = 0; rw [show πu a = 0 from ha, map_zero]))
          have hhs : WithConv.toConv (hs.ofConv.comp mkIs.toAlgHom) = jordanSemisimple g := by
            rw [← hπs g]; apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
          have hhu : WithConv.toConv (hu.ofConv.comp mkIu.toAlgHom) = jordanUnipotent g := by
            rw [← hπu g]; apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
          obtain ⟨c₂, hc₂_ne, hhu_eq⟩ := hx_star_eig hu
          refine ⟨c₁ hs * c₂, mul_ne_zero (hc₁_ne hs) hc₂_ne, ?_⟩
          have hg_split : g = jordanSemisimple g * jordanUnipotent g := jordan_mul g
          rw [hg_split, map_mul, mul_apply_eq_comp]
          have hact_u : ρ.toAutHom (jordanUnipotent g) v_star = c₂ • v_star := by
            dsimp only [v_star]
            rw [← hhu, ← subcomoduleCoords_toAutHom Wsub bW, ← comoduleMap_toAutHom]
            change (bW.equivFun.symm (σ_u.toAutHom hu x_star) : Fin m → k) = _
            rw [hhu_eq, map_smul, Submodule.coe_smul_of_tower]
          have hact_s : ρ.toAutHom (jordanSemisimple g) v_star = c₁ hs • v_star := by
            rw [← hhs]
            have h2 := (bW.equivFun.symm x_star).2 hs
            rwa [comoduleMap_toAutHom] at h2
          rw [hact_u, map_smul, hact_s, smul_smul, mul_comm]
        · -- Subcase 3b: `algDim (A ⧸ Is) = algDim A`, so `Is = ⊥` and `A ≃ₐc[k] DiagHopf k (DiagM r)` (`r ≥ 2`).
          have hIs_bot : Is = ⊥ :=
            eq_bot_of_algDim_quotient_eq (k := k) ((Ideal.Quotient.isDomain_iff_prime Is).mp hdom_s).ne_top (by omega)
          have hmk_bij : Function.Bijective (Ideal.Quotient.mk Is) := by
            refine ⟨fun a b h => ?_, Ideal.Quotient.mk_surjective⟩
            have hsub : a - b ∈ Is := Ideal.Quotient.eq.mp h
            rw [hIs_bot, Ideal.mem_bot] at hsub
            exact sub_eq_zero.mp hsub
          let eA_Is : A ≃ₐc[k] (A ⧸ Is) :=
            { __ := Bialgebra.Quotient.mkBialgHom Is
              invFun := Function.surjInv hmk_bij.2
              left_inv := fun a => hmk_bij.1 (Function.surjInv_eq hmk_bij.2 _)
              right_inv := fun z => Function.surjInv_eq hmk_bij.2 z }
          let eA_Q : A ≃ₐc[k] DiagHopf k Q := eA_Is.trans eQ
          have hdom_Q : IsDomain (DiagHopf k Q) :=
            Function.Injective.isDomain eA_Q.symm.toAlgEquiv.toRingHom eA_Q.symm.injective
          have htf_Q : Module.IsTorsionFree ℤ Q := isTorsionFree_of_isDomain_diagHopf (k := k)
          have _ : Module.Finite ℤ Q := Module.Finite.iff_addGroup_fg.mpr inferInstance
          have _ : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
          let bQ := Module.Free.chooseBasis ℤ Q
          have _ : Finite (Module.Free.ChooseBasisIndex ℤ Q) := Module.Finite.finite_basis bQ
          let _ : Fintype (Module.Free.ChooseBasisIndex ℤ Q) := Fintype.ofFinite _
          let r := Fintype.card (Module.Free.ChooseBasisIndex ℤ Q)
          let eIdx : Module.Free.ChooseBasisIndex ℤ Q ≃ Fin r := Fintype.equivFin _
          let eQ_M : Q ≃+ DiagM.{u} r := (bQ.reindex eIdx).equivFun.toAddEquiv.trans AddEquiv.ulift.symm
          let eA_M : A ≃ₐc[k] DiagHopf k (DiagM.{u} r) := eA_Q.trans (diagEquivBialgEquiv k eQ_M)
          have hr_eq : r = algDim A := by
            rw [← algDim_diagHopf_diagM (k := k) r, ← algDim_eq_of_ringEquiv eA_M.toAlgEquiv.toRingEquiv]
          have hr2 : 2 ≤ r := by omega
          let p₁ : DiagM.{u} r →+ DiagM.{u} 1 :=
            { toFun := fun v => ULift.up (fun _ => v.down ⟨0, by omega⟩)
              map_zero' := by apply ULift.ext; ext _; rfl
              map_add' := fun _ _ => by apply ULift.ext; ext _; rfl }
          let p₂ : DiagM.{u} r →+ DiagM.{u} (r - 1) :=
            { toFun := fun v => ULift.up (fun i => v.down ⟨i.1 + 1, by omega⟩)
              map_zero' := by apply ULift.ext; ext _; rfl
              map_add' := fun _ _ => by apply ULift.ext; ext _; rfl }
          let f₁ : A →ₐc[k] DiagHopf k (DiagM.{u} 1) := (diagMapBialgHom k p₁).comp eA_M.toBialgHom
          let f₂ : A →ₐc[k] DiagHopf k (DiagM.{u} (r - 1)) := (diagMapBialgHom k p₂).comp eA_M.toBialgHom
          have hdim₁ : algDim (DiagHopf k (DiagM.{u} 1)) < algDim A := by
            rw [algDim_diagHopf_diagM]; omega
          have hdim₂ : algDim (DiagHopf k (DiagM.{u} (r - 1))) < algDim A := by
            rw [algDim_diagHopf_diagM]; omega
          have hcomm_diag : ∀ s : ℕ, Group.IsSolvable (WithConv (DiagHopf k (DiagM.{u} s) →ₐ[k] k)) := by
            intro s
            refine Group.isSolvable_of_comm fun x y => ?_
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro f
            induction f using AddMonoidAlgebra.induction_on with
            | of v =>
              change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x.ofConv y.ofConv)
                (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v (1 : k)))) =
                (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map y.ofConv x.ofConv)
                  (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v (1 : k))))
              rw [AddMonoidAlgebra.comul_single]
              simp [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
            | add a b ha hb => rw [map_add, map_add, ha, hb]
            | smul c a ha => rw [map_smul, map_smul, ha]
          obtain ⟨v₁, hv₁_Z, hv₁_eig⟩ := ih' (DiagHopf k (DiagM.{u} 1)) hdim₁ (hcomm_diag 1)
            (comoduleMap ρ f₁) hZ (fun h v hv => by rw [comoduleMap_toAutHom]; exact hZ_inv _ v hv)
          choose c₁ hc₁_ne hv₁_eq using hv₁_eig
          let W : Submodule k (Fin m → k) :=
            { carrier := { v | ∀ h : WithConv (DiagHopf k (DiagM.{u} 1) →ₐ[k] k),
                (comoduleMap ρ f₁).toAutHom h v = c₁ h • v }
              zero_mem' := fun h => by rw [map_zero, smul_zero]
              add_mem' := fun {u v} hu hv h => by rw [map_add, hu h, hv h, smul_add]
              smul_mem' := fun a {v} hv h => by rw [map_smul, hv h, smul_comm] }
          have hW_inv : ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k), v ∈ W → ρ.toAutHom g v ∈ W := by
            intro g v hv h
            rw [comoduleMap_toAutHom, ← mul_apply_eq_comp, ← map_mul, hcomm _ g, map_mul,
              mul_apply_eq_comp, ← comoduleMap_toAutHom, hv h, map_smul]
          let Wsub : ρ.Subcomodule :=
            { toSubmodule := W
              coact_mem := subcomodule_of_invariant_kPoints ρ W hW_inv }
          let d := Module.finrank k W
          let bW : Module.Basis (Fin d) k W := Module.finBasis k W
          let σ₂ : Comodule k (DiagHopf k (DiagM.{u} (r - 1))) (Fin d → k) :=
            comoduleMap (subcomoduleCoords Wsub bW) f₂
          let Z' : Set (Fin d → k) := { x : Fin d → k | (bW.equivFun.symm x : Fin m → k) ∈ Z }
          have hZ' : IsProjectiveClosed Z' := isProjectiveClosed_restrict hZ bW ⟨⟨v₁, hv₁_eq⟩, hv₁_Z⟩
          have hZ'_inv : ∀ (h : WithConv (DiagHopf k (DiagM.{u} (r - 1)) →ₐ[k] k)) (x : Fin d → k),
              x ∈ Z' → σ₂.toAutHom h x ∈ Z' := by
            intro h x hx
            change (bW.equivFun.symm (σ₂.toAutHom h x) : Fin m → k) ∈ Z
            rw [comoduleMap_toAutHom]
            have hact := subcomoduleCoords_toAutHom Wsub bW (WithConv.toConv (h.ofConv.comp f₂.toAlgHom)) x
            exact hact.symm ▸ hZ_inv _ _ hx
          obtain ⟨x_star, hx_star_mem, hx_star_eig⟩ :=
            ih' (DiagHopf k (DiagM.{u} (r - 1))) hdim₂ (hcomm_diag (r - 1)) σ₂ hZ' hZ'_inv
          let v_star : Fin m → k := (bW.equivFun.symm x_star : Fin m → k)
          refine ⟨v_star, hx_star_mem, fun g => ?_⟩
          let ι₁ : DiagM.{u} 1 →+ DiagM.{u} r :=
            { toFun := fun w => ULift.up (fun j => if j.1 = 0 then w.down 0 else 0)
              map_zero' := by apply ULift.ext; ext j; change (if j.1 = 0 then (0 : ℤ) else 0) = 0; simp
              map_add' := fun w₁ w₂ => by
                apply ULift.ext; ext j
                change (if j.1 = 0 then w₁.down 0 + w₂.down 0 else 0) =
                  (if j.1 = 0 then w₁.down 0 else 0) + (if j.1 = 0 then w₂.down 0 else 0)
                split_ifs <;> simp }
          let ι₂ : DiagM.{u} (r - 1) →+ DiagM.{u} r :=
            { toFun := fun w => ULift.up (fun j => if h : 0 < j.1 then w.down ⟨j.1 - 1, by omega⟩ else 0)
              map_zero' := by apply ULift.ext; ext j; change (if h : 0 < j.1 then (0 : ℤ) else 0) = 0; simp
              map_add' := fun w₁ w₂ => by
                apply ULift.ext; ext j
                change (if h : 0 < j.1 then w₁.down ⟨j.1 - 1, by omega⟩ + w₂.down ⟨j.1 - 1, by omega⟩ else 0) =
                  (if h : 0 < j.1 then w₁.down ⟨j.1 - 1, by omega⟩ else 0) +
                  (if h : 0 < j.1 then w₂.down ⟨j.1 - 1, by omega⟩ else 0)
                split_ifs <;> simp }
          let h₁ : WithConv (DiagHopf k (DiagM.{u} 1) →ₐ[k] k) := WithConv.toConv
            ((g.ofConv.comp eA_M.symm.toAlgEquiv.toAlgHom).comp (diagMapBialgHom k ι₁).toAlgHom)
          let h₂ : WithConv (DiagHopf k (DiagM.{u} (r - 1)) →ₐ[k] k) := WithConv.toConv
            ((g.ofConv.comp eA_M.symm.toAlgEquiv.toAlgHom).comp (diagMapBialgHom k ι₂).toAlgHom)
          have hg_split : g =
              WithConv.toConv (h₁.ofConv.comp f₁.toAlgHom) *
              WithConv.toConv (h₂.ofConv.comp f₂.toAlgHom) := by
            apply WithConv.ofConv_injective
            apply AlgHom.ext; intro a
            have ha : a = eA_M.symm (eA_M a) := (eA_M.symm_apply_apply a).symm
            rw [ha]
            generalize eA_M a = y
            induction y using AddMonoidAlgebra.induction_on with
            | of v =>
              have hsplit_v : v = ι₁ (p₁ v) + ι₂ (p₂ v) := by
                apply ULift.ext; ext j
                change v.down j = (if j.1 = 0 then v.down ⟨0, by omega⟩ else 0) +
                  (if h : 0 < j.1 then v.down ⟨j.1 - 1 + 1, by omega⟩ else 0)
                by_cases hj0 : j.1 = 0
                · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
                  rw [hj]; simp
                · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
                  simp only [hj0, ↓reduceIte, hjpos, ↓reduceDIte, zero_add]
                  exact congrArg v.down (Fin.ext (by dsimp only; omega))
              have hof : AddMonoidAlgebra.of k (DiagM.{u} r) (Multiplicative.ofAdd v) =
                  AddMonoidAlgebra.single v (1 : k) := rfl
              rw [hof]
              have hcom : Coalgebra.comul (R := k) (eA_M.symm (AddMonoidAlgebra.single v (1 : k))) =
                  eA_M.symm (AddMonoidAlgebra.single v (1 : k)) ⊗ₜ[k]
                    eA_M.symm (AddMonoidAlgebra.single v (1 : k)) := by
                have h1 := LinearMap.congr_fun eA_M.symm.toBialgHom.map_comp_comul
                  (AddMonoidAlgebra.single v (1 : k))
                simp only [LinearMap.comp_apply] at h1
                change TensorProduct.map eA_M.symm.toLinearMap eA_M.symm.toLinearMap
                  (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v (1 : k))) =
                  Coalgebra.comul (R := k) (eA_M.symm (AddMonoidAlgebra.single v (1 : k))) at h1
                rw [← h1, AddMonoidAlgebra.comul_single]; rfl
              change g.ofConv (eA_M.symm (AddMonoidAlgebra.single v (1 : k))) =
                (Algebra.TensorProduct.lmul' k)
                  ((Algebra.TensorProduct.map (h₁.ofConv.comp f₁.toAlgHom) (h₂.ofConv.comp f₂.toAlgHom))
                    (Coalgebra.comul (R := k) (eA_M.symm (AddMonoidAlgebra.single v (1 : k)))))
              rw [hcom, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
              have hf1_eq : (h₁.ofConv.comp f₁.toAlgHom) (eA_M.symm (AddMonoidAlgebra.single v (1 : k))) =
                  g.ofConv (eA_M.symm (AddMonoidAlgebra.single (ι₁ (p₁ v)) (1 : k))) := by
                change g.ofConv (eA_M.symm (diagMapBialgHom k ι₁ (diagMapBialgHom k p₁ (eA_M (eA_M.symm (AddMonoidAlgebra.single v (1 : k))))))) = _
                rw [eA_M.apply_symm_apply, diagMapBialgHom_single, diagMapBialgHom_single]
              have hf2_eq : (h₂.ofConv.comp f₂.toAlgHom) (eA_M.symm (AddMonoidAlgebra.single v (1 : k))) =
                  g.ofConv (eA_M.symm (AddMonoidAlgebra.single (ι₂ (p₂ v)) (1 : k))) := by
                change g.ofConv (eA_M.symm (diagMapBialgHom k ι₂ (diagMapBialgHom k p₂ (eA_M (eA_M.symm (AddMonoidAlgebra.single v (1 : k))))))) = _
                rw [eA_M.apply_symm_apply, diagMapBialgHom_single, diagMapBialgHom_single]
              rw [hf1_eq, hf2_eq, ← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul, ← hsplit_v]
            | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, map_add, hx₁, hx₂]
            | smul c x hx => rw [map_smul, map_smul, map_smul, hx]
          obtain ⟨c₂, hc₂_ne, hh₂_eq⟩ := hx_star_eig h₂
          refine ⟨c₁ h₁ * c₂, mul_ne_zero (hc₁_ne h₁) hc₂_ne, ?_⟩
          rw [hg_split, map_mul, mul_apply_eq_comp]
          have hact₂ : ρ.toAutHom (WithConv.toConv (h₂.ofConv.comp f₂.toAlgHom)) v_star = c₂ • v_star := by
            dsimp only [v_star]
            rw [← subcomoduleCoords_toAutHom Wsub bW, ← comoduleMap_toAutHom]
            change (bW.equivFun.symm (σ₂.toAutHom h₂ x_star) : Fin m → k) = _
            rw [hh₂_eq, map_smul, Submodule.coe_smul_of_tower]
          have hact₁ : ρ.toAutHom (WithConv.toConv (h₁.ofConv.comp f₁.toAlgHom)) v_star = c₁ h₁ • v_star := by
            have h2 := (bW.equivFun.symm x_star).2 h₁
            rwa [comoduleMap_toAutHom] at h2
          rw [hact₂, map_smul, hact₁, smul_smul, mul_comm]
    · -- **Case 1: `G(k)` is not commutative**.
      push Not at hcomm
      obtain ⟨g₁, g₂, hne_comm⟩ := hcomm
      let Γ : Subgroup (WithConv (A →ₐ[k] k)) := ⁅(⊤ : Subgroup (WithConv (A →ₐ[k] k))), ⊤⁆
      let J : Ideal A := vanishingIdeal k A Γ
      have _ : J.IsHopfIdeal k := isHopfIdeal_vanishingIdeal k A Γ
      have ⟨hJ_dom, hJ_closed⟩ := derivedSubgroup_connected_closed (k := k) (A := A)
      have hJ_ft : Algebra.FiniteType k (A ⧸ J) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
      have hcomm_mem : ⁅g₁, g₂⁆ ∈ Γ :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂)
      have hcomm_ne1 : ⁅g₁, g₂⁆ ≠ 1 := by
        intro h1
        rw [commutatorElement_def] at h1
        apply hne_comm
        calc g₁ * g₂ = (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) * (g₂ * g₁) := by group
          _ = 1 * (g₂ * g₁) := by rw [h1]
          _ = g₂ * g₁ := one_mul _
      have hJ_pos : 0 < algDim (A ⧸ J) := by
        by_contra h0
        have hdim0 : algDim (A ⧸ J) = 0 := Nat.eq_zero_of_not_pos h0
        let x : WithConv ((A ⧸ J) →ₐ[k] k) := WithConv.toConv
          (Ideal.Quotient.liftₐ J ⁅g₁, g₂⁆.ofConv ((hJ_closed ⁅g₁, g₂⁆).mpr hcomm_mem))
        have hx1 : x = 1 := eq_one_of_algDim_eq_zero_of_isDomain hdim0 x
        apply hcomm_ne1
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hx1) (Ideal.Quotient.mk J a)
        change ⁅g₁, g₂⁆.ofConv a = Coalgebra.counit (R := k) (Ideal.Quotient.mk J a) at h1
        rw [Bialgebra.Quotient.counit_mk] at h1; exact h1
      have hΓ_ne_top : Γ ≠ ⊤ := by
        intro htop
        have hder_top : ∀ n : ℕ, Subgroup.derivedSeries (WithConv (A →ₐ[k] k)) n = ⊤ := by
          intro n; induction n with
          | zero => exact Subgroup.derivedSeries_zero _
          | succ n ihn =>
            rw [Subgroup.derivedSeries_succ, ihn]; exact htop
        obtain ⟨n, hn⟩ := hsolv.1
        rw [hder_top n] at hn
        have hmem_bot : ⁅g₁, g₂⁆ ∈ (⊥ : Subgroup (WithConv (A →ₐ[k] k))) := hn ▸ Subgroup.mem_top _
        exact hcomm_ne1 (Subgroup.mem_bot.mp hmem_bot)
      have hJ_ne_bot : J ≠ ⊥ := by
        intro hbot
        apply hΓ_ne_top
        rw [eq_top_iff]; intro g _
        refine (hJ_closed g).mp fun a ha => ?_
        change a ∈ J at ha
        rw [hbot, Ideal.mem_bot] at ha; rw [ha, map_zero]
      have hJ_lt : algDim (A ⧸ J) < algDim A :=
        algDim_quotient_lt_of_ne_bot (k := k) hJ_ne_bot
          ((Ideal.Quotient.isDomain_iff_prime J).mp hJ_dom).ne_top
      let mkJ : A →ₐc[k] (A ⧸ J) := Bialgebra.Quotient.mkBialgHom J
      have hJ_solv : Group.IsSolvable (WithConv ((A ⧸ J) →ₐ[k] k)) := by
        let emb : WithConv ((A ⧸ J) →ₐ[k] k) →* WithConv (A →ₐ[k] k) :=
          { toFun := fun h => WithConv.toConv (h.ofConv.comp mkJ.toAlgHom)
            map_one' := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
              exact LinearMap.congr_fun mkJ.counit_comp a
            map_mul' := fun h₁ h₂ => by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
              change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map h₁.ofConv h₂.ofConv)
                (Coalgebra.comul (R := k) (mkJ a))) =
                (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (h₁.ofConv.comp mkJ.toAlgHom)
                  (h₂.ofConv.comp mkJ.toAlgHom)) (Coalgebra.comul (R := k) a))
              have h1 := LinearMap.congr_fun mkJ.map_comp_comul a
              simp only [LinearMap.comp_apply] at h1
              change TensorProduct.map mkJ.toLinearMap mkJ.toLinearMap (Coalgebra.comul (R := k) a) =
                Coalgebra.comul (R := k) (mkJ a) at h1
              rw [← h1]
              have h2 : (Algebra.TensorProduct.lmul' k).comp
                  ((Algebra.TensorProduct.map h₁.ofConv h₂.ofConv).comp
                    (Algebra.TensorProduct.map mkJ.toAlgHom mkJ.toAlgHom)) =
                  (Algebra.TensorProduct.lmul' k).comp
                    (Algebra.TensorProduct.map (h₁.ofConv.comp mkJ.toAlgHom)
                      (h₂.ofConv.comp mkJ.toAlgHom)) := by
                apply Algebra.TensorProduct.ext'; intro a₁ a₂; rfl
              exact AlgHom.congr_fun h2 (Coalgebra.comul (R := k) a) }
        have hemb_inj : Function.Injective emb := by
          intro h₁ h₂ h
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          exact AlgHom.congr_fun (congrArg WithConv.ofConv h) a
        exact Group.isSolvable_of_isSolvable_injective hemb_inj
      -- Apply IH to `A ⧸ J`.
      obtain ⟨v₁, hv₁_Z, hv₁_eig⟩ := ih' (A ⧸ J) hJ_lt hJ_solv (comoduleMap ρ mkJ) hZ
        (fun h v hv => by rw [comoduleMap_toAutHom]; exact hZ_inv _ v hv)
      have hv₁_ne : v₁ ≠ 0 := hZ.ne_zero v₁ hv₁_Z
      -- Extract the eigencharacter `χ : Γ →* kˣ` on `v₁`.
      have hv₁_Γ : ∀ h : Γ, ∃ c : kˣ, ρ.toAutHom h.1 v₁ = (c : k) • v₁ := by
        intro h
        let h' : WithConv ((A ⧸ J) →ₐ[k] k) := WithConv.toConv
          (Ideal.Quotient.liftₐ J h.1.ofConv ((hJ_closed h.1).mpr h.2))
        obtain ⟨c, hc0, hc⟩ := hv₁_eig h'
        rw [comoduleMap_toAutHom] at hc
        have hlift : WithConv.toConv (h'.ofConv.comp mkJ.toAlgHom) = h.1 := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
        rw [hlift] at hc
        exact ⟨Units.mk0 c hc0, hc⟩
      choose χFun hχFun using hv₁_Γ
      let χ : Γ →* kˣ :=
        { toFun := χFun
          map_one' := by
            apply Units.ext
            have h1 := hχFun 1
            change ρ.toAutHom 1 v₁ = (χFun 1 : k) • v₁ at h1
            rw [map_one] at h1
            have h2 : ((χFun 1 : k) - 1) • v₁ = 0 := by rw [sub_smul, one_smul, ← h1]; simp
            exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₁_ne)
          map_mul' := fun h₁ h₂ => by
            apply Units.ext
            have h12 := hχFun (h₁ * h₂)
            change ρ.toAutHom (h₁.1 * h₂.1) v₁ = (χFun (h₁ * h₂) : k) • v₁ at h12
            rw [map_mul, mul_apply_eq_comp, hχFun h₂, map_smul, hχFun h₁, smul_smul] at h12
            have h2 : ((χFun (h₁ * h₂) : k) - (χFun h₁ : k) * (χFun h₂ : k)) • v₁ = 0 := by
              rw [sub_smul, ← h12, mul_comm, sub_self]
            exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv₁_ne) }
      -- By `character_trivial_of_derived`, `χ = 1`, so `Γ` acts trivially on `V_1`.
      have hχ_one : ∀ h : Γ, χ h = 1 := character_trivial_of_derived ρ χ hv₁_ne hχFun
      let W : Submodule k (Fin m → k) :=
        { carrier := { v | ∀ h : Γ, ρ.toAutHom h.1 v = v }
          zero_mem' := fun _ => map_zero _
          add_mem' := fun {u v} hu hv h => by rw [map_add, hu h, hv h]
          smul_mem' := fun c {v} hv h => by rw [map_smul, hv h] }
      have hv₁_W : v₁ ∈ W := fun h => by rw [hχFun h, show χFun h = χ h from rfl, hχ_one h]; simp
      have hW_inv : ∀ (g : WithConv (A →ₐ[k] k)) (v : Fin m → k), v ∈ W → ρ.toAutHom g v ∈ W := by
        intro g v hv h
        have hconj : h.1 * g = g * (g⁻¹ * h.1 * g) := by group
        rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp]
        have hmem : g⁻¹ * h.1 * g ∈ Γ := by
          simpa [inv_inv] using (inferInstance : Γ.Normal).conj_mem h.1 h.2 g⁻¹
        rw [hv ⟨g⁻¹ * h.1 * g, hmem⟩]
      exact borel_fixed_point_descend_trivial_normal hsolv J hJ_pos ρ hZ hZ_inv W hW_inv
        (fun h hh v hv => hv ⟨h, (hJ_closed h).mp hh⟩) ⟨⟨v₁, hv₁_W⟩, hv₁_Z⟩ ih'

/-- **Lie–Kolchin Theorem (common eigenvector)**: every nonzero finite-dimensional rational
representation of a connected solvable linear algebraic group over `k = k̄` has a common
eigenvector. -/
theorem lie_kolchin_common_eigenvector {A V : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    (ρ : Comodule k A V) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : WithConv (A →ₐ[k] k), ∃ c : k, c ≠ 0 ∧ ρ.toAutHom g v = c • v := by
  let m := Module.finrank k V
  let bV : Module.Basis (Fin m) k V := Module.finBasis k V
  let σ : Comodule k A (Fin m → k) :=
    comoduleOfMatrix (Matrix.of fun i j => ρ.matrixCoeff bV i j)
      (fun i j => by
        change Coalgebra.counit (R := k) (ρ.matrixCoeff bV i j) = _
        rw [ρ.counit_matrixCoeff bV i j, Matrix.one_apply])
      (fun i j => by
        change Coalgebra.comul (R := k) (ρ.matrixCoeff bV i j) = _
        exact ρ.comul_matrixCoeff bV i j)
  have hσ_act : ∀ (g : WithConv (A →ₐ[k] k)) (x : Fin m → k),
      bV.equivFun.symm (σ.toAutHom g x) = ρ.toAutHom g (bV.equivFun.symm x) := by
    intro g x
    apply bV.equivFun.injective
    rw [bV.equivFun.apply_symm_apply]
    ext i
    rw [comoduleOfMatrix_toAutHom_apply]
    have hx_sum : bV.equivFun.symm x = ∑ j : Fin m, x j • bV j := by
      apply bV.equivFun.injective
      rw [bV.equivFun.apply_symm_apply, map_sum]
      ext l
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · simp
      · intro j _ hjl; simp [hjl.symm]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [hx_sum, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    have hcoeff : bV.equivFun (ρ.toAutHom g (bV j)) i = g.ofConv (ρ.matrixCoeff bV i j) := by
      change bV.repr (TensorProduct.rid k V (g.ofConv.toLinearMap.lTensor V (ρ.coact (bV j)))) i = _
      rw [ρ.coact_basis bV j, map_sum, map_sum, map_sum, _root_.sum_apply,
        Finset.sum_eq_single i]
      · simp [TensorProduct.rid_tmul]
      · intro l _ hli; simp [TensorProduct.rid_tmul, hli.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hcoeff, mul_comm]; rfl
  let Z : Set (Fin m → k) := { x | x ≠ 0 }
  have hZ : IsProjectiveClosed Z := by
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    refine ⟨⟨bV.equivFun v₀, fun h0 => hv₀ (bV.equivFun.injective (h0.trans (map_zero _).symm))⟩,
      fun _ hx => hx, fun c hc _ hx => smul_ne_zero hc hx, ⟨∅, fun v hv => by simp [Z, hv]⟩⟩
  have hZ_inv : ∀ (g : WithConv (A →ₐ[k] k)) (x : Fin m → k), x ∈ Z → σ.toAutHom g x ∈ Z :=
    fun g x hx h0 => hx ((σ.toAutHom g).injective (h0.trans (map_zero _).symm))
  obtain ⟨x, hxZ, hx_eig⟩ := borel_fixed_point hsolv σ hZ hZ_inv
  refine ⟨bV.equivFun.symm x, fun h0 => hxZ (bV.equivFun.symm.injective (h0.trans (map_zero _).symm)),
    fun g => ?_⟩
  obtain ⟨c, hc0, hgx⟩ := hx_eig g
  exact ⟨c, hc0, by rw [← hσ_act g x, hgx, map_smul]⟩

/-- **Lie–Kolchin Theorem (upper-triangularization)**: every finite-dimensional rational
representation `(V, ρ)` of a connected solvable linear algebraic group `G = Spec A` over `k = k̄`
admits a basis `b : Module.Basis (Fin (finrank k V)) k V` in which every `g ∈ G(k)` acts by an
upper-triangular matrix (`j < i → (toMatrix b b (ρ g)) i j = 0`). -/
theorem lie_kolchin_upperTriangular_basis {A V : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Comodule k A V) :
    ∃ b : Module.Basis (Fin (Module.finrank k V)) k V,
      ∀ g : WithConv (A →ₐ[k] k), ∀ i j : Fin (Module.finrank k V), j < i →
        LinearMap.toMatrix b b (ρ.toAutHom g).toLinearMap i j = 0 := by
  classical
  -- Induct on `n = Module.finrank k V`.
  suffices h : ∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      Module.finrank k V = n → ∀ (ρ : Comodule k A V),
      ∃ b : Module.Basis (Fin n) k V,
        ∀ g : WithConv (A →ₐ[k] k), ∀ i j : Fin n, j < i →
          LinearMap.toMatrix b b (ρ.toAutHom g).toLinearMap i j = 0 by
    exact h (Module.finrank k V) V rfl ρ
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hdim ρ
    have _ : Subsingleton V := Module.finrank_zero_iff.mp hdim
    refine ⟨Module.Basis.mk (v := Fin.elim0) (linearIndependent_empty_type) (by
      intro v _; rw [Subsingleton.elim v 0]; exact Submodule.zero_mem _),
      fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    intro V _ _ _ hdim ρ
    have hnt : Nontrivial V := by
      obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank k V)
      exact ⟨⟨v, 0, hv⟩⟩
    obtain ⟨v₀, hv₀_ne, hv₀_eig⟩ := lie_kolchin_common_eigenvector hsolv ρ
    let L : Submodule k V := Submodule.span k {v₀}
    have hL_inv : ∀ g : WithConv (A →ₐ[k] k), ∀ v ∈ L, ρ.toAutHom g v ∈ L := by
      intro g v hv
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
      obtain ⟨c, _, hc⟩ := hv₀_eig g
      rw [map_smul, hc, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨r * c, rfl⟩
    let Lsub : ρ.Subcomodule :=
      { toSubmodule := L
        coact_mem := subcomodule_of_invariant_kPoints ρ L hL_inv }
    -- Form the quotient comodule `ρQ` on `V ⧸ L`.
    let mkQ : V →ₗ[k] (V ⧸ L) := L.mkQ
    have hcoact_ker : L ≤ LinearMap.ker ((mkQ.rTensor A) ∘ₗ ρ.coact) := by
      intro v hv
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      obtain ⟨z, hz⟩ := Lsub.coact_mem v hv
      rw [← hz, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      have h0 : mkQ ∘ₗ L.subtype = 0 := by ext x; exact Submodule.Quotient.mk_eq_zero L |>.mpr x.2
      rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply]
    let coactQ : (V ⧸ L) →ₗ[k] (V ⧸ L) ⊗[k] A := L.liftQ ((mkQ.rTensor A) ∘ₗ ρ.coact) hcoact_ker
    have hcoactQ_mk : ∀ v : V, coactQ (mkQ v) = (mkQ.rTensor A) (ρ.coact v) := fun _ => rfl
    let ρQ : Comodule k A (V ⧸ L) :=
      { coact := coactQ
        coassoc := by
          apply Submodule.linearMap_qext L
          apply LinearMap.ext; intro v
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
          change (TensorProduct.assoc k (V ⧸ L) A A) ((coactQ.rTensor A) (coactQ (mkQ v))) =
            (Coalgebra.comul (R := k) (A := A)).lTensor (V ⧸ L) (coactQ (mkQ v))
          rw [hcoactQ_mk]
          have hL1 : (TensorProduct.assoc k (V ⧸ L) A A).toLinearMap ∘ₗ (coactQ.rTensor A) ∘ₗ (mkQ.rTensor A) =
              (mkQ.rTensor (A ⊗[k] A)) ∘ₗ
                (TensorProduct.assoc k V A A).toLinearMap ∘ₗ (ρ.coact.rTensor A) := by
            rw [← LinearMap.rTensor_comp]
            have hcomp : coactQ ∘ₗ mkQ = (mkQ.rTensor A) ∘ₗ ρ.coact := by ext x; rfl
            rw [hcomp, LinearMap.rTensor_comp]
            have hassoc : (TensorProduct.assoc k (V ⧸ L) A A).toLinearMap ∘ₗ ((mkQ.rTensor A).rTensor A) =
                (mkQ.rTensor (A ⊗[k] A)) ∘ₗ (TensorProduct.assoc k V A A).toLinearMap := by
              apply TensorProduct.ext'; intro z a₂
              induction z using TensorProduct.inductionOn with
              | tmul u a₁ => rfl
              | add z₁ z₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
            rw [← LinearMap.comp_assoc, hassoc, LinearMap.comp_assoc]
          have hR1 : (Coalgebra.comul (R := k) (A := A)).lTensor (V ⧸ L) ∘ₗ (mkQ.rTensor A) =
              (mkQ.rTensor (A ⊗[k] A)) ∘ₗ (Coalgebra.comul (R := k) (A := A)).lTensor V := by
            apply TensorProduct.ext'; intro u a; rfl
          have h1 := LinearMap.congr_fun hL1 (ρ.coact v)
          have h2 := LinearMap.congr_fun hR1 (ρ.coact v)
          simp only [LinearMap.comp_apply] at h1 h2
          change (TensorProduct.assoc k (V ⧸ L) A A) ((coactQ.rTensor A) ((mkQ.rTensor A) (ρ.coact v))) = _ at h1
          rw [h1, h2]
          exact congrArg (mkQ.rTensor (A ⊗[k] A)) (LinearMap.congr_fun ρ.coassoc v)
        counit := by
          apply Submodule.linearMap_qext L
          apply LinearMap.ext; intro v
          simp only [LinearMap.comp_apply, LinearMap.id_apply]
          change (TensorProduct.rid k (V ⧸ L))
            ((Coalgebra.counit (R := k) (A := A)).lTensor (V ⧸ L) (coactQ (mkQ v))) = mkQ v
          rw [hcoactQ_mk]
          have h1 : (TensorProduct.rid k (V ⧸ L)).toLinearMap ∘ₗ
              (Coalgebra.counit (R := k) (A := A)).lTensor (V ⧸ L) ∘ₗ (mkQ.rTensor A) =
              mkQ ∘ₗ (TensorProduct.rid k V).toLinearMap ∘ₗ
                (Coalgebra.counit (R := k) (A := A)).lTensor V := by
            apply TensorProduct.ext'; intro u a; simp [TensorProduct.rid_tmul]
          have h2 := LinearMap.congr_fun h1 (ρ.coact v)
          simp only [LinearMap.comp_apply] at h2
          change (TensorProduct.rid k (V ⧸ L))
            ((Coalgebra.counit (R := k) (A := A)).lTensor (V ⧸ L) ((mkQ.rTensor A) (ρ.coact v))) = _ at h2
          rw [h2]
          exact congrArg mkQ (LinearMap.congr_fun ρ.counit v) }
    have hρQ_act : ∀ (g : WithConv (A →ₐ[k] k)) (v : V),
        ρQ.toAutHom g (mkQ v) = mkQ (ρ.toAutHom g v) := by
      intro g v
      change (TensorProduct.rid k (V ⧸ L))
        (g.ofConv.toLinearMap.lTensor (V ⧸ L) ((mkQ.rTensor A) (ρ.coact v))) = _
      have h1 : (TensorProduct.rid k (V ⧸ L)).toLinearMap ∘ₗ
          g.ofConv.toLinearMap.lTensor (V ⧸ L) ∘ₗ (mkQ.rTensor A) =
          mkQ ∘ₗ (TensorProduct.rid k V).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor V := by
        apply TensorProduct.ext'; intro u a; simp [TensorProduct.rid_tmul]
      exact LinearMap.congr_fun h1 (ρ.coact v)
    have hdimQ : Module.finrank k (V ⧸ L) = n := by
      have h1 := Submodule.finrank_quotient_add_finrank L
      have hL1 : Module.finrank k L = 1 := finrank_span_singleton hv₀_ne
      omega
    obtain ⟨bQ, hbQ⟩ := ih (V ⧸ L) hdimQ ρQ
    choose liftV hliftV using fun j : Fin n => Submodule.Quotient.mk_surjective L (bQ j)
    let vec : Fin (n + 1) → V := Fin.cons v₀ liftV
    have hli : LinearIndependent k vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hq := congrArg mkQ hc
      rw [map_zero, map_sum, Fin.sum_univ_succ] at hq
      have hv0q : mkQ (c 0 • vec 0) = 0 := by
        rw [map_smul]; change c 0 • mkQ v₀ = 0
        have h0 : mkQ v₀ = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span rfl)
        rw [h0, smul_zero]
      rw [hv0q, zero_add] at hq
      have hq' : ∑ j : Fin n, c j.succ • bQ j = 0 := by
        refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans hq
        rw [map_smul]; change c j.succ • mkQ (liftV j) = c j.succ • bQ j
        rw [show mkQ (liftV j) = bQ j from hliftV j]
      have hc_succ : ∀ j : Fin n, c j.succ = 0 := Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hq'
      intro i
      refine Fin.cases ?_ hc_succ i
      rw [Fin.sum_univ_succ] at hc
      have hrest : ∑ j : Fin n, c j.succ • vec j.succ = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hc_succ j, zero_smul]
      rw [hrest, add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right hv₀_ne
    have hspan : Submodule.span k (Set.range vec) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
    let b : Module.Basis (Fin (n + 1)) k V := Module.Basis.mk hli (le_of_eq hspan.symm)
    refine ⟨b, fun g i j hji => ?_⟩
    rw [LinearMap.toMatrix_apply]
    have hb_eq : ∀ r : Fin (n + 1), b r = vec r := fun r => Module.Basis.mk_apply hli _ r
    revert hji
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro hji; exact absurd hji (Fin.not_lt_zero j)
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro _
        rw [hb_eq 0]
        change b.repr (ρ.toAutHom g v₀) i'.succ = 0
        obtain ⟨c, _, hc⟩ := hv₀_eig g
        rw [hc, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hv₀_b : v₀ = b 0 := (hb_eq 0).symm
        rw [hv₀_b, b.repr_self, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i'), mul_zero]
      · intro hji'
        have hj'i' : j' < i' := Fin.succ_lt_succ_iff.mp hji'
        have hrepr_mkQ : ∀ u : V, b.repr u i'.succ = bQ.repr (mkQ u) i' := by
          intro u
          have hu := (b.sum_repr u).symm
          have hq := congrArg mkQ hu
          rw [map_sum, Fin.sum_univ_succ] at hq
          have h0 : mkQ (b.repr u 0 • b 0) = 0 := by
            rw [map_smul, hb_eq 0]; change b.repr u 0 • mkQ v₀ = 0
            have hmk0 : mkQ v₀ = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span rfl)
            rw [hmk0, smul_zero]
          rw [h0, zero_add] at hq
          have hq' : mkQ u = ∑ r : Fin n, b.repr u r.succ • bQ r := by
            refine hq.trans (Finset.sum_congr rfl fun r _ => ?_)
            rw [map_smul, hb_eq r.succ]; change b.repr u r.succ • mkQ (liftV r) = _
            rw [show mkQ (liftV r) = bQ r from hliftV r]
          rw [hq', map_sum, _root_.sum_apply, Finset.sum_eq_single i']
          · simp
          · intro r _ hri'; rw [map_smul, FunLike.coe_smul, Pi.smul_apply, bQ.repr_self,
              Finsupp.single_eq_of_ne hri'.symm, smul_zero]
          · intro hi'; exact absurd (Finset.mem_univ i') hi'
        change b.repr (ρ.toAutHom g (b j'.succ)) i'.succ = 0
        rw [hrepr_mkQ, ← hρQ_act g (b j'.succ), hb_eq j'.succ]
        change bQ.repr (ρQ.toAutHom g (mkQ (liftV j'))) i' = 0
        rw [show mkQ (liftV j') = bQ j' from hliftV j']
        have := hbQ g i' j' hj'i'
        rwa [LinearMap.toMatrix_apply] at this

end InductiveBorel

end GroupScheme

end AlgebraicGeometry
