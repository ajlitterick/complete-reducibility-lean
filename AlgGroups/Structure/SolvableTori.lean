import AlgGroups.Structure.BorelFixedPoint
import AlgGroups.Structure.Dynamic.DynamicCell

/-!
# Structure and Maximal Tori of Connected Solvable Algebraic Groups

This file combines the structure theory of connected solvable affine algebraic groups `B = Spec A`
over an algebraically closed field `k = k̄` (Borel §10.6, Humphreys §19, Springer §6.3):

1. **Unipotent part `B_u` is connected normal and `B / B_u` is a split torus**
   (`isDomain_unipotentPartIdeal_of_solvable`,
   `isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable`).
2. **Characteristic-free surjection `C_B(D)° ↠ B / Z₀`**
   (`pointDerivation_sup_diagCentralizer_eq_top`,
   `surj_quotient_of_diagCentralizer_identityComponent`).
3. **Pullback connectedness & torus rank bounds** (`pullback_connected_of_connected_kernel`,
   `torus_rank_bound_and_bijection_of_solvable`, `noncomm_unipotent_quotient_reduction`).
4. **Existence of maximal tori containing any diagonalizable subgroup**
   (`exists_maximalTorus_contains_diag_of_solvable`,
   `exists_maximalTorus_mem_of_solvable_semisimple`,
   `exists_maximalTorus_le_of_solvable_torus`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme
/-! ### 1. Connectedness of `B_u` and the Split Torus Quotient `B / B_u` -/

section SolvableUnipotentPart

open scoped commutatorElement

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- If `C` is a finitely generated integral domain Hopf algebra over `k = k̄` with only finitely
many `k`-points, then `algebraMap k C` is surjective and every `k`-point equals `1`. -/
lemma eq_one_of_finite_algHom_of_isDomain {C : Type u} [CommRing C] [IsDomain C] [HopfAlgebra k C]
    [Algebra.FiniteType k C] (hfin : Finite (C →ₐ[k] k)) (g : WithConv (C →ₐ[k] k)) : g = 1 := by
  classical
  have _ : Fintype (C →ₐ[k] k) := Fintype.ofFinite (C →ₐ[k] k)
  have hsurj : Function.Surjective (algebraMap k C) := by
    intro c
    let p : C := ∏ x : C →ₐ[k] k, (c - algebraMap k C (x c))
    have hp_zero : ∀ y : C →ₐ[k] k, y p = 0 := by
      intro y
      dsimp only [p]
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp)
    have hp_nil : IsNilpotent p := isNilpotent_of_forall_algHom_eq_zero (k := k) (a := p) hp_zero
    have hp_eq0 : p = 0 := hp_nil.eq_zero
    obtain ⟨x, _, hx⟩ := Finset.prod_eq_zero_iff.mp hp_eq0
    exact ⟨x c, (sub_eq_zero.mp hx).symm⟩
  apply WithConv.ofConv_injective
  apply AlgHom.ext; intro c
  obtain ⟨r, rfl⟩ := hsurj c
  rw [AlgHom.commutes]
  exact (AlgHom.commutes (Bialgebra.counitAlgHom k C) r).symm

omit [IsAlgClosed k] in
/-- For any finite-dimensional comodule `W` containing a finite `k`-algebra generating set of `A`,
if `g ∈ G(k)` acts as the identity on `W`, then `g = 1`. -/
lemma eq_one_of_toAutHom_eq_one_on_generating {A : Type u} [CommRing A] [HopfAlgebra k A]
    {S : Finset A} (hS : Algebra.adjoin k (S : Set A) = ⊤)
    (W : (regularComodule k A).Subcomodule) (hSW : ∀ s ∈ S, s ∈ W.toSubmodule)
    {g : WithConv (A →ₐ[k] k)} (hg : W.toComodule.toAutHom g = 1) : g = 1 := by
  have hR_id : rightTransAlgHom g = AlgHom.id k A := by
    apply AlgHom.ext; intro a
    have ha : a ∈ Algebra.adjoin k (S : Set A) := hS.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro s hs
      have hact : (W.toComodule.toAutHom g ⟨s, hSW s hs⟩ : A) = rightTransAlgHom g s := by
        have hco := W.toComodule_coact ⟨s, hSW s hs⟩
        have hm : W.toSubmodule.subtype ∘ₗ (TensorProduct.rid k W.toSubmodule).toLinearMap ∘ₗ
              g.ofConv.toLinearMap.lTensor W.toSubmodule =
            (TensorProduct.rid k A).toLinearMap ∘ₗ g.ofConv.toLinearMap.lTensor A ∘ₗ
              W.toSubmodule.subtype.rTensor A := by
          apply TensorProduct.ext'; intro u x; simp [TensorProduct.rid_tmul]
        have h1 := LinearMap.congr_fun hm (W.toComodule.coact ⟨s, hSW s hs⟩)
        simp only [LinearMap.comp_apply, hco] at h1
        exact h1.trans (LinearMap.congr_fun (rightTransAlgHom_toLinearMap g) s).symm
      rw [← hact, hg]; rfl
    · intro r; simp
    · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
    · intro x y _ _ hx hy; rw [map_mul, map_mul, hx, hy]
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  have h1 := AlgHom.congr_fun (comp_rightTransAlgHom (k := k) (A := A) 1 g) a
  simp only [one_mul, AlgHom.comp_apply, hR_id, AlgHom.id_apply] at h1
  exact h1.symm

omit [IsAlgClosed k] in
/-- For an upper triangular matrix `M` over a field `k`, `M` is unipotent iff all its diagonal
entries equal `1`. -/
private lemma isUnipotentElem_iff_diag_eq_one_of_upperTriangular {V : Type u}
    [AddCommGroup V] [Module k V] {n : ℕ} (b : Module.Basis (Fin n) k V)
    (f : V ≃ₗ[k] V) (htri : ∀ i j : Fin n, j < i → LinearMap.toMatrix b b f.toLinearMap i j = 0) :
    IsUnipotentElem f ↔ ∀ i : Fin n, LinearMap.toMatrix b b f.toLinearMap i i = 1 := by
  let M : Matrix (Fin n) (Fin n) k := LinearMap.toMatrix b b f.toLinearMap
  have hpow_tri : ∀ (N : Matrix (Fin n) (Fin n) k),
      (∀ i j : Fin n, j < i → N i j = 0) →
      ∀ (r : ℕ), (∀ i j : Fin n, j < i → (N ^ r) i j = 0) ∧
        (∀ i : Fin n, (N ^ r) i i = (N i i) ^ r) := by
    intro N hN r
    induction r with
    | zero =>
      refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · rw [pow_zero, Matrix.one_apply_ne (ne_of_gt hji)]
      · rw [pow_zero, Matrix.one_apply_eq, pow_zero]
    | succ r ih =>
      refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hli : l < i
        · rw [ih.1 i l hli, zero_mul]
        · have hjl : j < l := lt_of_lt_of_le hji (not_lt.mp hli)
          rw [hN l j hjl, mul_zero]
      · rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [ih.2 i, pow_succ]
        · intro l _ hli
          rcases lt_or_gt_of_ne hli with hlt | hgt
          · rw [ih.1 i l hlt, zero_mul]
          · rw [hN l i hgt, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
  have hMsub_tri : ∀ i j : Fin n, j < i → (M - 1) i j = 0 := fun i j hji => by
    change LinearMap.toMatrix b b f.toLinearMap i j - (1 : Matrix (Fin n) (Fin n) k) i j = 0
    rw [htri i j hji, Matrix.one_apply_ne (ne_of_gt hji), sub_zero]
  constructor
  · rintro ⟨r, hr⟩ i
    have hmat : (M - 1) ^ r = 0 := by
      have h1 : LinearMap.toMatrixAlgEquiv b ((f.toLinearMap - 1) ^ r) = 0 := by rw [hr, map_zero]
      rwa [map_pow, map_sub, map_one] at h1
    have hdiag := (hpow_tri (M - 1) hMsub_tri r).2 i
    rw [hmat, Matrix.zero_apply, Matrix.sub_apply, Matrix.one_apply_eq] at hdiag
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiag.symm)
  · intro hdiag
    -- Show strictly upper triangular `N = M - 1` satisfies `N ^ n = 0`!
    let N := M - 1
    have hN_le : ∀ i j : Fin n, j ≤ i → N i j = 0 := fun i j hji => by
      rcases lt_or_eq_of_le hji with hlt | rfl
      · exact hMsub_tri i j hlt
      · change LinearMap.toMatrix b b f.toLinearMap j j - (1 : Matrix (Fin n) (Fin n) k) j j = 0
        rw [hdiag j, Matrix.one_apply_eq, sub_self]
    have hN_pow : ∀ (r : ℕ) (i j : Fin n), (j : ℕ) < (i : ℕ) + r → (N ^ r) i j = 0 := by
      intro r
      induction r with
      | zero =>
        intro i j hji
        rw [pow_zero, Matrix.one_apply_ne]
        intro h; subst h; omega
      | succ r ih =>
        intro i j hji
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hlj : l ≤ j
        · by_cases hli : (l : ℕ) < (i : ℕ) + r
          · rw [ih i l hli, zero_mul]
          · have hjl : j ≤ l := by
              change (j : ℕ) ≤ (l : ℕ); omega
            rw [hN_le l j hjl, mul_zero]
        · rw [hN_le l j (le_of_not_ge hlj), mul_zero]
    have hNn : N ^ n = 0 := by
      ext i j
      rw [Matrix.zero_apply]
      exact hN_pow n i j (by omega)
    refine ⟨n, ?_⟩
    apply (LinearMap.toMatrixAlgEquiv b).injective
    rw [map_pow, map_sub, map_one, map_zero]
    exact hNn

omit [IsAlgClosed k] in
private lemma comodule_toAutHom_apply_basis {A V : Type u} [CommRing A] [HopfAlgebra k A]
    [AddCommGroup V] [Module k V] {n : ℕ}
    (ρ : Comodule k A V) (b : Module.Basis (Fin n) k V)
    (g : WithConv (A →ₐ[k] k)) (j : Fin n) :
    ρ.toAutHom g (b j) = ∑ i : Fin n, g.ofConv (ρ.matrixCoeff b i j) • b i := by
  change (TensorProduct.rid k V) (g.ofConv.toLinearMap.lTensor V (ρ.coact (b j))) = _
  rw [ρ.coact_basis b j, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [TensorProduct.rid_tmul]

/-- The radical Hopf ideal cutting out the unipotent elements of a connected solvable group `G = Spec A`. -/
noncomputable def unipotentPartIdeal (k A : Type u) [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] : Ideal A where
  carrier := { a : A | ∀ g : WithConv (A →ₐ[k] k), IsUnipotentPoint g → g.ofConv a = 0 }
  add_mem' {a b} ha hb g hg := by rw [map_add, ha g hg, hb g hg, add_zero]
  zero_mem' g _ := map_zero _
  smul_mem' c {a} ha g hg := by rw [smul_eq_mul, map_mul, ha g hg, mul_zero]

/-- For a connected solvable linear algebraic group `B = Spec A` over `k = k̄`, the set of
unipotent `k`-points `B_u(k)` is a Zariski-closed normal subgroup containing `[B(k), B(k)]`,
cut out by the radical Hopf ideal `unipotentPartIdeal k A`. -/
theorem unipotentPartIdeal_properties_of_solvable {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k))) :
    (unipotentPartIdeal k A).IsHopfIdeal k ∧
    _root_.IsReduced (A ⧸ unipotentPartIdeal k A) ∧
    (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (unipotentPartIdeal k A) g ↔ IsUnipotentPoint g) ∧
    (∀ g h : WithConv (A →ₐ[k] k), IsUnipotentPoint g → IsUnipotentPoint h → IsUnipotentPoint (g * h)) ∧
    (∀ g : WithConv (A →ₐ[k] k), IsUnipotentPoint g → IsUnipotentPoint g⁻¹) ∧
    (∀ g h : WithConv (A →ₐ[k] k), IsUnipotentPoint h → IsUnipotentPoint (g * h * g⁻¹)) ∧
    (∀ g₁ g₂ : WithConv (A →ₐ[k] k), IsUnipotentPoint ⁅g₁, g₂⁆) := by
  classical
  obtain ⟨S, hS⟩ := (inferInstance : Algebra.FiniteType k A).out
  obtain ⟨W, hWfin, hSW⟩ := (regularComodule k A).exists_fg_subcomodule_containing S
  have hW_fd : FiniteDimensional k W.toSubmodule := hWfin
  obtain ⟨b, hb⟩ := lie_kolchin_upperTriangular_basis hsolv W.toComodule
  let n := Module.finrank k W.toSubmodule
  let c : Fin n → Fin n → A := fun i j => W.toComodule.matrixCoeff b i j
  have hc_eval : ∀ (g : WithConv (A →ₐ[k] k)) (i j : Fin n),
      g.ofConv (c i j) = LinearMap.toMatrix b b (W.toComodule.toAutHom g).toLinearMap i j := by
    intro g i j
    change g.ofConv (W.toComodule.matrixCoeff b i j) = _
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, comodule_toAutHom_apply_basis W.toComodule b g j]
    rw [map_sum, _root_.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro l _ hli; rw [map_smul, FunLike.coe_smul, Pi.smul_apply, b.repr_self,
        Finsupp.single_eq_of_ne hli.symm, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Key characterization: `IsUnipotentPoint g ↔ ∀ i, g(c i i) = 1`!
  have hunip_iff : ∀ g : WithConv (A →ₐ[k] k), IsUnipotentPoint g ↔ ∀ i : Fin n, g.ofConv (c i i) = 1 := by
    intro g
    constructor
    · intro hg i
      rw [hc_eval g i i]
      have hgu : IsUnipotentElem (W.toComodule.toAutHom g) := by
        rw [hg]; exact (jordan_comodule W.toComodule g).2.1
      exact (isUnipotentElem_iff_diag_eq_one_of_upperTriangular b (W.toComodule.toAutHom g) (hb g)).mp hgu i
    · intro hdiag
      have hgu : IsUnipotentElem (W.toComodule.toAutHom g) :=
        (isUnipotentElem_iff_diag_eq_one_of_upperTriangular b (W.toComodule.toAutHom g) (hb g)).mpr
          (fun i => by rw [← hc_eval g i i]; exact hdiag i)
      have hfaith : Function.Injective W.toComodule.toAutHom := by
        intro g₁ g₂ h12
        have h1 : W.toComodule.toAutHom (g₁⁻¹ * g₂) = 1 := by
          rw [map_mul, map_inv, h12, inv_mul_cancel]
        exact eq_of_inv_mul_eq_one (eq_one_of_toAutHom_eq_one_on_generating hS W hSW h1)
      exact (isUnipotentPoint_iff_of_faithful W.toComodule hfaith g).mpr hgu
  -- Diagonal entries multiply as characters: `g ↦ (i ↦ g(c i i))` is a group hom to `Fin n → kˣ`!
  have hdiag_mul : ∀ (g₁ g₂ : WithConv (A →ₐ[k] k)) (i : Fin n),
      (g₁ * g₂).ofConv (c i i) = g₁.ofConv (c i i) * g₂.ofConv (c i i) := by
    intro g₁ g₂ i
    rw [hc_eval (g₁ * g₂) i i, map_mul]
    change (LinearMap.toMatrix b b ((W.toComodule.toAutHom g₁).toLinearMap.comp
      (W.toComodule.toAutHom g₂).toLinearMap)) i i = _
    rw [LinearMap.toMatrix_comp b b b, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hc_eval g₁ i i, hc_eval g₂ i i]
    · intro l _ hli
      rcases lt_or_gt_of_ne hli with hlt | hgt
      · rw [hb g₁ i l hlt, zero_mul]
      · rw [hb g₂ l i hgt, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdiag_one : ∀ i : Fin n, (1 : WithConv (A →ₐ[k] k)).ofConv (c i i) = 1 := by
    intro i; rw [hc_eval 1 i i, map_one]; simp
  have hdiag_inv : ∀ (g : WithConv (A →ₐ[k] k)) (i : Fin n),
      g⁻¹.ofConv (c i i) = (g.ofConv (c i i))⁻¹ := by
    intro g i
    have h1 := hdiag_mul g⁻¹ g i
    rw [inv_mul_cancel, hdiag_one i] at h1
    have hne : g.ofConv (c i i) ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; exact one_ne_zero h1
    exact eq_inv_of_mul_eq_one_left h1.symm
  have hmul : ∀ g h : WithConv (A →ₐ[k] k), IsUnipotentPoint g → IsUnipotentPoint h → IsUnipotentPoint (g * h) := by
    intro g h hg hh
    rw [hunip_iff] at hg hh ⊢
    intro i; rw [hdiag_mul, hg i, hh i, mul_one]
  have hinv : ∀ g : WithConv (A →ₐ[k] k), IsUnipotentPoint g → IsUnipotentPoint g⁻¹ := by
    intro g hg
    rw [hunip_iff] at hg ⊢
    intro i; rw [hdiag_inv, hg i, inv_one]
  have hconj : ∀ g h : WithConv (A →ₐ[k] k), IsUnipotentPoint h → IsUnipotentPoint (g * h * g⁻¹) := by
    intro g h hh
    rw [hunip_iff] at hh ⊢
    intro i
    rw [hdiag_mul, hdiag_mul, hdiag_inv, hh i, mul_one]
    have hne : g.ofConv (c i i) ≠ 0 := by
      intro h0
      have h1 := hdiag_mul g⁻¹ g i
      rw [inv_mul_cancel, hdiag_one i, h0, mul_zero] at h1
      exact one_ne_zero h1
    exact mul_inv_cancel₀ hne
  have hcomm : ∀ g₁ g₂ : WithConv (A →ₐ[k] k), IsUnipotentPoint ⁅g₁, g₂⁆ := by
    intro g₁ g₂
    rw [hunip_iff]; intro i
    rw [commutatorElement_def, hdiag_mul, hdiag_mul, hdiag_mul, hdiag_inv, hdiag_inv]
    have hne : ∀ g : WithConv (A →ₐ[k] k), g.ofConv (c i i) ≠ 0 := fun g h0 => by
      have h1 := hdiag_mul g⁻¹ g i
      rw [inv_mul_cancel, hdiag_one i, h0, mul_zero] at h1
      exact one_ne_zero h1
    have h1 := hne g₁; have h2 := hne g₂
    field_simp
  let U_sub : Subgroup (WithConv (A →ₐ[k] k)) :=
    { carrier := { g | IsUnipotentPoint g }
      one_mem' := (hunip_iff 1).mpr hdiag_one
      mul_mem' := fun {g h} hg hh => hmul g h hg hh
      inv_mem' := fun {g} hg => hinv g hg }
  have hhopf : (unipotentPartIdeal k A).IsHopfIdeal k :=
    isHopfIdeal_vanishingIdeal k A U_sub
  have hred : _root_.IsReduced (A ⧸ unipotentPartIdeal k A) := by
    rw [isReduced_iff]
    intro x ⟨r, hr⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro g hg
    have hgr : (g.ofConv a) ^ r = 0 := by rw [← map_pow]; exact hr g hg
    exact eq_zero_of_pow_eq_zero hgr
  have hkills : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (unipotentPartIdeal k A) g ↔ IsUnipotentPoint g := by
    intro g
    constructor
    · intro hkill
      rw [hunip_iff]; intro i
      have hmem : c i i - 1 ∈ unipotentPartIdeal k A := fun u hu => by
        rw [map_sub, map_one, (hunip_iff u).mp hu i, sub_self]
      have h0 := hkill _ hmem
      rw [map_sub, map_one] at h0
      exact sub_eq_zero.mp h0
    · intro hg a ha; exact ha g hg
  exact ⟨hhopf, hred, hkills, hmul, hinv, hconj, hcomm⟩

/-- `Spec (A ⧸ unipotentPartIdeal k A)` is a unipotent group scheme. -/
theorem isUnipotent_unipotentPartIdeal_of_solvable {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    [(unipotentPartIdeal k A).IsHopfIdeal k] :
    IsUnipotent k ((Spec ↧(A ⧸ unipotentPartIdeal k A)).asOver (Spec ↧k)) := by
  have ⟨_, hred, hkills, _, _, _, _⟩ := unipotentPartIdeal_properties_of_solvable (k := k) (A := A) hsolv
  have _ : Algebra.FiniteType k (A ⧸ unipotentPartIdeal k A) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  rw [isUnipotent_iff_forall_isUnipotentPoint]
  intro x
  let mkU : A →ₐc[k] (A ⧸ unipotentPartIdeal k A) := Bialgebra.Quotient.mkBialgHom (unipotentPartIdeal k A)
  let gx : WithConv (A →ₐ[k] k) := WithConv.toConv (x.ofConv.comp mkU.toAlgHom)
  have hgx_u : IsUnipotentPoint gx := (hkills gx).mp fun a ha => by
    change x.ofConv (Ideal.Quotient.mk (unipotentPartIdeal k A) a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hmap := (jordan_map_bialgHom mkU x).2
  have heq : WithConv.toConv (x.ofConv.comp mkU.toAlgHom) =
      WithConv.toConv ((jordanUnipotent x).ofConv.comp mkU.toAlgHom) := by
    calc WithConv.toConv (x.ofConv.comp mkU.toAlgHom) = gx := rfl
      _ = jordanUnipotent gx := hgx_u
      _ = WithConv.toConv ((jordanUnipotent x).ofConv.comp mkU.toAlgHom) := hmap
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact AlgHom.congr_fun (congrArg WithConv.ofConv heq) a

/-- **Connectedness of `B_u` and split torus quotient `B / B_u`** for a connected solvable
linear algebraic group `B = Spec A` over `k = k̄`:
1. `unipotentIdeal k A` is prime (`IsDomain (A ⧸ unipotentIdeal k A)`), so `B_u` is connected.
2. There exists a split torus quotient `Q_ring` (`incl : Q_ring →ₐc[k] A`) with `IsDomain Q_ring`,
   `IsSplitTorus k (Spec Q_ring)`, injective `incl`, surjective `π : B(k) ↠ Q(k)` with kernel
   `B_u(k)`, every `k`-point of `Q_ring` semisimple, and
   `algDim (A ⧸ unipotentIdeal k A) + algDim Q_ring = algDim A`. -/
theorem isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable {A : Type u} [CommRing A]
    [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k))) :
    IsDomain (A ⧸ unipotentPartIdeal k A) ∧
    ∃ (Q : Type u) (_ : CommRing Q) (_ : IsDomain Q) (_ : HopfAlgebra k Q)
      (_ : Algebra.FiniteType k Q) (incl : Q →ₐc[k] A),
      Function.Injective incl ∧
      IsSplitTorus k ((Spec ↧Q).asOver (Spec ↧k)) ∧
      (∀ y : WithConv (Q →ₐ[k] k), IsSemisimplePoint y) ∧
      (∀ y : WithConv (Q →ₐ[k] k), ∃ g : WithConv (A →ₐ[k] k),
        WithConv.toConv (g.ofConv.comp incl.toAlgHom) = y) ∧
      (∀ g : WithConv (A →ₐ[k] k),
        WithConv.toConv (g.ofConv.comp incl.toAlgHom) = 1 ↔ IsUnipotentPoint g) ∧
      algDim (A ⧸ unipotentPartIdeal k A) + algDim Q = algDim A := by
  classical
  have ⟨hIu_hopf, hIu_red, hIu_kills, hIu_mul, hIu_inv, hIu_conj, hIu_comm⟩ :=
    unipotentPartIdeal_properties_of_solvable (k := k) (A := A) hsolv
  let Iu := unipotentPartIdeal k A
  have _ : Algebra.FiniteType k (A ⧸ Iu) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iu) Ideal.Quotient.mk_surjective
  -- Take the identity component `U₀ = (B_u)°`, cut out by `J₀ = comap mk (identityComponentIdeal (A ⧸ Iu))`.
  let p₀ : Ideal (A ⧸ Iu) := identityComponentIdeal k (A ⧸ Iu)
  have _ : p₀.IsHopfIdeal k := isHopfIdeal_identityComponentIdeal k (A ⧸ Iu)
  have hp₀_prime : p₀.IsPrime := (identityComponentIdeal_mem_minimalPrimes k (A ⧸ Iu)).1.1
  let J₀ : Ideal A := p₀.comap (Ideal.Quotient.mk Iu)
  let eJ₀_alg : (A ⧸ J₀) ≃ₐ[k] ((A ⧸ Iu) ⧸ p₀) :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ J₀ ((Ideal.Quotient.mkₐ k p₀).comp (Ideal.Quotient.mkₐ k Iu))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
      intro x y h
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      change Ideal.Quotient.mk Iu (a - b) ∈ p₀
      rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk J₀ a, rfl⟩⟩
  have hJ₀_hopf : J₀.IsHopfIdeal k := by
    refine
      { counit_eq_zero := fun a ha => ?_
        map_mkQ_comul_eq_zero := fun a ha => ?_
        antipode_mem := fun a ha => ?_ }
    · have h1 := Submodule.IsCoideal.counit_eq_zero (I := p₀.restrictScalars k) ha
      rwa [Bialgebra.Quotient.counit_mk] at h1
    · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := p₀.restrictScalars k) ha
      change TensorProduct.map (Ideal.Quotient.mkₐ k p₀).toLinearMap (Ideal.Quotient.mkₐ k p₀).toLinearMap
        (Coalgebra.comul (R := k) (Ideal.Quotient.mk Iu a)) = 0 at h1
      rw [Bialgebra.Quotient.comul_mk] at h1
      change TensorProduct.map (Ideal.Quotient.mkₐ k J₀).toLinearMap (Ideal.Quotient.mkₐ k J₀).toLinearMap
        (Coalgebra.comul (R := k) a) = 0
      apply (TensorProduct.congr eJ₀_alg.toLinearEquiv eJ₀_alg.toLinearEquiv).injective
      rw [map_zero]
      change (TensorProduct.map eJ₀_alg.toLinearMap eJ₀_alg.toLinearMap ∘ₗ
        TensorProduct.map (Ideal.Quotient.mkₐ k J₀).toLinearMap (Ideal.Quotient.mkₐ k J₀).toLinearMap)
        (Coalgebra.comul (R := k) a) = 0
      have hcomp2 : TensorProduct.map eJ₀_alg.toLinearMap eJ₀_alg.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k J₀).toLinearMap (Ideal.Quotient.mkₐ k J₀).toLinearMap =
          TensorProduct.map (Ideal.Quotient.mkₐ k p₀).toLinearMap (Ideal.Quotient.mkₐ k p₀).toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k Iu).toLinearMap (Ideal.Quotient.mkₐ k Iu).toLinearMap := by
        apply TensorProduct.ext'; intro x y; rfl
      rw [hcomp2, LinearMap.comp_apply]; exact h1
    · change Ideal.Quotient.mk Iu (HopfAlgebra.antipode k a) ∈ p₀
      rw [← HopfAlgebra.Quotient.antipode_mk]
      exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
  have hJ₀_dom : IsDomain (A ⧸ J₀) := by
    have _ : IsDomain ((A ⧸ Iu) ⧸ p₀) := (Ideal.Quotient.isDomain_iff_prime p₀).mpr hp₀_prime
    exact Function.Injective.isDomain eJ₀_alg.toRingEquiv.toRingHom eJ₀_alg.injective
  have hIu_le_J₀ : Iu ≤ J₀ := fun a ha => by
    change Ideal.Quotient.mk Iu a ∈ p₀
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact p₀.zero_mem
  -- `J₀` is normal in `B(k)` (since conjugation preserves `Iu` and fixes `p₀`).
  have hJ₀_norm : ∀ g h : WithConv (A →ₐ[k] k), KillsIdeal k A J₀ h → KillsIdeal k A J₀ (g * h * g⁻¹) := by
    intro g h hh
    have hconj_Iu : ∀ a ∈ Iu, conjAlgEquiv g a ∈ Iu := fun a ha u hu => by
      have h1 := AlgHom.congr_fun (comp_conjAlgEquiv u g) a
      change u.ofConv (conjAlgEquiv g a) = (g * u * g⁻¹).ofConv a at h1
      rw [h1]; exact ha _ (hIu_conj g u hu)
    let eConjU : (A ⧸ Iu) ≃ₐ[k] (A ⧸ Iu) :=
      AlgEquiv.ofBijective
        (Ideal.Quotient.liftₐ Iu ((Ideal.Quotient.mkₐ k Iu).comp (conjAlgEquiv g).toAlgHom)
          (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hconj_Iu a ha))) ⟨by
        intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply Ideal.Quotient.eq.mpr
        have hsub : conjAlgEquiv g (a - b) ∈ Iu := by
          rw [map_sub]; exact Ideal.Quotient.eq.mp hxy
        intro u hu
        have h1 := AlgHom.congr_fun (comp_conjAlgEquiv (g⁻¹ * u * g) g) (a - b)
        change (g⁻¹ * u * g).ofConv (conjAlgEquiv g (a - b)) = (g * (g⁻¹ * u * g) * g⁻¹).ofConv (a - b) at h1
        have h2 : g * (g⁻¹ * u * g) * g⁻¹ = u := by group
        rw [h2] at h1
        rw [← h1]
        have hgu : IsUnipotentPoint (g⁻¹ * u * g) := by
          simpa [inv_inv] using hIu_conj g⁻¹ u hu
        exact hsub _ hgu, by
        intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        refine ⟨Ideal.Quotient.mk Iu ((conjAlgEquiv g).symm a), ?_⟩
        change Ideal.Quotient.mk Iu (conjAlgEquiv g ((conjAlgEquiv g).symm a)) = _
        rw [(conjAlgEquiv g).apply_symm_apply]⟩
    have hp₀_fix : p₀.comap eConjU.toRingHom = p₀ := by
      apply eq_identityComponentIdeal_of_mem_minimalPrimes
      · exact (comap_mem_minimalPrimes_iff eConjU.toRingEquiv p₀).mpr
          (identityComponentIdeal_mem_minimalPrimes k (A ⧸ Iu))
      · intro x hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        have h1 : eConjU (Ideal.Quotient.mk Iu a) ∈ RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ Iu)).toRingHom :=
          identityComponentIdeal_le_ker_counit k (A ⧸ Iu) hx
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk Iu (conjAlgEquiv g a)) = 0 at h1
        rw [Bialgebra.Quotient.counit_mk] at h1
        have h2 := AlgHom.congr_fun (counit_comp_conjAlgEquiv (k := k) (A := A) g) a
        change Coalgebra.counit (R := k) (conjAlgEquiv g a) = Coalgebra.counit (R := k) a at h2
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk Iu a) = 0
        rw [Bialgebra.Quotient.counit_mk, ← h2]; exact h1
    intro a ha
    have h1 := AlgHom.congr_fun (comp_conjAlgEquiv h g) a
    change h.ofConv (conjAlgEquiv g a) = (g * h * g⁻¹).ofConv a at h1
    rw [← h1]
    apply hh (conjAlgEquiv g a)
    change Ideal.Quotient.mk Iu (conjAlgEquiv g a) ∈ p₀
    have hmem : Ideal.Quotient.mk Iu a ∈ p₀.comap eConjU.toRingHom := hp₀_fix.symm ▸ ha
    exact hmem
  -- Every commutator `⁅g₁, g₂⁆` kills `J₀` (since `[B, B]` is connected and lies in `B_u`)!
  have hcomm_kills_J₀ : ∀ g₁ g₂ : WithConv (A →ₐ[k] k), KillsIdeal k A J₀ ⁅g₁, g₂⁆ := by
    let Γ : Subgroup (WithConv (A →ₐ[k] k)) := ⁅(⊤ : Subgroup (WithConv (A →ₐ[k] k))), ⊤⁆
    let U_sub : Subgroup (WithConv (A →ₐ[k] k)) :=
      { carrier := { g | IsUnipotentPoint g }
        one_mem' := isUnipotentPoint_one
        mul_mem' := fun {g h} hg hh => hIu_mul g h hg hh
        inv_mem' := fun {g} hg => hIu_inv g hg }
    have ⟨hΓ_dom, _⟩ := derivedSubgroup_connected_closed (k := k) (A := A)
    let IΓ := vanishingIdeal k A Γ
    have hIu_le_IΓ : Iu ≤ IΓ := fun a ha h hh => by
      have hhu : h ∈ U_sub := (Subgroup.commutator_le (H₃ := U_sub)).mpr (fun g₁ _ g₂ _ => hIu_comm g₁ g₂) hh
      exact ha h hhu
    let qΓ : Ideal (A ⧸ Iu) := Ideal.map (Ideal.Quotient.mk Iu) IΓ
    have hqΓ_prime : qΓ.IsPrime := by
      have hker : RingHom.ker (Ideal.Quotient.mk Iu) ≤ IΓ := by
        rw [Ideal.mk_ker]; exact hIu_le_IΓ
      have hdomΓ : IsDomain (A ⧸ IΓ) := hΓ_dom
      have hIΓ_prime : IΓ.IsPrime := (Ideal.Quotient.isDomain_iff_prime IΓ).mp hdomΓ
      exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
    have hqΓ_le_ker : qΓ ≤ RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ Iu)).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change Coalgebra.counit (R := k) (Ideal.Quotient.mk Iu a) = 0
      rw [Bialgebra.Quotient.counit_mk]
      exact ha 1 Γ.one_mem
    obtain ⟨p₁, hp₁_min, hp₁_le⟩ := Ideal.exists_minimalPrimes_le (J := qΓ) bot_le
    have hp₁_eq : p₁ = p₀ := eq_identityComponentIdeal_of_mem_minimalPrimes k (A ⧸ Iu) hp₁_min (hp₁_le.trans hqΓ_le_ker)
    have hJ₀_le_IΓ : J₀ ≤ IΓ := fun a ha => by
      have hmem : Ideal.Quotient.mk Iu a ∈ qΓ := hp₁_le (hp₁_eq ▸ ha)
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
      obtain ⟨b, hb, hba⟩ := hmem
      have hsub : b - a ∈ Iu := Ideal.Quotient.eq.mp hba
      have hba' : a = b - (b - a) := by ring
      rw [hba']
      exact IΓ.sub_mem hb (hIu_le_IΓ hsub)
    intro g₁ g₂ a ha
    exact hJ₀_le_IΓ ha ⁅g₁, g₂⁆ (Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂))
  -- Form the affine quotient `Q = B / U₀`!
  obtain ⟨Q, _, _, _, _, incl, hincl_inj, hπ_surj, hπ_ker, hdim_Q⟩ :=
    exists_affine_quotient_of_normal (k := k) (A := A) J₀ hJ₀_norm
  have hQ_dom : IsDomain Q := Function.Injective.isDomain incl.toAlgHom.toRingHom hincl_inj
  -- `Q(k)` is commutative (since `[B, B] ≤ U₀ = ker π` and `π` is surjective)!
  have hQ_comm : ∀ y₁ y₂ : WithConv (Q →ₐ[k] k), y₁ * y₂ = y₂ * y₁ := by
    intro y₁ y₂
    obtain ⟨g₁, rfl⟩ := hπ_surj y₁
    obtain ⟨g₂, rfl⟩ := hπ_surj y₂
    have hcomm1 : WithConv.toConv (⁅g₁, g₂⁆.ofConv.comp incl.toAlgHom) = 1 :=
      (hπ_ker ⁅g₁, g₂⁆).mpr (hcomm_kills_J₀ g₁ g₂)
    let π_hom : WithConv (A →ₐ[k] k) →* WithConv (Q →ₐ[k] k) :=
      { toFun := fun g => WithConv.toConv (g.ofConv.comp incl.toAlgHom)
        map_one' := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
          exact LinearMap.congr_fun incl.counit_comp q
        map_mul' := fun a b => by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
          change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map a.ofConv b.ofConv)
            (Coalgebra.comul (R := k) (incl q))) =
            (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (a.ofConv.comp incl.toAlgHom)
              (b.ofConv.comp incl.toAlgHom)) (Coalgebra.comul (R := k) q))
          have h1 := LinearMap.congr_fun incl.map_comp_comul q
          simp only [LinearMap.comp_apply] at h1
          change (TensorProduct.map incl.toLinearMap incl.toLinearMap) (Coalgebra.comul (R := k) q) =
            Coalgebra.comul (R := k) (incl q) at h1
          rw [← h1]
          have h2 : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
              (TensorProduct.map a.ofConv.toLinearMap b.ofConv.toLinearMap ∘ₗ
                TensorProduct.map incl.toLinearMap incl.toLinearMap) =
              (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                TensorProduct.map (a.ofConv.comp incl.toAlgHom).toLinearMap
                  (b.ofConv.comp incl.toAlgHom).toLinearMap := by
            apply TensorProduct.ext'; intro x₁ x₂; rfl
          exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) q) }
    have h1 : π_hom g₁ * π_hom g₂ * (π_hom g₁)⁻¹ * (π_hom g₂)⁻¹ = 1 := by
      have := hcomm1
      change π_hom ⁅g₁, g₂⁆ = 1 at this
      rwa [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv] at this
    calc π_hom g₁ * π_hom g₂ = (π_hom g₁ * π_hom g₂ * (π_hom g₁)⁻¹ * (π_hom g₂)⁻¹) * (π_hom g₂ * π_hom g₁) := by group
      _ = 1 * (π_hom g₂ * π_hom g₁) := by rw [h1]
      _ = π_hom g₂ * π_hom g₁ := one_mul _
  -- Decompose connected commutative `Q ≃ Q_s × Q_u` and prove `Q_u = 1`!
  obtain ⟨πs, πu, hπs, hπu, _, _, _, _, ⟨eProd⟩⟩ :=
    comm_semisimple_unipotent_decomp (k := k) (A := Q) hQ_comm
  let Is := RingHom.ker πs.toAlgHom.toRingHom
  let IuQ := RingHom.ker πu.toAlgHom.toRingHom
  have _ : Is.IsHopfIdeal k := isHopfIdeal_ker_bialgHom πs
  have _ : IuQ.IsHopfIdeal k := isHopfIdeal_ker_bialgHom πu
  have _ : Algebra.FiniteType k (Q ⧸ IuQ) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k IuQ) Ideal.Quotient.mk_surjective
  have hdom_prod : IsDomain (TensorProduct k (Q ⧸ Is) (Q ⧸ IuQ)) :=
    Function.Injective.isDomain eProd.symm.toAlgEquiv.toRingEquiv.toRingHom eProd.symm.injective
  have hdom_IuQ : IsDomain (Q ⧸ IuQ) := by
    let ι₂ : (Q ⧸ IuQ) →+* (TensorProduct k (Q ⧸ Is) (Q ⧸ IuQ)) :=
      Algebra.TensorProduct.includeRight.toRingHom
    have hι₂_inj : Function.Injective ι₂ := by
      intro x y hxy
      let ev : (TensorProduct k (Q ⧸ Is) (Q ⧸ IuQ)) →ₐ[k] (Q ⧸ IuQ) :=
        Algebra.TensorProduct.lift ((Algebra.ofId k (Q ⧸ IuQ)).comp (Bialgebra.counitAlgHom k (Q ⧸ Is)))
          (AlgHom.id k (Q ⧸ IuQ)) (fun _ _ => Commute.all _ _)
      have h1 := congrArg ev hxy
      simpa [ι₂, ev, Bialgebra.counit_one] using h1
    exact Function.Injective.isDomain ι₂ hι₂_inj
  -- Every `k`-point of `Q ⧸ IuQ` is unipotent in `Q(k)`, hence lifts to `U(k)`, hence lies in the
  -- finite quotient `U(k) / U₀(k)`!
  have hfin_Qu : Finite ((Q ⧸ IuQ) →ₐ[k] k) := by
    have hfin_idx : Finite (Points ((Spec ↧(A ⧸ Iu)).asOver (Spec ↧k)) (baseSpec k) ⧸
        (identityComponent k (A ⧸ Iu)).pointsSubgroup (baseSpec k)) :=
      finite_quotient_identityComponent (k := k) (A := A ⧸ Iu)
    -- Build a surjection from the finite quotient `(A ⧸ Iu)(k) / (A ⧸ Iu)°(k)` onto the image of `U(k)` in `Q(k)`,
    -- and an injection from `(Q ⧸ IuQ →ₐ[k] k)` into that image!
    let mkIu : A →ₐc[k] (A ⧸ Iu) := Bialgebra.Quotient.mkBialgHom Iu
    let toQ : Points ((Spec ↧(A ⧸ Iu)).asOver (Spec ↧k)) (baseSpec k) → WithConv (Q →ₐ[k] k) :=
      fun pt => WithConv.toConv (((affinePointsEquiv.symm pt).ofConv.comp mkIu.toAlgHom).comp incl.toAlgHom)
    have htoQ_well : ∀ p₁ p₂ : Points ((Spec ↧(A ⧸ Iu)).asOver (Spec ↧k)) (baseSpec k),
        (QuotientGroup.mk p₁ : Points ((Spec ↧(A ⧸ Iu)).asOver (Spec ↧k)) (baseSpec k) ⧸
          (identityComponent k (A ⧸ Iu)).pointsSubgroup (baseSpec k)) = QuotientGroup.mk p₂ →
        toQ p₁ = toQ p₂ := by
      intro p₁ p₂ heq
      rw [QuotientGroup.eq] at heq
      let u₁ := affinePointsEquiv.symm p₁
      let u₂ := affinePointsEquiv.symm p₂
      have hkill_p₀ : KillsIdeal k (A ⧸ Iu) p₀ (u₁⁻¹ * u₂) := by
        have hmem := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff p₀ _).mp heq
        intro x hx
        have h1 := hmem x hx
        change (affinePointsEquiv.symm (p₁⁻¹ * p₂)).ofConv x = 0 at h1
        have hsymm : affinePointsEquiv.symm (p₁⁻¹ * p₂) = u₁⁻¹ * u₂ := by
          rw [map_mul, map_inv]
        rwa [hsymm] at h1
      let g₁ : WithConv (A →ₐ[k] k) := WithConv.toConv (u₁.ofConv.comp mkIu.toAlgHom)
      let g₂ : WithConv (A →ₐ[k] k) := WithConv.toConv (u₂.ofConv.comp mkIu.toAlgHom)
      have hkill_J₀ : KillsIdeal k A J₀ (g₁⁻¹ * g₂) := by
        intro a ha
        -- Push `u₁⁻¹ * u₂` along `mkIu` gives `g₁⁻¹ * g₂`!
        let pull : WithConv ((A ⧸ Iu) →ₐ[k] k) →* WithConv (A →ₐ[k] k) :=
          { toFun := fun u => WithConv.toConv (u.ofConv.comp mkIu.toAlgHom)
            map_one' := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
              exact LinearMap.congr_fun mkIu.counit_comp x
            map_mul' := fun x y => by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro x'
              have h1 := LinearMap.congr_fun mkIu.map_comp_comul x'
              simp only [LinearMap.comp_apply] at h1
              change (TensorProduct.map mkIu.toLinearMap mkIu.toLinearMap) (Coalgebra.comul (R := k) x') =
                Coalgebra.comul (R := k) (mkIu x') at h1
              change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x.ofConv y.ofConv)
                (Coalgebra.comul (R := k) (mkIu x'))) = _
              rw [← h1]
              have h2 : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                  (TensorProduct.map x.ofConv.toLinearMap y.ofConv.toLinearMap ∘ₗ
                    TensorProduct.map mkIu.toLinearMap mkIu.toLinearMap) =
                  (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                    TensorProduct.map (x.ofConv.comp mkIu.toAlgHom).toLinearMap
                      (y.ofConv.comp mkIu.toAlgHom).toLinearMap := by
                apply TensorProduct.ext'; intro a₁ a₂; rfl
              exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) x') }
        have heq_g : g₁⁻¹ * g₂ = pull (u₁⁻¹ * u₂) := by rw [map_mul, map_inv]; rfl
        rw [heq_g]
        exact hkill_p₀ (Ideal.Quotient.mk Iu a) ha
      have h1 : WithConv.toConv ((g₁⁻¹ * g₂).ofConv.comp incl.toAlgHom) = 1 :=
        (hπ_ker (g₁⁻¹ * g₂)).mpr hkill_J₀
      let π_hom : WithConv (A →ₐ[k] k) →* WithConv (Q →ₐ[k] k) :=
        { toFun := fun g => WithConv.toConv (g.ofConv.comp incl.toAlgHom)
          map_one' := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
            exact LinearMap.congr_fun incl.counit_comp q
          map_mul' := fun x y => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
            have h2 := LinearMap.congr_fun incl.map_comp_comul q
            simp only [LinearMap.comp_apply] at h2
            change (TensorProduct.map incl.toLinearMap incl.toLinearMap) (Coalgebra.comul (R := k) q) =
              Coalgebra.comul (R := k) (incl q) at h2
            change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x.ofConv y.ofConv)
              (Coalgebra.comul (R := k) (incl q))) = _
            rw [← h2]
            have h3 : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                (TensorProduct.map x.ofConv.toLinearMap y.ofConv.toLinearMap ∘ₗ
                  TensorProduct.map incl.toLinearMap incl.toLinearMap) =
                (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                  TensorProduct.map (x.ofConv.comp incl.toAlgHom).toLinearMap
                    (y.ofConv.comp incl.toAlgHom).toLinearMap := by
              apply TensorProduct.ext'; intro a₁ a₂; rfl
            exact LinearMap.congr_fun h3 (Coalgebra.comul (R := k) q) }
      have h2 : (π_hom g₁)⁻¹ * π_hom g₂ = 1 := by
        rw [← map_inv, ← map_mul]; exact h1
      exact eq_of_inv_mul_eq_one h2
    -- Build an injective map `(Q ⧸ IuQ →ₐ[k] k) → (A ⧸ Iu)(k) / (A ⧸ Iu)°(k)`!
    let mkIuQ : Q →ₐc[k] (Q ⧸ IuQ) := Bialgebra.Quotient.mkBialgHom IuQ
    have hlift_pt : ∀ f : (Q ⧸ IuQ) →ₐ[k] k,
        ∃ q : Points ((Spec ↧(A ⧸ Iu)).asOver (Spec ↧k)) (baseSpec k) ⧸
            (identityComponent k (A ⧸ Iu)).pointsSubgroup (baseSpec k),
          Quotient.liftOn' q toQ (fun _ _ h => htoQ_well _ _ (Quotient.sound h)) =
            WithConv.toConv (f.comp mkIuQ.toAlgHom) := by
      intro f
      let y : WithConv (Q →ₐ[k] k) := WithConv.toConv (f.comp mkIuQ.toAlgHom)
      -- Show `IsUnipotentPoint y`!
      have hy_unip : IsUnipotentPoint y := by
        have h1 := hπu y
        -- For every `q : Q`, `y.ofConv (πu q) = y.ofConv q`? Wait: `πu` is a projection onto `Q ⧸ IuQ`!
        -- Wait: `hπu y` says `y ∘ πu = jordanUnipotent y`, and `y` factors through `Q ⧸ IuQ = Q ⧸ ker πu`!
        -- Better: check `jordanUnipotent y = y` by lifting `y` to `g ∈ B(k)`? No, wait:
        -- `πu` is idempotent on `Q`? Let's check: for any `q`, `πu (πu q) - πu q` vanishes on all `k`-points
        -- because `(y ∘ πu) ∘ πu = jordanUnipotent (jordanUnipotent y) = jordanUnipotent y = y ∘ πu`!
        have hπu_idem : ∀ q : Q, πu q - q ∈ IuQ := by
          intro q
          change πu (πu q - q) = 0
          rw [map_sub, sub_eq_zero]
          have hnil : IsNilpotent (πu (πu q) - πu q) :=
            isNilpotent_of_forall_algHom_eq_zero (k := k) fun z => by
              rw [map_sub, sub_eq_zero]
              have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hπu (WithConv.toConv z))) (πu q)
              have h2 := AlgHom.congr_fun (congrArg WithConv.ofConv
                (hπu (WithConv.toConv (z.comp πu.toAlgHom)))) q
              have hidem : jordanUnipotent (jordanUnipotent (WithConv.toConv z)) =
                  jordanUnipotent (WithConv.toConv z) :=
                (isUnipotentPoint_jordanUnipotent (WithConv.toConv z)).symm
              change z (πu (πu q)) = (jordanUnipotent (WithConv.toConv z)).ofConv (πu q) at h1
              change (WithConv.toConv (z.comp πu.toAlgHom)).ofConv (πu q) =
                (jordanUnipotent (WithConv.toConv (z.comp πu.toAlgHom))).ofConv q at h2
              rw [hπu (WithConv.toConv z), hidem] at h2
              have h3 := AlgHom.congr_fun (congrArg WithConv.ofConv (hπu (WithConv.toConv z))) q
              change z (πu q) = (jordanUnipotent (WithConv.toConv z)).ofConv q at h3
              rw [← h3] at h2
              exact h1.trans h2
          exact sub_eq_zero.mp hnil.eq_zero
        have hy_eq : WithConv.toConv (y.ofConv.comp πu.toAlgHom) = y := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
          have hmem := hπu_idem q
          have h0 : f (Ideal.Quotient.mk IuQ (πu q - q)) = 0 := by
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
          rw [map_sub, map_sub, sub_eq_zero] at h0
          exact h0
        exact (hy_eq.symm.trans (hπu y))
      obtain ⟨g, hg⟩ := hπ_surj y
      let gu := jordanUnipotent g
      have hgu_u : IsUnipotentPoint gu := isUnipotentPoint_jordanUnipotent g
      have hgu_maps : WithConv.toConv (gu.ofConv.comp incl.toAlgHom) = y := by
        rw [← (jordan_map_bialgHom incl g).2, hg]
        exact hy_unip.symm
      let uA : WithConv ((A ⧸ Iu) →ₐ[k] k) := WithConv.toConv
        (Ideal.Quotient.liftₐ Iu gu.ofConv ((hIu_kills gu).mpr hgu_u))
      refine ⟨QuotientGroup.mk (affinePointsEquiv uA), ?_⟩
      change toQ (affinePointsEquiv uA) = y
      dsimp only [toQ]
      rw [affinePointsEquiv.symm_apply_apply]
      rw [← hgu_maps]
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro q; rfl
    choose φ hφ using hlift_pt
    have hφ_inj : Function.Injective φ := by
      intro f₁ f₂ h12
      have h1 := (hφ f₁).symm.trans (congrArg (fun q => Quotient.liftOn' q toQ
        (fun _ _ h => htoQ_well _ _ (Quotient.sound h))) h12)
      rw [hφ f₂] at h1
      apply AlgHom.ext; intro x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact AlgHom.congr_fun (congrArg WithConv.ofConv h1) q
    exact Finite.of_injective φ hφ_inj
  -- Since `Q ⧸ IuQ` is a finite-type domain with finitely many `k`-points, every `k`-point is `1`!
  have hQ_ss : ∀ y : WithConv (Q →ₐ[k] k), IsSemisimplePoint y := by
    intro y
    let yu : WithConv ((Q ⧸ IuQ) →ₐ[k] k) := WithConv.toConv
      (Ideal.Quotient.liftₐ IuQ (y.ofConv.comp πu.toAlgHom) (fun q hq => by
        change y.ofConv (πu q) = 0; rw [show πu q = 0 from hq, map_zero]))
    have hyu1 : yu = 1 := eq_one_of_finite_algHom_of_isDomain hfin_Qu yu
    have hju1 : jordanUnipotent y = 1 := by
      rw [← hπu y]
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
      have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hyu1) (Ideal.Quotient.mk IuQ q)
      change y.ofConv (πu q) = Coalgebra.counit (R := k) (Ideal.Quotient.mk IuQ q) at h1
      rwa [Bialgebra.Quotient.counit_mk] at h1
    show y = jordanSemisimple y
    have hmul := jordan_mul y
    rwa [hju1, mul_one] at hmul
  -- Now every unipotent element `u ∈ B_u(k)` maps to a unipotent AND semisimple element of `Q(k)`,
  -- hence maps to `1`, hence kills `J₀`! So `Iu = J₀` and `IsDomain (A ⧸ Iu)`!!
  have hJ₀_eq_Iu : J₀ = Iu := by
    apply le_antisymm
    · intro a ha u hu
      have hπu_ss : IsSemisimplePoint (WithConv.toConv (u.ofConv.comp incl.toAlgHom)) := hQ_ss _
      have hπu_unip : IsUnipotentPoint (WithConv.toConv (u.ofConv.comp incl.toAlgHom)) := by
        show _ = jordanUnipotent _
        rw [(jordan_map_bialgHom incl u).2, ← hu]
      have hπu_one : WithConv.toConv (u.ofConv.comp incl.toAlgHom) = 1 := by
        have huniq := jordan_unique hπu_ss isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm
        rw [← hπu_unip] at huniq
        exact huniq.2.symm
      exact ((hπ_ker u).mp hπu_one) a ha
    · exact hIu_le_J₀
  have hIu_dom : IsDomain (A ⧸ Iu) := hJ₀_eq_Iu ▸ hJ₀_dom
  have hQ_torus : IsSplitTorus k ((Spec ↧Q).asOver (Spec ↧k)) :=
    isSplitTorus_of_comm_connected_semisimple hQ_comm hQ_ss
  refine ⟨hIu_dom, Q, inferInstance, hQ_dom, inferInstance, inferInstance, incl,
    hincl_inj, hQ_torus, hQ_ss, hπ_surj, ?_, ?_⟩
  · intro g; rw [hπ_ker g, hJ₀_eq_Iu, hIu_kills g]
  · have hredJ₀ : _root_.IsReduced (A ⧸ J₀) := hJ₀_eq_Iu ▸ hIu_red
    have hdim := hdim_Q
    rwa [hJ₀_eq_Iu] at hdim

/-- Connectedness of `B_u`: for any connected solvable group `B = Spec A`, `A ⧸ unipotentPartIdeal k A`
is an integral domain. -/
theorem isDomain_unipotentPartIdeal_of_solvable {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k))) :
    IsDomain (A ⧸ unipotentPartIdeal k A) :=
  (isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable hsolv).1

end SolvableUnipotentPart

/-! ### 2. Diagonalizable Closure of Commuting Semisimple Sets & Surjection `C_B(D)° ↠ B / Z₀` -/

section DiagCentralizerSurjection

open scoped commutatorElement

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Zariski closure of a commuting semisimple subset is reduced diagonalizable**:
for any commuting set `S ⊆ G(k)` of semisimple elements in a finite-type affine algebraic group
`G = Spec A` over `k = k̄`, the Zariski closure `I_S := vanishingIdeal k A (Subgroup.closure S)`
is a radical Hopf ideal such that:
1. `A ⧸ I_S ≃ₐc[k] DiagHopf k M` for a finitely generated abelian group `M`;
2. every `k`-point `g ∈ G(k)` killing `I_S` is semisimple, and `S ⊆ {g | KillsIdeal k A I_S g}`;
3. a point `x ∈ G(k)` commutes with all `g` killing `I_S` iff `x` commutes with all `s ∈ S`. -/
theorem exists_diagHopf_of_comm_semisimple_set {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (S : Set (WithConv (A →ₐ[k] k)))
    (hcomm : ∀ g ∈ S, ∀ h ∈ S, g * h = h * g)
    (hss : ∀ g ∈ S, IsSemisimplePoint g) :
    let H := Subgroup.closure S
    let I := vanishingIdeal k A H
    I.IsHopfIdeal k ∧
    _root_.IsReduced (A ⧸ I) ∧
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : AddGroup.FG M),
      Nonempty ((A ⧸ I) ≃ₐc[k] DiagHopf k M)) ∧
    (∀ s ∈ S, KillsIdeal k A I s) ∧
    (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g → IsSemisimplePoint g) ∧
    (∀ x : WithConv (A →ₐ[k] k),
      (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g → x * g = g * x) ↔
      (∀ s ∈ S, x * s = s * x)) := by
  classical
  intro H I
  have hH_comm : ∀ g ∈ H, ∀ h ∈ H, g * h = h * g := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ => ∀ h ∈ H, g * h = h * g)
      (fun s hs h hh => by
        refine Subgroup.closure_induction
          (p := fun h _ => s * h = h * s)
          (fun t ht => hcomm s hs t ht)
          (by simp)
          (fun x y _ _ hx hy => by rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc])
          (fun x _ hx => by
            calc s * x⁻¹ = x⁻¹ * (x * s) * x⁻¹ := by group
              _ = x⁻¹ * (s * x) * x⁻¹ := by rw [hx]
              _ = x⁻¹ * s := by group)
          hh)
      (fun h _ => by simp)
      (fun x y _ _ hx hy h hh => by rw [mul_assoc, hy h hh, ← mul_assoc, hx h hh, mul_assoc])
      (fun x _ hx h hh => by
        calc x⁻¹ * h = x⁻¹ * (h * x) * x⁻¹ := by group
          _ = x⁻¹ * (x * h) * x⁻¹ := by rw [hx h hh]
          _ = h * x⁻¹ := by group)
      hg
  have hH_ss : ∀ g ∈ H, IsSemisimplePoint g := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ => IsSemisimplePoint g)
      (fun s hs => hss s hs)
      isSemisimplePoint_one
      (fun x y hx hy hxs hys => isSemisimplePoint_mul_of_commute hxs hys (hH_comm x hx y hy))
      (fun x _ hxs => isSemisimplePoint_inv hxs)
      hg
  have hI_hopf : I.IsHopfIdeal k := isHopfIdeal_vanishingIdeal k A H
  have hI_red : _root_.IsReduced (A ⧸ I) := by
    rw [isReduced_iff]
    intro x ⟨r, hr⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro g hg
    have hgr : (g.ofConv a) ^ r = 0 := by rw [← map_pow]; exact hr g hg
    exact eq_zero_of_pow_eq_zero hgr
  -- Faithful finite-dimensional subcomodule `W` containing a generating set `T` of `A`!
  obtain ⟨T, hT⟩ := (inferInstance : Algebra.FiniteType k A).out
  obtain ⟨W, hWfin, hTW⟩ := (regularComodule k A).exists_fg_subcomodule_containing T
  have _ : FiniteDimensional k W.toSubmodule := hWfin
  have hfaith : Function.Injective W.toComodule.toAutHom := by
    intro g₁ g₂ h12
    have h1 : W.toComodule.toAutHom (g₁⁻¹ * g₂) = 1 := by
      rw [map_mul, map_inv, h12, inv_mul_cancel]
    exact eq_of_inv_mul_eq_one (eq_one_of_toAutHom_eq_one_on_generating hT W hTW h1)
  let SEnd : Set (Module.End k W.toSubmodule) :=
    { f | ∃ h ∈ H, f = (W.toComodule.toAutHom h).toLinearMap }
  have hSEnd_ss : ∀ f ∈ SEnd, f.IsSemisimple := by
    rintro _ ⟨h, hh, rfl⟩
    have h1 : IsSemisimpleElem (W.toComodule.toAutHom h) :=
      (isSemisimplePoint_iff_of_faithful W.toComodule hfaith h).mp (hH_ss h hh)
    exact h1
  have hSEnd_comm : ∀ f₁ ∈ SEnd, ∀ f₂ ∈ SEnd, Commute f₁ f₂ := by
    rintro _ ⟨h₁, hh₁, rfl⟩ _ ⟨h₂, hh₂, rfl⟩
    change (W.toComodule.toAutHom h₁).toLinearMap * (W.toComodule.toAutHom h₂).toLinearMap =
      (W.toComodule.toAutHom h₂).toLinearMap * (W.toComodule.toAutHom h₁).toLinearMap
    apply LinearMap.ext; intro v
    change W.toComodule.toAutHom h₁ (W.toComodule.toAutHom h₂ v) =
      W.toComodule.toAutHom h₂ (W.toComodule.toAutHom h₁ v)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hH_comm h₁ hh₁ h₂ hh₂]
  obtain ⟨b, hb⟩ := exists_simultaneous_eigenbasis_of_commute SEnd hSEnd_ss hSEnd_comm
  let n := Module.finrank k W.toSubmodule
  have hc_eval : ∀ (g : WithConv (A →ₐ[k] k)) (i j : Fin n),
      g.ofConv (W.toComodule.matrixCoeff b i j) =
        LinearMap.toMatrix b b (W.toComodule.toAutHom g).toLinearMap i j := by
    intro g i j
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, comodule_toAutHom_apply_basis W.toComodule b g j,
      map_sum, _root_.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro l _ hli; rw [map_smul, FunLike.coe_smul, Pi.smul_apply, b.repr_self,
        Finsupp.single_eq_of_ne hli.symm, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hoff_mem : ∀ i j : Fin n, i ≠ j → W.toComodule.matrixCoeff b i j ∈ I := by
    intro i j hij h hh
    rw [hc_eval h i j, LinearMap.toMatrix_apply]
    obtain ⟨c_eig, hc_eig⟩ := hb (W.toComodule.toAutHom h).toLinearMap ⟨h, hh, rfl⟩ j
    change b.repr ((W.toComodule.toAutHom h).toLinearMap (b j)) i = 0
    rw [hc_eig, map_smul, FunLike.coe_smul, Pi.smul_apply, b.repr_self]
    simp [hij.symm]
  have hdiag_of_kill : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g →
      ∀ j : Fin n, W.toComodule.toAutHom g (b j) =
        (g.ofConv (W.toComodule.matrixCoeff b j j)) • b j := by
    intro g hg j
    rw [comodule_toAutHom_apply_basis W.toComodule b g j, Finset.sum_eq_single j]
    · intro i _ hij
      rw [hg _ (hoff_mem i j hij), zero_smul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hss_kill : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g → IsSemisimplePoint g := by
    intro g hg
    rw [isSemisimplePoint_iff_of_faithful W.toComodule hfaith g]
    -- Diagonal linear map on basis `b` is semisimple!
    have hdiag := hdiag_of_kill g hg
    exact isSemisimple_of_eigenbasis b
      (fun j => g.ofConv (W.toComodule.matrixCoeff b j j)) hdiag
  have hcomm_kill : ∀ g₁ g₂ : WithConv (A →ₐ[k] k),
      KillsIdeal k A I g₁ → KillsIdeal k A I g₂ → g₁ * g₂ = g₂ * g₁ := by
    intro g₁ g₂ hg₁ hg₂
    apply hfaith
    apply LinearEquiv.toLinearMap_injective
    apply b.ext; intro j
    change W.toComodule.toAutHom (g₁ * g₂) (b j) = W.toComodule.toAutHom (g₂ * g₁) (b j)
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      hdiag_of_kill g₂ hg₂ j, map_smul, hdiag_of_kill g₁ hg₁ j,
      map_smul, hdiag_of_kill g₂ hg₂ j, smul_smul, smul_smul, mul_comm]
  have hQ_ft : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  let mkI : A →ₐc[k] (A ⧸ I) := Bialgebra.Quotient.mkBialgHom I
  have hQ_comm : ∀ x₁ x₂ : WithConv ((A ⧸ I) →ₐ[k] k), x₁ * x₂ = x₂ * x₁ := by
    intro x₁ x₂
    let g₁ : WithConv (A →ₐ[k] k) := WithConv.toConv (x₁.ofConv.comp mkI.toAlgHom)
    let g₂ : WithConv (A →ₐ[k] k) := WithConv.toConv (x₂.ofConv.comp mkI.toAlgHom)
    have hg₁ : KillsIdeal k A I g₁ := fun a ha => by
      change x₁.ofConv (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hg₂ : KillsIdeal k A I g₂ := fun a ha => by
      change x₂.ofConv (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have h12 := hcomm_kill g₁ g₂ hg₁ hg₂
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hcomp : ∀ u v : WithConv ((A ⧸ I) →ₐ[k] k),
        (WithConv.toConv (u.ofConv.comp mkI.toAlgHom) * WithConv.toConv (v.ofConv.comp mkI.toAlgHom)).ofConv a =
          (u * v).ofConv (Ideal.Quotient.mk I a) := by
      intro u v
      have h1 := LinearMap.congr_fun mkI.map_comp_comul a
      simp only [LinearMap.comp_apply] at h1
      change (TensorProduct.map mkI.toLinearMap mkI.toLinearMap) (Coalgebra.comul (R := k) a) =
        Coalgebra.comul (R := k) (mkI a) at h1
      change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (u.ofConv.comp mkI.toAlgHom)
        (v.ofConv.comp mkI.toAlgHom)) (Coalgebra.comul (R := k) a)) =
        (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map u.ofConv v.ofConv)
          (Coalgebra.comul (R := k) (mkI a)))
      rw [← h1]
      have h2 : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
          TensorProduct.map (u.ofConv.comp mkI.toAlgHom).toLinearMap
            (v.ofConv.comp mkI.toAlgHom).toLinearMap =
          (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
            (TensorProduct.map u.ofConv.toLinearMap v.ofConv.toLinearMap ∘ₗ
              TensorProduct.map mkI.toLinearMap mkI.toLinearMap) := by
        apply TensorProduct.ext'; intro a₁ a₂; rfl
      exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) a)
    rw [← hcomp x₁ x₂, ← hcomp x₂ x₁]
    exact AlgHom.congr_fun (congrArg WithConv.ofConv h12) a
  have hQ_ss : ∀ x : WithConv ((A ⧸ I) →ₐ[k] k), IsSemisimplePoint x := by
    intro x
    let gx : WithConv (A →ₐ[k] k) := WithConv.toConv (x.ofConv.comp mkI.toAlgHom)
    have hgx : KillsIdeal k A I gx := fun a ha => by
      change x.ofConv (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hgx_ss : IsSemisimplePoint gx := hss_kill gx hgx
    have hmap := (jordan_map_bialgHom mkI x).1
    have heq : WithConv.toConv (x.ofConv.comp mkI.toAlgHom) =
        WithConv.toConv ((jordanSemisimple x).ofConv.comp mkI.toAlgHom) := by
      calc WithConv.toConv (x.ofConv.comp mkI.toAlgHom) = gx := rfl
        _ = jordanSemisimple gx := hgx_ss
        _ = WithConv.toConv ((jordanSemisimple x).ofConv.comp mkI.toAlgHom) := hmap
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact AlgHom.congr_fun (congrArg WithConv.ofConv heq) a
  have hdiag := exists_diagHopf_bialgEquiv_of_comm_semisimple (k := k) (A := A ⧸ I) hQ_comm hQ_ss
  refine ⟨hI_hopf, hI_red, hdiag, fun s hs a ha => ha s (Subgroup.subset_closure hs), hss_kill, ?_⟩
  intro x
  constructor
  · intro hall s hs; exact hall s (fun a ha => ha s (Subgroup.subset_closure hs))
  · intro hScomm g hg
    have hHcomm : ∀ h ∈ H, x * h = h * x := by
      intro h hh
      refine Subgroup.closure_induction
        (p := fun h _ => x * h = h * x)
        (fun s hs => hScomm s hs)
        (by simp)
        (fun u v _ _ hu hv => by rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc])
        (fun u _ hu => by
          calc x * u⁻¹ = u⁻¹ * (u * x) * u⁻¹ := by group
            _ = u⁻¹ * (x * u) * u⁻¹ := by rw [hu]
            _ = u⁻¹ * x := by group)
        hh
    have hconj_eq : x * g * x⁻¹ = g := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      have hmem : conjAlgEquiv x a - a ∈ I := fun h hh => by
        rw [map_sub, sub_eq_zero]
        have h1 := AlgHom.congr_fun (comp_conjAlgEquiv h x) a
        change h.ofConv (conjAlgEquiv x a) = (x * h * x⁻¹).ofConv a at h1
        rw [h1, hHcomm h hh, mul_inv_cancel_right]
      have h0 := hg _ hmem
      rw [map_sub, sub_eq_zero] at h0
      have h1 := AlgHom.congr_fun (comp_conjAlgEquiv g x) a
      change g.ofConv (conjAlgEquiv x a) = (x * g * x⁻¹).ofConv a at h1
      rw [← h1]; exact h0
    calc x * g = (x * g * x⁻¹) * x := by group
      _ = g * x := by rw [hconj_eq]

omit [IsAlgClosed k] in
open Classical in
/-- **Idempotence & orthogonality of `diagConjCoeff`**:
`diagConjCoeff φ n (diagConjCoeff φ m a) = if m = n then diagConjCoeff φ m a else 0`. -/
lemma diagConjCoeff_comp {A M : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup M]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (m n : M) (a : A) :
    diagConjCoeff φ n (diagConjCoeff φ m a) = if m = n then diagConjCoeff φ m a else 0 := by
  classical
  let R₁ := AddMonoidAlgebra A M
  let R₂ := AddMonoidAlgebra R₁ M
  let idA : WithConv (A →ₐ[k] A) := WithConv.toConv (AlgHom.id k A)
  let orbA : WithConv (A →ₐ[k] R₁) := diagOrbitHom A φ idA
  let τ₁ : R₁ →ₐ[k] R₂ := AddMonoidAlgebra.singleZeroAlgHom
  let τ₂ : R₁ →ₐ[k] R₂ := AddMonoidAlgebra.mapAlgHom M AddMonoidAlgebra.singleZeroAlgHom
  let mulTTG : Multiplicative M →* R₂ :=
    { toFun := fun q => AddMonoidAlgebra.single (Multiplicative.toAdd q)
        (AddMonoidAlgebra.single (Multiplicative.toAdd q) (1 : A))
      map_one' := by
        change AddMonoidAlgebra.single (0 : M) (AddMonoidAlgebra.single (0 : M) (1 : A)) = 1
        rw [← AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.one_def]
      map_mul' := fun m₁ m₂ => by
        change AddMonoidAlgebra.single (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)
          (AddMonoidAlgebra.single (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) (1 : A)) =
          AddMonoidAlgebra.single (Multiplicative.toAdd m₁)
            (AddMonoidAlgebra.single (Multiplicative.toAdd m₁) (1 : A)) *
          AddMonoidAlgebra.single (Multiplicative.toAdd m₂)
            (AddMonoidAlgebra.single (Multiplicative.toAdd m₂) (1 : A))
        rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul] }
  let mulTT : R₁ →ₐ[k] R₂ :=
    AddMonoidAlgebra.liftNCAlgHom (τ₁.comp AddMonoidAlgebra.singleZeroAlgHom) mulTTG (fun _ _ => Commute.all _ _)
  have hmulTT_single : ∀ (q : M) (x : A),
      mulTT (AddMonoidAlgebra.single q x) = AddMonoidAlgebra.single q (AddMonoidAlgebra.single q x) := by
    intro q x
    change AddMonoidAlgebra.liftNC (τ₁.comp AddMonoidAlgebra.singleZeroAlgHom).toRingHom mulTTG
      (AddMonoidAlgebra.single q x) = _
    rw [AddMonoidAlgebra.liftNC_single]
    change AddMonoidAlgebra.single (0 : M) (AddMonoidAlgebra.single (0 : M) x) *
      AddMonoidAlgebra.single q (AddMonoidAlgebra.single q (1 : A)) = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.single_mul_single,
      zero_add, mul_one]
  have hmulTT_coeff : ∀ (f : R₁), ((mulTT f).coeff m).coeff n = if m = n then f.coeff m else 0 := by
    intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ =>
      rw [map_add]
      conv_lhs => rw [AddMonoidAlgebra.coeff_add, add_apply,
        AddMonoidAlgebra.coeff_add, add_apply]
      rw [h₁, h₂, AddMonoidAlgebra.coeff_add, add_apply]
      split_ifs <;> simp
    | single q x =>
      rw [hmulTT_single, AddMonoidAlgebra.coeff_single]
      by_cases hmq : m = q
      · subst hmq
        rw [Finsupp.single_eq_same, AddMonoidAlgebra.coeff_single]
        by_cases hmn : m = n
        · subst hmn; simp
        · rw [Finsupp.single_eq_of_ne (Ne.symm hmn), ite_eq_right (fun h => absurd h hmn)]
      · rw [Finsupp.single_eq_of_ne hmq, AddMonoidAlgebra.coeff_zero, zero_apply]
        split_ifs
        · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hmq]
        · rfl
  have hmul_c : convPost k A mulTT (diagCharT A φ) =
      convPost k A τ₂ (diagCharT A φ) * convPost k A τ₁ (diagCharT A φ) := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply]
    change mulTT (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A) (φ x)) =
      (Algebra.TensorProduct.lmul' k (S := R₂)).toLinearMap
        (TensorProduct.map (convPost k A τ₂ (diagCharT A φ)).ofConv.toLinearMap
          (convPost k A τ₁ (diagCharT A φ)).ofConv.toLinearMap (Coalgebra.comul (R := k) x))
    have h2 : (convPost k A τ₂ (diagCharT A φ)).ofConv.toLinearMap =
        (τ₂.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A))).toLinearMap ∘ₗ φ.toLinearMap := by
      apply LinearMap.ext; intro y
      rw [AlgHom.toLinearMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, convPost_ofConv_apply]
      rfl
    have h1 : (convPost k A τ₁ (diagCharT A φ)).ofConv.toLinearMap =
        (τ₁.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A))).toLinearMap ∘ₗ φ.toLinearMap := by
      apply LinearMap.ext; intro y
      rw [AlgHom.toLinearMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, convPost_ofConv_apply]
      rfl
    rw [h2, h1, TensorProduct.map_comp, LinearMap.comp_apply]
    have hcom := LinearMap.congr_fun φ.map_comp_comul x
    simp only [LinearMap.comp_apply] at hcom
    rw [hcom]
    have hlin : (mulTT.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A))).toLinearMap =
        (Algebra.TensorProduct.lmul' k (S := R₂)).toLinearMap ∘ₗ
          TensorProduct.map (τ₂.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A))).toLinearMap
            (τ₁.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A))).toLinearMap ∘ₗ
          Coalgebra.comul (R := k) := by
      apply LinearMap.ext; intro f
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f₁ f₂ hf₁ hf₂ => simp only [map_add, hf₁, hf₂]
      | single q r =>
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply]
        have hq_eq : AddMonoidAlgebra.single q r = r • AddMonoidAlgebra.single q (1 : k) := by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        have hq_comul : Coalgebra.comul (R := k) (AddMonoidAlgebra.single q r) =
            r • (AddMonoidAlgebra.single q (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single q (1 : k)) := by
          rw [hq_eq, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
            Algebra.TensorProduct.one_def, TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply]
        rw [hq_comul, map_smul, map_smul, TensorProduct.map_tmul]
        simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Algebra.TensorProduct.lmul'_apply_tmul, τ₁, τ₂]
        rw [AddMonoidAlgebra.mapAlgHom_single, hmulTT_single, AddMonoidAlgebra.mapAlgHom_single, map_one,
          AddMonoidAlgebra.mapAlgHom_single, AddMonoidAlgebra.singleZeroAlgHom_apply,
          AddMonoidAlgebra.singleZeroAlgHom_apply, AddMonoidAlgebra.single_mul_single, add_zero,
          AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
          AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single, Algebra.smul_def, mul_one]
        rfl
    exact LinearMap.congr_fun hlin (φ x)
  have hτ₂_c : convPost k A τ₂ (diagCharT A φ) = diagCharT R₁ φ := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply]
    change AddMonoidAlgebra.mapAlgHom M AddMonoidAlgebra.singleZeroAlgHom
        (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A) (φ x)) =
      AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k R₁) (φ x)
    have hcomp : (AddMonoidAlgebra.mapAlgHom M AddMonoidAlgebra.singleZeroAlgHom).comp
        (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A)) =
        AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k R₁) := by
      apply AddMonoidAlgebra.algHom_ext
      · intro q
        simp only [AlgHom.comp_apply, AddMonoidAlgebra.mapAlgHom_single, map_one]
      · exact Subsingleton.elim _ _
    exact AlgHom.congr_fun hcomp (φ x)
  have hmul_const : convPost k A mulTT (convPost k A AddMonoidAlgebra.singleZeroAlgHom idA) =
      convPost k A τ₁ (convPost k A AddMonoidAlgebra.singleZeroAlgHom idA) := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
    change mulTT (AddMonoidAlgebra.single (0 : M) x) =
      AddMonoidAlgebra.single (0 : M) (AddMonoidAlgebra.single (0 : M) x)
    exact hmulTT_single 0 x
  have horb_eq : diagOrbitHom R₁ φ orbA = convPost k A mulTT orbA := by
    dsimp only [orbA, diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hmul_c, hmul_const, hτ₂_c]
    rw [show convPost k A AddMonoidAlgebra.singleZeroAlgHom (diagCharT A φ) =
        convPost k A τ₁ (diagCharT A φ) from rfl]
    rw [show convPost k A AddMonoidAlgebra.singleZeroAlgHom (convPost k A AddMonoidAlgebra.singleZeroAlgHom idA) =
        convPost k A τ₁ (convPost k A AddMonoidAlgebra.singleZeroAlgHom idA) from rfl]
    group
  have hswap := congrArg (fun f : R₁ => f.coeff n) (diagOrbitHom_coeff R₁ φ orbA a m)
  rw [horb_eq, convPost_ofConv_apply] at hswap
  have hcoeff_mn : ((mulTT (orbA.ofConv a)).coeff m).coeff n =
      if m = n then (orbA.ofConv a).coeff m else 0 := hmulTT_coeff (orbA.ofConv a)
  rw [hcoeff_mn] at hswap
  have hrhs : (orbA.ofConv (diagConjCoeff φ m a)).coeff n = diagConjCoeff φ n (diagConjCoeff φ m a) := by
    rw [diagOrbitHom_coeff A φ idA (diagConjCoeff φ m a) n]; rfl
  rw [hrhs] at hswap
  have hlhs : (orbA.ofConv a).coeff m = diagConjCoeff φ m a := by
    rw [diagOrbitHom_coeff A φ idA a m]; rfl
  rw [hlhs] at hswap
  exact hswap.symm

omit [IsAlgClosed k] in
/-- Weight-`m` sum identity: `∑ m ∈ (diagUnivOrbit φ a).coeff.support, diagConjCoeff φ m a = a`. -/
lemma diagConjCoeff_sum {A M : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup M]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (a : A) :
    ∑ m ∈ (diagUnivOrbit φ a).coeff.support, diagConjCoeff φ m a = a := by
  classical
  let ev1 : AddMonoidAlgebra A M →ₐ[k] A := AddMonoidAlgebra.liftNCAlgHom
    (AlgHom.id k A) (1 : Multiplicative M →* A) (fun _ _ => Commute.all _ _)
  have hev1_single : ∀ (q : M) (x : A), ev1 (AddMonoidAlgebra.single q x) = x := fun q x => by
    simp [ev1]
  have hev1_char : convPost k A ev1 (diagCharT A φ) = 1 := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply]
    change ev1 (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A) (φ x)) =
      algebraMap k A (Coalgebra.counit (R := k) x)
    have hcomp : ev1.comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A)) =
        (Algebra.ofId k A).comp (Bialgebra.counitAlgHom k (AddMonoidAlgebra k M)) := by
      apply AddMonoidAlgebra.algHom_ext
      · intro q; simp [ev1, AddMonoidAlgebra.mapAlgHom_single]
      · exact Subsingleton.elim _ _
    rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply]
    change algebraMap k A (Coalgebra.counit (R := k) (φ x)) =
      algebraMap k A (Coalgebra.counit (R := k) x)
    exact congrArg (algebraMap k A) (LinearMap.congr_fun φ.counit_comp x)
  have hev1_orb : convPost k A ev1 (diagOrbitHom A φ (WithConv.toConv (AlgHom.id k A))) =
      WithConv.toConv (AlgHom.id k A) := by
    dsimp only [diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_mul, map_mul, map_inv, hev1_char, inv_one, one_mul, mul_one]
    apply WithConv.ext; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply, convPost_ofConv_apply]
    exact hev1_single 0 x
  have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hev1_orb) a
  rw [convPost_ofConv_apply] at h1
  change ev1 (diagUnivOrbit φ a) = a at h1
  have has_sum : diagUnivOrbit φ a =
      ∑ m ∈ (diagUnivOrbit φ a).coeff.support, AddMonoidAlgebra.single m ((diagUnivOrbit φ a).coeff m) := by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro q
    rw [AddMonoidAlgebra.coeff_sum]
    change (diagUnivOrbit φ a).coeff q = (∑ m ∈ (diagUnivOrbit φ a).coeff.support,
      Finsupp.single m ((diagUnivOrbit φ a).coeff m)) q
    rw [_root_.sum_apply]
    by_cases hq : q ∈ (diagUnivOrbit φ a).coeff.support
    · rw [Finset.sum_eq_single q]
      · simp
      · intro m _ hmq; simp [hmq]
      · intro h; exact absurd hq h
    · rw [Finsupp.notMem_support_iff.mp hq, Finset.sum_eq_zero]
      intro m hm
      have hmq : m ≠ q := fun h => hq (h ▸ hm)
      simp [hmq]
  conv_rhs => rw [← h1, has_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hev1_single]; rfl

/-- Weight-`m` projection on `PointDerivation k A` for a diagonalizable subgroup `φ : A →ₐc[k] k[M]`. -/
noncomputable def pdDiagWeightProj {A M : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup M]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (m : M) :
    PointDerivation k A →ₗ[k] PointDerivation k A where
  toFun D :=
    { toLinearMap := D.toLinearMap ∘ₗ diagConjCoeff φ m
      leibniz := fun a b => by
        classical
        change D ((diagUnivOrbit φ (a * b)).coeff m) = _
        rw [map_mul, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, map_sum]
        have hterm : ∀ m₁ : M, D (((diagUnivOrbit φ a).coeff m₁) * ((diagUnivOrbit φ b).coeff (-m₁ + m))) =
            (if m₁ = 0 then Coalgebra.counit (R := k) a * D (diagConjCoeff φ m b) else 0) +
            (if m₁ = m then D (diagConjCoeff φ m a) * Coalgebra.counit (R := k) b else 0) := by
          intro m₁
          rw [D.apply_mul]
          change Coalgebra.counit (R := k) (diagConjCoeff φ m₁ a) * D (diagConjCoeff φ (-m₁ + m) b) +
              D (diagConjCoeff φ m₁ a) * Coalgebra.counit (R := k) (diagConjCoeff φ (-m₁ + m) b) = _
          rw [counit_diagConjCoeff, counit_diagConjCoeff]
          have hneg : (-m₁ + m = 0) ↔ (m₁ = m) :=
            ⟨fun h => neg_add_eq_zero.mp h, fun h => h ▸ neg_add_cancel m₁⟩
          congr 1
          · split_ifs with h0
            · subst h0; simp
            · simp
          · by_cases h2 : m₁ = m
            · subst h2; simp
            · simp [h2, hneg]
        let S := insert (0 : M) (insert m (diagUnivOrbit φ a).coeff.support)
        have hsub : (diagUnivOrbit φ a).coeff.support ⊆ S := fun x hx =>
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
        rw [Finset.sum_subset hsub (fun x _ hnot => by
          rw [Finsupp.notMem_support_iff.mp hnot, zero_mul, map_zero])]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single 0]
          · simp only [↓reduceIte]; rfl
          · intro x _ hx; simp [hx]
          · intro hnot; exact absurd (Finset.mem_insert_self 0 _) hnot
        · rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte]; rfl
          · intro x _ hx; simp [hx]
          · intro hnot; exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self m _)) hnot }
  map_add' _ _ := by ext a; rfl
  map_smul' _ _ := by ext a; rfl

omit [IsAlgClosed k] in
lemma pdDiagWeightProj_apply {A M : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup M]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (m : M) (D : PointDerivation k A) (a : A) :
    pdDiagWeightProj φ m D a = D (diagConjCoeff φ m a) := rfl

omit [IsAlgClosed k] in
lemma pdDiagWeightProj_zero_mem_kill {A M : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup M]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) (D : PointDerivation k A) :
    pdDiagWeightProj φ 0 D ∈ pointDerivationKill (k := k) (diagCentralizerIdeal k A φ) := by
  intro x hx
  rw [diagCentralizerIdeal] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, m, hm, rfl⟩
    rw [pdDiagWeightProj_apply, diagConjCoeff_comp, ite_eq_right (fun h => absurd h hm), map_zero]
  · exact map_zero _
  · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
  · intro r u _ hu
    rw [smul_eq_mul, (pdDiagWeightProj φ 0 D).apply_mul, hu, mul_zero, zero_add]
    -- Also `diagConjCoeff φ m a` has counit `0` for `m ≠ 0`, so every `x ∈ diagCentralizerIdeal` has counit `0`!
    have hkill_counit : ∀ y ∈ diagCentralizerIdeal k A φ, Coalgebra.counit (R := k) y = 0 :=
      fun y hy => Submodule.IsCoideal.counit_eq_zero (I := (diagCentralizerIdeal k A φ).restrictScalars k) hy
    rw [hkill_counit u ‹_›, mul_zero]

omit [IsAlgClosed k] in
lemma exists_finset_pdDiagWeightProj_eq_zero {A M : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [AddCommGroup M] (φ : A →ₐc[k] AddMonoidAlgebra k M) :
    ∃ S : Finset M, ∀ (D : PointDerivation k A) (m : M), m ∉ S → pdDiagWeightProj φ m D = 0 := by
  classical
  obtain ⟨T, hT⟩ := (inferInstance : Algebra.FiniteType k A).out
  refine ⟨T.biUnion fun a => (diagUnivOrbit φ a).coeff.support, ?_⟩
  intro D m hm
  have hzero : ∀ a ∈ Algebra.adjoin k (T : Set A), pdDiagWeightProj φ m D a = 0 := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      have hx_not : m ∉ (diagUnivOrbit φ x).coeff.support := fun h =>
        hm (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
      rw [pdDiagWeightProj_apply]
      change D ((diagUnivOrbit φ x).coeff m) = 0
      rw [Finsupp.notMem_support_iff.mp hx_not, map_zero]
    · intro r; exact (pdDiagWeightProj φ m D).apply_algebraMap r
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro x y _ _ hx hy; rw [(pdDiagWeightProj φ m D).apply_mul, hx, hy, mul_zero, zero_mul, add_zero]
  ext a; exact hzero a (hT.symm ▸ Algebra.mem_top)

omit [IsAlgClosed k] in
lemma pdDiagWeightProj_sum {A M : Type u} [CommRing A] [HopfAlgebra k A] [AddCommGroup M]
    (φ : A →ₐc[k] AddMonoidAlgebra k M) {S : Finset M}
    (hS : ∀ (D : PointDerivation k A) (m : M), m ∉ S → pdDiagWeightProj φ m D = 0)
    (D : PointDerivation k A) :
    ∑ m ∈ S, pdDiagWeightProj φ m D = D := by
  classical
  ext a
  have hsum_apply : ∀ (T : Finset M) (f : M → PointDerivation k A),
      (∑ m ∈ T, f m) a = ∑ m ∈ T, f m a := by
    intro T f
    induction T using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (f x a + ·) ih
  rw [hsum_apply]
  let supp := (diagUnivOrbit φ a).coeff.support
  have h1 : ∑ m ∈ S, pdDiagWeightProj φ m D a = ∑ m ∈ S ∪ supp, pdDiagWeightProj φ m D a := by
    refine Finset.sum_subset Finset.subset_union_left fun m _ hnot => ?_
    rw [hS D m hnot]; rfl
  have h2 : ∑ m ∈ supp, pdDiagWeightProj φ m D a = ∑ m ∈ S ∪ supp, pdDiagWeightProj φ m D a := by
    refine Finset.sum_subset Finset.subset_union_right fun m _ hnot => ?_
    rw [pdDiagWeightProj_apply]
    change D ((diagUnivOrbit φ a).coeff m) = 0
    rw [Finsupp.notMem_support_iff.mp hnot, map_zero]
  rw [h1, ← h2]
  simp_rw [pdDiagWeightProj_apply]
  rw [← map_sum, diagConjCoeff_sum]

/-- **Characteristic-free Lie algebra decomposition `Lie(B) = Lie(C_B(D)) + Lie(Z₀)`**:
if `B = Spec A` is reduced of finite type over `k = k̄`, `Z₀ = Spec (A ⧸ I_Z)` is a reduced
closed subgroup containing `[B(k), B(k)]`, and `D = Spec (A ⧸ I_D)` is a reduced diagonalizable
closed subgroup (`(A ⧸ I_D) ≃ₐc[k] DiagHopf k M`), then:
1. every nonzero `D`-weight projection `pdDiagWeightProj φ m X` (`m ≠ 0`) kills `I_Z`;
2. `pointDerivationKill (centralizerIdeal k A I_D) ⊔ pointDerivationKill I_Z = ⊤`. -/
theorem pointDerivation_sup_diagCentralizer_eq_top {A M : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] [AddCommGroup M]
    (I_Z : Ideal A) [I_Z.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I_Z)]
    (hcomm_Z : ∀ g₁ g₂ : WithConv (A →ₐ[k] k), KillsIdeal k A I_Z ⁅g₁, g₂⁆)
    (I_D : Ideal A) [I_D.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I_D)]
    (eD : (A ⧸ I_D) ≃ₐc[k] DiagHopf k M) :
    pointDerivationKill (k := k) (centralizerIdeal k A I_D) ⊔ pointDerivationKill (k := k) I_Z = ⊤ := by
  classical
  let φ : A →ₐc[k] AddMonoidAlgebra k M := eD.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_D)
  rw [centralizerIdeal_eq_diagCentralizerIdeal I_D eD]
  have hred_M : _root_.IsReduced (DiagHopf k M) := by
    rw [isReduced_iff]
    intro x ⟨r, hr⟩
    have h1 : (eD.symm x) ^ r = 0 := by rw [← map_pow, hr, map_zero]
    have h2 : eD.symm x = 0 := IsReduced.eq_zero _ ⟨r, h1⟩
    simpa using congrArg eD h2
  have hft_M : Algebra.FiniteType k (DiagHopf k M) :=
    Algebra.FiniteType.of_surjective (eD.toAlgEquiv.toAlgHom.comp (Ideal.Quotient.mkₐ k I_D))
      (eD.surjective.comp Ideal.Quotient.mk_surjective)
  -- Universal commutator `comm_univ := u_D * u_G * u_D⁻¹ * u_G⁻¹` in `G(A[M])` kills `I_Z`!
  let R := AddMonoidAlgebra A M
  let u_D : WithConv (A →ₐ[k] R) := diagCharT A φ
  let u_G : WithConv (A →ₐ[k] R) := convPost k A AddMonoidAlgebra.singleZeroAlgHom (WithConv.toConv (AlgHom.id k A))
  let comm_univ : WithConv (A →ₐ[k] R) := u_D * u_G * u_D⁻¹ * u_G⁻¹
  have hcomm_kills_IZ : ∀ a ∈ I_Z, comm_univ.ofConv a = 0 := by
    intro a ha
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
    change (comm_univ.ofConv a).coeff m = 0
    -- Use Nullstellensatz on `A`: check `g ((comm_univ.ofConv a).coeff m) = 0` for all `g : A →ₐ[k] k`!
    suffices hnil : IsNilpotent ((comm_univ.ofConv a).coeff m) from IsReduced.eq_zero _ hnil
    refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun g => ?_
    -- For fixed `g : A →ₐ[k] k`, `mapAlgHom M g (comm_univ.ofConv a) ∈ DiagHopf k M` vanishes at all `d : DiagHopf k M →ₐ[k] k`!
    let evalG : R →ₐ[k] DiagHopf k M := AddMonoidAlgebra.mapAlgHom M g
    have hevalG_nil : IsNilpotent (evalG (comm_univ.ofConv a)) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun d => ?_
      let d_pt : WithConv (A →ₐ[k] k) := WithConv.toConv (d.comp φ.toAlgHom)
      let g_pt : WithConv (A →ₐ[k] k) := WithConv.toConv g
      let θ : R →ₐ[k] k := d.comp evalG
      have hθ_uD : convPost k A θ u_D = d_pt := by
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply]
        change d (AddMonoidAlgebra.mapAlgHom M g (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A) (φ x))) = d (φ x)
        have hcomp : (AddMonoidAlgebra.mapAlgHom M g).comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A)) =
            AlgHom.id k (DiagHopf k M) := by
          apply AddMonoidAlgebra.algHom_ext
          · intro q; simp [AddMonoidAlgebra.mapAlgHom_single]
          · exact Subsingleton.elim _ _
        change d (((AddMonoidAlgebra.mapAlgHom M g).comp (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A))) (φ x)) =
          d (φ x)
        rw [hcomp]; rfl
      have hθ_uG : convPost k A θ u_G = g_pt := by
        apply WithConv.ext; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply, convPost_ofConv_apply]
        change d (AddMonoidAlgebra.mapAlgHom M g (AddMonoidAlgebra.single (0 : M) x)) = g x
        rw [AddMonoidAlgebra.mapAlgHom_single]
        change d (algebraMap k (DiagHopf k M) (g x)) = g x
        exact AlgHom.commutes d (g x)
      have hθ_comm : convPost k A θ comm_univ = ⁅d_pt, g_pt⁆ := by
        dsimp only [comm_univ]
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hθ_uD, hθ_uG]; rfl
      have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hθ_comm) a
      rw [convPost_ofConv_apply] at h1
      change d (evalG (comm_univ.ofConv a)) = ⁅d_pt, g_pt⁆.ofConv a at h1
      rw [h1]
      exact hcomm_Z d_pt g_pt a ha
    have hevalG_zero : evalG (comm_univ.ofConv a) = 0 := IsReduced.eq_zero _ hevalG_nil
    have hm_zero := congrArg (fun f : DiagHopf k M => f.coeff m) hevalG_zero
    rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_mapAlgHom] at hm_zero
    exact hm_zero
  -- Also at counit `ε : A →ₐ[k] k`, `comm_univ` evaluates to `1`!
  have hcomm_counit : ∀ (x : A) (m : M),
      Coalgebra.counit (R := k) ((comm_univ.ofConv x).coeff m) =
        if m = 0 then Coalgebra.counit (R := k) x else 0 := by
    intro x m
    let evEps : R →ₐ[k] DiagHopf k M := AddMonoidAlgebra.mapAlgHom M (Bialgebra.counitAlgHom k A)
    have hevEps_uG : convPost k A evEps u_G = 1 := by
      apply WithConv.ext; apply AlgHom.ext; intro y
      rw [convPost_ofConv_apply, convPost_ofConv_apply]
      change AddMonoidAlgebra.mapAlgHom M (Bialgebra.counitAlgHom k A) (AddMonoidAlgebra.single (0 : M) y) =
        algebraMap k (DiagHopf k M) (Coalgebra.counit (R := k) y)
      rw [AddMonoidAlgebra.mapAlgHom_single]
      rfl
    have hevEps_comm : convPost k A evEps comm_univ = 1 := by
      dsimp only [comm_univ]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hevEps_uG, inv_one, mul_one, mul_one, mul_inv_cancel]
    have h1 := congrArg (fun f : DiagHopf k M => f.coeff m)
      (AlgHom.congr_fun (congrArg WithConv.ofConv hevEps_comm) x)
    rw [convPost_ofConv_apply, AddMonoidAlgebra.coeff_mapAlgHom] at h1
    change Coalgebra.counit (R := k) ((comm_univ.ofConv x).coeff m) =
      (AddMonoidAlgebra.single (0 : M) (Coalgebra.counit (R := k) x)).coeff m at h1
    rw [h1, AddMonoidAlgebra.coeff_single]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Finsupp.single_eq_of_ne hm, ite_eq_right (fun h => absurd h hm)]
  -- Polymorphic convolution factorization for any commutative `k`-algebra `T` and `f : A →ₐ[k] T`:
  have horb_split_gen : ∀ (T : Type u) [CommRing T] [Algebra k T] (f : A →ₐ[k] T) (a : A),
      (diagOrbitHom T φ (WithConv.toConv f)).ofConv a =
        (Algebra.TensorProduct.lmul' k (S := AddMonoidAlgebra T M))
          ((Algebra.TensorProduct.map
            ((AddMonoidAlgebra.mapAlgHom M f).comp comm_univ.ofConv)
            ((AddMonoidAlgebra.mapAlgHom M f).comp u_G.ofConv))
            (Coalgebra.comul (R := k) a)) := by
    intro T _ _ f a
    let mapF : AddMonoidAlgebra A M →ₐ[k] AddMonoidAlgebra T M := AddMonoidAlgebra.mapAlgHom M f
    let pushF := convPost (T₁ := AddMonoidAlgebra A M) (T₂ := AddMonoidAlgebra T M) k A mapF
    have hfactor : diagOrbitHom A φ (WithConv.toConv (AlgHom.id k A)) = comm_univ * u_G := by
      dsimp only [diagOrbitHom, comm_univ, u_D, u_G, MonoidHom.coe_mk, OneHom.coe_mk]
      group
    have hpush := congrArg pushF hfactor
    rw [map_mul] at hpush
    have heq : diagOrbitHom T φ (WithConv.toConv f) = pushF comm_univ * pushF u_G := by
      rw [← hpush]
      dsimp only [diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [map_mul, map_mul, map_inv]
      have hD : pushF (diagCharT A φ) = diagCharT T φ := by
        apply WithConv.ext; apply AlgHom.ext; intro y
        dsimp only [pushF]
        rw [convPost_ofConv_apply]
        change AddMonoidAlgebra.mapAlgHom M f
            (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A) (φ y)) =
          AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T) (φ y)
        have hcomp : (AddMonoidAlgebra.mapAlgHom M f).comp
            (AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k A)) =
            AddMonoidAlgebra.mapAlgHom M (Algebra.ofId k T) := by
          apply AddMonoidAlgebra.algHom_ext
          · intro q; simp [AddMonoidAlgebra.mapAlgHom_single]
          · exact Subsingleton.elim _ _
        exact AlgHom.congr_fun hcomp (φ y)
      have hG : pushF (convPost k A AddMonoidAlgebra.singleZeroAlgHom (WithConv.toConv (AlgHom.id k A))) =
          convPost k A AddMonoidAlgebra.singleZeroAlgHom (WithConv.toConv f) := by
        apply WithConv.ext; apply AlgHom.ext; intro y
        dsimp only [pushF]
        rw [convPost_ofConv_apply, convPost_ofConv_apply, convPost_ofConv_apply]
        change AddMonoidAlgebra.mapAlgHom M f (AddMonoidAlgebra.single (0 : M) y) =
          AddMonoidAlgebra.single (0 : M) (f y)
        rw [AddMonoidAlgebra.mapAlgHom_single]
      rw [hD, hG]
    rw [heq]
    have h1 : (pushF comm_univ).ofConv = (AddMonoidAlgebra.mapAlgHom M f).comp comm_univ.ofConv := by
      apply AlgHom.ext; intro y; exact convPost_ofConv_apply k mapF comm_univ y
    have h2 : (pushF u_G).ofConv = (AddMonoidAlgebra.mapAlgHom M f).comp u_G.ofConv := by
      apply AlgHom.ext; intro y; exact convPost_ofConv_apply k mapF u_G y
    change (Algebra.TensorProduct.lmul' k (S := AddMonoidAlgebra T M))
      ((Algebra.TensorProduct.map (pushF comm_univ).ofConv (pushF u_G).ofConv)
        (Coalgebra.comul (R := k) a)) = _
    rw [h1, h2]
  -- Now prove: for EVERY `X : PointDerivation k A` and EVERY `m ≠ 0`, `pdDiagWeightProj φ m X ∈ pointDerivationKill I_Z`!
  have hnonzero_kills_IZ : ∀ (X : PointDerivation k A) (m : M), m ≠ 0 →
      pdDiagWeightProj φ m X ∈ pointDerivationKill (k := k) I_Z := by
    intro X m hm a ha
    rw [pdDiagWeightProj_apply]
    let α_alg : A →ₐ[k] AddMonoidAlgebra (DualNumbers k) M :=
      (AddMonoidAlgebra.mapAlgHom M X.toDualAlgHom).comp comm_univ.ofConv
    let β_alg : A →ₐ[k] AddMonoidAlgebra (DualNumbers k) M :=
      (AddMonoidAlgebra.mapAlgHom M X.toDualAlgHom).comp u_G.ofConv
    -- Extract the `.snd` of the `m`-coefficient of `(diagOrbitHom (DualNumbers k) φ X.toDualAlgHom).ofConv a`:
    have hlhs : TrivSqZeroExt.snd (((diagOrbitHom (DualNumbers k) φ (WithConv.toConv X.toDualAlgHom)).ofConv a).coeff m) =
        X (diagConjCoeff φ m a) := by
      rw [diagOrbitHom_coeff (DualNumbers k) φ (WithConv.toConv X.toDualAlgHom) a m]
      exact X.toDualAlgHom_snd (diagConjCoeff φ m a)
    rw [← hlhs, horb_split_gen (DualNumbers k) X.toDualAlgHom a]
    -- Define `L_m : A ⊗[k] A →ₗ[k] k`, `x ⊗ₜ y ↦ snd ((α_alg x * β_alg y).coeff m)`.
    let coeffM : AddMonoidAlgebra (DualNumbers k) M →ₗ[k] DualNumbers k :=
      { toFun := fun f => f.coeff m
        map_add' := fun f₁ f₂ => DFunLike.congr_fun (AddMonoidAlgebra.coeff_add f₁ f₂) m
        map_smul' := fun r f => DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul r f) m }
    let Lm : TensorProduct k A A →ₗ[k] k :=
      (TrivSqZeroExt.sndHom k k) ∘ₗ coeffM ∘ₗ
        (Algebra.TensorProduct.lmul' k (S := AddMonoidAlgebra (DualNumbers k) M)).toLinearMap ∘ₗ
        TensorProduct.map α_alg.toLinearMap β_alg.toLinearMap
    change Lm (Coalgebra.comul (R := k) a) = 0
    -- Show `Lm (x ⊗ₜ y) = X ((comm_univ.ofConv x).coeff m) * Coalgebra.counit y`!
    let fm : A →ₗ[k] k :=
      { toFun := fun x => X ((comm_univ.ofConv x).coeff m)
        map_add' := fun x₁ x₂ => by
          rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, map_add]
        map_smul' := fun r x => by
          rw [map_smul, AddMonoidAlgebra.coeff_smul, smul_apply, map_smul]; rfl }
    have hLm_eq : Lm = (Algebra.TensorProduct.lmul' k (S := k)).toLinearMap ∘ₗ
        TensorProduct.map fm (Coalgebra.counit (R := k) (A := A)) := by
      apply TensorProduct.ext'; intro x y
      simp only [Lm, LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.lmul'_apply_tmul, coeffM, TrivSqZeroExt.sndHom_apply]
      have hβy : β_alg y = AddMonoidAlgebra.single (0 : M) (X.toDualAlgHom y) := by
        dsimp only [β_alg, u_G]
        rw [AlgHom.comp_apply, convPost_ofConv_apply]
        change AddMonoidAlgebra.mapAlgHom M X.toDualAlgHom (AddMonoidAlgebra.single (0 : M) y) = _
        rw [AddMonoidAlgebra.mapAlgHom_single]
      have hαx_coeff : (α_alg x).coeff m = X.toDualAlgHom ((comm_univ.ofConv x).coeff m) := by
        dsimp only [α_alg]
        rw [AlgHom.comp_apply]
        exact AddMonoidAlgebra.coeff_mapAlgHom X.toDualAlgHom (comm_univ.ofConv x) m
      rw [hβy]
      have hmul_single : (α_alg x * AddMonoidAlgebra.single (0 : M) (X.toDualAlgHom y)).coeff m =
          (α_alg x).coeff m * X.toDualAlgHom y := by
        rw [AddMonoidAlgebra.coeff_mul_apply_right, Finsupp.sum]
        rw [Finset.sum_eq_single (0 : M)]
        · rw [neg_zero, add_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        · intro q hq hq0
          simp [AddMonoidAlgebra.coeff_single, hq0]
        · intro hnot
          have h0 : (AddMonoidAlgebra.single (0 : M) (X.toDualAlgHom y)).coeff 0 = 0 :=
            Finsupp.notMem_support_iff.mp hnot
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
          simp [h0]
      change TrivSqZeroExt.snd ((α_alg x * AddMonoidAlgebra.single (0 : M) (X.toDualAlgHom y)).coeff m) = _
      rw [hmul_single, hαx_coeff, TrivSqZeroExt.snd_mul, X.toDualAlgHom_fst, X.toDualAlgHom_snd,
        X.toDualAlgHom_fst, X.toDualAlgHom_snd, hcomm_counit x m, ite_eq_right (fun h => absurd h hm)]
      simp [fm]
    -- Both `fm` and `counit` vanish on `I_Z`, so `Lm` factors through `map mkQ mkQ`!
    have hfm_kill : I_Z.restrictScalars k ≤ LinearMap.ker fm := fun x hx => by
      rw [LinearMap.mem_ker]
      change X ((comm_univ.ofConv x).coeff m) = 0
      rw [hcomm_kills_IZ x hx, AddMonoidAlgebra.coeff_zero, zero_apply, map_zero]
    have hε_kill : I_Z.restrictScalars k ≤ LinearMap.ker (Coalgebra.counit (R := k) (A := A)) := fun x hx =>
      Submodule.IsCoideal.counit_eq_zero (I := I_Z.restrictScalars k) hx
    let fmQ : (A ⧸ I_Z.restrictScalars k) →ₗ[k] k := (I_Z.restrictScalars k).liftQ fm hfm_kill
    let εQ : (A ⧸ I_Z.restrictScalars k) →ₗ[k] k :=
      (I_Z.restrictScalars k).liftQ (Coalgebra.counit (R := k) (A := A)) hε_kill
    have hLm_fact : Lm = (Algebra.TensorProduct.lmul' k (S := k)).toLinearMap ∘ₗ
        TensorProduct.map fmQ εQ ∘ₗ
        TensorProduct.map (I_Z.restrictScalars k).mkQ (I_Z.restrictScalars k).mkQ := by
      rw [hLm_eq]; apply TensorProduct.ext'; intro x y; rfl
    rw [hLm_fact, LinearMap.comp_apply, LinearMap.comp_apply]
    have hco : (TensorProduct.map (I_Z.restrictScalars k).mkQ (I_Z.restrictScalars k).mkQ)
        (Coalgebra.comul (R := k) a) = 0 :=
      Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := I_Z.restrictScalars k) ha
    rw [hco, map_zero, map_zero]
  -- Conclude `pointDerivationKill (diagCentralizerIdeal k A φ) ⊔ pointDerivationKill I_Z = ⊤`!
  rw [eq_top_iff]
  intro X _
  obtain ⟨S, hS⟩ := exists_finset_pdDiagWeightProj_eq_zero (k := k) φ
  let S' := insert (0 : M) S
  have hS' : ∀ (D : PointDerivation k A) (m : M), m ∉ S' → pdDiagWeightProj φ m D = 0 :=
    fun D m hm => hS D m (fun h => hm (Finset.mem_insert_of_mem h))
  have hsum := pdDiagWeightProj_sum φ hS' X
  have hsplit : X = pdDiagWeightProj φ 0 X + ∑ m ∈ S'.erase 0, pdDiagWeightProj φ m X := by
    conv_lhs => rw [← hsum]
    exact (Finset.add_sum_erase S' (fun m => pdDiagWeightProj φ m X) (Finset.mem_insert_self 0 S)).symm
  rw [hsplit]
  refine Submodule.add_mem_sup (pdDiagWeightProj_zero_mem_kill φ X) ?_
  refine Submodule.sum_mem _ fun m hm => ?_
  exact hnonzero_kills_IZ X m (Finset.ne_of_mem_erase hm)

/-- **Characteristic-free surjection `C_B(D)°(k) ↠ Q(k)`**:
if `B = Spec A` is connected (`[IsDomain A]`, finite type over `k = k̄`), `Z₀ = Spec (A ⧸ I_Z)` is a
reduced closed normal subgroup containing `[B(k), B(k)]`, `Q = Spec Q_ring` (`incl : Q_ring →ₐc[k] A`)
is a connected quotient with kernel `Z₀` (`algDim (A ⧸ I_Z) + algDim Q_ring = algDim A`), and
`D = Spec (A ⧸ I_D)` is any reduced diagonalizable closed subgroup of `B`, then the identity
component `C_B(D)°` surjects onto `Q` on `k`-points! -/
theorem surj_quotient_of_diagCentralizer_identityComponent {A Q_ring M : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [CommRing Q_ring] [IsDomain Q_ring] [HopfAlgebra k Q_ring] [Algebra.FiniteType k Q_ring]
    [AddCommGroup M]
    (I_Z : Ideal A) [I_Z.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I_Z)]
    (hcomm_Z : ∀ g₁ g₂ : WithConv (A →ₐ[k] k), KillsIdeal k A I_Z ⁅g₁, g₂⁆)
    (incl : Q_ring →ₐc[k] A)
    (hker_Z : ∀ g : WithConv (A →ₐ[k] k),
      WithConv.toConv (g.ofConv.comp incl.toAlgHom) = 1 ↔ KillsIdeal k A I_Z g)
    (hdim_Q : algDim (A ⧸ I_Z) + algDim Q_ring = algDim A)
    (I_D : Ideal A) [I_D.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I_D)]
    (eD : (A ⧸ I_D) ≃ₐc[k] DiagHopf k M) :
    let I_C := centralizerIdeal k A I_D
    let I_C0 := (identityComponentIdeal k (A ⧸ I_C)).comap (Ideal.Quotient.mk I_C)
    ∀ y : WithConv (Q_ring →ₐ[k] k), ∃ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_C0 g ∧ WithConv.toConv (g.ofConv.comp incl.toAlgHom) = y := by
  classical
  intro I_C I_C0
  have _ : Algebra.FiniteType k (A ⧸ I_Z) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Z) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (A ⧸ I_C) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C) Ideal.Quotient.mk_surjective
  have hC_red : _root_.IsReduced (A ⧸ I_C) := isReduced_centralizer_of_diagEquiv I_D eD
  have hC_smooth : Algebra.FormallySmooth k (A ⧸ I_C) := by
    have _ : Algebra.Smooth k A := smooth_of_reduced_hopfAlgebra
    exact formallySmooth_centralizer_of_diagEquiv I_D eD
  let p₀ : Ideal (A ⧸ I_C) := identityComponentIdeal k (A ⧸ I_C)
  have _ : p₀.IsHopfIdeal k := isHopfIdeal_identityComponentIdeal k (A ⧸ I_C)
  have hp₀_prime : p₀.IsPrime := (identityComponentIdeal_mem_minimalPrimes k (A ⧸ I_C)).1.1
  let eC0 : (A ⧸ I_C0) ≃ₐ[k] ((A ⧸ I_C) ⧸ p₀) :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ I_C0 ((Ideal.Quotient.mkₐ k p₀).comp (Ideal.Quotient.mkₐ k I_C))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
      intro x y h
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      change Ideal.Quotient.mk I_C (a - b) ∈ p₀
      rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk I_C0 a, rfl⟩⟩
  have _ : I_C0.IsHopfIdeal k := by
    refine
      { counit_eq_zero := fun a ha => ?_
        map_mkQ_comul_eq_zero := fun a ha => ?_
        antipode_mem := fun a ha => ?_ }
    · have h1 := Submodule.IsCoideal.counit_eq_zero (I := p₀.restrictScalars k) ha
      rwa [Bialgebra.Quotient.counit_mk] at h1
    · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := p₀.restrictScalars k) ha
      change TensorProduct.map (Ideal.Quotient.mkₐ k p₀).toLinearMap (Ideal.Quotient.mkₐ k p₀).toLinearMap
        (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_C a)) = 0 at h1
      rw [Bialgebra.Quotient.comul_mk] at h1
      change TensorProduct.map (Ideal.Quotient.mkₐ k I_C0).toLinearMap (Ideal.Quotient.mkₐ k I_C0).toLinearMap
        (Coalgebra.comul (R := k) a) = 0
      apply (TensorProduct.congr eC0.toLinearEquiv eC0.toLinearEquiv).injective
      rw [map_zero]
      change (TensorProduct.map eC0.toLinearMap eC0.toLinearMap ∘ₗ
        TensorProduct.map (Ideal.Quotient.mkₐ k I_C0).toLinearMap (Ideal.Quotient.mkₐ k I_C0).toLinearMap)
        (Coalgebra.comul (R := k) a) = 0
      have hcomp2 : TensorProduct.map eC0.toLinearMap eC0.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I_C0).toLinearMap (Ideal.Quotient.mkₐ k I_C0).toLinearMap =
          TensorProduct.map (Ideal.Quotient.mkₐ k p₀).toLinearMap (Ideal.Quotient.mkₐ k p₀).toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I_C).toLinearMap (Ideal.Quotient.mkₐ k I_C).toLinearMap := by
        apply TensorProduct.ext'; intro x y; rfl
      rw [hcomp2, LinearMap.comp_apply]; exact h1
    · change Ideal.Quotient.mk I_C (HopfAlgebra.antipode k a) ∈ p₀
      rw [← HopfAlgebra.Quotient.antipode_mk]
      exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
  have _ : IsDomain (A ⧸ I_C0) := by
    have _ : IsDomain ((A ⧸ I_C) ⧸ p₀) := (Ideal.Quotient.isDomain_iff_prime p₀).mpr hp₀_prime
    exact Function.Injective.isDomain eC0.toRingEquiv.toRingHom eC0.injective
  have _ : Algebra.FiniteType k (A ⧸ I_C0) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C0) Ideal.Quotient.mk_surjective
  have hdim_C0 : algDim (A ⧸ I_C0) = algDim (A ⧸ I_C) := by
    rw [algDim_eq_of_ringEquiv eC0.toRingEquiv, algDim_quotient_identityComponentIdeal]
  -- Consider `ψ : Q_ring →ₐc[k] (A ⧸ I_C0)` and show `ker ψ = ⊥` via tangent-space dimension count!
  let mkC0 : A →ₐc[k] (A ⧸ I_C0) := Bialgebra.Quotient.mkBialgHom I_C0
  let ψ : Q_ring →ₐc[k] (A ⧸ I_C0) := mkC0.comp incl
  let Kψ : Ideal (A ⧸ I_C0) := Ideal.map ψ.toAlgHom.toRingHom
    (RingHom.ker (Bialgebra.counitAlgHom k Q_ring).toRingHom)
  have hdim_sum := algDim_eq_algDim_ker_add_algDim_image (k := k) ψ
  change algDim ((A ⧸ I_C0) ⧸ Kψ) + algDim (Q_ring ⧸ RingHom.ker ψ.toAlgHom.toRingHom) =
    algDim (A ⧸ I_C0) at hdim_sum
  -- Compare `algDim ((A ⧸ I_C0) ⧸ Kψ)` with `finrank (pointDerivationKill I_C ⊓ pointDerivationKill I_Z)`!
  let L_raw : Ideal A := I_C0 ⊔ I_Z
  let L : Ideal A := L_raw.radical
  have _ : L.IsHopfIdeal k := by
    have _ : L_raw.IsHopfIdeal k := by
      refine
        { counit_eq_zero := fun x hx => ?_
          map_mkQ_comul_eq_zero := fun x hx => ?_
          antipode_mem := fun x hx => ?_ }
      · rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        rw [map_add,
          Submodule.IsCoideal.counit_eq_zero (I := I_C0.restrictScalars k) ha,
          Submodule.IsCoideal.counit_eq_zero (I := I_Z.restrictScalars k) hb, add_zero]
      · rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        rw [map_add, map_add]
        have hfa : (TensorProduct.map (L_raw.restrictScalars k).mkQ (L_raw.restrictScalars k).mkQ)
            (Coalgebra.comul (R := k) a) = 0 := by
          let q₁ : (A ⧸ I_C0.restrictScalars k) →ₗ[k] (A ⧸ L_raw.restrictScalars k) :=
            (I_C0.restrictScalars k).liftQ (L_raw.restrictScalars k).mkQ (fun x hx =>
              (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_sup_left hx))
          have hcomp : TensorProduct.map (L_raw.restrictScalars k).mkQ (L_raw.restrictScalars k).mkQ =
              TensorProduct.map q₁ q₁ ∘ₗ
                TensorProduct.map (I_C0.restrictScalars k).mkQ (I_C0.restrictScalars k).mkQ := by
            apply TensorProduct.ext'; intro x₁ x₂; rfl
          rw [hcomp, LinearMap.comp_apply,
            Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := I_C0.restrictScalars k) ha, map_zero]
        have hfb : (TensorProduct.map (L_raw.restrictScalars k).mkQ (L_raw.restrictScalars k).mkQ)
            (Coalgebra.comul (R := k) b) = 0 := by
          let q₂ : (A ⧸ I_Z.restrictScalars k) →ₗ[k] (A ⧸ L_raw.restrictScalars k) :=
            (I_Z.restrictScalars k).liftQ (L_raw.restrictScalars k).mkQ (fun x hx =>
              (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_sup_right hx))
          have hcomp : TensorProduct.map (L_raw.restrictScalars k).mkQ (L_raw.restrictScalars k).mkQ =
              TensorProduct.map q₂ q₂ ∘ₗ
                TensorProduct.map (I_Z.restrictScalars k).mkQ (I_Z.restrictScalars k).mkQ := by
            apply TensorProduct.ext'; intro x₁ x₂; rfl
          rw [hcomp, LinearMap.comp_apply,
            Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := I_Z.restrictScalars k) hb, map_zero]
        rw [hfa, hfb, add_zero]
      · rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        rw [map_add]
        exact Submodule.add_mem_sup (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
          (Ideal.IsHopfIdeal.antipode_mem (R := k) hb)
    exact isHopfIdeal_radical (k := k) (A := A) L_raw
  have _ : _root_.IsReduced (A ⧸ L) := by
    rw [isReduced_iff]
    intro x ⟨r, hr⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have ha : a ∈ L_raw.radical.radical := ⟨r, hr⟩
    rwa [Ideal.radical_idem] at ha
  have _ : Algebra.FiniteType k (A ⧸ L) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k L) Ideal.Quotient.mk_surjective
  -- Every `k`-point of `(A ⧸ I_C0) ⧸ Kψ` kills `L`, so `L ≤ Kψ_pull.radical`, giving `algDim ((A ⧸ I_C0) ⧸ Kψ) ≤ algDim (A ⧸ L)`!
  let Kψ_pull : Ideal A := Kψ.comap (Ideal.Quotient.mk I_C0)
  have hL_le_Kψ : L ≤ Kψ_pull.radical := by
    have hL_raw_le : L_raw ≤ Kψ_pull.radical := by
      rw [sup_le_iff]
      constructor
      · intro a ha
        refine Ideal.le_radical ?_
        change Ideal.Quotient.mk I_C0 a ∈ Kψ
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact Kψ.zero_mem
      · intro a ha
        -- Check `Ideal.Quotient.mk I_C0 a` is nilpotent mod `Kψ` using Nullstellensatz on `(A ⧸ I_C0) ⧸ Kψ`!
        have _ : Algebra.FiniteType k ((A ⧸ I_C0) ⧸ Kψ) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Kψ) Ideal.Quotient.mk_surjective
        have hnil : IsNilpotent (Ideal.Quotient.mk Kψ (Ideal.Quotient.mk I_C0 a)) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
          let g : WithConv (A →ₐ[k] k) := WithConv.toConv
            ((f.comp (Ideal.Quotient.mkₐ k Kψ)).comp (Ideal.Quotient.mkₐ k I_C0))
          have hg_one : WithConv.toConv (g.ofConv.comp incl.toAlgHom) = 1 := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
            let q₀ : Q_ring := q - algebraMap k Q_ring (Coalgebra.counit (R := k) q)
            have hq₀ : q₀ ∈ RingHom.ker (Bialgebra.counitAlgHom k Q_ring).toRingHom := by
              change Coalgebra.counit (R := k) (q - algebraMap k Q_ring (Coalgebra.counit (R := k) q)) = 0
              rw [map_sub, Bialgebra.counit_algebraMap, sub_self]
            have hmemK : ψ q₀ ∈ Kψ := Ideal.mem_map_of_mem ψ.toAlgHom.toRingHom hq₀
            have h0 : g.ofConv (incl q₀) = 0 := by
              change f (Ideal.Quotient.mk Kψ (ψ q₀)) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmemK, map_zero]
            have hsub : incl q₀ = incl q - algebraMap k A (Coalgebra.counit (R := k) q) := by
              dsimp only [q₀]; rw [map_sub]
              congr 1; exact AlgHom.commutes incl.toAlgHom _
            rw [hsub, map_sub, AlgHom.commutes] at h0
            exact sub_eq_zero.mp h0
          have hg_Z : KillsIdeal k A I_Z g := (hker_Z g).mp hg_one
          exact hg_Z a ha
        obtain ⟨n, hn⟩ := hnil
        rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
        exact ⟨n, hn⟩
    have hrad := Ideal.radical_mono hL_raw_le
    rwa [Ideal.radical_idem] at hrad
  have hdim_Kψ_le_L : algDim ((A ⧸ I_C0) ⧸ Kψ) ≤ algDim (A ⧸ L) := by
    let eK : (A ⧸ Kψ_pull) ≃+* ((A ⧸ I_C0) ⧸ Kψ) :=
      RingEquiv.ofBijective
        (Ideal.Quotient.lift Kψ_pull ((Ideal.Quotient.mk Kψ).comp (Ideal.Quotient.mk I_C0))
          (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
        intro x y h
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply Ideal.Quotient.eq.mpr
        change Ideal.Quotient.mk I_C0 (a - b) ∈ Kψ
        rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
        intro z
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk Kψ_pull a, rfl⟩⟩
    rw [← algDim_eq_of_ringEquiv eK, ← algDim_quotient_radical Kψ_pull]
    let Jbar : Ideal (A ⧸ L) := Ideal.map (Ideal.Quotient.mk L) Kψ_pull.radical
    let eQ : ((A ⧸ L) ⧸ Jbar) ≃+* (A ⧸ Kψ_pull.radical) :=
      RingEquiv.ofBijective
        (Ideal.Quotient.lift Jbar (Ideal.Quotient.lift L (Ideal.Quotient.mk Kψ_pull.radical)
          (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hL_le_Kψ ha))) (by
            intro x hx
            rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
            obtain ⟨a, ha, rfl⟩ := hx
            exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
        intro x y h
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
        apply Ideal.Quotient.eq.mpr
        change Ideal.Quotient.mk L (a - b) ∈ Jbar
        exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp h), by
        intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨Ideal.Quotient.mk Jbar (Ideal.Quotient.mk L a), rfl⟩⟩
    have hJbar_ntop : Jbar ≠ ⊤ := by
      intro htop
      have h1 : (1 : A ⧸ L) ∈ Jbar := htop ▸ Submodule.mem_top
      have h0 : (1 : A ⧸ Kψ_pull.radical) = 0 := by
        have h1' := Ideal.Quotient.eq_zero_iff_mem.mpr h1
        have := congrArg eQ h1'
        simpa [eQ] using this
      -- `Kψ_pull.radical ≠ ⊤` because `1 ∈ G(k)` kills `Kψ_pull`!
      have h1_mem : (1 : A) ∈ Kψ_pull.radical := Ideal.Quotient.eq_zero_iff_mem.mp h0
      obtain ⟨n, hn⟩ := h1_mem
      rw [one_pow] at hn
      have h1_K : (1 : A ⧸ I_C0) ∈ Kψ := hn
      -- Evaluate at counit of `A ⧸ I_C0`: every element of `Kψ` has counit `0`!
      have hc0 : Coalgebra.counit (R := k) (1 : A ⧸ I_C0) = 0 := by
        have hle : Kψ ≤ RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ I_C0)).toRingHom := by
          rw [Ideal.map_le_iff_le_comap]
          intro q hq
          change Coalgebra.counit (R := k) (ψ q) = 0
          exact (LinearMap.congr_fun ψ.counit_comp q).trans hq
        exact hle h1_K
      rw [Bialgebra.counit_one] at hc0
      exact one_ne_zero hc0
    have _ : Nontrivial (A ⧸ L) := ⟨⟨1, 0, fun h10 => by
      have hc := congrArg (Coalgebra.counit (R := k) (A := A ⧸ L)) h10
      rw [Bialgebra.counit_one, map_zero] at hc
      exact one_ne_zero hc⟩⟩
    rw [← algDim_eq_of_ringEquiv eQ]
    exact algDim_quotient_le (k := k) Jbar hJbar_ntop
  -- Tangent-space dimension count!
  have hfinA : Module.Finite k (PointDerivation k (A)) := inferInstance
  have hdimA_pd := algDim_eq_finrank_pointDerivation (k := k) (A := A)
  have hfinC : Module.Finite k (PointDerivation k (A ⧸ I_C)) := inferInstance
  have hdimC_pd := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I_C)
  have hfinZ : Module.Finite k (PointDerivation k (A ⧸ I_Z)) := inferInstance
  have hdimZ_pd := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I_Z)
  have hfinL : Module.Finite k (PointDerivation k (A ⧸ L)) := inferInstance
  have hdimL_pd := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ L)
  have _ : FiniteDimensional k (PointDerivation k A) := hfinA
  let UC : Submodule k (PointDerivation k A) := pointDerivationKill (k := k) I_C
  let UZ : Submodule k (PointDerivation k A) := pointDerivationKill (k := k) I_Z
  let UL : Submodule k (PointDerivation k A) := pointDerivationKill (k := k) L
  have hUL_le : UL ≤ UC ⊓ UZ := by
    intro D hD
    have hIC_le_L : I_C ≤ L := fun a ha => Ideal.le_radical (Ideal.mem_sup_left (by
      change Ideal.Quotient.mk I_C a ∈ p₀
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact p₀.zero_mem))
    have hIZ_le_L : I_Z ≤ L := fun a ha => Ideal.le_radical (Ideal.mem_sup_right ha)
    exact ⟨fun a ha => hD a (hIC_le_L ha), fun a ha => hD a (hIZ_le_L ha)⟩
  have hsup_top : UC ⊔ UZ = ⊤ :=
    pointDerivation_sup_diagCentralizer_eq_top I_Z hcomm_Z I_D eD
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq UC UZ
  rw [hsup_top, finrank_top] at hmod
  have hUC_eq : Module.finrank k UC = algDim (A ⧸ I_C) := by
    rw [← (pointDerivationQuotEquiv I_C).finrank_eq, hdimC_pd]
  have hUZ_eq : Module.finrank k UZ = algDim (A ⧸ I_Z) := by
    rw [← (pointDerivationQuotEquiv I_Z).finrank_eq, hdimZ_pd]
  have hUL_eq : Module.finrank k UL = algDim (A ⧸ L) := by
    rw [← (pointDerivationQuotEquiv L).finrank_eq, hdimL_pd]
  have hUL_le_inf : algDim (A ⧸ L) ≤ Module.finrank k (UC ⊓ UZ : Submodule k (PointDerivation k A)) := by
    rw [← hUL_eq]; exact Submodule.finrank_mono hUL_le
  have hdim_im_ge : algDim Q_ring ≤ algDim (Q_ring ⧸ RingHom.ker ψ.toAlgHom.toRingHom) := by
    omega
  have hker_ne_top : RingHom.ker ψ.toAlgHom.toRingHom ≠ ⊤ := by
    intro htop
    have h1 : (1 : Q_ring) ∈ RingHom.ker ψ.toAlgHom.toRingHom := htop ▸ Submodule.mem_top
    have h10 : (1 : A ⧸ I_C0) = 0 := by simp [RingHom.mem_ker] at h1
    exact one_ne_zero h10
  have hdim_im_le : algDim (Q_ring ⧸ RingHom.ker ψ.toAlgHom.toRingHom) ≤ algDim Q_ring :=
    algDim_quotient_le (k := k) (RingHom.ker ψ.toAlgHom.toRingHom) hker_ne_top
  have hker_bot : RingHom.ker ψ.toAlgHom.toRingHom = ⊥ :=
    eq_bot_of_algDim_quotient_eq (k := k) hker_ne_top (le_antisymm hdim_im_le hdim_im_ge)
  -- Since `ψ : Q_ring →ₐc[k] (A ⧸ I_C0)` is injective and `A ⧸ I_C0` is a domain, `(A ⧸ I_C0)(k) ↠ Q_ring(k)`!
  intro y
  have him := image_pointsSubgroup_eq_imageClosure_of_isDomain (k := k) (ofBialgHom ψ)
  have hcom : (comorph (ofBialgHom ψ)).toAlgHom.toRingHom = ψ.toAlgHom.toRingHom :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective (specMap_comorph (ofBialgHom ψ)))
  have hker_com_bot : RingHom.ker (comorph (ofBialgHom ψ)).toAlgHom.toRingHom = ⊥ := by
    rw [hcom]; exact hker_bot
  have hy_mem : affinePointsEquiv y ∈
      (ClosedSubgroupScheme.imageClosure (ofBialgHom ψ)).pointsSubgroup (baseSpec k) := by
    rw [ClosedSubgroupScheme.imageClosure, ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
    rw [hker_com_bot]
    intro q hq; rw [Ideal.mem_bot.mp hq, map_zero]
  rw [← him] at hy_mem
  obtain ⟨pt, hpt⟩ := hy_mem
  let x : WithConv ((A ⧸ I_C0) →ₐ[k] k) := affinePointsEquiv.symm pt
  let g : WithConv (A →ₐ[k] k) := WithConv.toConv (x.ofConv.comp mkC0.toAlgHom)
  refine ⟨g, fun a ha => by
    change x.ofConv (Ideal.Quotient.mk I_C0 a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero], ?_⟩
  apply affinePointsEquiv.injective
  rw [← hpt]
  ext1
  change Spec.map (CommRingCat.ofHom (x.ofConv.comp ψ.toAlgHom).toRingHom) = pt.left ≫ (ofBialgHom ψ).left
  rw [ofBialgHom_left]
  have hpt_eq : pt.left = Spec.map (CommRingCat.ofHom x.ofConv.toRingHom) :=
    (congrArg CommaMorphism.left (affinePointsEquiv.apply_symm_apply pt)).symm
  rw [hpt_eq]
  have hcomp : Spec.map (CommRingCat.ofHom (x.ofConv.comp ψ.toAlgHom).toRingHom) =
      Spec.map (CommRingCat.ofHom x.ofConv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom ψ.toAlgHom.toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  exact hcomp

end DiagCentralizerSurjection


/-! ### 1. Connected Pullbacks and Solvable Torus Rank -/

section SolvableToriHelpers

open scoped commutatorElement

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Helper: given a `k`-bialgebra hom `f : B →ₐc[k] A`, the induced pullback group homomorphism
`G(k) →* H(k)` on `k`-points. -/
noncomputable def kPointsPullHom {B A : Type u} [CommRing B] [HopfAlgebra k B]
    [CommRing A] [HopfAlgebra k A] (f : B →ₐc[k] A) :
    WithConv (A →ₐ[k] k) →* WithConv (B →ₐ[k] k) where
  toFun g := WithConv.toConv (g.ofConv.comp f.toAlgHom)
  map_one' := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    exact LinearMap.congr_fun f.counit_comp b
  map_mul' g₁ g₂ := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    have h1 := LinearMap.congr_fun f.map_comp_comul b
    simp only [LinearMap.comp_apply] at h1
    change (TensorProduct.map f.toLinearMap f.toLinearMap) (Coalgebra.comul (R := k) b) =
      Coalgebra.comul (R := k) (f b) at h1
    change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
      (Coalgebra.comul (R := k) (f b))) =
      (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map (g₁.ofConv.comp f.toAlgHom)
        (g₂.ofConv.comp f.toAlgHom)) (Coalgebra.comul (R := k) b))
    rw [← h1]
    have h2 : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
        (TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap ∘ₗ
          TensorProduct.map f.toLinearMap f.toLinearMap) =
        (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
          TensorProduct.map (g₁.ofConv.comp f.toAlgHom).toLinearMap
            (g₂.ofConv.comp f.toAlgHom).toLinearMap := by
      apply TensorProduct.ext'; intro x y; rfl
    exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) b)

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
    IsSplitTorus k ((Spec ↧B).asOver (Spec ↧k)) := by
  let eHopf : CommHopfAlgCat.of k B ≅ CommHopfAlgCat.of k (DiagHopf k (DiagM.{u} r)) :=
    CommHopfAlgCat.isoMk eBialg
  let eIso : ((Spec ↧B).asOver (Spec ↧k)) ≅ SplitTorus k r :=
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
  -- Identity component `I₀` of `A ⧸ I_H`!
  let p₀ := identityComponentIdeal k (A ⧸ I_H)
  let I₀ := p₀.comap (Ideal.Quotient.mk I_H)
  have ⟨hI₀_hopf, hI₀_dom, hIH_le_I₀, _, hI₀_le_of_prime⟩ :=
    identityComponentPull_properties (k := k) I_H
  have _ : Algebra.FiniteType k (A ⧸ I₀) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I₀) Ideal.Quotient.mk_surjective
  -- `I_H ≤ I_Z` and therefore `I₀ ≤ I_Z`!
  have hIH_le_IZ : I_H ≤ I_Z := by
    have hraw_le : I_raw ≤ I_Z := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      -- `incl b` vanishes at every `k`-point of `A ⧸ I_Z`, hence is nilpotent mod `I_Z`, hence `∈ I_Z`!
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
  -- Build the induced bialgebra hom `φ₀ : (Abar ⧸ I_Hbar) →ₐc[k] (A ⧸ I₀)` and prove `ker φ₀ = ⊥`!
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
    -- Cover `H(k)` by finitely many cosets of `H°(k)` using `finite_quotient_identityComponent`!
    have hfin_q := finite_quotient_identityComponent (k := k) (A := A ⧸ I_H)
    have _ : Fintype (Points ((Spec ↧(A ⧸ I_H)).asOver (Spec ↧k)) (baseSpec k) ⧸
        (identityComponent k (A ⧸ I_H)).pointsSubgroup (baseSpec k)) := Fintype.ofFinite _
    choose rep hrep using fun q : Points ((Spec ↧(A ⧸ I_H)).asOver (Spec ↧k)) (baseSpec k) ⧸
        (identityComponent k (A ⧸ I_H)).pointsSubgroup (baseSpec k) => Quotient.exists_rep q
    -- For each coset `q`, push `rep q` to a `k`-point `r q` of `Abar ⧸ I_Hbar`!
    let repH : _ → WithConv ((Abar ⧸ I_Hbar) →ₐ[k] k) := fun q =>
      let u := affinePointsEquiv.symm (rep q)
      let g : WithConv (A →ₐ[k] k) := WithConv.toConv (u.ofConv.comp (Ideal.Quotient.mkₐ k I_H))
      have hgH : KillsIdeal k A I_H g := fun a ha => by
        change u.ofConv (Ideal.Quotient.mk I_H a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
      WithConv.toConv (Ideal.Quotient.liftₐ I_Hbar (kPointsPullHom (k := k) incl g).ofConv ((hkills g).mp hgH))
    -- The product `∏ q, leftTransAlgHom (repH q)⁻¹ x` vanishes at EVERY `k`-point of `Abar ⧸ I_Hbar`!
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
      let q₀ : Points ((Spec ↧(A ⧸ I_H)).asOver (Spec ↧k)) (baseSpec k) ⧸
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
      -- Show `y_alg (leftTransAlgHom (repH q₀)⁻¹ x) = 0`!
      dsimp only [prodX]
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
      have h1 := AlgHom.congr_fun (comp_leftTransAlgHom (k := k) (A := Abar ⧸ I_Hbar) y (repH q₀)⁻¹) x
      change y.ofConv (leftTransAlgHom (repH q₀)⁻¹ x) = ((repH q₀)⁻¹ * y).ofConv x at h1
      change y.ofConv (leftTransAlgHom (repH q₀)⁻¹ x) = 0
      rw [h1]
      -- Identify `(repH q₀)⁻¹ * y` with the pushforward along `φ₀` of the point of `A ⧸ I₀`!
      let w0 : WithConv ((A ⧸ I₀) →ₐ[k] k) := WithConv.toConv
        (Ideal.Quotient.liftₐ I₀
          (((affinePointsEquiv.symm (rep q₀))⁻¹ * u).ofConv.comp (Ideal.Quotient.mkₐ k I_H))
          (fun a ha => hkill_p₀ (Ideal.Quotient.mk I_H a) ha))
      have hw0_eq : kPointsPullHom (k := k) φ₀ w0 = (repH q₀)⁻¹ * y := by
        -- Compare on generators `Ideal.Quotient.mk I_Hbar b`!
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
  -- Therefore `φ₀` induces a surjection `H°(k) ↠ H̄(k)`!
  have hφ₀_surj : Function.Surjective (kPointsPullHom (k := k) φ₀) :=
    kPointsPullHom_surjective_of_injective φ₀ hφ₀_inj
  -- Conclude `H(k) = H°(k)`, hence `I_H = I₀`, hence `IsDomain (A ⧸ I_H)`!
  have hI₀_eq_IH : I₀ = I_H := by
    apply le_antisymm
    · intro a ha
      -- Show `Ideal.Quotient.mk I_H a` vanishes at every `k`-point of `A ⧸ I_H`!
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
  -- Dimension formula: `algDim (A ⧸ I_H) = algDim (A ⧸ I_Z) + algDim (Abar ⧸ I_Hbar)`!
  have hdim_H : algDim (A ⧸ I_H) = algDim (A ⧸ I_Z) + algDim (Abar ⧸ I_Hbar) := by
    let K := Ideal.map φ₀.toAlgHom.toRingHom (RingHom.ker (Bialgebra.counitAlgHom k (Abar ⧸ I_Hbar)).toRingHom)
    have hsum := algDim_eq_algDim_ker_add_algDim_image (k := k) φ₀
    change algDim ((A ⧸ I₀) ⧸ K) + algDim ((Abar ⧸ I_Hbar) ⧸ RingHom.ker φ₀.toAlgHom.toRingHom) =
      algDim (A ⧸ I₀) at hsum
    have hker_bot : RingHom.ker φ₀.toAlgHom.toRingHom = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp hφ₀_inj
    have hdim_im : algDim ((Abar ⧸ I_Hbar) ⧸ RingHom.ker φ₀.toAlgHom.toRingHom) = algDim (Abar ⧸ I_Hbar) := by
      rw [hker_bot]; exact algDim_eq_of_ringEquiv (RingEquiv.quotientBot _)
    -- Show `K.radical = Ideal.map (Ideal.Quotient.mk I₀) I_Z`, so `algDim ((A ⧸ I₀) ⧸ K) = algDim (A ⧸ I_Z)`!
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
    (hT : IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)))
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

/-- **Torus rank bound and maximality characterization in a connected solvable group `B = Spec A`**:
for any torus `T = Spec (A ⧸ I_T)` in `B` and any split torus quotient `(Q, incl)` with kernel
`B_u`:
1. `algDim (A ⧸ I_T) ≤ algDim Q = algDim A - algDim (A ⧸ unipotentPartIdeal k A)`.
2. If `algDim (A ⧸ I_T) = algDim Q`, then `T(k) → Q(k)` is **bijective**, `B(k) = T(k) · B_u(k)`,
   and every semisimple element `s ∈ B(k)` commuting with `T(k)` lies in `T(k)`! -/
theorem torus_rank_bound_and_bijection_of_solvable {A Q : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [CommRing Q] [IsDomain Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]
    (incl : Q →ₐc[k] A)
    (hπ_ker : ∀ g : WithConv (A →ₐ[k] k), kPointsPullHom (k := k) incl g = 1 ↔ IsUnipotentPoint g)
    (I_T : Ideal A) [I_T.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k))) :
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
  -- Every `k`-point of `(A ⧸ I_T) ⧸ K` is BOTH semisimple and unipotent, hence `= 1`, so `algDim ((A ⧸ I_T) ⧸ K) = 0`!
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
`algDim B̄ < algDim B` and the SAME torus rank `algDim B̄ - algDim B̄_u = algDim B - algDim B_u`. -/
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
  -- Define `I_Z0` as the pullback of `vanishingIdeal k (A ⧸ Iu) ⁅⊤, ⊤⁆`!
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
  -- Non-commutativity of `B_u` gives `0 < algDim (A ⧸ I_Z0)`; solvability of `B_u` gives `algDim (A ⧸ I_Z0) < algDim (A ⧸ Iu)`!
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
  -- Normality of `I_Z0` in `B(k)` (conjugating by `g` induces an automorphism of `B_u`, preserving `ΓU`!).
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
  -- Form the quotient `Abar = B / Z₀`!
  obtain ⟨Abar, _, _, _, _, incl, hincl_inj, hπ_surj, hπ_ker, hdim_sum⟩ :=
    exists_affine_quotient_of_normal (k := k) (A := A) I_Z0 hZ0_norm
  have hAbar_dom : IsDomain Abar := Function.Injective.isDomain incl.toAlgHom.toRingHom hincl_inj
  have hπ_surj' : Function.Surjective (kPointsPullHom (k := k) incl) := hπ_surj
  have hAbar_solv : Group.IsSolvable (WithConv (Abar →ₐ[k] k)) :=
    Group.isSolvable_of_surjective hπ_surj'
  have hdim_eq : algDim (A ⧸ I_Z0) + algDim Abar = algDim A := hdim_sum
  have hAbar_lt : algDim Abar < algDim A := by omega
  -- Show `algDim (Abar ⧸ unipotentPartIdeal k Abar) + algDim (A ⧸ I_Z0) = algDim (A ⧸ Iu)`!
  have ⟨hIuBar_hopf, _, hIuBar_kills, _, _, _, _⟩ :=
    unipotentPartIdeal_properties_of_solvable (k := k) (A := Abar) hAbar_solv
  have hIuBar_dom : IsDomain (Abar ⧸ unipotentPartIdeal k Abar) :=
    isDomain_unipotentPartIdeal_of_solvable hAbar_solv
  let IuBar := unipotentPartIdeal k Abar
  have ⟨_, _, hpull_kills, hpull_dim⟩ :=
    pullback_connected_of_connected_kernel incl hπ_surj' I_Z0 hπ_ker IuBar
  -- Show the pullback of `IuBar` equals `Iu` (both radical with the exact same `k`-points: `u` unipotent ↔ `π(u)` unipotent)!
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

/-! ### 2. Existence of Maximal Tori Containing Any Diagonalizable Subgroup -/

section SolvableMaximalToriExistence

open scoped commutatorElement

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Existence of maximal tori in connected solvable groups (containing any reduced
diagonalizable closed subgroup)**:
let `B = Spec A` be a connected solvable linear algebraic group over `k = k̄`, and let
`D = Spec (A ⧸ I_D)` be ANY reduced diagonalizable closed subgroup (`(A ⧸ I_D) ≃ₐc[k] DiagHopf k M`).
Then there exists a split torus `T = Spec (A ⧸ I_T)` (`I_T.IsHopfIdeal k`, `IsDomain (A ⧸ I_T)`,
`IsSplitTorus k (Spec (A ⧸ I_T))`) containing `D` (`I_T ≤ I_D`) of dimension
`algDim (A ⧸ I_T) = algDim A - algDim (A ⧸ unipotentPartIdeal k A)`. -/
theorem exists_maximalTorus_contains_diag_of_solvable {A M : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A] [AddCommGroup M]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (I_D : Ideal A) [I_D.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I_D)]
    (eD : (A ⧸ I_D) ≃ₐc[k] DiagHopf k M) :
    ∃ (I_T : Ideal A) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_T)),
      IsSplitTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)) ∧
      I_T ≤ I_D ∧
      algDim (A ⧸ I_T) = algDim A - algDim (A ⧸ unipotentPartIdeal k A) := by
  classical
  -- Strong induction on `N = algDim A`.
  suffices hind : ∀ (N : ℕ) (A : Type u) [CommRing A] [IsDomain A] [HopfAlgebra k A]
      [Algebra.FiniteType k A], algDim A = N →
      Group.IsSolvable (WithConv (A →ₐ[k] k)) →
      ∀ (M : Type u) [AddCommGroup M] (I_D : Ideal A) [I_D.IsHopfIdeal k]
        [_root_.IsReduced (A ⧸ I_D)],
        ((A ⧸ I_D) ≃ₐc[k] DiagHopf k M) →
        ∃ (I_T : Ideal A) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_T)),
          IsSplitTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)) ∧
          I_T ≤ I_D ∧
          algDim (A ⧸ I_T) = algDim A - algDim (A ⧸ unipotentPartIdeal k A) by
    exact hind (algDim A) A rfl hsolv M I_D eD
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A _ _ _ _ hdim hsolv M _ I_D _ _ eD
    have ih' : ∀ (B : Type u) [CommRing B] [IsDomain B] [HopfAlgebra k B] [Algebra.FiniteType k B],
        algDim B < algDim A → Group.IsSolvable (WithConv (B →ₐ[k] k)) →
        ∀ (M' : Type u) [AddCommGroup M'] (I_D' : Ideal B) [I_D'.IsHopfIdeal k]
          [_root_.IsReduced (B ⧸ I_D')],
          ((B ⧸ I_D') ≃ₐc[k] DiagHopf k M') →
          ∃ (I_T : Ideal B) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (B ⧸ I_T)),
            IsSplitTorus k ((Spec ↧(B ⧸ I_T)).asOver (Spec ↧k)) ∧
            I_T ≤ I_D' ∧
            algDim (B ⧸ I_T) = algDim B - algDim (B ⧸ unipotentPartIdeal k B) :=
      fun B _ _ _ _ hlt => ih (algDim B) (hdim ▸ hlt) B rfl
    have hD_ss : ∀ d : WithConv (A →ₐ[k] k), KillsIdeal k A I_D d → IsSemisimplePoint d := by
      intro d hd
      let φD : A →ₐc[k] DiagHopf k M := eD.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_D)
      let x : WithConv (DiagHopf k M →ₐ[k] k) := WithConv.toConv
        ((Ideal.Quotient.liftₐ I_D d.ofConv hd).comp eD.symm.toAlgEquiv.toAlgHom)
      have hx_ss : IsSemisimplePoint x := isSemisimplePoint_diagHopf x
      have hd_eq : d = kPointsPullHom (k := k) φD x := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        change d.ofConv a = (Ideal.Quotient.liftₐ I_D d.ofConv hd) (eD.symm (eD (Ideal.Quotient.mk I_D a)))
        rw [eD.symm_apply_apply]; rfl
      rw [hd_eq]
      exact isSemisimplePoint_kPointsPullHom φD hx_ss
    have hD_comm : ∀ d₁ d₂ : WithConv (A →ₐ[k] k), KillsIdeal k A I_D d₁ → KillsIdeal k A I_D d₂ →
        d₁ * d₂ = d₂ * d₁ := by
      intro d₁ d₂ hd₁ hd₂
      let φD : A →ₐc[k] DiagHopf k M := eD.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_D)
      let x₁ : WithConv (DiagHopf k M →ₐ[k] k) := WithConv.toConv
        ((Ideal.Quotient.liftₐ I_D d₁.ofConv hd₁).comp eD.symm.toAlgEquiv.toAlgHom)
      let x₂ : WithConv (DiagHopf k M →ₐ[k] k) := WithConv.toConv
        ((Ideal.Quotient.liftₐ I_D d₂.ofConv hd₂).comp eD.symm.toAlgEquiv.toAlgHom)
      have hx_comm : x₁ * x₂ = x₂ * x₁ := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro f
        induction f using AddMonoidAlgebra.induction_on with
        | of v =>
          change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₁.ofConv x₂.ofConv)
            (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v (1 : k)))) =
            (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₂.ofConv x₁.ofConv)
              (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v (1 : k))))
          rw [AddMonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
            TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply]
          simp [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | smul c a ha => rw [map_smul, map_smul, ha]
      have h1 : d₁ = kPointsPullHom (k := k) φD x₁ := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        change d₁.ofConv a = (Ideal.Quotient.liftₐ I_D d₁.ofConv hd₁) (eD.symm (eD (Ideal.Quotient.mk I_D a)))
        rw [eD.symm_apply_apply]; rfl
      have h2 : d₂ = kPointsPullHom (k := k) φD x₂ := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        change d₂.ofConv a = (Ideal.Quotient.liftₐ I_D d₂.ofConv hd₂) (eD.symm (eD (Ideal.Quotient.mk I_D a)))
        rw [eD.symm_apply_apply]; rfl
      rw [h1, h2, ← map_mul, ← map_mul, hx_comm]
    -- Split by commutativity of `B(k)`:
    by_cases hcomm : ∀ g h : WithConv (A →ₐ[k] k), g * h = h * g
    · -- **Case 0: `B(k)` is commutative!**
      obtain ⟨πs, πu, hπs, hπu, _, _, _, _, ⟨eProd⟩⟩ :=
        comm_semisimple_unipotent_decomp (k := k) (A := A) hcomm
      let Is := RingHom.ker πs.toAlgHom.toRingHom
      let Iu_c := RingHom.ker πu.toAlgHom.toRingHom
      have _ : Is.IsHopfIdeal k := isHopfIdeal_ker_bialgHom πs
      have _ : Iu_c.IsHopfIdeal k := isHopfIdeal_ker_bialgHom πu
      have _ : Algebra.FiniteType k (A ⧸ Is) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Is) Ideal.Quotient.mk_surjective
      have _ : Algebra.FiniteType k (A ⧸ Iu_c) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iu_c) Ideal.Quotient.mk_surjective
      have hdom_prod : IsDomain (TensorProduct k (A ⧸ Is) (A ⧸ Iu_c)) :=
        Function.Injective.isDomain eProd.symm.toAlgEquiv.toRingEquiv.toRingHom eProd.symm.injective
      have hdom_s : IsDomain (A ⧸ Is) := by
        let ι₁ : (A ⧸ Is) →+* (TensorProduct k (A ⧸ Is) (A ⧸ Iu_c)) :=
          (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A ⧸ Is) (B := A ⧸ Iu_c)).toRingHom
        have hinj : Function.Injective ι₁ := fun x y hxy => by
          let ev : (TensorProduct k (A ⧸ Is) (A ⧸ Iu_c)) →ₐ[k] (A ⧸ Is) :=
            Algebra.TensorProduct.lift (AlgHom.id k (A ⧸ Is))
              ((Algebra.ofId k (A ⧸ Is)).comp (Bialgebra.counitAlgHom k (A ⧸ Iu_c)))
              (fun _ _ => Commute.all _ _)
          simpa [ι₁, ev, Bialgebra.counit_one] using congrArg ev hxy
        exact Function.Injective.isDomain ι₁ hinj
      have hdom_u : IsDomain (A ⧸ Iu_c) := by
        let ι₂ : (A ⧸ Iu_c) →+* (TensorProduct k (A ⧸ Is) (A ⧸ Iu_c)) :=
          (Algebra.TensorProduct.includeRight (R := k) (A := A ⧸ Is) (B := A ⧸ Iu_c)).toRingHom
        have hinj : Function.Injective ι₂ := fun x y hxy => by
          let ev : (TensorProduct k (A ⧸ Is) (A ⧸ Iu_c)) →ₐ[k] (A ⧸ Iu_c) :=
            Algebra.TensorProduct.lift
              ((Algebra.ofId k (A ⧸ Iu_c)).comp (Bialgebra.counitAlgHom k (A ⧸ Is)))
              (AlgHom.id k (A ⧸ Iu_c)) (fun _ _ => Commute.all _ _)
          simpa [ι₂, ev, Bialgebra.counit_one] using congrArg ev hxy
        exact Function.Injective.isDomain ι₂ hinj
      have hdim_sum : algDim A = algDim (A ⧸ Is) + algDim (A ⧸ Iu_c) := by
        rw [algDim_eq_of_ringEquiv eProd.toAlgEquiv.toRingEquiv, algDim_tensorProduct]
      -- Show `Iu_c = unipotentPartIdeal k A`!
      have hIuc_eq : Iu_c = unipotentPartIdeal k A := by
        apply le_antisymm
        · intro a ha g hg
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hπu g)) a
          change g.ofConv (πu a) = (jordanUnipotent g).ofConv a at h1
          rw [show πu a = 0 from ha, map_zero, ← hg] at h1
          exact h1.symm
        · intro a ha
          have hnil : IsNilpotent (Ideal.Quotient.mk Iu_c a) := by
            refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
            let g : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k Iu_c))
            have hgu : IsUnipotentPoint g := by
              -- `πu` is idempotent mod `Iu_c`: `g ∘ πu = g` since `πu(πu x - x) = 0`!
              have hπu_idem : ∀ x : A, πu x - x ∈ Iu_c := by
                intro x; change πu (πu x - x) = 0; rw [map_sub, sub_eq_zero]
                have hnil' : IsNilpotent (πu (πu x) - πu x) :=
                  isNilpotent_of_forall_algHom_eq_zero (k := k) fun z => by
                    rw [map_sub, sub_eq_zero]
                    have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hπu (WithConv.toConv z))) (πu x)
                    have h2 := AlgHom.congr_fun (congrArg WithConv.ofConv
                      (hπu (WithConv.toConv (z.comp πu.toAlgHom)))) x
                    change z (πu (πu x)) = (jordanUnipotent (WithConv.toConv z)).ofConv (πu x) at h1
                    change (WithConv.toConv (z.comp πu.toAlgHom)).ofConv (πu x) =
                      (jordanUnipotent (WithConv.toConv (z.comp πu.toAlgHom))).ofConv x at h2
                    rw [hπu (WithConv.toConv z), ← isUnipotentPoint_jordanUnipotent] at h2
                    have h3 := AlgHom.congr_fun (congrArg WithConv.ofConv (hπu (WithConv.toConv z))) x
                    change z (πu x) = (jordanUnipotent (WithConv.toConv z)).ofConv x at h3
                    rw [← h3] at h2
                    exact h1.trans h2
                exact sub_eq_zero.mp hnil'.eq_zero
              have hgeq : WithConv.toConv (g.ofConv.comp πu.toAlgHom) = g := by
                apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
                have h0 : f (Ideal.Quotient.mk Iu_c (πu x - x)) = 0 := by
                  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hπu_idem x), map_zero]
                rw [map_sub, map_sub, sub_eq_zero] at h0; exact h0
              exact hgeq.symm.trans (hπu g)
            exact ha g hgu
          exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
      -- Show `A ⧸ Is` is a split torus!
      have hIs_torus : IsSplitTorus k ((Spec ↧(A ⧸ Is)).asOver (Spec ↧k)) := by
        refine isSplitTorus_of_comm_connected_semisimple (fun x₁ x₂ => ?_) (fun x => ?_)
        · let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom Is)
          have hinj : Function.Injective emb := fun u v h => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact AlgHom.congr_fun (congrArg WithConv.ofConv h) a
          apply hinj; rw [map_mul, map_mul, hcomm]
        · let mkIs : A →ₐc[k] (A ⧸ Is) := Bialgebra.Quotient.mkBialgHom Is
          let g := kPointsPullHom (k := k) mkIs x
          have hgs : IsSemisimplePoint g := by
            have hπs_idem : ∀ a : A, πs a - a ∈ Is := by
              intro a; change πs (πs a - a) = 0; rw [map_sub, sub_eq_zero]
              have hnil' : IsNilpotent (πs (πs a) - πs a) :=
                isNilpotent_of_forall_algHom_eq_zero (k := k) fun z => by
                  rw [map_sub, sub_eq_zero]
                  have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hπs (WithConv.toConv z))) (πs a)
                  have h2 := AlgHom.congr_fun (congrArg WithConv.ofConv
                    (hπs (WithConv.toConv (z.comp πs.toAlgHom)))) a
                  change z (πs (πs a)) = (jordanSemisimple (WithConv.toConv z)).ofConv (πs a) at h1
                  change (WithConv.toConv (z.comp πs.toAlgHom)).ofConv (πs a) =
                    (jordanSemisimple (WithConv.toConv (z.comp πs.toAlgHom))).ofConv a at h2
                  rw [hπs (WithConv.toConv z), ← isSemisimplePoint_jordanSemisimple] at h2
                  have h3 := AlgHom.congr_fun (congrArg WithConv.ofConv (hπs (WithConv.toConv z))) a
                  change z (πs a) = (jordanSemisimple (WithConv.toConv z)).ofConv a at h3
                  rw [← h3] at h2
                  exact h1.trans h2
              exact sub_eq_zero.mp hnil'.eq_zero
            have hgeq : WithConv.toConv (g.ofConv.comp πs.toAlgHom) = g := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
              have h0 : x.ofConv (Ideal.Quotient.mk Is (πs a - a)) = 0 := by
                rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hπs_idem a), map_zero]
              rw [map_sub, map_sub, sub_eq_zero] at h0; exact h0
            exact hgeq.symm.trans (hπs g)
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (jordan_map_bialgHom mkIs x).1) a
          change (jordanSemisimple g).ofConv a = (jordanSemisimple x).ofConv (Ideal.Quotient.mk Is a) at h1
          rw [← hgs] at h1; exact h1
      -- Show `Is ≤ I_D` (every `k`-point of `A ⧸ I_D` is semisimple, hence kills `Is`)!
      have hIs_le_ID : Is ≤ I_D := by
        intro a ha
        have _ : Algebra.FiniteType k (A ⧸ I_D) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_D) Ideal.Quotient.mk_surjective
        have hnil : IsNilpotent (Ideal.Quotient.mk I_D a) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
          let d : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_D))
          have hdD : KillsIdeal k A I_D d := fun x hx => by
            change f (Ideal.Quotient.mk I_D x) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
          have hd_ss : IsSemisimplePoint d := hD_ss d hdD
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hπs d)) a
          change d.ofConv (πs a) = (jordanSemisimple d).ofConv a at h1
          rw [show πs a = 0 from ha, map_zero, ← hd_ss] at h1
          exact h1.symm
        exact Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ hnil)
      refine ⟨Is, inferInstance, hdom_s, hIs_torus, hIs_le_ID, ?_⟩
      rw [← hIuc_eq]; omega
    · -- `B(k)` is NOT commutative! Split by commutativity of `B_u(k)`:
      by_cases hBu_comm : ∀ u₁ u₂ : WithConv (A →ₐ[k] k),
          IsUnipotentPoint u₁ → IsUnipotentPoint u₂ → u₁ * u₂ = u₂ * u₁
      · -- **Case 2: `B(k)` is non-commutative, `B_u(k)` IS commutative!**
        have ⟨hIu_dom, Q, _, hQ_dom, _, _, incl, _, _, _, hπ_surj, hπ_ker, hdim_Q⟩ :=
          isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
        have ⟨hIu_hopf, hIu_red, hIu_kills, _, _, _, hIu_comm⟩ :=
          unipotentPartIdeal_properties_of_solvable (k := k) (A := A) hsolv
        let Iu := unipotentPartIdeal k A
        -- Find a reduced diagonalizable `D'` NOT central in `B(k)`!
        have hex_D' : ∃ (M' : Type u) (_ : AddCommGroup M') (I_D' : Ideal A) (_ : I_D'.IsHopfIdeal k)
            (_ : _root_.IsReduced (A ⧸ I_D')),
            Nonempty ((A ⧸ I_D') ≃ₐc[k] DiagHopf k M') ∧
            (∃ d' g : WithConv (A →ₐ[k] k), KillsIdeal k A I_D' d' ∧ d' * g ≠ g * d') ∧
            (∀ d : WithConv (A →ₐ[k] k), KillsIdeal k A I_D d →
              ∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A (centralizerIdeal k A I_D') x → d * x = x * d) := by
          by_cases hD_cent : ∀ d g : WithConv (A →ₐ[k] k), KillsIdeal k A I_D d → d * g = g * d
          · -- `D` is central in `B(k)`: pick a non-central semisimple `s' ∈ B(k)`!
            have hex_s' : ∃ s' g : WithConv (A →ₐ[k] k), IsSemisimplePoint s' ∧ s' * g ≠ g * s' := by
              by_contra hall
              push Not at hall
              apply hcomm
              intro g₁ g₂
              have h1 := jordan_mul g₁; have h2 := jordan_mul g₂
              have hs₁ : ∀ x, jordanSemisimple g₁ * x = x * jordanSemisimple g₁ :=
                fun x => hall (jordanSemisimple g₁) x (isSemisimplePoint_jordanSemisimple g₁)
              have hs₂ : ∀ x, jordanSemisimple g₂ * x = x * jordanSemisimple g₂ :=
                fun x => hall (jordanSemisimple g₂) x (isSemisimplePoint_jordanSemisimple g₂)
              have hu_comm : jordanUnipotent g₁ * jordanUnipotent g₂ = jordanUnipotent g₂ * jordanUnipotent g₁ :=
                hBu_comm _ _ (isUnipotentPoint_jordanUnipotent g₁) (isUnipotentPoint_jordanUnipotent g₂)
              rw [h1, h2]
              calc jordanSemisimple g₁ * jordanUnipotent g₁ * (jordanSemisimple g₂ * jordanUnipotent g₂)
                  = jordanSemisimple g₁ * (jordanUnipotent g₁ * jordanSemisimple g₂) * jordanUnipotent g₂ := by group
                _ = jordanSemisimple g₁ * (jordanSemisimple g₂ * jordanUnipotent g₁) * jordanUnipotent g₂ := by
                    rw [← hs₂ (jordanUnipotent g₁)]
                _ = (jordanSemisimple g₁ * jordanSemisimple g₂) * (jordanUnipotent g₁ * jordanUnipotent g₂) := by group
                _ = (jordanSemisimple g₂ * jordanSemisimple g₁) * (jordanUnipotent g₂ * jordanUnipotent g₁) := by
                    rw [hs₁ (jordanSemisimple g₂), hu_comm]
                _ = jordanSemisimple g₂ * (jordanSemisimple g₁ * jordanUnipotent g₂) * jordanUnipotent g₁ := by group
                _ = jordanSemisimple g₂ * (jordanUnipotent g₂ * jordanSemisimple g₁) * jordanUnipotent g₁ := by
                    rw [hs₁ (jordanUnipotent g₂)]
                _ = jordanSemisimple g₂ * jordanUnipotent g₂ * (jordanSemisimple g₁ * jordanUnipotent g₁) := by group
            obtain ⟨s', g₀, hs'_ss, hne_s'⟩ := hex_s'
            have ⟨hID'_hopf, hID'_red, ⟨M', _, _, ⟨eD'⟩⟩, hs'_kills, _, _⟩ :=
              exists_diagHopf_of_comm_semisimple_set (k := k) (A := A) ({s'} : Set _)
                (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact hs'_ss)
            refine ⟨M', inferInstance, vanishingIdeal k A (Subgroup.closure {s'}), hID'_hopf, hID'_red,
              ⟨eD'⟩, ⟨s', g₀, hs'_kills s' rfl, hne_s'⟩, fun d hd x _ => hD_cent d x hd⟩
          · push Not at hD_cent
            obtain ⟨d₀, g₀, hd₀, hne_d₀⟩ := hD_cent
            refine ⟨M, inferInstance, I_D, inferInstance, inferInstance, ⟨eD⟩, ⟨d₀, g₀, hd₀, hne_d₀⟩, ?_⟩
            intro d hd x hx
            have h1 := (killsIdeal_centralizerIdeal_kPoints_iff (k := k) (A := A) I_D x).mp hx d hd
            calc d * x = (x * d * x⁻¹) * x := by rw [h1]
              _ = x * d := by group
        obtain ⟨M', _, I_D', _, _, ⟨eD'⟩, ⟨d₀, g₀, hd₀_kills, hd₀_nc⟩, hD_comm_C⟩ := hex_D'
        let I_C := centralizerIdeal k A I_D'
        let I_C0 := (identityComponentIdeal k (A ⧸ I_C)).comap (Ideal.Quotient.mk I_C)
        have hC_red : _root_.IsReduced (A ⧸ I_C) := isReduced_centralizer_of_diagEquiv I_D' eD'
        have ⟨hIC0_hopf, hIC0_dom, hIC_le_IC0, hdim_C0, _⟩ :=
          identityComponentPull_properties (k := k) I_C
        have _ : Algebra.FiniteType k (A ⧸ I_C0) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C0) Ideal.Quotient.mk_surjective
        -- `I_C ≠ ⊥` (since `g₀` does not commute with `d₀`), so `algDim (A ⧸ I_C0) < algDim A`!
        have hIC_ne_bot : I_C ≠ ⊥ := by
          intro hbot
          have hg₀_kills : KillsIdeal k A I_C g₀ := fun a ha => by
            rw [hbot, Ideal.mem_bot] at ha; rw [ha, map_zero]
          have h1 := (killsIdeal_centralizerIdeal_kPoints_iff (k := k) (A := A) I_D' g₀).mp hg₀_kills d₀ hd₀_kills
          apply hd₀_nc
          calc d₀ * g₀ = (g₀ * d₀ * g₀⁻¹) * g₀ := by rw [h1]
            _ = g₀ * d₀ := by group
        have hIC_ne_top : I_C ≠ ⊤ := by
          intro htop
          have h1 : (1 : A) ∈ I_C := htop ▸ Submodule.mem_top
          have hc0 := Submodule.IsCoideal.counit_eq_zero (I := I_C.restrictScalars k) h1
          rw [Bialgebra.counit_one] at hc0; exact one_ne_zero hc0
        have hC0_lt : algDim (A ⧸ I_C0) < algDim A := by
          rw [hdim_C0]; exact algDim_quotient_lt_of_ne_bot (k := k) hIC_ne_bot hIC_ne_top
        -- By Section 2 (`surj_quotient_of_diagCentralizer_identityComponent`), `C_B(D')°(k) ↠ Q(k)`!
        have hsurj_C0 := surj_quotient_of_diagCentralizer_identityComponent
          Iu (fun g₁ g₂ => (hIu_kills _).mpr (hIu_comm g₁ g₂)) incl
          (fun g => by rw [hπ_ker g, hIu_kills g]) hdim_Q I_D' eD'
        -- Show `algDim (A ⧸ I_C0) - algDim ((A ⧸ I_C0) ⧸ unipotentPartIdeal k (A ⧸ I_C0)) = algDim Q`!
        let mkC0 : A →ₐc[k] (A ⧸ I_C0) := Bialgebra.Quotient.mkBialgHom I_C0
        let ψ : Q →ₐc[k] (A ⧸ I_C0) := mkC0.comp incl
        have hC0_solv : Group.IsSolvable (WithConv ((A ⧸ I_C0) →ₐ[k] k)) := by
          have hinj : Function.Injective (kPointsPullHom (k := k) mkC0) := fun x y h => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact AlgHom.congr_fun (congrArg WithConv.ofConv h) a
          exact Group.isSolvable_of_isSolvable_injective hinj
        have hC0_rank : algDim (A ⧸ I_C0) - algDim ((A ⧸ I_C0) ⧸ unipotentPartIdeal k (A ⧸ I_C0)) =
            algDim Q := by
          have hψ_surj : Function.Surjective (kPointsPullHom (k := k) ψ) := by
            intro y
            obtain ⟨g, hgC0, hgy⟩ := hsurj_C0 y
            refine ⟨WithConv.toConv (Ideal.Quotient.liftₐ I_C0 g.ofConv hgC0), ?_⟩
            rw [← hgy]; apply WithConv.ofConv_injective; apply AlgHom.ext; intro q; rfl
          have hψ_inj : Function.Injective ψ := by
            rw [injective_iff_map_eq_zero]; intro q hq
            have hnil : IsNilpotent q := isNilpotent_of_forall_algHom_eq_zero (k := k) fun y_alg => by
              obtain ⟨x, hx⟩ := hψ_surj (WithConv.toConv y_alg)
              have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hx) q
              change x.ofConv (ψ q) = y_alg q at h1
              rw [hq, map_zero] at h1; exact h1.symm
            exact hnil.eq_zero
          let Kψ := Ideal.map ψ.toAlgHom.toRingHom (RingHom.ker (Bialgebra.counitAlgHom k Q).toRingHom)
          have hsum := algDim_eq_algDim_ker_add_algDim_image (k := k) ψ
          change algDim ((A ⧸ I_C0) ⧸ Kψ) + algDim (Q ⧸ RingHom.ker ψ.toAlgHom.toRingHom) =
            algDim (A ⧸ I_C0) at hsum
          have hker_bot : RingHom.ker ψ.toAlgHom.toRingHom = ⊥ :=
            (RingHom.injective_iff_ker_eq_bot _).mp hψ_inj
          have hdim_im : algDim (Q ⧸ RingHom.ker ψ.toAlgHom.toRingHom) = algDim Q := by
            rw [hker_bot]; exact algDim_eq_of_ringEquiv (RingEquiv.quotientBot Q)
          -- Show `Kψ.radical = unipotentPartIdeal k (A ⧸ I_C0)`!
          have hKψ_rad : Kψ.radical = unipotentPartIdeal k (A ⧸ I_C0) := by
            have _ : Algebra.FiniteType k ((A ⧸ I_C0) ⧸ Kψ) :=
              Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Kψ) Ideal.Quotient.mk_surjective
            have hUnip_iff : ∀ x : WithConv ((A ⧸ I_C0) →ₐ[k] k),
                IsUnipotentPoint x ↔ kPointsPullHom (k := k) ψ x = 1 := by
              intro x
              have hpush : IsUnipotentPoint x ↔ IsUnipotentPoint (kPointsPullHom (k := k) mkC0 x) := by
                constructor
                · intro hx; exact isUnipotentPoint_kPointsPullHom mkC0 hx
                · intro hgx
                  apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
                  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
                  have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (jordan_map_bialgHom mkC0 x).2) a
                  change (jordanUnipotent (kPointsPullHom (k := k) mkC0 x)).ofConv a =
                    (jordanUnipotent x).ofConv (Ideal.Quotient.mk I_C0 a) at h1
                  rw [← hgx] at h1; exact h1
              rw [hpush, ← hπ_ker (kPointsPullHom (k := k) mkC0 x)]
              rfl
            apply le_antisymm
            · have hle : Kψ ≤ unipotentPartIdeal k (A ⧸ I_C0) := by
                rw [Ideal.map_le_iff_le_comap]; intro q hq x hx
                have hx1 : kPointsPullHom (k := k) ψ x = 1 := (hUnip_iff x).mp hx
                have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hx1) q
                change x.ofConv (ψ q) = Coalgebra.counit (R := k) q at h1
                change x.ofConv (ψ q) = 0
                rw [h1]; exact hq
              have hrad := Ideal.radical_mono hle
              have hprime : (unipotentPartIdeal k (A ⧸ I_C0)).IsPrime :=
                (Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_unipotentPartIdeal_of_solvable hC0_solv)
              rwa [hprime.radical] at hrad
            · intro z hz
              have hnil : IsNilpotent (Ideal.Quotient.mk Kψ z) := by
                refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
                let x : WithConv ((A ⧸ I_C0) →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k Kψ))
                have hx1 : kPointsPullHom (k := k) ψ x = 1 := by
                  apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
                  let q₀ : Q := q - algebraMap k Q (Coalgebra.counit (R := k) q)
                  have hq₀ : q₀ ∈ RingHom.ker (Bialgebra.counitAlgHom k Q).toRingHom := by
                    change Coalgebra.counit (R := k) q₀ = 0
                    dsimp only [q₀]; rw [map_sub, Bialgebra.counit_algebraMap, sub_self]
                  have hmemK : ψ q₀ ∈ Kψ := Ideal.mem_map_of_mem ψ.toAlgHom.toRingHom hq₀
                  have h0 : x.ofConv (ψ q₀) = 0 := by
                    change f (Ideal.Quotient.mk Kψ (ψ q₀)) = 0
                    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmemK, map_zero]
                  have hψq₀ : ψ q₀ = ψ q - algebraMap k (A ⧸ I_C0) (Coalgebra.counit (R := k) q) := by
                    dsimp only [q₀]; rw [map_sub]; congr 1; exact AlgHom.commutes ψ.toAlgHom _
                  rw [hψq₀, map_sub, AlgHom.commutes] at h0
                  exact sub_eq_zero.mp h0
                exact hz x ((hUnip_iff x).mpr hx1)
              obtain ⟨n, hn⟩ := hnil
              rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
              exact ⟨n, hn⟩
          rw [← algDim_quotient_radical Kψ, hKψ_rad, hdim_im] at hsum
          omega
        -- Apply IH to `(A ⧸ I_C0, trivial diagonalizable {1})`!
        let I1 : Ideal (A ⧸ I_C0) := vanishingIdeal k (A ⧸ I_C0) (⊥ : Subgroup _)
        have _ : I1.IsHopfIdeal k := isHopfIdeal_vanishingIdeal k (A ⧸ I_C0) (⊥ : Subgroup _)
        have hI1_iff : ∀ x : A ⧸ I_C0, x ∈ I1 ↔ Coalgebra.counit (R := k) x = 0 := fun x =>
          ⟨fun hx => hx 1 (Subgroup.mem_bot.mpr rfl), fun hx g hg => by
            rw [Subgroup.mem_bot.mp hg]; exact hx⟩
        let e1 : ((A ⧸ I_C0) ⧸ I1) ≃ₐc[k] DiagHopf k (DiagM.{u} 0) := by
          let toK : ((A ⧸ I_C0) ⧸ I1) →ₐ[k] k :=
            Ideal.Quotient.liftₐ I1 (Bialgebra.counitAlgHom k (A ⧸ I_C0)) (fun x hx => (hI1_iff x).mp hx)
          let toD0 : ((A ⧸ I_C0) ⧸ I1) →ₐ[k] DiagHopf k (DiagM.{u} 0) :=
            (Algebra.ofId k (DiagHopf k (DiagM.{u} 0))).comp toK
          let fromD0 : DiagHopf k (DiagM.{u} 0) →ₐ[k] ((A ⧸ I_C0) ⧸ I1) :=
            (Algebra.ofId k ((A ⧸ I_C0) ⧸ I1)).comp (Bialgebra.counitAlgHom k (DiagHopf k (DiagM.{u} 0)))
          have h0_eq : ∀ v : DiagM.{u} 0, v = 0 := fun v => by apply ULift.ext; ext i; exact Fin.elim0 i
          refine
            { __ := toD0
              map_smul' := map_smul toD0
              invFun := fromD0
              left_inv := fun z => by
                obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
                change algebraMap k ((A ⧸ I_C0) ⧸ I1)
                  (Coalgebra.counit (R := k) (algebraMap k (DiagHopf k (DiagM.{u} 0)) (Coalgebra.counit (R := k) x))) =
                  Ideal.Quotient.mk I1 x
                rw [Bialgebra.counit_algebraMap]
                apply Ideal.Quotient.eq.mpr
                rw [hI1_iff, map_sub, Bialgebra.counit_algebraMap, sub_self]
              right_inv := fun f => by
                induction f using AddMonoidAlgebra.induction_linear with
                | zero => change toD0 (fromD0 0) = 0; simp
                | add a b ha hb =>
                  change toD0 (fromD0 (a + b)) = a + b
                  rw [map_add, map_add]; exact congrArg₂ (· + ·) ha hb
                | single v r =>
                  rw [h0_eq v]
                  change toD0 (fromD0 (AddMonoidAlgebra.single (0 : DiagM.{u} 0) r)) = _
                  have hsingle : AddMonoidAlgebra.single (0 : DiagM.{u} 0) r =
                      algebraMap k (DiagHopf k (DiagM.{u} 0)) r := by
                    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
                      AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
                  rw [hsingle, AlgHom.commutes, AlgHom.commutes]
              counit_comp := by
                apply LinearMap.ext; intro z
                obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
                change Coalgebra.counit (R := k) (algebraMap k (DiagHopf k (DiagM.{u} 0)) (Coalgebra.counit (R := k) x)) =
                  Coalgebra.counit (R := k) (Ideal.Quotient.mk I1 x)
                rw [Bialgebra.counit_algebraMap, Bialgebra.Quotient.counit_mk]
              map_comp_comul := by
                apply LinearMap.ext; intro z
                obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
                have hz : Ideal.Quotient.mk I1 x = algebraMap k ((A ⧸ I_C0) ⧸ I1) (Coalgebra.counit (R := k) x) := by
                  apply Ideal.Quotient.eq.mpr
                  rw [hI1_iff, map_sub, Bialgebra.counit_algebraMap, sub_self]
                rw [hz]
                simp only [LinearMap.comp_apply]
                change TensorProduct.map toD0.toLinearMap toD0.toLinearMap
                  (Coalgebra.comul (R := k) (algebraMap k ((A ⧸ I_C0) ⧸ I1) (Coalgebra.counit (R := k) x))) =
                  Coalgebra.comul (R := k) (toD0 (algebraMap k ((A ⧸ I_C0) ⧸ I1) (Coalgebra.counit (R := k) x)))
                rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_smul,
                  Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
                  AlgHom.toLinearMap_apply, map_one toD0, Bialgebra.comul_one, Algebra.TensorProduct.one_def] }
        have hred1 : _root_.IsReduced ((A ⧸ I_C0) ⧸ I1) := by
          rw [isReduced_iff]; intro z ⟨r, hr⟩
          have h1 : (e1 z) ^ r = 0 := by rw [← map_pow, hr, map_zero]
          have h2 : e1 z = 0 := IsReduced.eq_zero _ ⟨r, h1⟩
          exact e1.injective (h2.trans (map_zero _).symm)
        obtain ⟨J_T, _, _, hJT_torus, _, hJT_dim⟩ :=
          ih' (A ⧸ I_C0) hC0_lt hC0_solv (DiagM.{u} 0) I1 e1
        -- Lift `J_T` back to `A` via `I_T := J_T.comap (Ideal.Quotient.mk I_C0)`!
        let I_T : Ideal A := J_T.comap (Ideal.Quotient.mk I_C0)
        let eT_alg : (A ⧸ I_T) ≃ₐ[k] ((A ⧸ I_C0) ⧸ J_T) :=
          AlgEquiv.ofBijective
            (Ideal.Quotient.liftₐ I_T ((Ideal.Quotient.mkₐ k J_T).comp (Ideal.Quotient.mkₐ k I_C0))
              (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
            intro x y h
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
            apply Ideal.Quotient.eq.mpr
            change Ideal.Quotient.mk I_C0 (a - b) ∈ J_T
            rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
            intro z
            obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
            exact ⟨Ideal.Quotient.mk I_T a, rfl⟩⟩
        have _ : I_T.IsHopfIdeal k := by
          refine
            { counit_eq_zero := fun a ha => ?_
              map_mkQ_comul_eq_zero := fun a ha => ?_
              antipode_mem := fun a ha => ?_ }
          · have h1 := Submodule.IsCoideal.counit_eq_zero (I := J_T.restrictScalars k) ha
            rwa [Bialgebra.Quotient.counit_mk] at h1
          · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J_T.restrictScalars k) ha
            change TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_C0 a)) = 0 at h1
            rw [Bialgebra.Quotient.comul_mk] at h1
            change TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap
              (Coalgebra.comul (R := k) a) = 0
            apply (TensorProduct.congr eT_alg.toLinearEquiv eT_alg.toLinearEquiv).injective
            rw [map_zero]
            have hcomp2 : TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap =
                TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_C0).toLinearMap (Ideal.Quotient.mkₐ k I_C0).toLinearMap := by
              apply TensorProduct.ext'; intro x y; rfl
            change (TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap)
              (Coalgebra.comul (R := k) a) = 0
            rw [hcomp2, LinearMap.comp_apply]; exact h1
          · change Ideal.Quotient.mk I_C0 (HopfAlgebra.antipode k a) ∈ J_T
            rw [← HopfAlgebra.Quotient.antipode_mk]
            exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
        have hIT_dom : IsDomain (A ⧸ I_T) :=
          Function.Injective.isDomain eT_alg.toRingEquiv.toRingHom eT_alg.injective
        let eT_bialg : (A ⧸ I_T) ≃ₐc[k] ((A ⧸ I_C0) ⧸ J_T) :=
          { __ := eT_alg
            map_smul' := map_smul eT_alg
            counit_comp := by
              apply LinearMap.ext; intro z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              change Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_C0 a)) =
                Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a)
              rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
            map_comp_comul := by
              apply LinearMap.ext; intro z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              simp only [LinearMap.comp_apply]
              change TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)) =
                Coalgebra.comul (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_C0 a))
              rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
              have hcomp2 : TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap =
                  TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_C0).toLinearMap (Ideal.Quotient.mkₐ k I_C0).toLinearMap := by
                apply TensorProduct.ext'; intro x y; rfl
              exact LinearMap.congr_fun hcomp2 (Coalgebra.comul (R := k) a) }
        have hIT_torus : IsSplitTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)) := by
          obtain ⟨r, ⟨eJ⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus
            ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJT_torus)
          exact isSplitTorus_of_bialgEquiv_diagM (eT_bialg.trans eJ)
        have hIT_dim : algDim (A ⧸ I_T) = algDim Q := by
          rw [algDim_eq_of_ringEquiv eT_alg.toRingEquiv, hJT_dim, hC0_rank]
        -- Since `T ≤ C_B(D')° ≤ C_B(D')`, every `d ∈ D(k)` commutes with `T(k)` and is semisimple,
        -- hence `d ∈ T(k)` by `torus_rank_bound_and_bijection_of_solvable`, giving `I_T ≤ I_D`!
        have hIT_le_ID : I_T ≤ I_D := by
          have ⟨_, hbij_T⟩ := torus_rank_bound_and_bijection_of_solvable incl hπ_ker I_T
            ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hIT_torus)
          have hmem_T := (hbij_T hIT_dim).2
          intro a ha
          have _ : Algebra.FiniteType k (A ⧸ I_D) :=
            Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_D) Ideal.Quotient.mk_surjective
          have hnil : IsNilpotent (Ideal.Quotient.mk I_D a) := by
            refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
            let d : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_D))
            have hdD : KillsIdeal k A I_D d := fun x hx => by
              change f (Ideal.Quotient.mk I_D x) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
            have hd_T : KillsIdeal k A I_T d := hmem_T d (hD_ss d hdD) fun t htT => by
              have htC : KillsIdeal k A I_C t := fun x hx => htT x (by
                change Ideal.Quotient.mk I_C0 x ∈ J_T
                rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIC_le_IC0 hx)]; exact J_T.zero_mem)
              exact hD_comm_C d hdD t htC
            exact hd_T a ha
          exact Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ hnil)
        refine ⟨I_T, inferInstance, hIT_dom, hIT_torus, hIT_le_ID, ?_⟩
        rw [hIT_dim]; omega
      · -- **Case 1: `B(k)` is non-commutative, `B_u(k)` is non-commutative!**
        obtain ⟨I_Z0, _, _, Abar, _, _, _, _, incl, hincl_inj, hπ_surj, hπ_ker, hAbar_solv,
          hZ0_unip, hZ0_pos, hZ0_lt_Iu, hAbar_lt, hdim_sum, hrank_eq⟩ :=
          noncomm_unipotent_quotient_reduction hsolv hBu_comm
        -- Take diagonalizable closure `Dbar` of `π(D(k))` in `Abar`!
        let SD : Set (WithConv (Abar →ₐ[k] k)) :=
          { y | ∃ d : WithConv (A →ₐ[k] k), KillsIdeal k A I_D d ∧ kPointsPullHom (k := k) incl d = y }
        have hSD_comm : ∀ y₁ ∈ SD, ∀ y₂ ∈ SD, y₁ * y₂ = y₂ * y₁ := by
          rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
          rw [← map_mul, ← map_mul, hD_comm d₁ d₂ hd₁ hd₂]
        have hSD_ss : ∀ y ∈ SD, IsSemisimplePoint y := by
          rintro _ ⟨d, hd, rfl⟩
          exact isSemisimplePoint_kPointsPullHom incl (hD_ss d hd)
        have ⟨hIDbar_hopf, hIDbar_red, ⟨Mbar, _, _, ⟨eDbar⟩⟩, hSD_kills, _, _⟩ :=
          exists_diagHopf_of_comm_semisimple_set (k := k) (A := Abar) SD hSD_comm hSD_ss
        let I_Dbar := vanishingIdeal k Abar (Subgroup.closure SD)
        -- Apply IH to `(Abar, Dbar)`!
        obtain ⟨I_Tbar, _, _, hTbar_torus, hTbar_le_Dbar, hTbar_dim⟩ :=
          ih' Abar hAbar_lt hAbar_solv Mbar I_Dbar eDbar
        -- Pull back `Tbar` to `H = π⁻¹(Tbar) ≤ B`!
        have ⟨hIH_hopf, hIH_dom, hIH_kills, hIH_dim⟩ :=
          pullback_connected_of_connected_kernel incl hπ_surj I_Z0 hπ_ker I_Tbar
        let I_H := (Ideal.map incl.toAlgHom.toRingHom I_Tbar).radical
        have _ : Algebra.FiniteType k (A ⧸ I_H) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H) Ideal.Quotient.mk_surjective
        have hH_lt : algDim (A ⧸ I_H) < algDim A := by
          rw [hIH_dim, hTbar_dim, hrank_eq]
          have hIu_le : algDim (A ⧸ unipotentPartIdeal k A) ≤ algDim A := by
            have ⟨_, Q, _, _, _, _, _, _, _, _, _, _, hdimQ⟩ :=
              isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
            omega
          omega
        have hH_solv : Group.IsSolvable (WithConv ((A ⧸ I_H) →ₐ[k] k)) := by
          let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H)
          have hinj : Function.Injective emb := fun u v h => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact AlgHom.congr_fun (congrArg WithConv.ofConv h) a
          exact Group.isSolvable_of_isSolvable_injective hinj
        -- Show `I_H ≤ I_D`!
        have hIH_le_ID : I_H ≤ I_D := by
          intro a ha
          have _ : Algebra.FiniteType k (A ⧸ I_D) :=
            Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_D) Ideal.Quotient.mk_surjective
          have hnil : IsNilpotent (Ideal.Quotient.mk I_D a) := by
            refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
            let d : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_D))
            have hdD : KillsIdeal k A I_D d := fun x hx => by
              change f (Ideal.Quotient.mk I_D x) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
            have hdH : KillsIdeal k A I_H d := (hIH_kills d).mpr fun b hb =>
              hSD_kills _ ⟨d, hdD, rfl⟩ b (hTbar_le_Dbar hb)
            exact hdH a ha
          exact Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ hnil)
        -- Show `H_u = Z₀` so `algDim (A ⧸ I_H) - algDim H_u = algDim (Abar ⧸ I_Tbar) = algDim A - algDim B_u`!
        have hHu_dim : algDim ((A ⧸ I_H) ⧸ unipotentPartIdeal k (A ⧸ I_H)) = algDim (A ⧸ I_Z0) := by
          let IuH_pull : Ideal A := (unipotentPartIdeal k (A ⧸ I_H)).comap (Ideal.Quotient.mk I_H)
          let eHu : (A ⧸ IuH_pull) ≃+* ((A ⧸ I_H) ⧸ unipotentPartIdeal k (A ⧸ I_H)) :=
            RingEquiv.ofBijective
              (Ideal.Quotient.lift IuH_pull ((Ideal.Quotient.mk _).comp (Ideal.Quotient.mk I_H))
                (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
              intro x y h
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
              obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
              apply Ideal.Quotient.eq.mpr
              change Ideal.Quotient.mk I_H (a - b) ∈ unipotentPartIdeal k (A ⧸ I_H)
              rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
              intro z
              obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
              exact ⟨Ideal.Quotient.mk IuH_pull a, rfl⟩⟩
          rw [← algDim_eq_of_ringEquiv eHu]
          have hIuH_eq_Z0 : IuH_pull = I_Z0 := by
            let mkH : A →ₐc[k] (A ⧸ I_H) := Bialgebra.Quotient.mkBialgHom I_H
            have hpts : ∀ x : WithConv ((A ⧸ I_H) →ₐ[k] k),
                IsUnipotentPoint x ↔ KillsIdeal k A I_Z0 (kPointsPullHom (k := k) mkH x) := by
              intro x
              let g := kPointsPullHom (k := k) mkH x
              have hgH : KillsIdeal k A I_H g := fun a ha => by
                change x.ofConv (Ideal.Quotient.mk I_H a) = 0
                rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
              have hpush : IsUnipotentPoint x ↔ IsUnipotentPoint g := by
                constructor
                · intro hx; exact isUnipotentPoint_kPointsPullHom mkH hx
                · intro hg
                  apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
                  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
                  have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (jordan_map_bialgHom mkH x).2) a
                  change (jordanUnipotent g).ofConv a = (jordanUnipotent x).ofConv (Ideal.Quotient.mk I_H a) at h1
                  rw [← hg] at h1; exact h1
              rw [hpush, ← hπ_ker g]
              constructor
              · intro hg
                have hy_u : IsUnipotentPoint (kPointsPullHom (k := k) incl g) :=
                  isUnipotentPoint_kPointsPullHom incl hg
                have hy_ss : IsSemisimplePoint (kPointsPullHom (k := k) incl g) :=
                  isSemisimplePoint_of_killsIdeal_isTorus I_Tbar
                    ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hTbar_torus) ((hIH_kills g).mp hgH)
                have huniq := jordan_unique hy_ss isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm
                rw [← hy_u] at huniq
                exact huniq.2.symm
              · intro hg1; exact hZ0_unip g ((hπ_ker g).mp hg1)
            apply le_antisymm
            · intro a ha
              have _ : Algebra.FiniteType k (A ⧸ I_Z0) :=
                Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Z0) Ideal.Quotient.mk_surjective
              have hnil : IsNilpotent (Ideal.Quotient.mk I_Z0 a) := by
                refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
                let g : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_Z0))
                have hgZ : KillsIdeal k A I_Z0 g := fun x hx => by
                  change f (Ideal.Quotient.mk I_Z0 x) = 0
                  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
                have hgH : KillsIdeal k A I_H g := (hIH_kills g).mpr (by
                  rw [(hπ_ker g).mpr hgZ]
                  intro b hb; exact Submodule.IsCoideal.counit_eq_zero (I := I_Tbar.restrictScalars k) hb)
                let x : WithConv ((A ⧸ I_H) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_H g.ofConv hgH)
                have hgx : kPointsPullHom (k := k) mkH x = g := by
                  apply WithConv.ofConv_injective; apply AlgHom.ext; intro y; rfl
                have hxu : IsUnipotentPoint x := (hpts x).mpr (hgx.symm ▸ hgZ)
                exact ha x hxu
              exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
            · intro a ha x hx
              exact ((hpts x).mp hx) a ha
          rw [hIuH_eq_Z0]
        -- Push `D` into `H` via `J_D := Ideal.map (Ideal.Quotient.mk I_H) I_D`!
        let J_D : Ideal (A ⧸ I_H) := Ideal.map (Ideal.Quotient.mk I_H) I_D
        let eJD_alg : ((A ⧸ I_H) ⧸ J_D) ≃ₐ[k] (A ⧸ I_D) :=
          AlgEquiv.ofBijective
            (Ideal.Quotient.liftₐ J_D (Ideal.Quotient.liftₐ I_H (Ideal.Quotient.mkₐ k I_D)
              (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hIH_le_ID ha))) (by
                intro z hz
                rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
                obtain ⟨a, ha, rfl⟩ := hz
                exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
            intro x y h
            obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
            apply Ideal.Quotient.eq.mpr
            change Ideal.Quotient.mk I_H (a - b) ∈ J_D
            exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp h), by
            intro z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact ⟨Ideal.Quotient.mk J_D (Ideal.Quotient.mk I_H a), rfl⟩⟩
        have _ : J_D.IsHopfIdeal k := by
          refine
            { counit_eq_zero := fun z hz => ?_
              map_mkQ_comul_eq_zero := fun z hz => ?_
              antipode_mem := fun z hz => ?_ }
          · change z ∈ J_D at hz
            rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
            obtain ⟨a, ha, rfl⟩ := hz
            rw [Bialgebra.Quotient.counit_mk]
            exact Submodule.IsCoideal.counit_eq_zero (I := I_D.restrictScalars k) ha
          · change z ∈ J_D at hz
            rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
            obtain ⟨a, ha, rfl⟩ := hz
            change TensorProduct.map (Ideal.Quotient.mkₐ k J_D).toLinearMap (Ideal.Quotient.mkₐ k J_D).toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_H a)) = 0
            rw [Bialgebra.Quotient.comul_mk]
            apply (TensorProduct.congr eJD_alg.toLinearEquiv eJD_alg.toLinearEquiv).injective
            rw [map_zero]
            have hcomp2 : TensorProduct.map eJD_alg.toLinearMap eJD_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k J_D).toLinearMap (Ideal.Quotient.mkₐ k J_D).toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap =
                TensorProduct.map (Ideal.Quotient.mkₐ k I_D).toLinearMap (Ideal.Quotient.mkₐ k I_D).toLinearMap := by
              apply TensorProduct.ext'; intro x y; rfl
            change (TensorProduct.map eJD_alg.toLinearMap eJD_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k J_D).toLinearMap (Ideal.Quotient.mkₐ k J_D).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap)
              (Coalgebra.comul (R := k) a) = 0
            rw [hcomp2]
            exact Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := I_D.restrictScalars k) ha
          · rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
            obtain ⟨a, ha, rfl⟩ := hz
            rw [HopfAlgebra.Quotient.antipode_mk]
            exact Ideal.mem_map_of_mem _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
        have hred_JD : _root_.IsReduced ((A ⧸ I_H) ⧸ J_D) := by
          rw [isReduced_iff]; intro z ⟨r, hr⟩
          have h1 : (eJD_alg z) ^ r = 0 := by rw [← map_pow, hr, map_zero]
          exact eJD_alg.injective ((IsReduced.eq_zero _ ⟨r, h1⟩).trans (map_zero _).symm)
        let eJD_bialg : ((A ⧸ I_H) ⧸ J_D) ≃ₐc[k] (A ⧸ I_D) :=
          { __ := eJD_alg
            map_smul' := map_smul eJD_alg
            counit_comp := by
              apply LinearMap.ext; intro z
              obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
              change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_D a) =
                Coalgebra.counit (R := k) (Ideal.Quotient.mk J_D (Ideal.Quotient.mk I_H a))
              rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
            map_comp_comul := by
              apply LinearMap.ext; intro z
              obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
              simp only [LinearMap.comp_apply]
              change TensorProduct.map eJD_alg.toLinearMap eJD_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk J_D (Ideal.Quotient.mk I_H a))) =
                Coalgebra.comul (R := k) (Ideal.Quotient.mk I_D a)
              rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
              have hcomp2 : TensorProduct.map eJD_alg.toLinearMap eJD_alg.toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k J_D).toLinearMap (Ideal.Quotient.mkₐ k J_D).toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap =
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_D).toLinearMap (Ideal.Quotient.mkₐ k I_D).toLinearMap := by
                apply TensorProduct.ext'; intro x y; rfl
              exact LinearMap.congr_fun hcomp2 (Coalgebra.comul (R := k) a) }
        -- Apply IH to `(A ⧸ I_H, J_D)`!
        obtain ⟨J_T, _, _, hJT_torus, hJT_le_JD, hJT_dim⟩ :=
          ih' (A ⧸ I_H) hH_lt hH_solv M J_D (eJD_bialg.trans eD)
        -- Pull `J_T` back to `A` via `I_T := J_T.comap (Ideal.Quotient.mk I_H)`!
        let I_T : Ideal A := J_T.comap (Ideal.Quotient.mk I_H)
        let eT_alg : (A ⧸ I_T) ≃ₐ[k] ((A ⧸ I_H) ⧸ J_T) :=
          AlgEquiv.ofBijective
            (Ideal.Quotient.liftₐ I_T ((Ideal.Quotient.mkₐ k J_T).comp (Ideal.Quotient.mkₐ k I_H))
              (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
            intro x y h
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
            apply Ideal.Quotient.eq.mpr
            change Ideal.Quotient.mk I_H (a - b) ∈ J_T
            rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
            intro z
            obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
            exact ⟨Ideal.Quotient.mk I_T a, rfl⟩⟩
        have _ : I_T.IsHopfIdeal k := by
          refine
            { counit_eq_zero := fun a ha => ?_
              map_mkQ_comul_eq_zero := fun a ha => ?_
              antipode_mem := fun a ha => ?_ }
          · have h1 := Submodule.IsCoideal.counit_eq_zero (I := J_T.restrictScalars k) ha
            rwa [Bialgebra.Quotient.counit_mk] at h1
          · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J_T.restrictScalars k) ha
            change TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_H a)) = 0 at h1
            rw [Bialgebra.Quotient.comul_mk] at h1
            change TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap
              (Coalgebra.comul (R := k) a) = 0
            apply (TensorProduct.congr eT_alg.toLinearEquiv eT_alg.toLinearEquiv).injective
            rw [map_zero]
            have hcomp2 : TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap =
                TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap := by
              apply TensorProduct.ext'; intro x y; rfl
            change (TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap)
              (Coalgebra.comul (R := k) a) = 0
            rw [hcomp2, LinearMap.comp_apply]; exact h1
          · change Ideal.Quotient.mk I_H (HopfAlgebra.antipode k a) ∈ J_T
            rw [← HopfAlgebra.Quotient.antipode_mk]
            exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
        have hIT_dom : IsDomain (A ⧸ I_T) :=
          Function.Injective.isDomain eT_alg.toRingEquiv.toRingHom eT_alg.injective
        let eT_bialg : (A ⧸ I_T) ≃ₐc[k] ((A ⧸ I_H) ⧸ J_T) :=
          { __ := eT_alg
            map_smul' := map_smul eT_alg
            counit_comp := by
              apply LinearMap.ext; intro z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              change Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_H a)) =
                Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a)
              rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
            map_comp_comul := by
              apply LinearMap.ext; intro z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              simp only [LinearMap.comp_apply]
              change TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)) =
                Coalgebra.comul (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_H a))
              rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
              have hcomp2 : TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap =
                  TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap := by
                apply TensorProduct.ext'; intro x y; rfl
              exact LinearMap.congr_fun hcomp2 (Coalgebra.comul (R := k) a) }
        have hIT_torus : IsSplitTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)) := by
          obtain ⟨r, ⟨eJ⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus
            ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJT_torus)
          exact isSplitTorus_of_bialgEquiv_diagM (eT_bialg.trans eJ)
        have hIT_le_ID : I_T ≤ I_D := fun a ha => by
          have hmem : Ideal.Quotient.mk I_H a ∈ J_D := hJT_le_JD ha
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
          obtain ⟨b, hb, hba⟩ := hmem
          have hsub : b - a ∈ I_H := Ideal.Quotient.eq.mp hba
          have ha_eq : a = b - (b - a) := by ring
          rw [ha_eq]
          exact I_D.sub_mem hb (hIH_le_ID hsub)
        refine ⟨I_T, inferInstance, hIT_dom, hIT_torus, hIT_le_ID, ?_⟩
        rw [algDim_eq_of_ringEquiv eT_alg.toRingEquiv, hJT_dim, hHu_dim, hIH_dim,
          Nat.add_sub_cancel_left, hTbar_dim, hrank_eq]

/-- Every semisimple element of a connected solvable group `B = Spec A` lies in a maximal split
torus `T = Spec (A ⧸ I_T)` of dimension `algDim B - algDim B_u`. -/
theorem exists_maximalTorus_mem_of_solvable_semisimple {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (s : WithConv (A →ₐ[k] k)) (hs : IsSemisimplePoint s) :
    ∃ (I_T : Ideal A) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_T)),
      IsSplitTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)) ∧
      KillsIdeal k A I_T s ∧
      algDim (A ⧸ I_T) = algDim A - algDim (A ⧸ unipotentPartIdeal k A) := by
  have ⟨hID_hopf, hID_red, ⟨M, _, _, ⟨eD⟩⟩, hs_kills, _, _⟩ :=
    exists_diagHopf_of_comm_semisimple_set (k := k) (A := A) ({s} : Set _)
      (by rintro _ rfl _ rfl; rfl) (by rintro _ rfl; exact hs)
  obtain ⟨I_T, _, _, hT_torus, hT_le, hT_dim⟩ :=
    exists_maximalTorus_contains_diag_of_solvable hsolv (vanishingIdeal k A (Subgroup.closure {s})) eD
  exact ⟨I_T, inferInstance, inferInstance, hT_torus, fun a ha => hs_kills s rfl a (hT_le ha), hT_dim⟩

/-- Every torus `S = Spec (A ⧸ I_S)` in a connected solvable group `B = Spec A` is contained in a
maximal split torus `T = Spec (A ⧸ I_T)` of dimension `algDim B - algDim B_u`. -/
theorem exists_maximalTorus_le_of_solvable_torus {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (I_S : Ideal A) [I_S.IsHopfIdeal k]
    (hS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k))) :
    ∃ (I_T : Ideal A) (_ : I_T.IsHopfIdeal k) (_ : IsDomain (A ⧸ I_T)),
      IsSplitTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)) ∧
      I_T ≤ I_S ∧
      algDim (A ⧸ I_T) = algDim A - algDim (A ⧸ unipotentPartIdeal k A) := by
  obtain ⟨r, ⟨eS⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hS
  have _ : IsDomain (A ⧸ I_S) :=
    Function.Injective.isDomain eS.toAlgEquiv.toRingEquiv.toRingHom eS.injective
  exact exists_maximalTorus_contains_diag_of_solvable hsolv I_S eS

end SolvableMaximalToriExistence

/-! ### Section 3: Conjugacy of Maximal Tori in Connected Solvable Groups -/

section SolvableToriConjugacy

variable {k : Type u} [Field k] [IsAlgClosed k]

open scoped commutatorElement

/-- **Infinitude of an algebraically closed field** (avoiding any Mathlib import dependency). -/
lemma infinite_of_isAlgClosed : Infinite k := by
  classical
  by_contra hnot
  have _ : Finite k := not_infinite_iff_finite.mp hnot
  have _ : Fintype k := Fintype.ofFinite k
  let p : Polynomial k := 1 + ∏ a : k, (Polynomial.X - Polynomial.C a)
  have hmonic_prod : (∏ a : k, (Polynomial.X - Polynomial.C a)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a
  have hdeg_prod : (∏ a : k, (Polynomial.X - Polynomial.C a)).natDegree = Fintype.card k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a]
    simp
  have hcard : 2 ≤ Fintype.card k := by
    have h1 : (0 : k) ≠ 1 := zero_ne_one
    have hle : ({0, 1} : Finset k).card ≤ (Finset.univ : Finset k).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rwa [Finset.card_pair h1] at hle
  have hdeg_p : p.degree ≠ 0 := by
    have hnat : p.natDegree = Fintype.card k := by
      dsimp only [p]
      rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hdeg_prod
      · rw [Polynomial.natDegree_one, hdeg_prod]; omega
    intro h0
    have hnat0 : p.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg_p
  have heval : p.eval r = 1 := by
    dsimp only [p]
    rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_prod]
    have hprod0 : ∏ a : k, (Polynomial.X - Polynomial.C a).eval r = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
    rw [hprod0, add_zero]
  rw [Polynomial.IsRoot.def, heval] at hr
  exact one_ne_zero hr

/-- Over an algebraically closed field `k`, for any finite set `S : Finset ℤ` there exists a unit
`lam : kˣ` such that `(lam : k) ^ m ≠ 1` for every nonzero `m ∈ S`. -/
lemma exists_unit_avoiding_finset_zpow (S : Finset ℤ) :
    ∃ lam : kˣ, ∀ m ∈ S, m ≠ 0 → (lam : k) ^ m ≠ 1 := by
  classical
  have _ : Infinite k := infinite_of_isAlgClosed (k := k)
  let bad : Set k := {0} ∪ ⋃ m ∈ S.filter (· ≠ 0), {x : k | x ^ m.natAbs = 1}
  have hbad_fin : bad.Finite := by
    refine (Set.finite_singleton 0).union ?_
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun m hm => ?_
    have hm_ne : m ≠ 0 := (Finset.mem_filter.mp hm).2
    have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm_ne
    let q : Polynomial k := Polynomial.X ^ m.natAbs - 1
    have hq_ne : q ≠ 0 := by
      intro h0
      have h1 : q.coeff m.natAbs = 0 := by rw [h0]; simp
      simp only [q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true,
        Polynomial.coeff_one, show m.natAbs ≠ 0 by omega, ite_false, sub_zero] at h1
      exact one_ne_zero h1
    refine (q.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
    simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    exact sub_eq_zero.mpr hx
  obtain ⟨x, _, hx_not⟩ := (Set.infinite_univ (α := k)).exists_notMem_finite hbad_fin
  have hx0 : x ≠ 0 := fun h0 => hx_not (Or.inl h0)
  refine ⟨Units.mk0 x hx0, fun m hm hm0 => ?_⟩
  intro heq
  have hx_pow : x ^ m.natAbs = 1 := by
    rcases Int.natAbs_eq m with hpos | hneg
    · rw [hpos, zpow_natCast] at heq; exact heq
    · rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at heq; exact heq
  exact hx_not (Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hm, hm0⟩) hx_pow))

/-- **Bialgebra homomorphism criterion via `k`-points**: for reduced finite-type Hopf algebras `A, B`
over `k = k̄`, a `k`-algebra homomorphism `f : A →ₐ[k] B` whose induced pullback on `k`-points is a
group homomorphism (`1 ↦ 1` and `x * y ↦ x ∘ f * y ∘ f`) is automatically a `BialgHom A B`! -/
noncomputable def mkBialgHom_of_kPoints_isMonHom {A B : Type u}
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [CommRing B] [_root_.IsReduced B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    (f : A →ₐ[k] B)
    (hone : WithConv.toConv ((1 : WithConv (B →ₐ[k] k)).ofConv.comp f) = 1)
    (hmul : ∀ x y : WithConv (B →ₐ[k] k),
      WithConv.toConv ((x * y).ofConv.comp f) =
        WithConv.toConv (x.ofConv.comp f) * WithConv.toConv (y.ofConv.comp f)) :
    A →ₐc[k] B :=
  { __ := f
    map_smul' := map_smul f
    counit_comp := by
      apply LinearMap.ext; intro a
      exact AlgHom.congr_fun (congrArg WithConv.ofConv hone) a
    map_comp_comul := by
      have _ : _root_.IsReduced (TensorProduct k B B) := isReduced_tensorProduct_of_isAlgClosed
      have _ : Algebra.FiniteType k (TensorProduct k B B) := algebraFiniteType_tensorProduct (k := k)
      apply LinearMap.ext; intro a
      simp only [LinearMap.comp_apply]
      apply sub_eq_zero.mp
      refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun h => ?_).eq_zero
      let x : WithConv (B →ₐ[k] k) := WithConv.toConv (h.comp (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := B) (B := B)))
      let y : WithConv (B →ₐ[k] k) := WithConv.toConv (h.comp (Algebra.TensorProduct.includeRight (R := k) (A := B) (B := B)))
      have hh_eq : h = (Algebra.TensorProduct.lmul' k (S := k)).comp (Algebra.TensorProduct.map x.ofConv y.ofConv) := by
        apply Algebra.TensorProduct.ext'
        intro b₁ b₂
        change h (b₁ ⊗ₜ[k] b₂) = h (b₁ ⊗ₜ[k] 1) * h (1 ⊗ₜ[k] b₂)
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [map_sub, sub_eq_zero]
      have hL : h ((TensorProduct.map f.toLinearMap f.toLinearMap) (Coalgebra.comul (R := k) a)) =
          (WithConv.toConv (x.ofConv.comp f) * WithConv.toConv (y.ofConv.comp f)).ofConv a := by
        rw [hh_eq]
        have hcomp : ((Algebra.TensorProduct.lmul' k (S := k)).comp (Algebra.TensorProduct.map x.ofConv y.ofConv)).toLinearMap ∘ₗ
            TensorProduct.map f.toLinearMap f.toLinearMap =
            (Algebra.TensorProduct.lmul' k (S := k)).toLinearMap ∘ₗ
              TensorProduct.map (x.ofConv.comp f).toLinearMap (y.ofConv.comp f).toLinearMap := by
          apply TensorProduct.ext'; intro a₁ a₂; rfl
        exact LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) a)
      have hR : h (Coalgebra.comul (R := k) (f a)) = ((x * y).ofConv.comp f) a := by
        rw [hh_eq]; rfl
      change h ((TensorProduct.map f.toLinearMap f.toLinearMap) (Coalgebra.comul (R := k) a)) =
        h (Coalgebra.comul (R := k) (f a))
      rw [hL, hR]
      exact (AlgHom.congr_fun (congrArg WithConv.ofConv (hmul x y)) a).symm }

/-- **Surjectivity on `k`-points from injectivity on Lie algebras**: if `φ : A →ₐc[k] B` is a
bialgebra hom between finite-type Hopf domains of equal `algDim` whose induced differential
`PointDerivation k B → PointDerivation k A` is injective, then `φ` is injective and
`kPointsPullHom φ` is surjective! -/
lemma surjective_kPointsPullHom_of_injective_pointDerivation {A B : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [CommRing B] [IsDomain B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    (φ : A →ₐc[k] B) (hdim : algDim A = algDim B)
    (hinj : ∀ D : PointDerivation k B, (∀ a : A, D (φ a) = 0) → D = 0) :
    Function.Surjective (kPointsPullHom (k := k) φ) := by
  let K : Ideal A := RingHom.ker φ.toAlgHom.toRingHom
  have _ : K.IsHopfIdeal k := isHopfIdeal_ker_bialgHom φ
  have _ : K.IsPrime := RingHom.ker_isPrime φ.toAlgHom.toRingHom
  have _ : IsDomain (A ⧸ K) := Ideal.Quotient.isDomain K
  have _ : Algebra.FiniteType k (A ⧸ K) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k K) Ideal.Quotient.mk_surjective
  -- Pullback of point derivations along `φ` lands in `pointDerivationKill K`!
  let dφ : PointDerivation k B →ₗ[k] pointDerivationKill (k := k) K :=
    { toFun := fun D =>
        ⟨{ toLinearMap := D.toLinearMap.comp φ.toLinearMap
           leibniz := fun a₁ a₂ => by
             change D (φ (a₁ * a₂)) = _
             rw [map_mul, D.apply_mul]
             have hε₁ := LinearMap.congr_fun φ.counit_comp a₁
             have hε₂ := LinearMap.congr_fun φ.counit_comp a₂
             change Coalgebra.counit (R := k) (φ a₁) = Coalgebra.counit (R := k) a₁ at hε₁
             change Coalgebra.counit (R := k) (φ a₂) = Coalgebra.counit (R := k) a₂ at hε₂
             rw [hε₁, hε₂]; rfl },
         fun a ha => by
           change D (φ a) = 0
           rw [show φ a = 0 from ha, map_zero]⟩
      map_add' := fun D₁ D₂ => by ext a; rfl
      map_smul' := fun r D => by ext a; rfl }
  have hdφ_inj : Function.Injective dφ := by
    rw [injective_iff_map_eq_zero]
    intro D hD
    exact hinj D fun a => congrArg (fun x : pointDerivationKill (k := k) K => x.1 a) hD
  have hfinB : Module.Finite k (PointDerivation k (B)) := inferInstance
  have hdimB := algDim_eq_finrank_pointDerivation (k := k) (A := B)
  have hfinAK : Module.Finite k (PointDerivation k (A ⧸ K)) := inferInstance
  have hdimAK := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ K)
  let eK := pointDerivationQuotEquiv (k := k) K
  have _ : Module.Finite k (pointDerivationKill (k := k) K) :=
    Module.Finite.equiv eK
  have hle : Module.finrank k (PointDerivation k B) ≤
      Module.finrank k (pointDerivationKill (k := k) K) :=
    LinearMap.finrank_le_finrank_of_injective hdφ_inj
  have hdim_le : algDim B ≤ algDim (A ⧸ K) := by
    rw [← hdimB, ← hdimAK, eK.finrank_eq]; exact hle
  have hK_bot : K = ⊥ := by
    by_contra hne
    have hlt := algDim_quotient_lt_of_ne_bot (k := k) hne (Ideal.IsPrime.ne_top inferInstance)
    omega
  have hφ_inj : Function.Injective φ := (RingHom.injective_iff_ker_eq_bot φ.toAlgHom.toRingHom).mpr hK_bot
  exact kPointsPullHom_surjective_of_injective φ hφ_inj

/-- Evaluation of a Laurent polynomial `GmHopf T` at a unit `lam : kˣ`, sending
`single n x ↦ (lam : k) ^ n • x`. -/
noncomputable def laurentEvalT (T : Type u) [CommRing T] [Algebra k T] (lam : kˣ) :
    GmHopf T →ₐ[k] T :=
  AddMonoidAlgebra.liftNCAlgHom (AlgHom.id k T)
    { toFun := fun m => algebraMap k T ((lam : k) ^ (Multiplicative.toAdd m))
      map_one' := by
        change algebraMap k T ((lam : k) ^ (0 : ℤ)) = 1
        rw [zpow_zero, map_one]
      map_mul' := fun m₁ m₂ => by
        change algebraMap k T ((lam : k) ^ (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)) =
          algebraMap k T ((lam : k) ^ (Multiplicative.toAdd m₁)) *
          algebraMap k T ((lam : k) ^ (Multiplicative.toAdd m₂))
        rw [zpow_add₀ lam.ne_zero, map_mul] }
    (fun _ _ => Commute.all _ _)

omit [IsAlgClosed k] in
lemma laurentEvalT_single (T : Type u) [CommRing T] [Algebra k T] (lam : kˣ) (n : ℤ) (x : T) :
    laurentEvalT (k := k) T lam (AddMonoidAlgebra.single n x) = (lam : k) ^ n • x := by
  change AddMonoidAlgebra.liftNC (AlgHom.id k T).toLinearMap.toAddMonoidHom _ (AddMonoidAlgebra.single n x) = _
  rw [AddMonoidAlgebra.liftNC_single]
  change x * algebraMap k T ((lam : k) ^ n) = (lam : k) ^ n • x
  rw [Algebra.smul_def, mul_comm]

/-- Evaluating a cocharacter `c : 𝔾_m → Spec A` at a unit `lam : kˣ`, producing a `k`-point
`c(lam) ∈ G(k)`. -/
noncomputable def cocharEval {A : Type u} [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (lam : kˣ) :
    WithConv (A →ₐ[k] k) :=
  WithConv.toConv ((laurentEvalT (k := k) k lam).comp (cocharAlg k c))

omit [IsAlgClosed k] in
lemma cocharEval_mul {A : Type u} [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (lam₁ lam₂ : kˣ) :
    cocharEval (k := k) c (lam₁ * lam₂) = cocharEval (k := k) c lam₁ * cocharEval (k := k) c lam₂ := by
  have hev_mul : WithConv.toConv (laurentEvalT (k := k) k (lam₁ * lam₂)) =
      WithConv.toConv (laurentEvalT (k := k) k lam₁) * WithConv.toConv (laurentEvalT (k := k) k lam₂) := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single n r =>
      change laurentEvalT (k := k) k (lam₁ * lam₂) (AddMonoidAlgebra.single n r) =
        (Algebra.TensorProduct.lmul' k (S := k)) ((Algebra.TensorProduct.map
          (laurentEvalT (k := k) k lam₁) (laurentEvalT (k := k) k lam₂))
          (Coalgebra.comul (R := k) (AddMonoidAlgebra.single n r)))
      have hcom : Coalgebra.comul (R := k) (AddMonoidAlgebra.single n r) =
          r • (AddMonoidAlgebra.single n (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single n (1 : k)) := by
        have hsr : AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : k) := by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsr, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
          Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
      rw [hcom, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.lmul'_apply_tmul, laurentEvalT_single, laurentEvalT_single,
        laurentEvalT_single]
      simp only [Units.val_mul, mul_zpow, smul_eq_mul, mul_one]
      ring
  have heq : ∀ l : kˣ, cocharEval (k := k) c l =
      kPointsPullHom (k := k) (cocharBialgHom c) (WithConv.toConv (laurentEvalT (k := k) k l)) := fun l => by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change laurentEvalT (k := k) k l (cocharAlg k c a) = laurentEvalT (k := k) k l ((cocharBialgHom c) a)
    rw [← cocharBialgHom_toAlgHom c]; rfl
  rw [heq, heq, heq, hev_mul, map_mul]

omit [IsAlgClosed k] in
lemma cocharEval_one {A : Type u} [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    cocharEval (k := k) c 1 = 1 := by
  have h := cocharEval_mul (k := k) c 1 1
  rw [one_mul] at h
  exact mul_left_cancel (by rw [← h, mul_one])

omit [IsAlgClosed k] in
lemma cocharEval_inv {A : Type u} [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (lam : kˣ) :
    cocharEval (k := k) c lam⁻¹ = (cocharEval (k := k) c lam)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cocharEval_mul, inv_mul_cancel, cocharEval_one]

/-- `cocharEval c lam` is always a semisimple `k`-point. -/
lemma isSemisimplePoint_cocharEval {A : Type u} [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (lam : kˣ) :
    IsSemisimplePoint (cocharEval (k := k) c lam) := by
  -- Identify `GmHopf k ≃ₐc[k] DiagHopf k (DiagM 1)`!
  let eInt : ℤ ≃+ DiagM.{u} 1 :=
    { toFun := fun n => ULift.up (fun _ => n)
      invFun := fun v => v.down 0
      left_inv := fun _ => rfl
      right_inv := fun v => by apply ULift.ext; ext i; rw [Subsingleton.elim i 0]
      map_add' := fun _ _ => rfl }
  let fFwd : GmHopf k →ₐ[k] DiagHopf k (DiagM.{u} 1) :=
    AddMonoidAlgebra.mapDomainAlgHom k k eInt.toAddMonoidHom
  let fBwd : DiagHopf k (DiagM.{u} 1) →ₐ[k] GmHopf k :=
    AddMonoidAlgebra.mapDomainAlgHom k k eInt.symm.toAddMonoidHom
  let eGm_alg : GmHopf k ≃ₐ[k] DiagHopf k (DiagM.{u} 1) :=
    { __ := fFwd
      invFun := fBwd
      left_inv := fun f => by
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => change fBwd (fFwd 0) = 0; simp
        | add f₁ f₂ h₁ h₂ =>
          change fBwd (fFwd (f₁ + f₂)) = f₁ + f₂
          rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | single n r =>
          change fBwd (fFwd (AddMonoidAlgebra.single n r)) = AddMonoidAlgebra.single n r
          simp only [fFwd, fBwd, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
          exact congrArg (fun x => AddMonoidAlgebra.single x r) (eInt.symm_apply_apply n)
      right_inv := fun f => by
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => change fFwd (fBwd 0) = 0; simp
        | add f₁ f₂ h₁ h₂ =>
          change fFwd (fBwd (f₁ + f₂)) = f₁ + f₂
          rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
        | single v r =>
          change fFwd (fBwd (AddMonoidAlgebra.single v r)) = AddMonoidAlgebra.single v r
          simp only [fFwd, fBwd, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
          exact congrArg (fun x => AddMonoidAlgebra.single x r) (eInt.apply_symm_apply v) }
  let eGm : GmHopf k ≃ₐc[k] DiagHopf k (DiagM.{u} 1) :=
    { __ := eGm_alg
      map_smul' := map_smul eGm_alg
      counit_comp := by
        apply LinearMap.ext; intro f
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add f₁ f₂ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | single n r =>
          have hsr : AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : k) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          have hsr' : eGm_alg (AddMonoidAlgebra.single n r) = r • AddMonoidAlgebra.single (eInt n) (1 : k) := by
            change fFwd (AddMonoidAlgebra.single n r) = _
            rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
              AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]; rfl
          change Coalgebra.counit (R := k) (eGm_alg (AddMonoidAlgebra.single n r)) =
            Coalgebra.counit (R := k) (AddMonoidAlgebra.single n r)
          rw [hsr', hsr, map_smul, map_smul, AddMonoidAlgebra.counit_single, AddMonoidAlgebra.counit_single]
      map_comp_comul := by
        apply LinearMap.ext; intro f
        induction f using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add f₁ f₂ h₁ h₂ => simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
        | single n r =>
          have hsr : AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : k) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          have h1 : eGm_alg (AddMonoidAlgebra.single n (1 : k)) = AddMonoidAlgebra.single (eInt n) (1 : k) := by
            change fFwd (AddMonoidAlgebra.single n (1 : k)) = _
            rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]; rfl
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eGm_alg.toLinearMap eGm_alg.toLinearMap
            (Coalgebra.comul (R := k) (AddMonoidAlgebra.single n r)) =
            Coalgebra.comul (R := k) (eGm_alg (AddMonoidAlgebra.single n r))
          rw [hsr, map_smul, map_smul, map_smul, map_smul, AddMonoidAlgebra.comul_single,
            Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
            TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply, AlgEquiv.toLinearMap_apply, h1,
            AddMonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
            TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply] }
  let evPt : WithConv (GmHopf k →ₐ[k] k) := WithConv.toConv (laurentEvalT (k := k) k lam)
  have hev_ss : IsSemisimplePoint evPt := by
    -- `evPt` pulls back from `DiagHopf k (DiagM 1)` via `eGm.symm`!
    let dPt : WithConv (DiagHopf k (DiagM.{u} 1) →ₐ[k] k) := kPointsPullHom (k := k) eGm.symm.toBialgHom evPt
    have hd_ss : IsSemisimplePoint dPt := by
      have _ : (⊥ : Ideal (DiagHopf k (DiagM.{u} 1))).IsHopfIdeal k := by
        convert isHopfIdeal_ker_bialgHom (BialgHom.id k (DiagHopf k (DiagM.{u} 1)))
        ext x; simp
      have hT : IsTorus k ((Spec ↧(DiagHopf k (DiagM.{u} 1) ⧸ (⊥ : Ideal (DiagHopf k (DiagM.{u} 1))))).asOver (Spec ↧k)) := by
        let eQ_alg : (DiagHopf k (DiagM.{u} 1) ⧸ (⊥ : Ideal _)) ≃ₐ[k] DiagHopf k (DiagM.{u} 1) :=
          AlgEquiv.ofCommutes (RingEquiv.quotientBot (DiagHopf k (DiagM.{u} 1))) (fun _ => rfl)
        let eQ : (DiagHopf k (DiagM.{u} 1) ⧸ (⊥ : Ideal _)) ≃ₐc[k] DiagHopf k (DiagM.{u} 1) :=
          { __ := eQ_alg
            map_smul' := map_smul eQ_alg
            counit_comp := by
              apply LinearMap.ext; intro x
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
              change Coalgebra.counit (R := k) a = Coalgebra.counit (R := k) (Ideal.Quotient.mk ⊥ a)
              rw [Bialgebra.Quotient.counit_mk]
            map_comp_comul := by
              apply LinearMap.ext; intro x
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
              simp only [LinearMap.comp_apply]
              change TensorProduct.map eQ_alg.toLinearMap eQ_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk ⊥ a)) =
                Coalgebra.comul (R := k) a
              rw [Bialgebra.Quotient.comul_mk]
              have h2 : TensorProduct.map eQ_alg.toLinearMap eQ_alg.toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k (⊥ : Ideal _)).toLinearMap
                    (Ideal.Quotient.mkₐ k (⊥ : Ideal _)).toLinearMap = LinearMap.id := by
                apply TensorProduct.ext'; intro a₁ a₂; rfl
              exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) a) }
        exact (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM eQ)
      exact isSemisimplePoint_of_killsIdeal_isTorus (⊥ : Ideal _) hT fun _ ha => by
        rw [Ideal.mem_bot.mp ha, map_zero]
    have hback : kPointsPullHom (k := k) eGm.toBialgHom dPt = evPt := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro f
      change evPt.ofConv (eGm.symm (eGm f)) = evPt.ofConv f
      rw [eGm.symm_apply_apply]
    rw [← hback]
    exact isSemisimplePoint_kPointsPullHom eGm.toBialgHom hd_ss
  have heq : cocharEval (k := k) c lam = kPointsPullHom (k := k) (cocharBialgHom c) evPt := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change laurentEvalT (k := k) k lam (cocharAlg k c a) = laurentEvalT (k := k) k lam ((cocharBialgHom c) a)
    rw [← cocharBialgHom_toAlgHom c]; rfl
  rw [heq]
  exact isSemisimplePoint_kPointsPullHom (cocharBialgHom c) hev_ss

omit [IsAlgClosed k] in
/-- `cocharEval c lam` lies in `L_G(c)(k) = leviSubgroup k k c`. -/
lemma mem_leviSubgroup_cocharEval {A : Type u} [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (lam : kˣ) :
    cocharEval (k := k) c lam ∈ leviSubgroup k k c := by
  change orbitHom k k c (cocharEval (k := k) c lam) =
    convPost k A (laurentConst k k) (cocharEval (k := k) c lam)
  -- Pull both `cocharT k k c` and `convPost (laurentConst k k) (cocharEval c lam)` from `GmHopf k`!
  let pullG : WithConv (GmHopf k →ₐ[k] GmHopf k) →* WithConv (A →ₐ[k] GmHopf k) :=
    { toFun := fun g => WithConv.toConv (g.ofConv.comp (cocharBialgHom c).toAlgHom)
      map_one' := by
        apply WithConv.ext; apply AlgHom.ext; intro a
        change algebraMap k (GmHopf k) (Coalgebra.counit (R := k) ((cocharBialgHom c) a)) =
          algebraMap k (GmHopf k) (Coalgebra.counit (R := k) a)
        exact congrArg (algebraMap k (GmHopf k)) (LinearMap.congr_fun (cocharBialgHom c).counit_comp a)
      map_mul' := fun g₁ g₂ => by
        apply WithConv.ext; apply AlgHom.ext; intro a
        have h1 := LinearMap.congr_fun (cocharBialgHom c).map_comp_comul a
        simp only [LinearMap.comp_apply] at h1
        change TensorProduct.map (cocharBialgHom c).toLinearMap (cocharBialgHom c).toLinearMap
          (Coalgebra.comul (R := k) a) = Coalgebra.comul (R := k) ((cocharBialgHom c) a) at h1
        change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
          (Coalgebra.comul (R := k) ((cocharBialgHom c) a))) =
          (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map
            (g₁.ofConv.comp (cocharBialgHom c).toAlgHom)
            (g₂.ofConv.comp (cocharBialgHom c).toAlgHom)) (Coalgebra.comul (R := k) a))
        rw [← h1]
        have h2 : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
            (TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap ∘ₗ
              TensorProduct.map (cocharBialgHom c).toLinearMap (cocharBialgHom c).toLinearMap) =
            (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
              TensorProduct.map (g₁.ofConv.comp (cocharBialgHom c).toAlgHom).toLinearMap
                (g₂.ofConv.comp (cocharBialgHom c).toAlgHom).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) a) }
  let gId : WithConv (GmHopf k →ₐ[k] GmHopf k) := WithConv.toConv (AlgHom.id k (GmHopf k))
  let gEv : WithConv (GmHopf k →ₐ[k] GmHopf k) :=
    WithConv.toConv ((laurentConst k k).comp (laurentEvalT (k := k) k lam))
  have hcomm : gId * gEv = gEv * gId := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single n r =>
      have hcom : Coalgebra.comul (R := k) (AddMonoidAlgebra.single n r) =
          r • (AddMonoidAlgebra.single n (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single n (1 : k)) := by
        have hsr : AddMonoidAlgebra.single n r = r • AddMonoidAlgebra.single n (1 : k) := by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsr, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
          Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
      change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map gId.ofConv gEv.ofConv)
        (Coalgebra.comul (R := k) (AddMonoidAlgebra.single n r))) =
        (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map gEv.ofConv gId.ofConv)
        (Coalgebra.comul (R := k) (AddMonoidAlgebra.single n r)))
      rw [hcom, map_smul, map_smul, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
        Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
  have h1 : cocharT k k c = pullG gId := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    change laurentMap k (Algebra.ofId k k) (cocharAlg k c a) = (cocharBialgHom c) a
    rw [← cocharBialgHom_toAlgHom c]
    have hmap : laurentMap k (Algebra.ofId k k) = AlgHom.id k (GmHopf k) := by
      apply AlgHom.ext; intro f
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | single n r => exact AddMonoidAlgebra.mapAlgHom_single (Algebra.ofId k k) n r
    rw [hmap]; rfl
  have h2 : convPost k A (laurentConst k k) (cocharEval (k := k) c lam) = pullG gEv := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    rw [convPost_ofConv_apply]
    change laurentConst k k (laurentEvalT (k := k) k lam (cocharAlg k c a)) =
      laurentConst k k (laurentEvalT (k := k) k lam ((cocharBialgHom c) a))
    rw [← cocharBialgHom_toAlgHom c]; rfl
  change cocharT k k c * convPost k A (laurentConst k k) (cocharEval (k := k) c lam) * (cocharT k k c)⁻¹ = _
  rw [h1, h2, ← map_mul, hcomm, map_mul, mul_assoc, mul_inv_cancel, mul_one]

omit [IsAlgClosed k] in
/-- **Universal weight action of `cocharEval c lam` on `dynCoeff k c m a`**:
for ANY commutative `k`-algebra `T` and ANY `T`-point `g : WithConv (A →ₐ[k] T)`,
`(c(lam) · g · c(lam)⁻¹) (dynCoeff k c m a) = (lam : k) ^ m • g (dynCoeff k c m a)`! -/
lemma cocharEval_conj_dynCoeff {A T : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing T] [Algebra k T]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (lam : kˣ) (m : ℤ) (a : A)
    (g : WithConv (A →ₐ[k] T)) :
    (convPost k A (Algebra.ofId k T) (cocharEval (k := k) c lam) * g *
      (convPost k A (Algebra.ofId k T) (cocharEval (k := k) c lam))⁻¹).ofConv (dynCoeff k c m a) =
      (lam : k) ^ m • g.ofConv (dynCoeff k c m a) := by
  let evT : GmHopf T →ₐ[k] T := laurentEvalT (k := k) T lam
  have h1 : convPost k A evT (cocharT k T c) =
      convPost k A (Algebra.ofId k T) (cocharEval (k := k) c lam) := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply, convPost_ofConv_apply]
    change evT (laurentMap k (Algebra.ofId k T) (cocharAlg k c x)) =
      algebraMap k T (laurentEvalT (k := k) k lam (cocharAlg k c x))
    generalize cocharAlg k c x = f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single n r =>
      change evT (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k T) (AddMonoidAlgebra.single n r)) = _
      rw [AddMonoidAlgebra.mapAlgHom_single, laurentEvalT_single, laurentEvalT_single,
        smul_eq_mul, map_mul, Algebra.smul_def, Algebra.ofId_apply]
  have h2 : convPost k A evT (convPost k A (laurentConst k T) g) = g := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply, convPost_ofConv_apply]
    change evT (AddMonoidAlgebra.single (0 : ℤ) (g.ofConv x)) = g.ofConv x
    rw [laurentEvalT_single, zpow_zero, one_smul]
  have horb_ev : convPost k A evT (orbitHom k T c g) =
      convPost k A (Algebra.ofId k T) (cocharEval (k := k) c lam) * g *
        (convPost k A (Algebra.ofId k T) (cocharEval (k := k) c lam))⁻¹ := by
    change convPost k A evT (cocharT k T c * convPost k A (laurentConst k T) g * (cocharT k T c)⁻¹) = _
    rw [map_mul, map_mul, map_inv, h1, h2]
  have horb_single : (orbitHom k T c g).ofConv (dynCoeff k c m a) =
      AddMonoidAlgebra.single m (g.ofConv (dynCoeff k c m a)) := by
    ext n
    rw [orbitHom_coeff, dynCoeff_comp, AddMonoidAlgebra.coeff_single]
    split_ifs with h
    · subst h; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
  rw [← horb_ev, convPost_ofConv_apply, horb_single, laurentEvalT_single]

/-- On a reduced finite-type Hopf algebra `A`, `conjAlgEquiv (cocharEval c lam)` scales
`dynCoeff k c m a` by `(lam : k) ^ m`. -/
lemma conjAlgEquiv_cocharEval_dynCoeff {A : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (lam : kˣ) (m : ℤ) (a : A) :
    conjAlgEquiv (cocharEval (k := k) c lam) (dynCoeff k c m a) =
      (lam : k) ^ m • dynCoeff k c m a := by
  apply sub_eq_zero.mp
  refine (isNilpotent_of_forall_algHom_eq_zero (k := k) fun h_alg => ?_).eq_zero
  let h : WithConv (A →ₐ[k] k) := WithConv.toConv h_alg
  rw [map_sub, map_smul, sub_eq_zero]
  have h1 := AlgHom.congr_fun (comp_conjAlgEquiv h (cocharEval (k := k) c lam)) (dynCoeff k c m a)
  change h.ofConv (conjAlgEquiv (cocharEval (k := k) c lam) (dynCoeff k c m a)) =
    (cocharEval (k := k) c lam * h * (cocharEval (k := k) c lam)⁻¹).ofConv (dynCoeff k c m a) at h1
  rw [h1]
  have h2 := cocharEval_conj_dynCoeff (k := k) (T := k) c lam m a h
  have hid : convPost k A (Algebra.ofId k k) (cocharEval (k := k) c lam) = cocharEval (k := k) c lam := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    rw [convPost_ofConv_apply]; rfl
  rwa [hid] at h2

omit [IsAlgClosed k] in
/-- Relation between `cocharEval c.neg lam` and `(cocharEval c lam)⁻¹`. -/
lemma cocharEval_neg {A : Type u} [CommRing A] [HopfAlgebra k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (lam : kˣ) :
    cocharEval (k := k) c.neg lam = (cocharEval (k := k) c lam)⁻¹ := by
  rw [← cocharEval_inv]
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  change laurentEvalT (k := k) k lam (cocharAlg k c.neg a) =
    laurentEvalT (k := k) k lam⁻¹ (cocharAlg k c a)
  rw [cocharAlg_neg, AlgHom.comp_apply]
  have hcomp : (laurentEvalT (k := k) k lam).comp (GmHopf.powAlgHom k (-1)) =
      laurentEvalT (k := k) k lam⁻¹ := by
    apply GmHopf.algHom_ext k
    simp only [AlgHom.comp_apply, GmHopf.powAlgHom_T_one]
    change laurentEvalT (k := k) k lam (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) =
      laurentEvalT (k := k) k lam⁻¹ (AddMonoidAlgebra.single (1 : ℤ) (1 : k))
    rw [laurentEvalT_single, laurentEvalT_single]
    simp [Units.val_inv_eq_inv_val]
  exact AlgHom.congr_fun hcomp (cocharAlg k c a)

/-- **Key commutator surjectivity on `U_B(c')`**: if `U = Spec (A ⧸ dynamicUnipotentIdeal k A c')`
is commutative and `lam' : kˣ` avoids the finitely many nonzero weight roots of unity of `c'`,
then `z ↦ c'(lam') * z * c'(lam')⁻¹ * z⁻¹` is surjective on `U(k)`! -/
private lemma commutator_map_surjective_dynamicUnipotent {A : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (c' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (lam' : kˣ)
    (hlam' : ∀ (D : PointDerivation k A) (m : ℤ), m ≠ 0 →
      (lam' : k) ^ m = 1 → pdWeightProj c' m D = 0)
    (hU_comm : ∀ x y : WithConv ((A ⧸ dynamicUnipotentIdeal k A c') →ₐ[k] k), x * y = y * x) :
    let t := cocharEval (k := k) c' lam'
    ∀ u : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicUnipotentIdeal k A c') u →
      ∃ z : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicUnipotentIdeal k A c') z ∧
        t * z * t⁻¹ * z⁻¹ = u := by
  intro t
  let I_U := dynamicUnipotentIdeal k A c'
  let A_U := A ⧸ I_U
  have _ : IsDomain A_U := isDomain_dynamicUnipotent c'
  have _ : Algebra.FiniteType k A_U :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_U) Ideal.Quotient.mk_surjective
  -- `conjAlgEquiv t` preserves `I_U`!
  have hconj_IU : ∀ x ∈ I_U, conjAlgEquiv t x ∈ I_U := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ (⟨a, n, hn, rfl⟩ | ⟨a, rfl⟩)
      · rw [conjAlgEquiv_cocharEval_dynCoeff, Algebra.smul_def]
        exact I_U.mul_mem_left _ (Ideal.subset_span (Or.inl ⟨a, n, hn, rfl⟩))
      · rw [map_sub, conjAlgEquiv_cocharEval_dynCoeff, zpow_zero, one_smul, AlgEquiv.commutes]
        exact Ideal.subset_span (Or.inr ⟨a, rfl⟩)
    · rw [map_zero]; exact I_U.zero_mem
    · intro a b _ _ ha hb; rw [map_add]; exact I_U.add_mem ha hb
    · intro r a _ ha; rw [smul_eq_mul, map_mul]; exact I_U.mul_mem_left _ ha
  -- Descend `conjAlgEquiv t` to `conjU : A_U →ₐ[k] A_U`!
  let conjU : A_U →ₐ[k] A_U :=
    Ideal.Quotient.liftₐ I_U ((Ideal.Quotient.mkₐ k I_U).comp (conjAlgEquiv t).toAlgHom)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hconj_IU a ha))
  let emb : WithConv (A_U →ₐ[k] k) →* WithConv (A →ₐ[k] k) :=
    kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_U)
  have hemb_inj : Function.Injective emb := by
    intro x₁ x₂ h12
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact AlgHom.congr_fun (congrArg WithConv.ofConv h12) a
  have hconjU_emb : ∀ z : WithConv (A_U →ₐ[k] k),
      emb (WithConv.toConv (z.ofConv.comp conjU)) = t * emb z * t⁻¹ := fun z => by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    have h1 := AlgHom.congr_fun (comp_conjAlgEquiv (emb z) t) a
    exact h1
  -- Define `φ_alg : A_U →ₐ[k] A_U` inducing `z ↦ (z ∘ conjU) * z⁻¹`!
  let φ_alg : A_U →ₐ[k] A_U :=
    (WithConv.toConv conjU * (WithConv.toConv (AlgHom.id k A_U))⁻¹).ofConv
  have hφ_pt : ∀ z : WithConv (A_U →ₐ[k] k),
      WithConv.toConv (z.ofConv.comp φ_alg) = WithConv.toConv (z.ofConv.comp conjU) * z⁻¹ := fun z => by
    have h1 : WithConv.toConv (z.ofConv.comp φ_alg) =
        convPost k A_U z.ofConv (WithConv.toConv conjU * (WithConv.toConv (AlgHom.id k A_U))⁻¹) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
      rw [convPost_ofConv_apply]; rfl
    rw [h1, map_mul, map_inv]
    congr 1
    · apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rw [convPost_ofConv_apply]; rfl
    · congr 1; apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rw [convPost_ofConv_apply]; rfl
  -- Upgrade `φ_alg` to `φ : A_U →ₐc[k] A_U` using `mkBialgHom_of_kPoints_isMonHom`!
  let φ : A_U →ₐc[k] A_U :=
    mkBialgHom_of_kPoints_isMonHom φ_alg
      (by
        apply hemb_inj
        rw [hφ_pt, map_mul, map_inv, hconjU_emb, map_one, mul_one, mul_inv_cancel, inv_one, mul_one])
      (fun x y => by
        have hconj_mul : WithConv.toConv ((x * y).ofConv.comp conjU) =
            WithConv.toConv (x.ofConv.comp conjU) * WithConv.toConv (y.ofConv.comp conjU) := by
          apply hemb_inj
          rw [map_mul, hconjU_emb, hconjU_emb, hconjU_emb, map_mul]; group
        rw [hφ_pt, hφ_pt, hφ_pt, hconj_mul, mul_inv_rev]
        -- Use commutativity of `U(k)`!
        have hc1 := hU_comm (WithConv.toConv (y.ofConv.comp conjU)) x⁻¹
        have hc2 := hU_comm y⁻¹ x⁻¹
        calc
          WithConv.toConv (x.ofConv.comp conjU) * WithConv.toConv (y.ofConv.comp conjU) * (y⁻¹ * x⁻¹)
              = WithConv.toConv (x.ofConv.comp conjU) * (WithConv.toConv (y.ofConv.comp conjU) * x⁻¹) * y⁻¹ := by
                rw [hc2]; group
          _ = WithConv.toConv (x.ofConv.comp conjU) * (x⁻¹ * WithConv.toConv (y.ofConv.comp conjU)) * y⁻¹ := by
                rw [hc1]
          _ = WithConv.toConv (x.ofConv.comp conjU) * x⁻¹ * (WithConv.toConv (y.ofConv.comp conjU) * y⁻¹) := by
                group)
  -- Show the differential of `φ` is injective!
  have hφ_surj : Function.Surjective (kPointsPullHom (k := k) φ) := by
    refine surjective_kPointsPullHom_of_injective_pointDerivation φ rfl fun D hD => ?_
    -- Pull `D.toDualAlgHom` back along `φ_alg`: since `D (φ x) = 0`, `D.toDualAlgHom ∘ φ_alg = 1`!
    have hD_dual1 : WithConv.toConv (D.toDualAlgHom.comp φ_alg) = 1 := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
      apply TrivSqZeroExt.ext
      · change TrivSqZeroExt.fst (D.toDualAlgHom (φ x)) = Coalgebra.counit (R := k) x
        rw [D.toDualAlgHom_fst]
        exact LinearMap.congr_fun φ.counit_comp x
      · change TrivSqZeroExt.snd (D.toDualAlgHom (φ x)) = 0
        rw [D.toDualAlgHom_snd]; exact hD x
    have hD_split : WithConv.toConv (D.toDualAlgHom.comp φ_alg) =
        WithConv.toConv (D.toDualAlgHom.comp conjU) * (WithConv.toConv D.toDualAlgHom)⁻¹ := by
      have h1 : WithConv.toConv (D.toDualAlgHom.comp φ_alg) =
          convPost k A_U D.toDualAlgHom (WithConv.toConv conjU * (WithConv.toConv (AlgHom.id k A_U))⁻¹) := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply]; rfl
      rw [h1, map_mul, map_inv]
      congr 1
      · apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rw [convPost_ofConv_apply]; rfl
      · congr 1; apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rw [convPost_ofConv_apply]; rfl
    have hD_conj_eq : WithConv.toConv (D.toDualAlgHom.comp conjU) = WithConv.toConv D.toDualAlgHom :=
      mul_inv_eq_one.mp (hD_split.symm.trans hD_dual1)
    -- Pull `D` to `E : PointDerivation k A`!
    let E : PointDerivation k A :=
      { toLinearMap := D.toLinearMap.comp (Ideal.Quotient.mkₐ k I_U).toLinearMap
        leibniz := fun a₁ a₂ => by
          change D (Ideal.Quotient.mk I_U (a₁ * a₂)) = _
          rw [map_mul, D.apply_mul, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]; rfl }
    have hE_kill : E ∈ pointDerivationKill (k := k) I_U := fun a ha => by
      change D (Ideal.Quotient.mk I_U a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hE_proj0 : ∀ m : ℤ, pdWeightProj c' m E = 0 := fun m => by
      by_cases hm0 : m ≤ 0
      · exact (mem_pointDerivationKill_dynamicUnipotent_iff c' E).mp hE_kill m hm0
      · have hm_ne : m ≠ 0 := by omega
        by_cases hlam1 : (lam' : k) ^ m = 1
        · exact hlam' E m hm_ne hlam1
        · ext a
          have hval := congrArg (fun f : A_U →ₐ[k] DualNumbers k =>
            TrivSqZeroExt.snd (f (Ideal.Quotient.mk I_U (dynCoeff k c' m a))))
            (congrArg WithConv.ofConv hD_conj_eq)
          simp only [AlgHom.comp_apply, D.toDualAlgHom_snd] at hval
          have hconj_mk : conjU (Ideal.Quotient.mk I_U (dynCoeff k c' m a)) =
              (lam' : k) ^ m • Ideal.Quotient.mk I_U (dynCoeff k c' m a) := by
            change Ideal.Quotient.mk I_U (conjAlgEquiv t (dynCoeff k c' m a)) = _
            rw [conjAlgEquiv_cocharEval_dynCoeff]; rfl
          rw [hconj_mk, map_smul, smul_eq_mul] at hval
          have hsub : ((lam' : k) ^ m - 1) * pdWeightProj c' m E a = 0 := by
            rw [pdWeightProj_apply]; change ((lam' : k) ^ m - 1) * D (Ideal.Quotient.mk I_U (dynCoeff k c' m a)) = 0
            linear_combination hval
          exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlam1)
    obtain ⟨S', hS'⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c'
    have hE0 : E = 0 := by
      rw [← pdWeightProj_sum c' hS' E]
      exact Finset.sum_eq_zero fun m _ => hE_proj0 m
    ext z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg (fun F : PointDerivation k A => F a) hE0
  -- Conclude surjectivity on `U(k)`!
  intro u hu
  let uU : WithConv (A_U →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_U u.ofConv hu)
  obtain ⟨zU, hzU⟩ := hφ_surj uU
  refine ⟨emb zU, fun a ha => ?_, ?_⟩
  · change zU.ofConv (Ideal.Quotient.mk I_U a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · have h1 : emb (kPointsPullHom (k := k) φ zU) = emb uU := congrArg emb hzU
    have huU : emb uU = u := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
    rw [huU] at h1
    have hL : emb (kPointsPullHom (k := k) φ zU) = t * emb zU * t⁻¹ * (emb zU)⁻¹ := by
      change emb (WithConv.toConv (zU.ofConv.comp φ_alg)) = _
      rw [hφ_pt, map_mul, map_inv, hconjU_emb]
    exact hL.symm.trans h1

/-- Every `k`-point of `U_B(c)` in a connected solvable group `B = Spec A` is unipotent, hence
`unipotentPartIdeal k A ≤ dynamicUnipotentIdeal k A c`. -/
private lemma unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable {A : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    unipotentPartIdeal k A ≤ dynamicUnipotentIdeal k A c := by
  let Iu := unipotentPartIdeal k A
  let I_U := dynamicUnipotentIdeal k A c
  have _ : IsDomain (A ⧸ I_U) := isDomain_dynamicUnipotent c
  have _ : Algebra.FiniteType k (A ⧸ I_U) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_U) Ideal.Quotient.mk_surjective
  obtain ⟨hIu_hopf, hIu_red, hIu_kills, _, _, _, _⟩ := unipotentPartIdeal_properties_of_solvable (k := k) (A := A) hsolv
  obtain ⟨_, AQ, _, _, _, _, inclQ, _, hAQ_split, _, _, hQ_ker, _⟩ :=
    isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
  obtain ⟨rQ, ⟨eQ⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hAQ_split)
  -- Every `k`-point `u` of `A ⧸ I_U` is unipotent (its image in the torus `Q` is `1`)!
  have hall_unip : ∀ u : WithConv (A →ₐ[k] k), KillsIdeal k A I_U u → IsUnipotentPoint u := by
    intro u hu
    have hu_mem : u ∈ uniSubgroup k k c := (killsIdeal_unipotent_iff k u).mp hu
    obtain ⟨ψ, hψ_zero, hψ_poly⟩ := hu_mem
    -- Pull `ψ` and `orbitHom` to `AQ` (which is cocommutative since `AQ ≃ₐc[k] DiagHopf k (DiagM rQ)`)!
    let pullGm : WithConv (A →ₐ[k] GmHopf k) →* WithConv (AQ →ₐ[k] GmHopf k) :=
      { toFun := fun g => WithConv.toConv (g.ofConv.comp inclQ.toAlgHom)
        map_one' := by
          apply WithConv.ext; apply AlgHom.ext; intro q
          change algebraMap k (GmHopf k) (Coalgebra.counit (R := k) (inclQ q)) =
            algebraMap k (GmHopf k) (Coalgebra.counit (R := k) q)
          exact congrArg (algebraMap k (GmHopf k)) (LinearMap.congr_fun inclQ.counit_comp q)
        map_mul' := fun g₁ g₂ => by
          apply WithConv.ext; apply AlgHom.ext; intro q
          have h1 := LinearMap.congr_fun inclQ.map_comp_comul q
          simp only [LinearMap.comp_apply] at h1
          change TensorProduct.map inclQ.toLinearMap inclQ.toLinearMap (Coalgebra.comul (R := k) q) =
            Coalgebra.comul (R := k) (inclQ q) at h1
          change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
            (Coalgebra.comul (R := k) (inclQ q))) =
            (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map
              (g₁.ofConv.comp inclQ.toAlgHom) (g₂.ofConv.comp inclQ.toAlgHom))
              (Coalgebra.comul (R := k) q))
          rw [← h1]
          have h2 : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
              (TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap ∘ₗ
                TensorProduct.map inclQ.toLinearMap inclQ.toLinearMap) =
              (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                TensorProduct.map (g₁.ofConv.comp inclQ.toAlgHom).toLinearMap
                  (g₂.ofConv.comp inclQ.toAlgHom).toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) q) }
    have hAQ_comm : ∀ g₁ g₂ : WithConv (AQ →ₐ[k] GmHopf k), g₁ * g₂ = g₂ * g₁ := by
      intro g₁ g₂
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
      rw [← eQ.symm_apply_apply q]
      generalize eQ q = f
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | single v r =>
        have hcom_f : Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r) =
            r • (AddMonoidAlgebra.single v (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single v (1 : k)) := by
          have hsr : AddMonoidAlgebra.single v r = r • AddMonoidAlgebra.single v (1 : k) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hsr, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
            Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
        have hcom : Coalgebra.comul (R := k) (eQ.symm (AddMonoidAlgebra.single v r)) =
            r • (eQ.symm (AddMonoidAlgebra.single v (1 : k)) ⊗ₜ[k]
              eQ.symm (AddMonoidAlgebra.single v (1 : k))) := by
          have h1 := LinearMap.congr_fun eQ.symm.toBialgHom.map_comp_comul (AddMonoidAlgebra.single v r)
          simp only [LinearMap.comp_apply] at h1
          change TensorProduct.map eQ.symm.toBialgHom.toLinearMap eQ.symm.toBialgHom.toLinearMap
            (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r)) =
            Coalgebra.comul (R := k) (eQ.symm (AddMonoidAlgebra.single v r)) at h1
          rw [← h1, hcom_f, map_smul, TensorProduct.map_tmul]; rfl
        change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
          (Coalgebra.comul (R := k) (eQ.symm (AddMonoidAlgebra.single v r)))) =
          (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₂.ofConv g₁.ofConv)
          (Coalgebra.comul (R := k) (eQ.symm (AddMonoidAlgebra.single v r))))
        rw [hcom, map_smul, map_smul, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
          Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
    have hconst : pullGm (convPost k A (polyT k k) ψ) =
        pullGm (convPost k A (laurentConst k k) u) := by
      rw [hψ_poly]
      change pullGm (cocharT k k c * convPost k A (laurentConst k k) u * (cocharT k k c)⁻¹) = _
      rw [map_mul, map_mul, map_inv, hAQ_comm (pullGm (cocharT k k c)), mul_assoc, mul_inv_cancel, mul_one]
    -- Therefore `(ψ.ofConv ∘ inclQ) q` is a constant polynomial equal to `u (inclQ q)`!
    have hq1 : kPointsPullHom (k := k) inclQ u = 1 := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro q
      have hp_eq := AlgHom.congr_fun (congrArg WithConv.ofConv hconst) q
      change (convPost k A (polyT k k) ψ).ofConv (inclQ q) =
        (convPost k A (laurentConst k k) u).ofConv (inclQ q) at hp_eq
      rw [convPost_ofConv_apply, convPost_ofConv_apply] at hp_eq
      change polyToLaurent k (ψ.ofConv (inclQ q)) = laurentConst k k (u.ofConv (inclQ q)) at hp_eq
      have hpoly_eq : ψ.ofConv (inclQ q) = Polynomial.C (u.ofConv (inclQ q)) := by
        ext n
        change (ψ.ofConv (inclQ q)).coeff n = (Polynomial.C (u.ofConv (inclQ q))).coeff n
        have hcoeff := congrArg (fun f : GmHopf k => f.coeff (n : ℤ)) hp_eq
        have hL : (polyToLaurent k (ψ.ofConv (inclQ q))).coeff (n : ℤ) = (ψ.ofConv (inclQ q)).coeff n := by
          generalize ψ.ofConv (inclQ q) = p
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ h₁ h₂ =>
            rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, Polynomial.coeff_add, h₁, h₂]
          | monomial m a =>
            change (Polynomial.aeval (AddMonoidAlgebra.single (1 : ℤ) (1 : k))
              (Polynomial.monomial m a)).coeff (n : ℤ) = (Polynomial.monomial m a).coeff n
            rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
              AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
              AddMonoidAlgebra.single_mul_single, zero_add, mul_one, Polynomial.coeff_monomial,
              AddMonoidAlgebra.coeff_single]
            by_cases hmn : m = n
            · subst hmn; simp
            · simp [hmn]
        rw [hL, laurentConst_coeff] at hcoeff
        rw [hcoeff, Polynomial.coeff_C]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl
      have h0 := AlgHom.congr_fun (congrArg WithConv.ofConv (MonoidHom.mem_ker.mp hψ_zero)) (inclQ q)
      rw [convPost_ofConv_apply] at h0
      change Polynomial.eval 0 (ψ.ofConv (inclQ q)) = Coalgebra.counit (R := k) (inclQ q) at h0
      rw [hpoly_eq, Polynomial.eval_C] at h0
      change u.ofConv (inclQ q) = Coalgebra.counit (R := k) q
      rw [h0]
      exact LinearMap.congr_fun inclQ.counit_comp q
    exact (hQ_ker u).mp hq1
  -- Since `A ⧸ I_U` is reduced, `Iu ≤ I_U`!
  intro a ha
  have hnil : IsNilpotent (Ideal.Quotient.mk I_U a) := by
    refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
    let u : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_U))
    have hu : KillsIdeal k A I_U u := fun x hx => by
      change f (Ideal.Quotient.mk I_U x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    exact (hIu_kills u).mpr (hall_unip u hu) a ha
  exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero

/-- Abstract surjectivity of the triple multiplication map `Spec B₁ × Spec B₂ × Spec B₃ → Spec Au`
for a commutative connected affine group `Spec Au` when `algDim B₁ + algDim B₂ + algDim B₃ = algDim Au`
and the sum of the three pushed-forward tangent spaces is direct (injective). -/
private lemma surj_triple_mul_comm {Au B₁ B₂ B₃ : Type u}
    [CommRing Au] [IsDomain Au] [HopfAlgebra k Au] [Algebra.FiniteType k Au]
    [CommRing B₁] [IsDomain B₁] [HopfAlgebra k B₁] [Algebra.FiniteType k B₁]
    [CommRing B₂] [IsDomain B₂] [HopfAlgebra k B₂] [Algebra.FiniteType k B₂]
    [CommRing B₃] [IsDomain B₃] [HopfAlgebra k B₃] [Algebra.FiniteType k B₃]
    (hAu_comm : ∀ x y : WithConv (Au →ₐ[k] k), x * y = y * x)
    (π₁ : Au →ₐc[k] B₁) (π₂ : Au →ₐc[k] B₂) (π₃ : Au →ₐc[k] B₃)
    (hdim : algDim B₁ + algDim B₂ + algDim B₃ = algDim Au)
    (hlie_inj : ∀ (E₁ : PointDerivation k B₁) (E₂ : PointDerivation k B₂) (E₃ : PointDerivation k B₃),
      (∀ x : Au, E₁ (π₁ x) + E₂ (π₂ x) + E₃ (π₃ x) = 0) → E₁ = 0 ∧ E₂ = 0 ∧ E₃ = 0) :
    ∀ w : WithConv (Au →ₐ[k] k),
      ∃ (x₁ : WithConv (B₁ →ₐ[k] k)) (x₂ : WithConv (B₂ →ₐ[k] k)) (x₃ : WithConv (B₃ →ₐ[k] k)),
        w = kPointsPullHom (k := k) π₁ x₁ * kPointsPullHom (k := k) π₂ x₂ * kPointsPullHom (k := k) π₃ x₃ := by
  have _ : Algebra.FiniteType k (TensorProduct k B₁ B₂) := algebraFiniteType_tensorProduct (k := k)
  have _ : Algebra.FiniteType k (TensorProduct k (TensorProduct k B₁ B₂) B₃) :=
    algebraFiniteType_tensorProduct (k := k)
  have _ : IsDomain (TensorProduct k B₁ B₂) := isDomain_tensorProduct_of_isAlgClosed
  have _ : IsDomain (TensorProduct k (TensorProduct k B₁ B₂) B₃) :=
    isDomain_tensorProduct_of_isAlgClosed
  have hdimC : algDim Au = algDim (TensorProduct k (TensorProduct k B₁ B₂) B₃) := by
    rw [algDim_tensorProduct (k := k), algDim_tensorProduct (k := k), hdim]
  -- Helper: `includeLeft` and `includeRight` are `BialgHom`s!
  let incL : ∀ {X Y : Type u} [CommRing X] [HopfAlgebra k X] [CommRing Y] [HopfAlgebra k Y],
      X →ₐc[k] TensorProduct k X Y := fun {X Y} _ _ _ _ =>
    { __ := Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := X) (B := Y)
      map_smul' := map_smul (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := X) (B := Y))
      counit_comp := by
        apply LinearMap.ext; intro x
        change Coalgebra.counit (R := k) (x ⊗ₜ[k] (1 : Y)) = Coalgebra.counit (R := k) x
        simp [Bialgebra.counit_one]
      map_comp_comul := by
        apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply]
        change TensorProduct.map (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := X) (B := Y)).toLinearMap
            (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := X) (B := Y)).toLinearMap
            (Coalgebra.comul (R := k) x) =
          Coalgebra.comul (R := k) (x ⊗ₜ[k] (1 : Y))
        rw [TensorProduct.comul_def, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul,
          Bialgebra.comul_one, Algebra.TensorProduct.one_def]
        generalize Coalgebra.comul (R := k) x = z
        induction z using TensorProduct.inductionOn with
        | tmul x₁ x₂ =>
          simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
            Algebra.TensorProduct.includeLeft_apply]
          rfl
        | add z₁ z₂ h₁ h₂ =>
          rw [map_add, TensorProduct.add_tmul, map_add, h₁, h₂] }
  let incR : ∀ {X Y : Type u} [CommRing X] [HopfAlgebra k X] [CommRing Y] [HopfAlgebra k Y],
      Y →ₐc[k] TensorProduct k X Y := fun {X Y} _ _ _ _ =>
    { __ := Algebra.TensorProduct.includeRight (R := k) (A := X) (B := Y)
      map_smul' := map_smul (Algebra.TensorProduct.includeRight (R := k) (A := X) (B := Y))
      counit_comp := by
        apply LinearMap.ext; intro y
        change Coalgebra.counit (R := k) ((1 : X) ⊗ₜ[k] y) = Coalgebra.counit (R := k) y
        simp [Bialgebra.counit_one]
      map_comp_comul := by
        apply LinearMap.ext; intro y
        simp only [LinearMap.comp_apply]
        change TensorProduct.map (Algebra.TensorProduct.includeRight (R := k) (A := X) (B := Y)).toLinearMap
            (Algebra.TensorProduct.includeRight (R := k) (A := X) (B := Y)).toLinearMap
            (Coalgebra.comul (R := k) y) =
          Coalgebra.comul (R := k) ((1 : X) ⊗ₜ[k] y)
        rw [TensorProduct.comul_def, LinearMap.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul,
          Bialgebra.comul_one, Algebra.TensorProduct.one_def]
        generalize Coalgebra.comul (R := k) y = z
        induction z using TensorProduct.inductionOn with
        | tmul y₁ y₂ =>
          simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
            Algebra.TensorProduct.includeRight_apply]
          rfl
        | add z₁ z₂ h₁ h₂ =>
          rw [map_add, TensorProduct.tmul_add, map_add, h₁, h₂] }
  let ι₁ : B₁ →ₐc[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ :=
    (incL (X := TensorProduct k B₁ B₂) (Y := B₃)).comp (incL (X := B₁) (Y := B₂))
  let ι₂ : B₂ →ₐc[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ :=
    (incL (X := TensorProduct k B₁ B₂) (Y := B₃)).comp (incR (X := B₁) (Y := B₂))
  let ι₃ : B₃ →ₐc[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ :=
    incR (X := TensorProduct k B₁ B₂) (Y := B₃)
  let f₁ : Au →ₐc[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ := ι₁.comp π₁
  let f₂ : Au →ₐc[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ := ι₂.comp π₂
  let f₃ : Au →ₐc[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ := ι₃.comp π₃
  let g₁ : WithConv (Au →ₐ[k] TensorProduct k (TensorProduct k B₁ B₂) B₃) := WithConv.toConv f₁.toAlgHom
  let g₂ : WithConv (Au →ₐ[k] TensorProduct k (TensorProduct k B₁ B₂) B₃) := WithConv.toConv f₂.toAlgHom
  let g₃ : WithConv (Au →ₐ[k] TensorProduct k (TensorProduct k B₁ B₂) B₃) := WithConv.toConv f₃.toAlgHom
  let φ_alg : Au →ₐ[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ := (g₁ * g₂ * g₃).ofConv
  have hφ_eval : ∀ x : WithConv (TensorProduct k (TensorProduct k B₁ B₂) B₃ →ₐ[k] k),
      WithConv.toConv (x.ofConv.comp φ_alg) =
        kPointsPullHom (k := k) f₁ x * kPointsPullHom (k := k) f₂ x * kPointsPullHom (k := k) f₃ x := fun x => by
    have h1 : WithConv.toConv (x.ofConv.comp φ_alg) = convPost k Au x.ofConv (g₁ * g₂ * g₃) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro z; rw [convPost_ofConv_apply]; rfl
    rw [h1, map_mul, map_mul]
    congr 1
    · congr 1
      · apply WithConv.ofConv_injective; apply AlgHom.ext; intro z; rw [convPost_ofConv_apply]; rfl
      · apply WithConv.ofConv_injective; apply AlgHom.ext; intro z; rw [convPost_ofConv_apply]; rfl
    · apply WithConv.ofConv_injective; apply AlgHom.ext; intro z; rw [convPost_ofConv_apply]; rfl
  let φ : Au →ₐc[k] TensorProduct k (TensorProduct k B₁ B₂) B₃ :=
    mkBialgHom_of_kPoints_isMonHom φ_alg
      (by rw [hφ_eval, map_one, map_one, map_one, one_mul, one_mul])
      (fun x y => by
        rw [hφ_eval, hφ_eval, hφ_eval, map_mul, map_mul, map_mul]
        generalize kPointsPullHom (k := k) f₁ x = a₁
        generalize kPointsPullHom (k := k) f₁ y = b₁
        generalize kPointsPullHom (k := k) f₂ x = a₂
        generalize kPointsPullHom (k := k) f₂ y = b₂
        generalize kPointsPullHom (k := k) f₃ x = a₃
        generalize kPointsPullHom (k := k) f₃ y = b₃
        calc
          a₁ * b₁ * (a₂ * b₂) * (a₃ * b₃)
              = a₁ * (b₁ * a₂) * b₂ * a₃ * b₃ := by group
          _ = a₁ * (a₂ * b₁) * b₂ * a₃ * b₃ := by rw [hAu_comm b₁ a₂]
          _ = a₁ * a₂ * (b₁ * b₂ * a₃) * b₃ := by group
          _ = a₁ * a₂ * (a₃ * (b₁ * b₂)) * b₃ := by rw [hAu_comm (b₁ * b₂) a₃]
          _ = a₁ * a₂ * a₃ * (b₁ * b₂ * b₃) := by group)
  have hφ_surj : Function.Surjective (kPointsPullHom (k := k) φ) := by
    refine surjective_kPointsPullHom_of_injective_pointDerivation φ hdimC fun D hD => ?_
    let D₁ : PointDerivation k B₁ :=
      { toLinearMap := D.toLinearMap.comp ι₁.toLinearMap
        leibniz := fun a₁ a₂ => by
          change D (ι₁ (a₁ * a₂)) = _
          rw [map_mul, D.apply_mul]
          have hε₁ := LinearMap.congr_fun ι₁.counit_comp a₁
          have hε₂ := LinearMap.congr_fun ι₁.counit_comp a₂
          change Coalgebra.counit (R := k) (ι₁ a₁) = Coalgebra.counit (R := k) a₁ at hε₁
          change Coalgebra.counit (R := k) (ι₁ a₂) = Coalgebra.counit (R := k) a₂ at hε₂
          rw [hε₁, hε₂]; rfl }
    let D₂ : PointDerivation k B₂ :=
      { toLinearMap := D.toLinearMap.comp ι₂.toLinearMap
        leibniz := fun a₁ a₂ => by
          change D (ι₂ (a₁ * a₂)) = _
          rw [map_mul, D.apply_mul]
          have hε₁ := LinearMap.congr_fun ι₂.counit_comp a₁
          have hε₂ := LinearMap.congr_fun ι₂.counit_comp a₂
          change Coalgebra.counit (R := k) (ι₂ a₁) = Coalgebra.counit (R := k) a₁ at hε₁
          change Coalgebra.counit (R := k) (ι₂ a₂) = Coalgebra.counit (R := k) a₂ at hε₂
          rw [hε₁, hε₂]; rfl }
    let D₃ : PointDerivation k B₃ :=
      { toLinearMap := D.toLinearMap.comp ι₃.toLinearMap
        leibniz := fun a₁ a₂ => by
          change D (ι₃ (a₁ * a₂)) = _
          rw [map_mul, D.apply_mul]
          have hε₁ := LinearMap.congr_fun ι₃.counit_comp a₁
          have hε₂ := LinearMap.congr_fun ι₃.counit_comp a₂
          change Coalgebra.counit (R := k) (ι₃ a₁) = Coalgebra.counit (R := k) a₁ at hε₁
          change Coalgebra.counit (R := k) (ι₃ a₂) = Coalgebra.counit (R := k) a₂ at hε₂
          rw [hε₁, hε₂]; rfl }
    let E₁ : PointDerivation k Au :=
      { toLinearMap := D₁.toLinearMap.comp π₁.toLinearMap
        leibniz := fun a₁ a₂ => by
          change D₁ (π₁ (a₁ * a₂)) = _
          rw [map_mul, D₁.apply_mul]
          have hε₁ := LinearMap.congr_fun π₁.counit_comp a₁
          have hε₂ := LinearMap.congr_fun π₁.counit_comp a₂
          change Coalgebra.counit (R := k) (π₁ a₁) = Coalgebra.counit (R := k) a₁ at hε₁
          change Coalgebra.counit (R := k) (π₁ a₂) = Coalgebra.counit (R := k) a₂ at hε₂
          rw [hε₁, hε₂]; rfl }
    let E₂ : PointDerivation k Au :=
      { toLinearMap := D₂.toLinearMap.comp π₂.toLinearMap
        leibniz := fun a₁ a₂ => by
          change D₂ (π₂ (a₁ * a₂)) = _
          rw [map_mul, D₂.apply_mul]
          have hε₁ := LinearMap.congr_fun π₂.counit_comp a₁
          have hε₂ := LinearMap.congr_fun π₂.counit_comp a₂
          change Coalgebra.counit (R := k) (π₂ a₁) = Coalgebra.counit (R := k) a₁ at hε₁
          change Coalgebra.counit (R := k) (π₂ a₂) = Coalgebra.counit (R := k) a₂ at hε₂
          rw [hε₁, hε₂]; rfl }
    let E₃ : PointDerivation k Au :=
      { toLinearMap := D₃.toLinearMap.comp π₃.toLinearMap
        leibniz := fun a₁ a₂ => by
          change D₃ (π₃ (a₁ * a₂)) = _
          rw [map_mul, D₃.apply_mul]
          have hε₁ := LinearMap.congr_fun π₃.counit_comp a₁
          have hε₂ := LinearMap.congr_fun π₃.counit_comp a₂
          change Coalgebra.counit (R := k) (π₃ a₁) = Coalgebra.counit (R := k) a₁ at hε₁
          change Coalgebra.counit (R := k) (π₃ a₂) = Coalgebra.counit (R := k) a₂ at hε₂
          rw [hε₁, hε₂]; rfl }
    have hdual : WithConv.toConv (D.toDualAlgHom.comp φ_alg) =
        WithConv.toConv E₁.toDualAlgHom * WithConv.toConv E₂.toDualAlgHom * WithConv.toConv E₃.toDualAlgHom := by
      have h1 : WithConv.toConv (D.toDualAlgHom.comp φ_alg) = convPost k Au D.toDualAlgHom (g₁ * g₂ * g₃) := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rw [convPost_ofConv_apply]; rfl
      rw [h1, map_mul, map_mul]
      congr 1
      · congr 1
        · apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
          rw [convPost_ofConv_apply]; apply TrivSqZeroExt.ext
          · simp only [g₁, D.toDualAlgHom_fst, PointDerivation.toDualAlgHom_fst]
            exact LinearMap.congr_fun f₁.counit_comp a
          · simp only [g₁, D.toDualAlgHom_snd, PointDerivation.toDualAlgHom_snd]; rfl
        · apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
          rw [convPost_ofConv_apply]; apply TrivSqZeroExt.ext
          · simp only [g₂, D.toDualAlgHom_fst, PointDerivation.toDualAlgHom_fst]
            exact LinearMap.congr_fun f₂.counit_comp a
          · simp only [g₂, D.toDualAlgHom_snd, PointDerivation.toDualAlgHom_snd]; rfl
      · apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        rw [convPost_ofConv_apply]; apply TrivSqZeroExt.ext
        · simp only [g₃, D.toDualAlgHom_fst, PointDerivation.toDualAlgHom_fst]
          exact LinearMap.congr_fun f₃.counit_comp a
        · simp only [g₃, D.toDualAlgHom_snd, PointDerivation.toDualAlgHom_snd]; rfl
    rw [← PointDerivation.toDualAlgHom_add, ← PointDerivation.toDualAlgHom_add] at hdual
    have hsum0 : ∀ a : Au, D₁ (π₁ a) + D₂ (π₂ a) + D₃ (π₃ a) = 0 := fun a => by
      have h := congrArg (fun f : Au →ₐ[k] DualNumbers k => TrivSqZeroExt.snd (f a))
        (congrArg WithConv.ofConv hdual)
      simp only [AlgHom.comp_apply, D.toDualAlgHom_snd, PointDerivation.toDualAlgHom_snd] at h
      exact h.symm.trans (hD a)
    obtain ⟨hD₁0, hD₂0, hD₃0⟩ := hlie_inj D₁ D₂ D₃ hsum0
    ext z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => rw [map_add, h₁, h₂]; simp
    | tmul w₁₂ w₃ =>
      have hD3 : D ((1 : TensorProduct k B₁ B₂) ⊗ₜ[k] w₃) = 0 :=
        congrArg (fun F : PointDerivation k B₃ => F w₃) hD₃0
      have hD12 : D (w₁₂ ⊗ₜ[k] (1 : B₃)) = 0 := by
        induction w₁₂ using TensorProduct.inductionOn with
        | add u₁ u₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, h₁, h₂, add_zero]
        | tmul w₁ w₂ =>
          have hsp2 : (w₁ ⊗ₜ[k] w₂) ⊗ₜ[k] (1 : B₃) =
              ((w₁ ⊗ₜ[k] (1 : B₂)) ⊗ₜ[k] (1 : B₃)) * (((1 : B₁) ⊗ₜ[k] w₂) ⊗ₜ[k] (1 : B₃)) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              mul_one, one_mul, mul_one]
          rw [hsp2, D.apply_mul]
          have hD1 : D ((w₁ ⊗ₜ[k] (1 : B₂)) ⊗ₜ[k] (1 : B₃)) = 0 :=
            congrArg (fun F : PointDerivation k B₁ => F w₁) hD₁0
          have hD2 : D (((1 : B₁) ⊗ₜ[k] w₂) ⊗ₜ[k] (1 : B₃)) = 0 :=
            congrArg (fun F : PointDerivation k B₂ => F w₂) hD₂0
          rw [hD1, hD2, zero_mul, mul_zero, add_zero]
      have hsplit : w₁₂ ⊗ₜ[k] w₃ = (w₁₂ ⊗ₜ[k] (1 : B₃)) * ((1 : TensorProduct k B₁ B₂) ⊗ₜ[k] w₃) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hsplit, D.apply_mul, hD12, hD3, zero_mul, mul_zero, add_zero]; rfl
  intro w
  obtain ⟨x, hx⟩ := hφ_surj w
  refine ⟨kPointsPullHom (k := k) ι₁ x, kPointsPullHom (k := k) ι₂ x, kPointsPullHom (k := k) ι₃ x, ?_⟩
  rw [← hx]
  exact hφ_eval x

/-- **Triangular decomposition of commutative `B_u`**: when `B = Spec A` is connected solvable with
commutative unipotent part `B_u`, and `c : 𝔾_m → B` is a cocharacter whose dynamic Levi
`L_B(c) = C_B(T₁)` contains a maximal torus `T₁`, every `w ∈ B_u(k)` factors as
`w = u⁻ * z₀ * u⁺` with `u⁻ ∈ U_B(-c)(k)`, `z₀ ∈ L_B(c)(k) ∩ B_u(k)`, `u⁺ ∈ U_B(c)(k)`! -/
private lemma unipotent_decomp_of_comm_unipotent {A : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (hU_comm : ∀ x y : WithConv (A →ₐ[k] k), IsUnipotentPoint x → IsUnipotentPoint y → x * y = y * x)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (I₁ : Ideal A) [I₁.IsHopfIdeal k] [IsDomain (A ⧸ I₁)]
    (hT₁ : IsTorus k ((Spec ↧(A ⧸ I₁)).asOver (Spec ↧k)))
    (hdim₁ : algDim (A ⧸ I₁) = algDim A - algDim (A ⧸ unipotentPartIdeal k A))
    (hIL_le_I₁ : dynamicLeviIdeal k A c ≤ I₁) :
    ∀ w : WithConv (A →ₐ[k] k), IsUnipotentPoint w →
      ∃ u_m z₀ u_p : WithConv (A →ₐ[k] k),
        KillsIdeal k A (dynamicUnipotentIdeal k A c.neg) u_m ∧
        KillsIdeal k A (dynamicLeviIdeal k A c) z₀ ∧ IsUnipotentPoint z₀ ∧
        KillsIdeal k A (dynamicUnipotentIdeal k A c) u_p ∧
        w = u_m * z₀ * u_p := by
  let Iu := unipotentPartIdeal k A
  have ⟨hIu_hopf, hIu_red, hIu_kills, _, _, _, _⟩ := unipotentPartIdeal_properties_of_solvable (k := k) (A := A) hsolv
  have _ : IsDomain (A ⧸ Iu) := isDomain_unipotentPartIdeal_of_solvable (k := k) (A := A) hsolv
  have _ : Algebra.FiniteType k (A ⧸ Iu) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Iu) Ideal.Quotient.mk_surjective
  let I_Um := dynamicUnipotentIdeal k A c.neg
  let I_L := dynamicLeviIdeal k A c
  let I_Up := dynamicUnipotentIdeal k A c
  have _ : IsDomain (A ⧸ I_Um) := isDomain_dynamicUnipotent c.neg
  have _ : IsDomain (A ⧸ I_L) := isDomain_dynamicLevi c
  have _ : IsDomain (A ⧸ I_Up) := isDomain_dynamicUnipotent c
  have _ : Algebra.FiniteType k (A ⧸ I_Um) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Um) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (A ⧸ I_L) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_L) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (A ⧸ I_Up) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Up) Ideal.Quotient.mk_surjective
  -- `L_B(c)` is connected solvable; define its unipotent part `I_Lu`!
  have hL_solv : Group.IsSolvable (WithConv ((A ⧸ I_L) →ₐ[k] k)) := by
    let embL := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_L)
    have hinj : Function.Injective embL := by
      intro x y hxy; apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact AlgHom.congr_fun (congrArg WithConv.ofConv hxy) a
    exact Group.isSolvable_of_isSolvable_injective hinj
  have ⟨hLu_hopf, _, hLu_kills, _, _, _, _⟩ :=
    unipotentPartIdeal_properties_of_solvable (k := k) (A := A ⧸ I_L) hL_solv
  have _ : IsDomain ((A ⧸ I_L) ⧸ unipotentPartIdeal k (A ⧸ I_L)) :=
    isDomain_unipotentPartIdeal_of_solvable (k := k) (A := A ⧸ I_L) hL_solv
  let J_Lu := unipotentPartIdeal k (A ⧸ I_L)
  let I_Lu : Ideal A := J_Lu.comap (Ideal.Quotient.mk I_L)
  let eLu_alg : (A ⧸ I_Lu) ≃ₐ[k] ((A ⧸ I_L) ⧸ J_Lu) :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ I_Lu ((Ideal.Quotient.mkₐ k J_Lu).comp (Ideal.Quotient.mkₐ k I_L))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
      intro x y h
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      change Ideal.Quotient.mk I_L (a - b) ∈ J_Lu
      rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk I_Lu a, rfl⟩⟩
  have _ : I_Lu.IsHopfIdeal k := by
    refine { counit_eq_zero := fun a ha => ?_, map_mkQ_comul_eq_zero := fun a ha => ?_, antipode_mem := fun a ha => ?_ }
    · have h1 := Submodule.IsCoideal.counit_eq_zero (I := J_Lu.restrictScalars k) ha
      rwa [Bialgebra.Quotient.counit_mk] at h1
    · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J_Lu.restrictScalars k) ha
      change TensorProduct.map (Ideal.Quotient.mkₐ k J_Lu).toLinearMap (Ideal.Quotient.mkₐ k J_Lu).toLinearMap
        (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_L a)) = 0 at h1
      rw [Bialgebra.Quotient.comul_mk] at h1
      change TensorProduct.map (Ideal.Quotient.mkₐ k I_Lu).toLinearMap (Ideal.Quotient.mkₐ k I_Lu).toLinearMap
        (Coalgebra.comul (R := k) a) = 0
      apply (TensorProduct.congr eLu_alg.toLinearEquiv eLu_alg.toLinearEquiv).injective
      rw [map_zero]
      have hcomp2 : TensorProduct.map eLu_alg.toLinearMap eLu_alg.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I_Lu).toLinearMap (Ideal.Quotient.mkₐ k I_Lu).toLinearMap =
          TensorProduct.map (Ideal.Quotient.mkₐ k J_Lu).toLinearMap (Ideal.Quotient.mkₐ k J_Lu).toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I_L).toLinearMap (Ideal.Quotient.mkₐ k I_L).toLinearMap := by
        apply TensorProduct.ext'; intro x y; rfl
      change (TensorProduct.map eLu_alg.toLinearMap eLu_alg.toLinearMap ∘ₗ
        TensorProduct.map (Ideal.Quotient.mkₐ k I_Lu).toLinearMap (Ideal.Quotient.mkₐ k I_Lu).toLinearMap)
        (Coalgebra.comul (R := k) a) = 0
      rw [hcomp2, LinearMap.comp_apply]; exact h1
    · change Ideal.Quotient.mk I_L (HopfAlgebra.antipode k a) ∈ J_Lu
      rw [← HopfAlgebra.Quotient.antipode_mk]
      exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
  have _ : IsDomain (A ⧸ I_Lu) :=
    Function.Injective.isDomain eLu_alg.toRingEquiv.toRingHom eLu_alg.injective
  have _ : Algebra.FiniteType k (A ⧸ I_Lu) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_Lu) Ideal.Quotient.mk_surjective
  have hIL_le_ILu : I_L ≤ I_Lu := fun a ha => by
    change Ideal.Quotient.mk I_L a ∈ J_Lu
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact J_Lu.zero_mem
  have hIu_le_Um : Iu ≤ I_Um := unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c.neg
  have hIu_le_Up : Iu ≤ I_Up := unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c
  have hIu_le_Lu : Iu ≤ I_Lu := by
    intro a ha
    have hnil : IsNilpotent (Ideal.Quotient.mk I_Lu a) := by
      refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
      let gLu : WithConv ((A ⧸ I_Lu) →ₐ[k] k) := WithConv.toConv f
      let gL : WithConv ((A ⧸ I_L) →ₐ[k] k) := WithConv.toConv ((f.comp eLu_alg.symm.toAlgHom).comp (Ideal.Quotient.mkₐ k J_Lu))
      have hgL_unip : IsUnipotentPoint gL := (hLu_kills gL).mp fun z hz => by
        change f (eLu_alg.symm (Ideal.Quotient.mk J_Lu z)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero, map_zero]
      let mkL := Bialgebra.Quotient.mkBialgHom (R := k) I_L
      have hg_unip := isUnipotentPoint_kPointsPullHom mkL hgL_unip
      have hg_eq : (kPointsPullHom (k := k) mkL gL).ofConv a = f (Ideal.Quotient.mk I_Lu a) := by
        change f (eLu_alg.symm (eLu_alg (Ideal.Quotient.mk I_Lu a))) = _
        rw [eLu_alg.symm_apply_apply]
      rw [← hg_eq]
      exact (hIu_kills (kPointsPullHom (k := k) mkL gL)).mpr hg_unip a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
  -- Compute `algDim (A ⧸ I_Lu) = algDim (A ⧸ I_L) - (algDim A - algDim (A ⧸ Iu))`!
  have hdim_Lu : algDim (A ⧸ I_L) - algDim (A ⧸ I_Lu) = algDim A - algDim (A ⧸ Iu) := by
    -- Lower bound: `T₁ ≤ L_B(c)` gives `algDim T₁ ≤ algDim L - algDim L_u`!
    let J₁ : Ideal (A ⧸ I_L) := I₁.map (Ideal.Quotient.mk I_L)
    let eJ₁_alg : ((A ⧸ I_L) ⧸ J₁) ≃ₐ[k] (A ⧸ I₁) :=
      AlgEquiv.ofBijective
        (Ideal.Quotient.liftₐ J₁ (Ideal.Quotient.liftₐ I_L (Ideal.Quotient.mkₐ k I₁)
          (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hIL_le_I₁ ha))) (by
          intro y hy
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
          obtain ⟨a, ha, rfl⟩ := hy
          exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
        intro x y h
        obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x'
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y'
        apply Ideal.Quotient.eq.mpr
        rw [← map_sub]
        exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp h), by
        intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨Ideal.Quotient.mk J₁ (Ideal.Quotient.mk I_L a), rfl⟩⟩
    have _ : J₁.IsHopfIdeal k := by
      refine { counit_eq_zero := fun y hy => ?_, map_mkQ_comul_eq_zero := fun y hy => ?_, antipode_mem := fun y hy => ?_ }
      · change y ∈ Ideal.map (Ideal.Quotient.mk I_L) I₁ at hy
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        rw [Bialgebra.Quotient.counit_mk]; exact Submodule.IsCoideal.counit_eq_zero (I := I₁.restrictScalars k) ha
      · change y ∈ Ideal.map (Ideal.Quotient.mk I_L) I₁ at hy
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        change TensorProduct.map (Ideal.Quotient.mkₐ k J₁).toLinearMap (Ideal.Quotient.mkₐ k J₁).toLinearMap
          (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_L a)) = 0
        rw [Bialgebra.Quotient.comul_mk]
        apply (TensorProduct.congr eJ₁_alg.toLinearEquiv eJ₁_alg.toLinearEquiv).injective
        rw [map_zero]
        have hcomp : TensorProduct.map eJ₁_alg.toLinearMap eJ₁_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k J₁).toLinearMap (Ideal.Quotient.mkₐ k J₁).toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_L).toLinearMap (Ideal.Quotient.mkₐ k I_L).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k I₁).toLinearMap (Ideal.Quotient.mkₐ k I₁).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        change (TensorProduct.map eJ₁_alg.toLinearMap eJ₁_alg.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k J₁).toLinearMap (Ideal.Quotient.mkₐ k J₁).toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I_L).toLinearMap (Ideal.Quotient.mkₐ k I_L).toLinearMap)
          (Coalgebra.comul (R := k) a) = 0
        rw [hcomp]
        exact Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := I₁.restrictScalars k) ha
      · rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        rw [HopfAlgebra.Quotient.antipode_mk]
        exact Ideal.mem_map_of_mem _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
    have _ : IsDomain ((A ⧸ I_L) ⧸ J₁) :=
      Function.Injective.isDomain eJ₁_alg.toRingEquiv.toRingHom eJ₁_alg.injective
    let eJ₁_bialg : ((A ⧸ I_L) ⧸ J₁) ≃ₐc[k] (A ⧸ I₁) :=
      { __ := eJ₁_alg
        map_smul' := map_smul eJ₁_alg
        counit_comp := by
          apply LinearMap.ext; intro z
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk I₁ a) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk J₁ (Ideal.Quotient.mk I_L a))
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro z
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eJ₁_alg.toLinearMap eJ₁_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk J₁ (Ideal.Quotient.mk I_L a))) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk I₁ a)
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have hcomp : TensorProduct.map eJ₁_alg.toLinearMap eJ₁_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k J₁).toLinearMap (Ideal.Quotient.mkₐ k J₁).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_L).toLinearMap (Ideal.Quotient.mkₐ k I_L).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k I₁).toLinearMap (Ideal.Quotient.mkₐ k I₁).toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          exact LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) a) }
    obtain ⟨r₁, ⟨e₁⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT₁
    have hJ₁_torus : IsTorus k ((Spec ↧((A ⧸ I_L) ⧸ J₁)).asOver (Spec ↧k)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eJ₁_bialg.trans e₁))
    have hle1 : algDim (A ⧸ I₁) ≤ algDim (A ⧸ I_L) - algDim (A ⧸ I_Lu) := by
      obtain ⟨_, QL, _, _, _, _, inclQL, _, _, _, _, hQL_ker, hQL_dim⟩ :=
        isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A ⧸ I_L) hL_solv
      have h := (torus_rank_bound_and_bijection_of_solvable inclQL hQL_ker J₁ hJ₁_torus).1
      rw [algDim_eq_of_ringEquiv eJ₁_alg.toRingEquiv] at h
      rw [algDim_eq_of_ringEquiv eLu_alg.toRingEquiv]
      dsimp only [J_Lu]
      omega
    -- Upper bound: a maximal torus of `L_B(c)` is also a torus of `B`!
    obtain ⟨J_T, _, _, hJT_split, _, hJT_dim⟩ :=
      exists_maximalTorus_le_of_solvable_torus hL_solv J₁ hJ₁_torus
    let I_T : Ideal A := J_T.comap (Ideal.Quotient.mk I_L)
    let eT_alg : (A ⧸ I_T) ≃ₐ[k] ((A ⧸ I_L) ⧸ J_T) :=
      AlgEquiv.ofBijective
        (Ideal.Quotient.liftₐ I_T ((Ideal.Quotient.mkₐ k J_T).comp (Ideal.Quotient.mkₐ k I_L))
          (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
        intro x y h
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply Ideal.Quotient.eq.mpr
        change Ideal.Quotient.mk I_L (a - b) ∈ J_T
        rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
        intro z
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk I_T a, rfl⟩⟩
    have _ : I_T.IsHopfIdeal k := by
      refine { counit_eq_zero := fun a ha => ?_, map_mkQ_comul_eq_zero := fun a ha => ?_, antipode_mem := fun a ha => ?_ }
      · have h1 := Submodule.IsCoideal.counit_eq_zero (I := J_T.restrictScalars k) ha
        rwa [Bialgebra.Quotient.counit_mk] at h1
      · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J_T.restrictScalars k) ha
        change TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap
          (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_L a)) = 0 at h1
        rw [Bialgebra.Quotient.comul_mk] at h1
        change TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap
          (Coalgebra.comul (R := k) a) = 0
        apply (TensorProduct.congr eT_alg.toLinearEquiv eT_alg.toLinearEquiv).injective
        rw [map_zero]
        have hcomp2 : TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k I_L).toLinearMap (Ideal.Quotient.mkₐ k I_L).toLinearMap := by
          apply TensorProduct.ext'; intro x y; rfl
        change (TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
          TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap)
          (Coalgebra.comul (R := k) a) = 0
        rw [hcomp2, LinearMap.comp_apply]; exact h1
      · change Ideal.Quotient.mk I_L (HopfAlgebra.antipode k a) ∈ J_T
        rw [← HopfAlgebra.Quotient.antipode_mk]
        exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
    have _ : IsDomain (A ⧸ I_T) :=
      Function.Injective.isDomain eT_alg.toRingEquiv.toRingHom eT_alg.injective
    let eT_bialg : (A ⧸ I_T) ≃ₐc[k] ((A ⧸ I_L) ⧸ J_T) :=
      { __ := eT_alg
        map_smul' := map_smul eT_alg
        counit_comp := by
          apply LinearMap.ext; intro z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_L a)) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a)
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_L a))
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have hcomp2 : TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_L).toLinearMap (Ideal.Quotient.mkₐ k I_L).toLinearMap := by
            apply TensorProduct.ext'; intro x y; rfl
          exact LinearMap.congr_fun hcomp2 (Coalgebra.comul (R := k) a) }
    obtain ⟨rT, ⟨eT_diag⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus
      ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJT_split)
    have hIT_torus : IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)) :=
      (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eT_bialg.trans eT_diag))
    have hle2 : algDim (A ⧸ I_L) - algDim (A ⧸ I_Lu) ≤ algDim A - algDim (A ⧸ Iu) := by
      obtain ⟨_, QA, _, _, _, _, inclQA, _, _, _, _, hQA_ker, hQA_dim⟩ :=
        isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
      have h := (torus_rank_bound_and_bijection_of_solvable inclQA hQA_ker I_T hIT_torus).1
      rw [algDim_eq_of_ringEquiv eT_alg.toRingEquiv, hJT_dim,
        ← algDim_eq_of_ringEquiv eLu_alg.toRingEquiv] at h
      dsimp only [Iu]
      omega
    dsimp only [Iu] at hle1 hle2 hdim₁ ⊢
    omega
  -- Exact dimension sum `algDim U_B(-c) + algDim L_u + algDim U_B(c) = algDim B_u`!
  have hdim_u_sum : algDim (A ⧸ I_Um) + algDim (A ⧸ I_Lu) + algDim (A ⧸ I_Up) = algDim (A ⧸ Iu) := by
    have hall := algDim_dynamicUnipotent_neg_add_levi_add_pos (k := k) (A := A) c
    have hLu_le : algDim (A ⧸ I_Lu) ≤ algDim (A ⧸ I_L) := by
      rw [algDim_eq_of_ringEquiv eLu_alg.toRingEquiv]
      by_cases h0 : J_Lu = ⊥
      · rw [h0]; exact le_of_eq (algDim_eq_of_ringEquiv (RingEquiv.quotientBot (A ⧸ I_L)))
      · exact le_of_lt (algDim_quotient_lt_of_ne_bot (k := k) h0
          ((Ideal.Quotient.isDomain_iff_prime J_Lu).mp inferInstance).ne_top)
    have hIu_le : algDim (A ⧸ Iu) ≤ algDim A := by
      by_cases h0 : Iu = ⊥
      · rw [h0]; exact le_of_eq (algDim_eq_of_ringEquiv (RingEquiv.quotientBot A))
      · exact le_of_lt (algDim_quotient_lt_of_ne_bot (k := k) h0
          ((Ideal.Quotient.isDomain_iff_prime Iu).mp inferInstance).ne_top)
    dsimp only [I_Um, I_L, I_Up, Iu] at hall hdim_Lu hLu_le hIu_le ⊢
    omega
  -- Apply `surj_triple_mul_comm` to `A ⧸ Iu → (A ⧸ I_Um) ⊗ (A ⧸ I_Lu) ⊗ (A ⧸ I_Up)`!
  let mkQuot : ∀ (J : Ideal A) [J.IsHopfIdeal k] (hle : Iu ≤ J), (A ⧸ Iu) →ₐc[k] (A ⧸ J) := fun J _ hle =>
    let f : (A ⧸ Iu) →ₐ[k] (A ⧸ J) := Ideal.Quotient.liftₐ Iu (Ideal.Quotient.mkₐ k J)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))
    { __ := f
      map_smul' := map_smul f
      counit_comp := by
        apply LinearMap.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Coalgebra.counit (R := k) (Ideal.Quotient.mk J a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk Iu a)
        rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
      map_comp_comul := by
        apply LinearMap.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp only [LinearMap.comp_apply]
        change TensorProduct.map f.toLinearMap f.toLinearMap
          (Coalgebra.comul (R := k) (Ideal.Quotient.mk Iu a)) =
          Coalgebra.comul (R := k) (Ideal.Quotient.mk J a)
        rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
        have h2 : TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k Iu).toLinearMap (Ideal.Quotient.mkₐ k Iu).toLinearMap =
            TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap := by
          apply TensorProduct.ext'; intro a₁ a₂; rfl
        exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) a) }
  have hAu_comm : ∀ x y : WithConv ((A ⧸ Iu) →ₐ[k] k), x * y = y * x := by
    intro x y
    let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom Iu)
    have hinj : Function.Injective emb := by
      intro p q hpq; apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact AlgHom.congr_fun (congrArg WithConv.ofConv hpq) a
    apply hinj; rw [map_mul, map_mul]
    refine hU_comm (emb x) (emb y) ((hIu_kills _).mp fun a ha => ?_) ((hIu_kills _).mp fun a ha => ?_)
    · change x.ofConv (Ideal.Quotient.mk Iu a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    · change y.ofConv (Ideal.Quotient.mk Iu a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  let π_Um := mkQuot I_Um hIu_le_Um
  let π_Lu := mkQuot I_Lu hIu_le_Lu
  let π_Up := mkQuot I_Up hIu_le_Up
  have hsurj := surj_triple_mul_comm hAu_comm π_Um π_Lu π_Up hdim_u_sum fun D₁ D₂ D₃ hsum => by
    let E₁ : PointDerivation k A :=
      { toLinearMap := D₁.toLinearMap.comp (Ideal.Quotient.mkₐ k I_Um).toLinearMap
        leibniz := fun a₁ a₂ => by
          change D₁ (Ideal.Quotient.mk I_Um (a₁ * a₂)) = _
          rw [map_mul, D₁.apply_mul, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]; rfl }
    let E₂ : PointDerivation k A :=
      { toLinearMap := D₂.toLinearMap.comp (Ideal.Quotient.mkₐ k I_Lu).toLinearMap
        leibniz := fun a₁ a₂ => by
          change D₂ (Ideal.Quotient.mk I_Lu (a₁ * a₂)) = _
          rw [map_mul, D₂.apply_mul, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]; rfl }
    let E₃ : PointDerivation k A :=
      { toLinearMap := D₃.toLinearMap.comp (Ideal.Quotient.mkₐ k I_Up).toLinearMap
        leibniz := fun a₁ a₂ => by
          change D₃ (Ideal.Quotient.mk I_Up (a₁ * a₂)) = _
          rw [map_mul, D₃.apply_mul, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]; rfl }
    have hsum0 : E₁ + E₂ + E₃ = 0 := by ext a; exact hsum (Ideal.Quotient.mk Iu a)
    have hE₁_kill : E₁ ∈ pointDerivationKill (k := k) I_Um := fun a ha => by
      change D₁ (Ideal.Quotient.mk I_Um a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hE₂_kill : E₂ ∈ pointDerivationKill (k := k) I_L := fun a ha => by
      change D₂ (Ideal.Quotient.mk I_Lu a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIL_le_ILu ha), map_zero]
    have hE₃_kill : E₃ ∈ pointDerivationKill (k := k) I_Up := fun a ha => by
      change D₃ (Ideal.Quotient.mk I_Up a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    obtain ⟨S, hS⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c
    have hE₁_0 : E₁ = 0 := by
      rw [← pdWeightProj_sum c hS E₁]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : 0 ≤ m
      · exact (mem_pointDerivationKill_dynamicUnipotent_neg_iff c E₁).mp hE₁_kill m hm
      · have h0 := congrArg (pdWeightProj c m) hsum0
        rw [map_add, map_add, map_zero,
          (mem_pointDerivationKill_dynamicLevi_iff c E₂).mp hE₂_kill m (by omega),
          (mem_pointDerivationKill_dynamicUnipotent_iff c E₃).mp hE₃_kill m (by omega),
          add_zero, add_zero] at h0
        exact h0
    have hE₂_0 : E₂ = 0 := by
      rw [← pdWeightProj_sum c hS E₂]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : m ≠ 0
      · exact (mem_pointDerivationKill_dynamicLevi_iff c E₂).mp hE₂_kill m hm
      · push Not at hm; subst hm
        have h0 := congrArg (pdWeightProj c 0) hsum0
        rw [map_add, map_add, map_zero,
          (mem_pointDerivationKill_dynamicUnipotent_neg_iff c E₁).mp hE₁_kill 0 le_rfl,
          (mem_pointDerivationKill_dynamicUnipotent_iff c E₃).mp hE₃_kill 0 le_rfl,
          zero_add, add_zero] at h0
        exact h0
    have hE₃_0 : E₃ = 0 := by rw [hE₁_0, hE₂_0, zero_add, zero_add] at hsum0; exact hsum0
    refine ⟨?_, ?_, ?_⟩
    · ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact congrArg (fun F : PointDerivation k A => F a) hE₁_0
    · ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact congrArg (fun F : PointDerivation k A => F a) hE₂_0
    · ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact congrArg (fun F : PointDerivation k A => F a) hE₃_0
  -- Extract the factorization for any `w ∈ B_u(k)`!
  intro w hw
  let wU : WithConv ((A ⧸ Iu) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ Iu w.ofConv ((hIu_kills w).mpr hw))
  obtain ⟨x₁, x₂, x₃, hx⟩ := hsurj wU
  let u_m : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Um) x₁
  let z₀ : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Lu) x₂
  let u_p : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_Up) x₃
  refine ⟨u_m, z₀, u_p, fun a ha => ?_, fun a ha => ?_, ?_, fun a ha => ?_, ?_⟩
  · change x₁.ofConv (Ideal.Quotient.mk I_Um a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · change x₂.ofConv (Ideal.Quotient.mk I_Lu a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIL_le_ILu ha), map_zero]
  · exact (hIu_kills z₀).mp fun a ha => by
      change x₂.ofConv (Ideal.Quotient.mk I_Lu a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIu_le_Lu ha), map_zero]
  · change x₃.ofConv (Ideal.Quotient.mk I_Up a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom Iu)
    have h1 := congrArg emb hx
    rw [map_mul, map_mul] at h1
    have hw_eq : emb wU = w := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
    rw [hw_eq] at h1
    exact h1

/-- Conjugation `conjAlgEquiv g : A ≃ₐ[k] A` upgraded to a bialgebra automorphism `A ≃ₐc[k] A`
for any reduced finite-type Hopf algebra `A` over `k = k̄`. -/
noncomputable def conjBialgEquiv {A : Type u} [CommRing A] [_root_.IsReduced A]
    [HopfAlgebra k A] [Algebra.FiniteType k A] (g : WithConv (A →ₐ[k] k)) :
    A ≃ₐc[k] A :=
  let φ : A →ₐc[k] A :=
    mkBialgHom_of_kPoints_isMonHom (conjAlgEquiv g).toAlgHom
      (by
        apply WithConv.ofConv_injective
        have h := comp_conjAlgEquiv (1 : WithConv (A →ₐ[k] k)) g
        rw [mul_one, mul_inv_cancel] at h; exact h)
      (fun x y => by
        apply WithConv.ofConv_injective
        rw [comp_conjAlgEquiv, comp_conjAlgEquiv, comp_conjAlgEquiv]
        exact congrArg WithConv.ofConv (by group : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹)))
  { __ := φ
    invFun := (conjAlgEquiv g).symm
    left_inv := (conjAlgEquiv g).left_inv
    right_inv := (conjAlgEquiv g).right_inv }

/-- Pushing a torus `T = Spec (A ⧸ I_T)` forward along a quotient `incl : Abar →ₐc[k] A` whose
kernel consists of unipotent elements produces a torus `T̄ = Spec (Abar ⧸ I_T.comap incl)` of the
EXACT same dimension `algDim (Abar ⧸ Ibar) = algDim (A ⧸ I_T)`! -/
private lemma push_torus_of_unipotent_ker {A Abar : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [CommRing Abar] [IsDomain Abar] [HopfAlgebra k Abar] [Algebra.FiniteType k Abar]
    (incl : Abar →ₐc[k] A)
    (hker_unip : ∀ g : WithConv (A →ₐ[k] k), kPointsPullHom (k := k) incl g = 1 → IsUnipotentPoint g)
    (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k))) :
    let Ibar : Ideal Abar := I_T.comap incl.toAlgHom.toRingHom
    ∃ (_ : Ibar.IsHopfIdeal k),
      IsDomain (Abar ⧸ Ibar) ∧
      IsTorus k ((Spec ↧(Abar ⧸ Ibar)).asOver (Spec ↧k)) ∧
      algDim (Abar ⧸ Ibar) = algDim (A ⧸ I_T) := by
  classical
  intro Ibar
  have hIbar_ker : Ibar = RingHom.ker ((Bialgebra.Quotient.mkBialgHom I_T).comp incl).toAlgHom.toRingHom := by
    ext b; change incl b ∈ I_T ↔ Ideal.Quotient.mk I_T (incl b) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have hIbar_hopf : Ibar.IsHopfIdeal k := by
    rw [hIbar_ker]; exact isHopfIdeal_ker_bialgHom ((Bialgebra.Quotient.mkBialgHom I_T).comp incl)
  have hIbar_prime : Ibar.IsPrime := by
    rw [hIbar_ker]; exact RingHom.ker_isPrime _
  have hIbar_dom : IsDomain (Abar ⧸ Ibar) := Ideal.Quotient.isDomain Ibar
  have _ : Algebra.FiniteType k (Abar ⧸ Ibar) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Ibar) Ideal.Quotient.mk_surjective
  have _ : Algebra.FiniteType k (A ⧸ I_T) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_T) Ideal.Quotient.mk_surjective
  -- Every `k`-point of `A ⧸ I_T` is semisimple, and `T(k)` is commutative!
  obtain ⟨rT, ⟨eT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT
  have hT_ss : ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t → IsSemisimplePoint t :=
    fun t ht => isSemisimplePoint_of_killsIdeal_isTorus I_T hT ht
  have hT_comm : ∀ t₁ t₂ : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t₁ → KillsIdeal k A I_T t₂ →
      t₁ * t₂ = t₂ * t₁ := by
    intro t₁ t₂ h₁ h₂
    let x₁ : WithConv ((A ⧸ I_T) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_T t₁.ofConv h₁)
    let x₂ : WithConv ((A ⧸ I_T) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_T t₂.ofConv h₂)
    have hcomm_x : x₁ * x₂ = x₂ * x₁ := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
      rw [← eT.symm_apply_apply z]
      generalize eT z = f
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f₁ f₂ ha hb => simp only [map_add, ha, hb]
      | single v r =>
        have hcom_f : Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r) =
            r • (AddMonoidAlgebra.single v (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single v (1 : k)) := by
          have hsr : AddMonoidAlgebra.single v r = r • AddMonoidAlgebra.single v (1 : k) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hsr, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
            Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
        have hcom : Coalgebra.comul (R := k) (eT.symm (AddMonoidAlgebra.single v r)) =
            r • (eT.symm (AddMonoidAlgebra.single v (1 : k)) ⊗ₜ[k]
              eT.symm (AddMonoidAlgebra.single v (1 : k))) := by
          have h1 := LinearMap.congr_fun eT.symm.toBialgHom.map_comp_comul (AddMonoidAlgebra.single v r)
          simp only [LinearMap.comp_apply] at h1
          change TensorProduct.map eT.symm.toBialgHom.toLinearMap eT.symm.toBialgHom.toLinearMap
            (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r)) =
            Coalgebra.comul (R := k) (eT.symm (AddMonoidAlgebra.single v r)) at h1
          rw [← h1, hcom_f, map_smul, TensorProduct.map_tmul]; rfl
        change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₁.ofConv x₂.ofConv)
          (Coalgebra.comul (R := k) (eT.symm (AddMonoidAlgebra.single v r)))) =
          (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₂.ofConv x₁.ofConv)
          (Coalgebra.comul (R := k) (eT.symm (AddMonoidAlgebra.single v r))))
        rw [hcom, map_smul, map_smul, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
          Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
    have hemb : ∀ x : WithConv ((A ⧸ I_T) →ₐ[k] k),
        kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) x =
          WithConv.toConv (x.ofConv.comp (Ideal.Quotient.mkₐ k I_T)) := fun _ => rfl
    have h12 : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) (x₁ * x₂) =
        kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) (x₂ * x₁) :=
      congrArg _ hcomm_x
    rw [map_mul, map_mul] at h12
    have hx₁ : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) x₁ = t₁ := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
    have hx₂ : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) x₂ = t₂ := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
    rwa [hx₁, hx₂] at h12
  -- Show `Ibar = vanishingIdeal k Abar (Subgroup.closure ST)` where `ST = π(T(k))`!
  let ST : Set (WithConv (Abar →ₐ[k] k)) :=
    { y | ∃ t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t ∧ kPointsPullHom (k := k) incl t = y }
  have hST_comm : ∀ y₁ ∈ ST, ∀ y₂ ∈ ST, y₁ * y₂ = y₂ * y₁ := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    rw [← map_mul, ← map_mul, hT_comm t₁ t₂ ht₁ ht₂]
  have hST_ss : ∀ y ∈ ST, IsSemisimplePoint y := by
    rintro _ ⟨t, ht, rfl⟩
    exact isSemisimplePoint_kPointsPullHom incl (hT_ss t ht)
  have ⟨_, _, ⟨M, _, _, ⟨eM⟩⟩, hST_kills, _, _⟩ :=
    exists_diagHopf_of_comm_semisimple_set (k := k) (A := Abar) ST hST_comm hST_ss
  have hIbar_eq : Ibar = vanishingIdeal k Abar (Subgroup.closure ST) := by
    apply le_antisymm
    · intro b hb g hg
      have hsub : Subgroup.closure ST ≤
          { carrier := { y | KillsIdeal k Abar Ibar y }
            one_mem' := fun x hx => by
              change Coalgebra.counit (R := k) x = 0
              exact Submodule.IsCoideal.counit_eq_zero (I := Ibar.restrictScalars k) hx
            mul_mem' := fun {y₁ y₂} hy₁ hy₂ => killsIdeal_mul_of_isHopfIdeal Ibar hy₁ hy₂
            inv_mem' := fun {y} hy x hx => by
              change y.ofConv (HopfAlgebra.antipode k x) = 0
              exact hy _ (Ideal.IsHopfIdeal.antipode_mem (R := k) hx) } := by
        rw [Subgroup.closure_le]
        rintro _ ⟨t, ht, rfl⟩ x hx
        exact ht (incl x) hx
      exact hsub hg b hb
    · intro b hb
      -- `incl b` vanishes at every `k`-point of `A ⧸ I_T`, hence `incl b ∈ I_T` since `A ⧸ I_T` is reduced!
      have hnil : IsNilpotent (Ideal.Quotient.mk I_T (incl b)) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
        let t : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I_T))
        have ht : KillsIdeal k A I_T t := fun x hx => by
          change f (Ideal.Quotient.mk I_T x) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
        have hmem : kPointsPullHom (k := k) incl t ∈ Subgroup.closure ST :=
          Subgroup.subset_closure ⟨t, ht, rfl⟩
        exact hb _ hmem
      change incl b ∈ I_T
      exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
  -- Upgrade `Abar ⧸ Ibar ≃ₐc[k] DiagHopf k M` + `IsDomain` to `IsTorus`!
  have hIbar_torus : IsTorus k ((Spec ↧(Abar ⧸ Ibar)).asOver (Spec ↧k)) := by
    let eEq_alg : (Abar ⧸ Ibar) ≃ₐ[k] (Abar ⧸ vanishingIdeal k Abar (Subgroup.closure ST)) :=
      Ideal.quotientEquivAlgOfEq k hIbar_eq
    let eEq : (Abar ⧸ Ibar) ≃ₐc[k] (Abar ⧸ vanishingIdeal k Abar (Subgroup.closure ST)) :=
      { __ := eEq_alg
        map_smul' := map_smul eEq_alg
        counit_comp := by
          apply LinearMap.ext; intro x; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Coalgebra.counit (R := k) (eEq_alg (Ideal.Quotient.mk Ibar b)) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk Ibar b)
          rw [Ideal.quotientEquivAlgOfEq_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
        map_comp_comul := by
          apply LinearMap.ext; intro x; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [LinearMap.comp_apply]
          change TensorProduct.map eEq_alg.toLinearMap eEq_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk Ibar b)) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk _ b)
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have h3 : TensorProduct.map eEq_alg.toLinearMap eEq_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k Ibar).toLinearMap (Ideal.Quotient.mkₐ k Ibar).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k _).toLinearMap (Ideal.Quotient.mkₐ k _).toLinearMap := by
            apply TensorProduct.ext'; intro a₁ a₂; rfl
          exact LinearMap.congr_fun h3 (Coalgebra.comul (R := k) b) }
    let eAM : (Abar ⧸ Ibar) ≃ₐc[k] DiagHopf k M := eEq.trans eM
    have _ : IsDomain (DiagHopf k M) :=
      Function.Injective.isDomain eAM.symm.toAlgEquiv.toRingEquiv.toRingHom eAM.symm.injective
    have _ : Module.IsTorsionFree ℤ M := isTorsionFree_of_isDomain_diagHopf (k := k)
    have _ : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.mpr inferInstance
    have _ : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
    let bM := Module.Free.chooseBasis ℤ M
    have _ : Finite (Module.Free.ChooseBasisIndex ℤ M) := Module.Finite.finite_basis bM
    let _ : Fintype (Module.Free.ChooseBasisIndex ℤ M) := Fintype.ofFinite _
    let r := Fintype.card (Module.Free.ChooseBasisIndex ℤ M)
    let eIdx : Module.Free.ChooseBasisIndex ℤ M ≃ Fin r := Fintype.equivFin _
    let eM_r : M ≃+ DiagM.{u} r := (bM.reindex eIdx).equivFun.toAddEquiv.trans AddEquiv.ulift.symm
    exact (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr
      (isSplitTorus_of_bialgEquiv_diagM (eAM.trans (diagEquivBialgEquiv k eM_r)))
  -- Compute `algDim (Abar ⧸ Ibar) = algDim (A ⧸ I_T)` via `algDim_eq_algDim_ker_add_algDim_image`!
  have hdim_eq : algDim (Abar ⧸ Ibar) = algDim (A ⧸ I_T) := by
    let ψ_alg : (Abar ⧸ Ibar) →ₐ[k] (A ⧸ I_T) :=
      Ideal.Quotient.liftₐ Ibar ((Ideal.Quotient.mkₐ k I_T).comp incl.toAlgHom)
        (fun b hb => Ideal.Quotient.eq_zero_iff_mem.mpr hb)
    have hψ_inj : Function.Injective ψ_alg := by
      intro x y h
      obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply Ideal.Quotient.eq.mpr
      change incl (b₁ - b₂) ∈ I_T
      rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h
    let ψ : (Abar ⧸ Ibar) →ₐc[k] (A ⧸ I_T) :=
      { __ := ψ_alg
        map_smul' := map_smul ψ_alg
        counit_comp := by
          apply LinearMap.ext; intro x; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T (incl b)) =
            Coalgebra.counit (R := k) (Ideal.Quotient.mk Ibar b)
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
          exact LinearMap.congr_fun incl.counit_comp b
        map_comp_comul := by
          apply LinearMap.ext; intro x; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [LinearMap.comp_apply]
          change TensorProduct.map ψ_alg.toLinearMap ψ_alg.toLinearMap
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk Ibar b)) =
            Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T (incl b))
          rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
          have h1 := LinearMap.congr_fun incl.map_comp_comul b
          simp only [LinearMap.comp_apply] at h1
          change TensorProduct.map incl.toLinearMap incl.toLinearMap (Coalgebra.comul (R := k) b) =
            Coalgebra.comul (R := k) (incl b) at h1
          rw [← h1]
          have h2 : TensorProduct.map ψ_alg.toLinearMap ψ_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k Ibar).toLinearMap (Ideal.Quotient.mkₐ k Ibar).toLinearMap =
              TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap ∘ₗ
              TensorProduct.map incl.toLinearMap incl.toLinearMap := by
            apply TensorProduct.ext'; intro b₁ b₂; rfl
          exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) b) }
    have hdim_form := algDim_eq_algDim_ker_add_algDim_image (k := k) ψ
    have hker_ψ : RingHom.ker ψ.toAlgHom.toRingHom = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot ψ.toAlgHom.toRingHom).mp hψ_inj
    dsimp only at hdim_form
    rw [hker_ψ, algDim_eq_of_ringEquiv (RingEquiv.quotientBot (Abar ⧸ Ibar))] at hdim_form
    -- Show `algDim ((A ⧸ I_T) ⧸ IK) = 0` because the kernel has ONLY `1` as a `k`-point!
    let IK : Ideal (A ⧸ I_T) :=
      Ideal.map ψ.toAlgHom.toRingHom (RingHom.ker (Bialgebra.counitAlgHom k (Abar ⧸ Ibar)).toRingHom)
    have hIK_rad0 : algDim ((A ⧸ I_T) ⧸ IK.radical) = 0 := by
      have hIK_ne_top : IK.radical ≠ ⊤ := by
        intro htop
        have h1 : (1 : A ⧸ I_T) ∈ IK.radical := htop ▸ Submodule.mem_top
        obtain ⟨n, hn⟩ := h1
        rw [one_pow] at hn
        have hle : IK ≤ RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ I_T)).toRingHom := by
          rw [Ideal.map_le_iff_le_comap]
          intro y hy
          have hε := LinearMap.congr_fun ψ.counit_comp y
          change Coalgebra.counit (R := k) (ψ y) = Coalgebra.counit (R := k) y at hε
          change Coalgebra.counit (R := k) (ψ y) = 0
          rw [hε]; exact hy
        have h0 : Coalgebra.counit (R := k) (1 : A ⧸ I_T) = 0 := hle hn
        rw [Bialgebra.counit_one] at h0; exact one_ne_zero h0
      have _ : Nontrivial ((A ⧸ I_T) ⧸ IK.radical) := Ideal.Quotient.nontrivial_iff.mpr hIK_ne_top
      have _ : Algebra.FiniteType k ((A ⧸ I_T) ⧸ IK.radical) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k IK.radical) Ideal.Quotient.mk_surjective
      have _ : _root_.IsReduced ((A ⧸ I_T) ⧸ IK.radical) := by
        rw [isReduced_iff]; intro x ⟨m, hm⟩
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical IK ⟨m, hm⟩)
      rw [algDim_eq_zero_iff_finite_algHom (k := k)]
      refine @Finite.of_subsingleton _ ⟨fun f₁ f₂ => ?_⟩
      have h1_eq : ∀ f : ((A ⧸ I_T) ⧸ IK.radical) →ₐ[k] k,
          f.comp (Ideal.Quotient.mkₐ k IK.radical) = Bialgebra.counitAlgHom k (A ⧸ I_T) := fun f => by
        let x : WithConv ((A ⧸ I_T) →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k IK.radical))
        have hx_kill : KillsIdeal k (A ⧸ I_T) IK x := fun z hz => by
          change f (Ideal.Quotient.mk IK.radical z) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical hz), map_zero]
        have hx_ker : kPointsPullHom (k := k) ψ x = 1 := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro y
          have hmem : ψ y - algebraMap k (A ⧸ I_T) (Coalgebra.counit (R := k) y) ∈ IK := by
            have hy : y - algebraMap k (Abar ⧸ Ibar) (Coalgebra.counit (R := k) y) ∈
                RingHom.ker (Bialgebra.counitAlgHom k (Abar ⧸ Ibar)).toRingHom := by
              simp [RingHom.mem_ker, Bialgebra.counit_algebraMap]
            have hmap := Ideal.mem_map_of_mem ψ.toAlgHom.toRingHom hy
            rw [map_sub] at hmap
            change ψ.toAlgHom y - ψ.toAlgHom (algebraMap k (Abar ⧸ Ibar) (Coalgebra.counit (R := k) y)) ∈ IK at hmap
            rwa [AlgHom.commutes] at hmap
          have h0 := hx_kill _ hmem
          change x.ofConv (ψ y - algebraMap k (A ⧸ I_T) (Coalgebra.counit (R := k) y)) = 0 at h0
          rw [map_sub, AlgHom.commutes, sub_eq_zero] at h0
          exact h0
        let t : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_T) x
        have ht_T : KillsIdeal k A I_T t := fun a ha => by
          change x.ofConv (Ideal.Quotient.mk I_T a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
        have ht_ker : kPointsPullHom (k := k) incl t = 1 := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
          have h := AlgHom.congr_fun (congrArg WithConv.ofConv hx_ker) (Ideal.Quotient.mk Ibar b)
          change x.ofConv (Ideal.Quotient.mk I_T (incl b)) = Coalgebra.counit (R := k) (Ideal.Quotient.mk Ibar b) at h
          rw [Bialgebra.Quotient.counit_mk] at h
          exact h
        have ht_ss : IsSemisimplePoint t := hT_ss t ht_T
        have ht_u : IsUnipotentPoint t := hker_unip t ht_ker
        have ht1 : t = 1 := by
          have huniq := jordan_unique ht_ss isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm
          rw [← ht_u] at huniq
          exact huniq.2.symm
        apply AlgHom.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        have h := AlgHom.congr_fun (congrArg WithConv.ofConv ht1) a
        change x.ofConv (Ideal.Quotient.mk I_T a) = Coalgebra.counit (R := k) a at h
        change x.ofConv (Ideal.Quotient.mk I_T a) = Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a)
        rw [Bialgebra.Quotient.counit_mk]; exact h
      apply Ideal.Quotient.algHom_ext
      exact (h1_eq f₁).trans (h1_eq f₂).symm
    have hIK_dim : algDim ((A ⧸ I_T) ⧸ IK) = 0 := by
      rw [← algDim_quotient_radical IK]; exact hIK_rad0
    change algDim ((A ⧸ I_T) ⧸ IK) + algDim (Abar ⧸ Ibar) = algDim (A ⧸ I_T) at hdim_form
    omega
  exact ⟨hIbar_hopf, hIbar_dom, hIbar_torus, hdim_eq⟩

/-- **Conjugacy of maximal tori in connected solvable algebraic groups by `B_u(k)`**
(Borel §10.6(4), Humphreys §19.2, Springer §6.3.5, completely characteristic-free):
any two maximal tori `T₁ = Spec (A ⧸ I₁)` and `T₂ = Spec (A ⧸ I₂)` of a connected solvable
affine algebraic group `B = Spec A` over `k = k̄` are conjugate by a unipotent element `u ∈ B_u(k)`
(`Ideal.comap (conjAlgEquiv u).toRingHom I₂ = I₁`, i.e., `u * T₂(k) * u⁻¹ = T₁(k)`). -/
theorem maximalTori_conjugate_in_solvable {A : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (I₁ : Ideal A) [I₁.IsHopfIdeal k] [IsDomain (A ⧸ I₁)]
    (hT₁ : IsTorus k ((Spec ↧(A ⧸ I₁)).asOver (Spec ↧k)))
    (hdim₁ : algDim (A ⧸ I₁) = algDim A - algDim (A ⧸ unipotentPartIdeal k A))
    (I₂ : Ideal A) [I₂.IsHopfIdeal k] [IsDomain (A ⧸ I₂)]
    (hT₂ : IsTorus k ((Spec ↧(A ⧸ I₂)).asOver (Spec ↧k)))
    (hdim₂ : algDim (A ⧸ I₂) = algDim A - algDim (A ⧸ unipotentPartIdeal k A)) :
    ∃ u : WithConv (A →ₐ[k] k), IsUnipotentPoint u ∧
      Ideal.comap (conjAlgEquiv u).toRingHom I₂ = I₁ := by
  classical
  -- Strong induction on `n = algDim A`!
  suffices h : ∀ (n : ℕ) (A : Type u) [CommRing A] [IsDomain A] [HopfAlgebra k A]
      [Algebra.FiniteType k A], algDim A = n → Group.IsSolvable (WithConv (A →ₐ[k] k)) →
      ∀ (I₁ : Ideal A) [I₁.IsHopfIdeal k] [IsDomain (A ⧸ I₁)],
        IsTorus k ((Spec ↧(A ⧸ I₁)).asOver (Spec ↧k)) →
        algDim (A ⧸ I₁) = algDim A - algDim (A ⧸ unipotentPartIdeal k A) →
      ∀ (I₂ : Ideal A) [I₂.IsHopfIdeal k] [IsDomain (A ⧸ I₂)],
        IsTorus k ((Spec ↧(A ⧸ I₂)).asOver (Spec ↧k)) →
        algDim (A ⧸ I₂) = algDim A - algDim (A ⧸ unipotentPartIdeal k A) →
      ∃ u : WithConv (A →ₐ[k] k), IsUnipotentPoint u ∧
        Ideal.comap (conjAlgEquiv u).toRingHom I₂ = I₁ by
    exact h (algDim A) A rfl hsolv I₁ hT₁ hdim₁ I₂ hT₂ hdim₂
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ _ _ hdimA hsolv I₁ _ _ hT₁ hdim₁ I₂ _ _ hT₂ hdim₂
    have ih' : ∀ (B : Type u) [CommRing B] [IsDomain B] [HopfAlgebra k B] [Algebra.FiniteType k B],
        algDim B < algDim A → Group.IsSolvable (WithConv (B →ₐ[k] k)) →
        ∀ (J₁ : Ideal B) [J₁.IsHopfIdeal k] [IsDomain (B ⧸ J₁)],
          IsTorus k ((Spec ↧(B ⧸ J₁)).asOver (Spec ↧k)) →
          algDim (B ⧸ J₁) = algDim B - algDim (B ⧸ unipotentPartIdeal k B) →
        ∀ (J₂ : Ideal B) [J₂.IsHopfIdeal k] [IsDomain (B ⧸ J₂)],
          IsTorus k ((Spec ↧(B ⧸ J₂)).asOver (Spec ↧k)) →
          algDim (B ⧸ J₂) = algDim B - algDim (B ⧸ unipotentPartIdeal k B) →
        ∃ u : WithConv (B →ₐ[k] k), IsUnipotentPoint u ∧
          Ideal.comap (conjAlgEquiv u).toRingHom J₂ = J₁ :=
      fun B _ _ _ _ hlt => ih (algDim B) (hdimA ▸ hlt) B rfl
    have ⟨hIu_hopf, hIu_red, hIu_kills, hIu_mul, hIu_inv, hIu_conj, _⟩ :=
      unipotentPartIdeal_properties_of_solvable (k := k) (A := A) hsolv
    -- Helper: two reduced Hopf ideals with the same `k`-points are equal!
    have heq_of_same_pts : ∀ (J₁ J₂ : Ideal A) [IsDomain (A ⧸ J₁)] [IsDomain (A ⧸ J₂)],
        (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A J₁ g ↔ KillsIdeal k A J₂ g) → J₁ = J₂ := by
      intro J₁ J₂ _ _ hiff
      have _ : Algebra.FiniteType k (A ⧸ J₁) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J₁) Ideal.Quotient.mk_surjective
      have _ : Algebra.FiniteType k (A ⧸ J₂) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J₂) Ideal.Quotient.mk_surjective
      apply le_antisymm
      · intro a ha
        have hnil : IsNilpotent (Ideal.Quotient.mk J₂ a) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
          let g : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k J₂))
          have hg2 : KillsIdeal k A J₂ g := fun x hx => by
            change f (Ideal.Quotient.mk J₂ x) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
          exact ((hiff g).mpr hg2) a ha
        exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
      · intro a ha
        have hnil : IsNilpotent (Ideal.Quotient.mk J₁ a) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
          let g : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k J₁))
          have hg1 : KillsIdeal k A J₁ g := fun x hx => by
            change f (Ideal.Quotient.mk J₁ x) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
          exact ((hiff g).mp hg1) a ha
        exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
    -- Helper: conjugating a torus ideal `J` by `z` gives a torus ideal `J' = J.comap (conjAlgEquiv z)`
    -- cutting out `z * T(k) * z⁻¹`!
    have hconj_torus : ∀ (z : WithConv (A →ₐ[k] k)) (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) →
        let J' := Ideal.comap (conjAlgEquiv z).toRingHom J
        ∃ (_ : J'.IsHopfIdeal k), IsDomain (A ⧸ J') ∧
        IsTorus k ((Spec ↧(A ⧸ J')).asOver (Spec ↧k)) ∧
        algDim (A ⧸ J') = algDim (A ⧸ J) ∧
        (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A J' g ↔ KillsIdeal k A J (z⁻¹ * g * z)) := by
      intro z J _ _ hTJ J'
      have hJ'_ker : J' = RingHom.ker ((Bialgebra.Quotient.mkBialgHom J).comp (conjBialgEquiv z).toBialgHom).toAlgHom.toRingHom := by
        ext a; change conjAlgEquiv z a ∈ J ↔ Ideal.Quotient.mk J (conjAlgEquiv z a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.symm
      have hJ'_hopf : J'.IsHopfIdeal k := by
        rw [hJ'_ker]; exact isHopfIdeal_ker_bialgHom _
      let eJ_alg : (A ⧸ J') ≃ₐ[k] (A ⧸ J) :=
        AlgEquiv.ofBijective
          (Ideal.Quotient.liftₐ J' ((Ideal.Quotient.mkₐ k J).comp (conjAlgEquiv z).toAlgHom)
            (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
          intro x y h
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          apply Ideal.Quotient.eq.mpr
          change conjAlgEquiv z (a - b) ∈ J
          rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
          intro y
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          refine ⟨Ideal.Quotient.mk J' ((conjAlgEquiv z).symm a), ?_⟩
          change Ideal.Quotient.mk J (conjAlgEquiv z ((conjAlgEquiv z).symm a)) = _
          rw [AlgEquiv.apply_symm_apply]⟩
      have hJ'_dom : IsDomain (A ⧸ J') :=
        Function.Injective.isDomain eJ_alg.toRingEquiv.toRingHom eJ_alg.injective
      let eJ_bialg : (A ⧸ J') ≃ₐc[k] (A ⧸ J) :=
        { __ := eJ_alg
          map_smul' := map_smul eJ_alg
          counit_comp := by
            apply LinearMap.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Coalgebra.counit (R := k) (Ideal.Quotient.mk J (conjAlgEquiv z a)) =
              Coalgebra.counit (R := k) (Ideal.Quotient.mk J' a)
            rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
            exact AlgHom.congr_fun (counit_comp_conjAlgEquiv (k := k) (A := A) z) a
          map_comp_comul := by
            apply LinearMap.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            simp only [LinearMap.comp_apply]
            change TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk J' a)) =
              Coalgebra.comul (R := k) (Ideal.Quotient.mk J (conjAlgEquiv z a))
            rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
            have h1 := LinearMap.congr_fun (conjBialgEquiv z).toBialgHom.map_comp_comul a
            simp only [LinearMap.comp_apply] at h1
            change TensorProduct.map (conjAlgEquiv z).toLinearMap (conjAlgEquiv z).toLinearMap
              (Coalgebra.comul (R := k) a) = Coalgebra.comul (R := k) (conjAlgEquiv z a) at h1
            rw [← h1]
            have h2 : TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k J').toLinearMap (Ideal.Quotient.mkₐ k J').toLinearMap =
                TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap ∘ₗ
                TensorProduct.map (conjAlgEquiv z).toLinearMap (conjAlgEquiv z).toLinearMap := by
              apply TensorProduct.ext'; intro a₁ a₂; rfl
            exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) a) }
      obtain ⟨rJ, ⟨eJ_diag⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hTJ
      have hJ'_torus : IsTorus k ((Spec ↧(A ⧸ J')).asOver (Spec ↧k)) :=
        (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eJ_bialg.trans eJ_diag))
      refine ⟨hJ'_hopf, hJ'_dom, hJ'_torus, algDim_eq_of_ringEquiv eJ_alg.toRingEquiv, fun g => ?_⟩
      constructor
      · intro hg a ha
        have h1 := AlgHom.congr_fun (comp_conjAlgEquiv_symm g z) a
        change g.ofConv ((conjAlgEquiv z).symm a) = (z⁻¹ * g * z).ofConv a at h1
        rw [← h1]
        exact hg ((conjAlgEquiv z).symm a) (by
          change conjAlgEquiv z ((conjAlgEquiv z).symm a) ∈ J
          rwa [AlgEquiv.apply_symm_apply])
      · intro hg b hb
        have h1 := AlgHom.congr_fun (comp_conjAlgEquiv_symm g z) (conjAlgEquiv z b)
        change g.ofConv ((conjAlgEquiv z).symm (conjAlgEquiv z b)) =
          (z⁻¹ * g * z).ofConv (conjAlgEquiv z b) at h1
        rw [AlgEquiv.symm_apply_apply] at h1
        rw [h1]; exact hg (conjAlgEquiv z b) hb
    -- Helper: descending two maximal tori `J₁, J₂` into a smaller connected subgroup `H = Spec (A ⧸ I_H)`
    -- and applying IH there!
    have hdescend_ih : ∀ (I_H : Ideal A) [I_H.IsHopfIdeal k] [IsDomain (A ⧸ I_H)],
        algDim (A ⧸ I_H) < algDim A →
        I_H ≤ I₁ →
        ∀ (I₂' : Ideal A) [I₂'.IsHopfIdeal k] [IsDomain (A ⧸ I₂')],
          IsTorus k ((Spec ↧(A ⧸ I₂')).asOver (Spec ↧k)) →
          algDim (A ⧸ I₂') = algDim A - algDim (A ⧸ unipotentPartIdeal k A) →
          I_H ≤ I₂' →
          ∃ v : WithConv (A →ₐ[k] k), IsUnipotentPoint v ∧
            Ideal.comap (conjAlgEquiv v).toRingHom I₂' = I₁ := by
      intro I_H _ _ hH_lt hIH_le_1 I₂' _ _ hT₂' hdim₂' hIH_le_2
      have _ : Algebra.FiniteType k (A ⧸ I_H) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H) Ideal.Quotient.mk_surjective
      let embH := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_H)
      have hembH_inj : Function.Injective embH := fun x y hxy => by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact AlgHom.congr_fun (congrArg WithConv.ofConv hxy) a
      have hH_solv : Group.IsSolvable (WithConv ((A ⧸ I_H) →ₐ[k] k)) :=
        Group.isSolvable_of_isSolvable_injective hembH_inj
      -- Push `I₁` and `I₂'` to `A ⧸ I_H` via `Ideal.map (Ideal.Quotient.mk I_H)`!
      have hpush_H : ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
          IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) → I_H ≤ J →
          let Jbar : Ideal (A ⧸ I_H) := J.map (Ideal.Quotient.mk I_H)
          ∃ (_ : Jbar.IsHopfIdeal k), IsDomain ((A ⧸ I_H) ⧸ Jbar) ∧
          IsTorus k ((Spec ↧((A ⧸ I_H) ⧸ Jbar)).asOver (Spec ↧k)) ∧
          algDim ((A ⧸ I_H) ⧸ Jbar) = algDim (A ⧸ J) ∧
          Jbar.comap (Ideal.Quotient.mk I_H) = J := by
        intro J _ _ hTJ hle Jbar
        let eJ_alg : ((A ⧸ I_H) ⧸ Jbar) ≃ₐ[k] (A ⧸ J) :=
          AlgEquiv.ofBijective
            (Ideal.Quotient.liftₐ Jbar (Ideal.Quotient.liftₐ I_H (Ideal.Quotient.mkₐ k J)
              (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))) (by
              intro y hy
              rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
              obtain ⟨a, ha, rfl⟩ := hy
              exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
            intro x y h
            obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x'
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y'
            apply Ideal.Quotient.eq.mpr; rw [← map_sub]
            exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp h), by
            intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact ⟨Ideal.Quotient.mk Jbar (Ideal.Quotient.mk I_H a), rfl⟩⟩
        have hJbar_hopf : Jbar.IsHopfIdeal k := by
          refine { counit_eq_zero := fun y hy => ?_, map_mkQ_comul_eq_zero := fun y hy => ?_, antipode_mem := fun y hy => ?_ }
          · change y ∈ Ideal.map (Ideal.Quotient.mk I_H) J at hy
            rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
            obtain ⟨a, ha, rfl⟩ := hy
            rw [Bialgebra.Quotient.counit_mk]; exact Submodule.IsCoideal.counit_eq_zero (I := J.restrictScalars k) ha
          · change y ∈ Ideal.map (Ideal.Quotient.mk I_H) J at hy
            rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
            obtain ⟨a, ha, rfl⟩ := hy
            change TensorProduct.map (Ideal.Quotient.mkₐ k Jbar).toLinearMap (Ideal.Quotient.mkₐ k Jbar).toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_H a)) = 0
            rw [Bialgebra.Quotient.comul_mk]
            apply (TensorProduct.congr eJ_alg.toLinearEquiv eJ_alg.toLinearEquiv).injective
            rw [map_zero]
            have hcomp : TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k Jbar).toLinearMap (Ideal.Quotient.mkₐ k Jbar).toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap =
                TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap := by
              apply TensorProduct.ext'; intro x y; rfl
            change (TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k Jbar).toLinearMap (Ideal.Quotient.mkₐ k Jbar).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap)
              (Coalgebra.comul (R := k) a) = 0
            rw [hcomp]
            exact Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J.restrictScalars k) ha
          · rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
            obtain ⟨a, ha, rfl⟩ := hy
            rw [HopfAlgebra.Quotient.antipode_mk]
            exact Ideal.mem_map_of_mem _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
        have hJbar_dom : IsDomain ((A ⧸ I_H) ⧸ Jbar) :=
          Function.Injective.isDomain eJ_alg.toRingEquiv.toRingHom eJ_alg.injective
        let eJ_bialg : ((A ⧸ I_H) ⧸ Jbar) ≃ₐc[k] (A ⧸ J) :=
          { __ := eJ_alg
            map_smul' := map_smul eJ_alg
            counit_comp := by
              apply LinearMap.ext; intro z
              obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
              change Coalgebra.counit (R := k) (Ideal.Quotient.mk J a) =
                Coalgebra.counit (R := k) (Ideal.Quotient.mk Jbar (Ideal.Quotient.mk I_H a))
              rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
            map_comp_comul := by
              apply LinearMap.ext; intro z
              obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
              simp only [LinearMap.comp_apply]
              change TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk Jbar (Ideal.Quotient.mk I_H a))) =
                Coalgebra.comul (R := k) (Ideal.Quotient.mk J a)
              rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
              have hcomp : TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k Jbar).toLinearMap (Ideal.Quotient.mkₐ k Jbar).toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap =
                  TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap := by
                apply TensorProduct.ext'; intro x y; rfl
              exact LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) a) }
        obtain ⟨rJ, ⟨eJ_diag⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hTJ
        have hJbar_torus : IsTorus k ((Spec ↧((A ⧸ I_H) ⧸ Jbar)).asOver (Spec ↧k)) :=
          (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eJ_bialg.trans eJ_diag))
        refine ⟨hJbar_hopf, hJbar_dom, hJbar_torus, algDim_eq_of_ringEquiv eJ_alg.toRingEquiv, ?_⟩
        ext a
        dsimp only [Jbar]
        rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
        constructor
        · rintro ⟨b, hb, hab⟩
          have hsub : b - a ∈ I_H := Ideal.Quotient.eq.mp hab
          have := J.sub_mem hb (hle hsub); simpa using this
        · intro ha; exact ⟨a, ha, rfl⟩
      have ⟨hJ1_hopf, hJ1_dom, hJ1_torus, hJ1_dim, hJ1_comap⟩ := hpush_H I₁ hT₁ hIH_le_1
      have ⟨hJ2_hopf, hJ2_dom, hJ2_torus, hJ2_dim, hJ2_comap⟩ := hpush_H I₂' hT₂' hIH_le_2
      let J₁ : Ideal (A ⧸ I_H) := I₁.map (Ideal.Quotient.mk I_H)
      let J₂ : Ideal (A ⧸ I_H) := I₂'.map (Ideal.Quotient.mk I_H)
      -- Show `algDim (A ⧸ I_H) - algDim H_u = algDim A - algDim B_u`!
      have hH_rank : algDim (A ⧸ I_H) - algDim ((A ⧸ I_H) ⧸ unipotentPartIdeal k (A ⧸ I_H)) =
          algDim A - algDim (A ⧸ unipotentPartIdeal k A) := by
        have hle1 : algDim A - algDim (A ⧸ unipotentPartIdeal k A) ≤
            algDim (A ⧸ I_H) - algDim ((A ⧸ I_H) ⧸ unipotentPartIdeal k (A ⧸ I_H)) := by
          obtain ⟨_, QH, _, _, _, _, inclQH, _, _, _, _, hQH_ker, hQH_dim⟩ :=
            isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A ⧸ I_H) hH_solv
          have h := (torus_rank_bound_and_bijection_of_solvable inclQH hQH_ker J₁ hJ1_torus).1
          rw [hJ1_dim, hdim₁] at h
          omega
        obtain ⟨J_T, _, _, hJT_split, _, hJT_dim⟩ :=
          exists_maximalTorus_le_of_solvable_torus hH_solv J₁ hJ1_torus
        let I_T : Ideal A := J_T.comap (Ideal.Quotient.mk I_H)
        let eT_alg : (A ⧸ I_T) ≃ₐ[k] ((A ⧸ I_H) ⧸ J_T) :=
          AlgEquiv.ofBijective
            (Ideal.Quotient.liftₐ I_T ((Ideal.Quotient.mkₐ k J_T).comp (Ideal.Quotient.mkₐ k I_H))
              (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)) ⟨by
            intro x y h
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
            apply Ideal.Quotient.eq.mpr
            change Ideal.Quotient.mk I_H (a - b) ∈ J_T
            rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact h, by
            intro z; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
            exact ⟨Ideal.Quotient.mk I_T a, rfl⟩⟩
        have _ : I_T.IsHopfIdeal k := by
          refine { counit_eq_zero := fun a ha => ?_, map_mkQ_comul_eq_zero := fun a ha => ?_, antipode_mem := fun a ha => ?_ }
          · have h1 := Submodule.IsCoideal.counit_eq_zero (I := J_T.restrictScalars k) ha
            rwa [Bialgebra.Quotient.counit_mk] at h1
          · have h1 := Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := J_T.restrictScalars k) ha
            change TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap
              (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_H a)) = 0 at h1
            rw [Bialgebra.Quotient.comul_mk] at h1
            change TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap
              (Coalgebra.comul (R := k) a) = 0
            apply (TensorProduct.congr eT_alg.toLinearEquiv eT_alg.toLinearEquiv).injective
            rw [map_zero]
            have hcomp2 : TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap =
                TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap := by
              apply TensorProduct.ext'; intro x y; rfl
            change (TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap)
              (Coalgebra.comul (R := k) a) = 0
            rw [hcomp2, LinearMap.comp_apply]; exact h1
          · change Ideal.Quotient.mk I_H (HopfAlgebra.antipode k a) ∈ J_T
            rw [← HopfAlgebra.Quotient.antipode_mk]
            exact Ideal.IsHopfIdeal.antipode_mem (R := k) ha
        have _ : IsDomain (A ⧸ I_T) :=
          Function.Injective.isDomain eT_alg.toRingEquiv.toRingHom eT_alg.injective
        let eT_bialg : (A ⧸ I_T) ≃ₐc[k] ((A ⧸ I_H) ⧸ J_T) :=
          { __ := eT_alg
            map_smul' := map_smul eT_alg
            counit_comp := by
              apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              change Coalgebra.counit (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_H a)) =
                Coalgebra.counit (R := k) (Ideal.Quotient.mk I_T a)
              rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
            map_comp_comul := by
              apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              simp only [LinearMap.comp_apply]
              change TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_T a)) =
                Coalgebra.comul (R := k) (Ideal.Quotient.mk J_T (Ideal.Quotient.mk I_H a))
              rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
              have hcomp2 : TensorProduct.map eT_alg.toLinearMap eT_alg.toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_T).toLinearMap (Ideal.Quotient.mkₐ k I_T).toLinearMap =
                  TensorProduct.map (Ideal.Quotient.mkₐ k J_T).toLinearMap (Ideal.Quotient.mkₐ k J_T).toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k I_H).toLinearMap (Ideal.Quotient.mkₐ k I_H).toLinearMap := by
                apply TensorProduct.ext'; intro x y; rfl
              exact LinearMap.congr_fun hcomp2 (Coalgebra.comul (R := k) a) }
        obtain ⟨rT, ⟨eT_diag⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus
          ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJT_split)
        have hIT_torus : IsTorus k ((Spec ↧(A ⧸ I_T)).asOver (Spec ↧k)) :=
          (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM (eT_bialg.trans eT_diag))
        have hle2 : algDim (A ⧸ I_H) - algDim ((A ⧸ I_H) ⧸ unipotentPartIdeal k (A ⧸ I_H)) ≤
            algDim A - algDim (A ⧸ unipotentPartIdeal k A) := by
          obtain ⟨_, QA, _, _, _, _, inclQA, _, _, _, _, hQA_ker, hQA_dim⟩ :=
            isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
          have h := (torus_rank_bound_and_bijection_of_solvable inclQA hQA_ker I_T hIT_torus).1
          rw [algDim_eq_of_ringEquiv eT_alg.toRingEquiv, hJT_dim] at h; omega
        omega
      obtain ⟨vH, hvH_unip, hvH_conj⟩ :=
        ih' (A ⧸ I_H) hH_lt hH_solv J₁ hJ1_torus (hJ1_dim.trans (hdim₁.trans hH_rank.symm))
          J₂ hJ2_torus (hJ2_dim.trans (hdim₂'.trans hH_rank.symm))
      let mkH := Bialgebra.Quotient.mkBialgHom (R := k) I_H
      have hv_unip := isUnipotentPoint_kPointsPullHom mkH hvH_unip
      let v : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) mkH vH
      have ⟨_, hI2c_dom, _, _, hI2c_kills⟩ := hconj_torus v I₂' hT₂'
      refine ⟨v, hv_unip, heq_of_same_pts (Ideal.comap (conjAlgEquiv v).toRingHom I₂') I₁ fun g => ?_⟩
      rw [hI2c_kills]
      -- Check `KillsIdeal k A I₂' (v⁻¹ * g * v) ↔ KillsIdeal k A I₁ g`!
      have hvH_kills : ∀ x : WithConv ((A ⧸ I_H) →ₐ[k] k),
          KillsIdeal k (A ⧸ I_H) J₂ (vH⁻¹ * x * vH) ↔ KillsIdeal k (A ⧸ I_H) J₁ x := fun x => by
        rw [← hvH_conj]
        constructor
        · intro hx y hy
          have h1 := AlgHom.congr_fun (comp_conjAlgEquiv_symm x vH) (conjAlgEquiv vH y)
          change x.ofConv ((conjAlgEquiv vH).symm (conjAlgEquiv vH y)) =
            (vH⁻¹ * x * vH).ofConv (conjAlgEquiv vH y) at h1
          rw [AlgEquiv.symm_apply_apply] at h1
          rw [h1]; exact hx _ hy
        · intro hx y hy
          have h1 := AlgHom.congr_fun (comp_conjAlgEquiv_symm x vH) y
          change x.ofConv ((conjAlgEquiv vH).symm y) = (vH⁻¹ * x * vH).ofConv y at h1
          rw [← h1]
          exact hx _ (by change conjAlgEquiv vH ((conjAlgEquiv vH).symm y) ∈ J₂; rwa [AlgEquiv.apply_symm_apply])
      constructor
      · intro hg
        have hgH : KillsIdeal k A I_H g := by
          have hvH_mem : KillsIdeal k A I_H v := fun a ha => by
            change vH.ofConv (Ideal.Quotient.mk I_H a) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
          have hvgi : KillsIdeal k A I_H (v⁻¹ * g * v) := fun a ha => hg a (hIH_le_2 ha)
          have hmul1 : KillsIdeal k A I_H (v * (v⁻¹ * g * v) * v⁻¹) := by
            have hv_inv : KillsIdeal k A I_H v⁻¹ := fun a ha => by
              change v.ofConv (HopfAlgebra.antipode k a) = 0
              exact hvH_mem _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
            exact killsIdeal_mul_of_isHopfIdeal I_H (killsIdeal_mul_of_isHopfIdeal I_H hvH_mem hvgi) hv_inv
          have hsimp : v * (v⁻¹ * g * v) * v⁻¹ = g := by group
          rwa [hsimp] at hmul1
        let gH : WithConv ((A ⧸ I_H) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_H g.ofConv hgH)
        have h1 : KillsIdeal k (A ⧸ I_H) J₂ (vH⁻¹ * gH * vH) := fun y hy => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          have h2 := AlgHom.congr_fun (congrArg WithConv.ofConv (by
            rw [map_mul, map_mul, map_inv] :
            embH (vH⁻¹ * gH * vH) = v⁻¹ * embH gH * v)) a
          have hgH_emb : embH gH = g := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rfl
          rw [hgH_emb] at h2
          change (embH (vH⁻¹ * gH * vH)).ofConv a = 0
          rw [h2]; exact hg a (hJ2_comap ▸ hy)
        have h2 := (hvH_kills gH).mp h1
        intro a ha
        exact h2 (Ideal.Quotient.mk I_H a) (Ideal.mem_map_of_mem _ ha)
      · intro hg
        have hgH : KillsIdeal k A I_H g := fun a ha => hg a (hIH_le_1 ha)
        let gH : WithConv ((A ⧸ I_H) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_H g.ofConv hgH)
        have h1 : KillsIdeal k (A ⧸ I_H) J₁ gH := fun y hy => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact hg a (hJ1_comap ▸ hy)
        have h2 := (hvH_kills gH).mpr h1
        intro a ha
        have h3 := AlgHom.congr_fun (congrArg WithConv.ofConv (by
          rw [map_mul, map_mul, map_inv] :
          embH (vH⁻¹ * gH * vH) = v⁻¹ * embH gH * v)) a
        have hgH_emb : embH gH = g := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rfl
        rw [hgH_emb] at h3
        rw [← h3]
        exact h2 (Ideal.Quotient.mk I_H a) (Ideal.mem_map_of_mem _ ha)
    -- Split into Case 0 (`B` commutative), Case 1 (`B_u` non-commutative), Case 2 (`B_u` commutative, `B` non-commutative)!
    by_cases hcomm : ∀ g h : WithConv (A →ₐ[k] k), g * h = h * g
    · -- **Case 0: `B(k)` is commutative — `T₁ = T₂` directly!**
      obtain ⟨_, AQ, _, _, _, _, inclQ, _, _, _, _, hQ_ker, hQ_dim⟩ :=
        isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
      have hbij₁ := (torus_rank_bound_and_bijection_of_solvable inclQ hQ_ker I₁ hT₁).2 (by omega)
      have hbij₂ := (torus_rank_bound_and_bijection_of_solvable inclQ hQ_ker I₂ hT₂).2 (by omega)
      refine ⟨1, isUnipotentPoint_one, ?_⟩
      have h1_id : conjAlgEquiv (1 : WithConv (A →ₐ[k] k)) = AlgEquiv.refl := by
        ext a
        change leftTransAlgHom 1 (rightTransAlgHom (1 : WithConv (A →ₐ[k] k))⁻¹ a) = a
        rw [inv_one, rightTransAlgHom_one, leftTransAlgHom_one]; rfl
      have hcomap1 : Ideal.comap (conjAlgEquiv (1 : WithConv (A →ₐ[k] k))).toRingHom I₂ = I₂ := by
        ext a; simp [h1_id]
      rw [hcomap1]
      refine heq_of_same_pts I₂ I₁ fun g => ?_
      constructor
      · intro hg2
        obtain ⟨t₁, ⟨ht₁, hqt⟩, _⟩ := hbij₁.1 (kPointsPullHom (k := k) inclQ g)
        have hdiff_u : IsUnipotentPoint (t₁⁻¹ * g) :=
          (hQ_ker _).mp (by
            change kPointsPullHom (k := k) inclQ (t₁⁻¹ * g) = 1
            rw [map_mul, map_inv, hqt, inv_mul_cancel])
        have hdiff_ss : IsSemisimplePoint (t₁⁻¹ * g) :=
          isSemisimplePoint_mul_of_commute
            (isSemisimplePoint_inv (isSemisimplePoint_of_killsIdeal_isTorus I₁ hT₁ ht₁))
            (isSemisimplePoint_of_killsIdeal_isTorus I₂ hT₂ hg2) (hcomm _ _)
        have huniq := jordan_unique hdiff_ss isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm
        rw [← hdiff_u] at huniq
        have h1 : g = t₁ := (inv_mul_eq_one.mp huniq.2.symm).symm
        rwa [h1]
      · intro hg1
        obtain ⟨t₂, ⟨ht₂, hqt⟩, _⟩ := hbij₂.1 (kPointsPullHom (k := k) inclQ g)
        have hdiff_u : IsUnipotentPoint (t₂⁻¹ * g) :=
          (hQ_ker _).mp (by
            change kPointsPullHom (k := k) inclQ (t₂⁻¹ * g) = 1
            rw [map_mul, map_inv, hqt, inv_mul_cancel])
        have hdiff_ss : IsSemisimplePoint (t₂⁻¹ * g) :=
          isSemisimplePoint_mul_of_commute
            (isSemisimplePoint_inv (isSemisimplePoint_of_killsIdeal_isTorus I₂ hT₂ ht₂))
            (isSemisimplePoint_of_killsIdeal_isTorus I₁ hT₁ hg1) (hcomm _ _)
        have huniq := jordan_unique hdiff_ss isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm
        rw [← hdiff_u] at huniq
        have h1 : g = t₂ := (inv_mul_eq_one.mp huniq.2.symm).symm
        rwa [h1]
    · by_cases hBu_comm : ∃ u₁ u₂ : WithConv (A →ₐ[k] k),
          IsUnipotentPoint u₁ ∧ IsUnipotentPoint u₂ ∧ u₁ * u₂ ≠ u₂ * u₁
      · -- **Case 1: `B_u` is non-commutative — quotient by `Z₀ = [B_u, B_u]`!**
        obtain ⟨I_Z0, _, _, Abar, _, _, _, _, incl, hincl_inj, hπ_surj, hπ_ker, hAbar_solv,
          hZ0_unip, hZ0_pos, hZ0_lt_Iu, hAbar_lt, hdim_sum, hrank_eq⟩ :=
          noncomm_unipotent_quotient_reduction hsolv
            (fun h => let ⟨u₁, u₂, hu₁, hu₂, hne⟩ := hBu_comm; hne (h u₁ u₂ hu₁ hu₂))
        have hker_unip : ∀ g, kPointsPullHom (k := k) incl g = 1 → IsUnipotentPoint g :=
          fun g hg => hZ0_unip g ((hπ_ker g).mp hg)
        have ⟨hIb1_hopf, hIb1_dom, hIb1_torus, hIb1_dim⟩ :=
          push_torus_of_unipotent_ker incl hker_unip I₁ hT₁
        have ⟨hIb2_hopf, hIb2_dom, hIb2_torus, hIb2_dim⟩ :=
          push_torus_of_unipotent_ker incl hker_unip I₂ hT₂
        let Ibar₁ : Ideal Abar := I₁.comap incl.toAlgHom.toRingHom
        let Ibar₂ : Ideal Abar := I₂.comap incl.toAlgHom.toRingHom
        -- Apply IH in `Abar` to conjugate `Ibar₂` to `Ibar₁` by `ubar ∈ B̄_u(k)`!
        obtain ⟨ubar, hubar_unip, hubar_conj⟩ :=
          ih' Abar hAbar_lt hAbar_solv Ibar₁ hIb1_torus
            (hIb1_dim.trans (hdim₁.trans hrank_eq.symm)) Ibar₂ hIb2_torus
            (hIb2_dim.trans (hdim₂.trans hrank_eq.symm))
        -- Lift `ubar` to `u₀ ∈ B_u(k)`!
        obtain ⟨u₀, hu₀_eq⟩ := hπ_surj ubar
        have hu₀_unip : IsUnipotentPoint u₀ := by
          have hs_ker : kPointsPullHom (k := k) incl (jordanSemisimple u₀) = 1 := by
            have h1 := (jordan_map_bialgHom incl u₀).1
            change jordanSemisimple (kPointsPullHom (k := k) incl u₀) =
              kPointsPullHom (k := k) incl (jordanSemisimple u₀) at h1
            rw [← h1, hu₀_eq]
            have huniq := jordan_unique isSemisimplePoint_one hubar_unip (Commute.one_left _) (one_mul _).symm
            exact huniq.1.symm
          have hs_u : IsUnipotentPoint (jordanSemisimple u₀) := hker_unip _ hs_ker
          have huniq := jordan_unique (isSemisimplePoint_jordanSemisimple u₀) isUnipotentPoint_one
            (Commute.one_right _) (mul_one _).symm
          rw [← hs_u] at huniq
          have hs1 : jordanSemisimple u₀ = 1 := huniq.2.symm
          have hu_eq : u₀ = jordanUnipotent u₀ := by
            have hmul := jordan_mul u₀
            rw [hs1, one_mul] at hmul; exact hmul
          rw [hu_eq]; exact isUnipotentPoint_jordanUnipotent u₀
        -- Conjugate `I₂` by `u₀`: `I₂' = I₂.comap (conjAlgEquiv u₀)`!
        have ⟨hI2'_hopf, hI2'_dom, hI2'_torus, hI2'_dim, hI2'_kills⟩ := hconj_torus u₀ I₂ hT₂
        let I₂' : Ideal A := Ideal.comap (conjAlgEquiv u₀).toRingHom I₂
        -- Pull back `Ibar₁` to `H = π⁻¹(T̄₁) ≤ B`!
        have ⟨hIH_hopf, hIH_dom, hIH_kills, hIH_dim⟩ :=
          pullback_connected_of_connected_kernel incl hπ_surj I_Z0 hπ_ker Ibar₁
        let I_H : Ideal A := (Ideal.map incl.toAlgHom.toRingHom Ibar₁).radical
        have hH_lt : algDim (A ⧸ I_H) < algDim A := by
          rw [hIH_dim, hIb1_dim, hdim₁]
          have hIu_le : algDim (A ⧸ unipotentPartIdeal k A) ≤ algDim A := by
            have ⟨_, Q, _, _, _, _, _, _, _, _, _, _, hdimQ⟩ :=
              isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
            omega
          omega
        -- Both `I₁` and `I₂'` contain `I_H`!
        have hIH_le_1 : I_H ≤ I₁ := by
          have hraw : Ideal.map incl.toAlgHom.toRingHom Ibar₁ ≤ I₁ :=
            Ideal.map_le_iff_le_comap.mpr le_rfl
          have hrad := Ideal.radical_mono hraw
          rwa [((Ideal.Quotient.isDomain_iff_prime I₁).mp inferInstance).radical] at hrad
        have hIH_le_2' : I_H ≤ I₂' := by
          intro a ha
          have _ : Algebra.FiniteType k (A ⧸ I₂') :=
            Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I₂') Ideal.Quotient.mk_surjective
          have hnil : IsNilpotent (Ideal.Quotient.mk I₂' a) := by
            refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
            let g : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I₂'))
            have hg2' : KillsIdeal k A I₂' g := fun x hx => by
              change f (Ideal.Quotient.mk I₂' x) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
            have hg2 : KillsIdeal k A I₂ (u₀⁻¹ * g * u₀) := (hI2'_kills g).mp hg2'
            have hgb2 : KillsIdeal k Abar Ibar₂ (ubar⁻¹ * kPointsPullHom (k := k) incl g * ubar) := fun b hb => by
              rw [← hu₀_eq, ← map_inv, ← map_mul, ← map_mul]
              exact hg2 (incl b) hb
            have hgb1 : KillsIdeal k Abar Ibar₁ (kPointsPullHom (k := k) incl g) := fun b hb => by
              rw [← hubar_conj] at hb
              have h1 := AlgHom.congr_fun (comp_conjAlgEquiv_symm (kPointsPullHom (k := k) incl g) ubar) (conjAlgEquiv ubar b)
              change (kPointsPullHom (k := k) incl g).ofConv ((conjAlgEquiv ubar).symm (conjAlgEquiv ubar b)) =
                (ubar⁻¹ * kPointsPullHom (k := k) incl g * ubar).ofConv (conjAlgEquiv ubar b) at h1
              rw [AlgEquiv.symm_apply_apply] at h1
              rw [h1]; exact hgb2 (conjAlgEquiv ubar b) hb
            exact ((hIH_kills g).mpr hgb1) a ha
          exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
        obtain ⟨v, hv_unip, hv_conj⟩ :=
          hdescend_ih I_H hH_lt hIH_le_1 I₂' hI2'_torus (hI2'_dim.trans hdim₂) hIH_le_2'
        refine ⟨v * u₀, hIu_mul v u₀ hv_unip hu₀_unip, ?_⟩
        have ⟨_, hI2vu_dom, _, _, hI2vu_kills⟩ := hconj_torus (v * u₀) I₂ hT₂
        refine heq_of_same_pts (Ideal.comap (conjAlgEquiv (v * u₀)).toRingHom I₂) I₁ fun g => ?_
        rw [hI2vu_kills]
        have h1 : KillsIdeal k A I₂' (v⁻¹ * g * v) ↔ KillsIdeal k A I₁ g := by
          rw [← hv_conj]
          constructor
          · intro hg a ha
            have h2 := AlgHom.congr_fun (comp_conjAlgEquiv_symm g v) (conjAlgEquiv v a)
            change g.ofConv ((conjAlgEquiv v).symm (conjAlgEquiv v a)) = (v⁻¹ * g * v).ofConv (conjAlgEquiv v a) at h2
            rw [AlgEquiv.symm_apply_apply] at h2; rw [h2]; exact hg _ ha
          · intro hg a ha
            have h2 := AlgHom.congr_fun (comp_conjAlgEquiv_symm g v) a
            change g.ofConv ((conjAlgEquiv v).symm a) = (v⁻¹ * g * v).ofConv a at h2
            rw [← h2]; exact hg _ (by change conjAlgEquiv v ((conjAlgEquiv v).symm a) ∈ I₂'; rwa [AlgEquiv.apply_symm_apply])
        rw [← h1, hI2'_kills]
        have heq_g : (v * u₀)⁻¹ * g * (v * u₀) = u₀⁻¹ * (v⁻¹ * g * v) * u₀ := by group
        rw [heq_g]
      · -- **Case 2: `B_u` is commutative, `B` is non-commutative!**
        have hU_comm : ∀ x y : WithConv (A →ₐ[k] k), IsUnipotentPoint x → IsUnipotentPoint y → x * y = y * x := by
          intro x y hx hy; by_contra hne; exact hBu_comm ⟨x, y, hx, hy, hne⟩
        obtain ⟨_, AQ, _, _, _, _, inclQ, _, _, _, _, hQ_ker, hQ_dim⟩ :=
          isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable (k := k) (A := A) hsolv
        have hbij₁ := (torus_rank_bound_and_bijection_of_solvable inclQ hQ_ker I₁ hT₁).2 (by omega)
        have hbij₂ := (torus_rank_bound_and_bijection_of_solvable inclQ hQ_ker I₂ hT₂).2 (by omega)
        -- Step 2.1: `T₁` is NOT central in `B` (else `B(k) = T₁(k) · B_u(k)` is commutative)!
        have hCT1_ne_bot : centralizerIdeal k A I₁ ≠ ⊥ := by
          intro hbot
          apply hcomm
          intro g₁ g₂
          obtain ⟨t₁, ⟨ht₁, hq₁⟩, _⟩ := hbij₁.1 (kPointsPullHom (k := k) inclQ g₁)
          obtain ⟨t₂, ⟨ht₂, hq₂⟩, _⟩ := hbij₁.1 (kPointsPullHom (k := k) inclQ g₂)
          let w₁ := t₁⁻¹ * g₁
          let w₂ := t₂⁻¹ * g₂
          have hw₁ : IsUnipotentPoint w₁ := (hQ_ker _).mp (by
            change kPointsPullHom (k := k) inclQ (t₁⁻¹ * g₁) = 1
            rw [map_mul, map_inv, hq₁, inv_mul_cancel])
          have hw₂ : IsUnipotentPoint w₂ := (hQ_ker _).mp (by
            change kPointsPullHom (k := k) inclQ (t₂⁻¹ * g₂) = 1
            rw [map_mul, map_inv, hq₂, inv_mul_cancel])
          have hg₁ : g₁ = t₁ * w₁ := (mul_inv_cancel_left t₁ g₁).symm
          have hg₂ : g₂ = t₂ * w₂ := (mul_inv_cancel_left t₂ g₂).symm
          have hcent : ∀ (x t : WithConv (A →ₐ[k] k)), KillsIdeal k A I₁ t → x * t = t * x := by
            intro x t ht
            have hx_kill : KillsIdeal k A (centralizerIdeal k A I₁) x := by
              rw [hbot]; intro a ha; rw [Ideal.mem_bot.mp ha, map_zero]
            have h1 := ((killsIdeal_centralizerIdeal_iff k A I₁ x).mp hx_kill) k (AlgHom.id k k) t ht
            have hid : WithConv.toConv ((AlgHom.id k k).comp x.ofConv) = x := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
            rw [hid] at h1
            exact eq_mul_of_mul_inv_eq h1
          rw [hg₁, hg₂]
          calc
            t₁ * w₁ * (t₂ * w₂) = t₁ * (w₁ * t₂) * w₂ := by group
            _ = t₁ * (t₂ * w₁) * w₂ := by rw [hcent w₁ t₂ ht₂]
            _ = (t₁ * t₂) * (w₁ * w₂) := by group
            _ = (t₂ * t₁) * (w₂ * w₁) := by rw [hcent t₁ t₂ ht₂, hU_comm w₁ w₂ hw₁ hw₂]
            _ = t₂ * (t₁ * w₂) * w₁ := by group
            _ = t₂ * (w₂ * t₁) * w₁ := by rw [← hcent w₂ t₁ ht₁]
            _ = t₂ * w₂ * (t₁ * w₁) := by group
        -- Step 2.2: Choose cocharacter `c : 𝔾_m → B` with `dynamicLeviIdeal k A c = centralizerIdeal k A I₁`!
        obtain ⟨c, hc_eq⟩ := exists_cochar_centralizer_isTorus_eq_dynamicLevi I₁ hT₁
        have hIL_ne_bot : dynamicLeviIdeal k A c ≠ ⊥ := hc_eq ▸ hCT1_ne_bot
        have hIL_ne_top : dynamicLeviIdeal k A c ≠ ⊤ :=
          ((Ideal.Quotient.isDomain_iff_prime (dynamicLeviIdeal k A c)).mp (isDomain_dynamicLevi c)).ne_top
        have hIL_lt : algDim (A ⧸ dynamicLeviIdeal k A c) < algDim A :=
          algDim_quotient_lt_of_ne_bot (k := k) hIL_ne_bot hIL_ne_top
        -- `T₁` is cocommutative (hence commutative on all `T'`-points), so `dynamicLeviIdeal k A c ≤ I₁`!
        have hT₁_commT : ∀ {T' : Type u} [CommRing T'] [Algebra k T']
            (x y : WithConv (A →ₐ[k] T')), KillsIdeal k A I₁ x → KillsIdeal k A I₁ y → x * y = y * x := by
          obtain ⟨r₁, ⟨e₁⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT₁
          intro T' _ _ t₁ t₂ h₁ h₂
          let x₁ : WithConv ((A ⧸ I₁) →ₐ[k] T') := WithConv.toConv (Ideal.Quotient.liftₐ I₁ t₁.ofConv h₁)
          let x₂ : WithConv ((A ⧸ I₁) →ₐ[k] T') := WithConv.toConv (Ideal.Quotient.liftₐ I₁ t₂.ofConv h₂)
          have hcomm_x : x₁ * x₂ = x₂ * x₁ := by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            rw [← e₁.symm_apply_apply z]; generalize e₁ z = f
            induction f using AddMonoidAlgebra.induction_linear with
            | zero => simp
            | add f₁ f₂ ha hb => simp only [map_add, ha, hb]
            | single v r =>
              have hcom_f : Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r) =
                  r • (AddMonoidAlgebra.single v (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single v (1 : k)) := by
                have hsr : AddMonoidAlgebra.single v r = r • AddMonoidAlgebra.single v (1 : k) := by
                  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
                rw [hsr, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
                  Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
              have hcom : Coalgebra.comul (R := k) (e₁.symm (AddMonoidAlgebra.single v r)) =
                  r • (e₁.symm (AddMonoidAlgebra.single v (1 : k)) ⊗ₜ[k]
                    e₁.symm (AddMonoidAlgebra.single v (1 : k))) := by
                have h1 := LinearMap.congr_fun e₁.symm.toBialgHom.map_comp_comul (AddMonoidAlgebra.single v r)
                simp only [LinearMap.comp_apply] at h1
                change TensorProduct.map e₁.symm.toBialgHom.toLinearMap e₁.symm.toBialgHom.toLinearMap
                  (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r)) =
                  Coalgebra.comul (R := k) (e₁.symm (AddMonoidAlgebra.single v r)) at h1
                rw [← h1, hcom_f, map_smul, TensorProduct.map_tmul]; rfl
              change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₁.ofConv x₂.ofConv)
                (Coalgebra.comul (R := k) (e₁.symm (AddMonoidAlgebra.single v r)))) =
                (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₂.ofConv x₁.ofConv)
                (Coalgebra.comul (R := k) (e₁.symm (AddMonoidAlgebra.single v r))))
              rw [hcom, map_smul, map_smul, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
                Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
                Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
          let pull1 : WithConv ((A ⧸ I₁) →ₐ[k] T') →* WithConv (A →ₐ[k] T') :=
            { toFun := fun g => WithConv.toConv (g.ofConv.comp (Ideal.Quotient.mkₐ k I₁))
              map_one' := by
                apply WithConv.ext; apply AlgHom.ext; intro a
                change algebraMap k T' (Coalgebra.counit (R := k) (Ideal.Quotient.mk I₁ a)) =
                  algebraMap k T' (Coalgebra.counit (R := k) a)
                rw [Bialgebra.Quotient.counit_mk]
              map_mul' := fun g₁ g₂ => by
                apply WithConv.ext; apply AlgHom.ext; intro a
                change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g₁.ofConv g₂.ofConv)
                  (Coalgebra.comul (R := k) (Ideal.Quotient.mk I₁ a))) =
                  (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map
                    (g₁.ofConv.comp (Ideal.Quotient.mkₐ k I₁)) (g₂.ofConv.comp (Ideal.Quotient.mkₐ k I₁)))
                    (Coalgebra.comul (R := k) a))
                rw [Bialgebra.Quotient.comul_mk]
                have h2 : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                    (TensorProduct.map g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap ∘ₗ
                      TensorProduct.map (Ideal.Quotient.mkₐ k I₁).toLinearMap (Ideal.Quotient.mkₐ k I₁).toLinearMap) =
                    (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                      TensorProduct.map (g₁.ofConv.comp (Ideal.Quotient.mkₐ k I₁)).toLinearMap
                        (g₂.ofConv.comp (Ideal.Quotient.mkₐ k I₁)).toLinearMap := by
                  apply TensorProduct.ext'; intro a₁ a₂; rfl
                exact LinearMap.congr_fun h2 (Coalgebra.comul (R := k) a) }
          have h12 := congrArg pull1 hcomm_x
          rw [map_mul, map_mul] at h12
          have hx₁ : pull1 x₁ = t₁ := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
          have hx₂ : pull1 x₂ = t₂ := by apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
          rwa [hx₁, hx₂] at h12
        have hT₁_comm : ∀ x y : WithConv (A →ₐ[k] k), KillsIdeal k A I₁ x → KillsIdeal k A I₁ y → x * y = y * x :=
          fun x y hx hy => hT₁_commT x y hx hy
        have hIL_le_I₁ : dynamicLeviIdeal k A c ≤ I₁ := by
          rw [← hc_eq]
          intro a ha
          have _ : Algebra.FiniteType k (A ⧸ I₁) :=
            Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I₁) Ideal.Quotient.mk_surjective
          have hnil : IsNilpotent (Ideal.Quotient.mk I₁ a) := by
            refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
            let t : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I₁))
            have ht : KillsIdeal k A I₁ t := fun x hx => by
              change f (Ideal.Quotient.mk I₁ x) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
            have hkill_C : KillsIdeal k A (centralizerIdeal k A I₁) t :=
              (killsIdeal_centralizerIdeal_iff k A I₁ t).mpr fun T' _ _ ψ h hh => by
                have ht' : KillsIdeal k A I₁ (WithConv.toConv (ψ.comp t.ofConv)) := fun x hx => by
                  change ψ (t.ofConv x) = 0; rw [ht x hx, map_zero]
                rw [hT₁_commT _ h ht' hh, mul_inv_cancel_right]
            exact hkill_C a ha
          exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
        -- Step 2.3: Choose `lam : kˣ` avoiding the finitely many nonzero `c`-weights, set `t₁ := c(lam)`!
        obtain ⟨S, hS⟩ := exists_finset_pdWeightProj_eq_zero (k := k) (A := A) c
        obtain ⟨lam, hlam⟩ := exists_unit_avoiding_finset_zpow (k := k) S
        let t₁ : WithConv (A →ₐ[k] k) := cocharEval (k := k) c lam
        have ht₁_ss : IsSemisimplePoint t₁ := isSemisimplePoint_cocharEval c lam
        have ht₁_levi : KillsIdeal k A (dynamicLeviIdeal k A c) t₁ :=
          (killsIdeal_levi_iff k t₁).mpr (mem_leviSubgroup_cocharEval c lam)
        -- Show `t₁ ∈ T₁(k)`!
        have ht₁_T₁ : KillsIdeal k A I₁ t₁ := by
          obtain ⟨s, ⟨hs, hqs⟩, _⟩ := hbij₁.1 (kPointsPullHom (k := k) inclQ t₁)
          have hcomm_st : s * t₁ = t₁ * s := by
            have hkill_C : KillsIdeal k A (centralizerIdeal k A I₁) t₁ := hc_eq.symm ▸ ht₁_levi
            have h1 := ((killsIdeal_centralizerIdeal_iff k A I₁ t₁).mp hkill_C) k (AlgHom.id k k) s hs
            have hid : WithConv.toConv ((AlgHom.id k k).comp t₁.ofConv) = t₁ := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rfl
            rw [hid] at h1
            exact (eq_mul_of_mul_inv_eq h1).symm
          have hdiff_u : IsUnipotentPoint (s⁻¹ * t₁) :=
            (hQ_ker _).mp (by
              change kPointsPullHom (k := k) inclQ (s⁻¹ * t₁) = 1
              rw [map_mul, map_inv, hqs, inv_mul_cancel])
          have hdiff_ss : IsSemisimplePoint (s⁻¹ * t₁) :=
            isSemisimplePoint_mul_of_commute
              (isSemisimplePoint_inv (isSemisimplePoint_of_killsIdeal_isTorus I₁ hT₁ hs)) ht₁_ss
              (by
                change s⁻¹ * t₁ = t₁ * s⁻¹
                calc
                  s⁻¹ * t₁ = s⁻¹ * (t₁ * s) * s⁻¹ := by group
                  _ = s⁻¹ * (s * t₁) * s⁻¹ := by rw [← hcomm_st]
                  _ = t₁ * s⁻¹ := by group)
          have huniq := jordan_unique hdiff_ss isUnipotentPoint_one (Commute.one_right _) (mul_one _).symm
          rw [← hdiff_u] at huniq
          have heq : t₁ = s := (inv_mul_eq_one.mp huniq.2.symm).symm
          rwa [heq]
        -- Step 2.4: Lift `π_Q(t₁)` to `t₂ ∈ T₂(k)`, factor `w⁻¹ = u⁻ * z₀⁻¹ * u⁺`, and conjugate `t₂` to `t₁`!
        obtain ⟨t₂, ⟨ht₂_T₂, hqt⟩, _⟩ := hbij₂.1 (kPointsPullHom (k := k) inclQ t₁)
        let w : WithConv (A →ₐ[k] k) := t₁⁻¹ * t₂
        have hw_unip : IsUnipotentPoint w :=
          (hQ_ker w).mp (by
            change kPointsPullHom (k := k) inclQ (t₁⁻¹ * t₂) = 1
            rw [map_mul, map_inv, hqt, inv_mul_cancel])
        obtain ⟨u_m, z₀_inv, u_p, hu_m, hz₀_levi, hz₀_inv_unip, hu_p, hw_inv_fac⟩ :=
          unipotent_decomp_of_comm_unipotent hsolv hU_comm c I₁ hT₁ hdim₁ hIL_le_I₁ w⁻¹ (hIu_inv w hw_unip)
        -- Commutativity of `U_B(c)` and `U_B(-c)` (both are subgroups of `B_u`!)
        have hUp_comm : ∀ x y : WithConv ((A ⧸ dynamicUnipotentIdeal k A c) →ₐ[k] k), x * y = y * x := by
          intro x y
          let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (dynamicUnipotentIdeal k A c))
          have hinj : Function.Injective emb := fun p q hpq => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact AlgHom.congr_fun (congrArg WithConv.ofConv hpq) a
          have hle := unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c
          apply hinj; rw [map_mul, map_mul]
          refine hU_comm _ _ ((hIu_kills _).mp fun a ha => ?_) ((hIu_kills _).mp fun a ha => ?_)
          · change x.ofConv (Ideal.Quotient.mk _ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha), map_zero]
          · change y.ofConv (Ideal.Quotient.mk _ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha), map_zero]
        have hUm_comm : ∀ x y : WithConv ((A ⧸ dynamicUnipotentIdeal k A c.neg) →ₐ[k] k), x * y = y * x := by
          intro x y
          let emb := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (dynamicUnipotentIdeal k A c.neg))
          have hinj : Function.Injective emb := fun p q hpq => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            exact AlgHom.congr_fun (congrArg WithConv.ofConv hpq) a
          have hle := unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c.neg
          apply hinj; rw [map_mul, map_mul]
          refine hU_comm _ _ ((hIu_kills _).mp fun a ha => ?_) ((hIu_kills _).mp fun a ha => ?_)
          · change x.ofConv (Ideal.Quotient.mk _ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha), map_zero]
          · change y.ofConv (Ideal.Quotient.mk _ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha), map_zero]
        -- Solve `t₁⁻¹ * z_p * t₁ * z_p⁻¹ = u_p` in `U_B(c)` (using `lam⁻¹`)!
        obtain ⟨z_p, hz_p_kill, hz_p_eq⟩ := commutator_map_surjective_dynamicUnipotent c lam⁻¹
          (fun D m hm0 hpow => by
            by_cases hmS : m ∈ S
            · exfalso; apply hlam m hmS hm0
              simpa [Units.val_inv_eq_inv_val, inv_zpow, inv_eq_one] using hpow
            · exact hS D m hmS) hUp_comm u_p hu_p
        -- Solve `t₁⁻¹ * z_m * t₁ * z_m⁻¹ = u_m` in `U_B(-c)` (using `c.neg` and `lam`, since `cocharEval c.neg lam = t₁⁻¹`)!
        obtain ⟨z_m, hz_m_kill, hz_m_eq⟩ := commutator_map_surjective_dynamicUnipotent c.neg lam
          (fun D m hm0 hpow => by
            have hneg_D : pdWeightProj c.neg m D = pdWeightProj c (-m) D := by
              ext a; rw [pdWeightProj_apply, pdWeightProj_apply, dynCoeff_neg]
            rw [hneg_D]
            by_cases hmS : -m ∈ S
            · exfalso; apply hlam (-m) hmS (neg_ne_zero.mpr hm0)
              rw [zpow_neg, inv_eq_one]; exact hpow
            · exact hS D (-m) hmS) hUm_comm u_m hu_m
        have hcochar_inv_eq : cocharEval (k := k) c lam⁻¹ = t₁⁻¹ := cocharEval_inv c lam
        have hcochar_neg_eq : cocharEval (k := k) c.neg lam = t₁⁻¹ := cocharEval_neg c lam
        rw [hcochar_inv_eq, inv_inv] at hz_p_eq
        rw [hcochar_neg_eq, inv_inv] at hz_m_eq
        -- Set `z := z_m * z_p ∈ B_u(k)` and verify `z * t₂ * z⁻¹ = t₁`!
        have hz_m_unip : IsUnipotentPoint z_m :=
          (hIu_kills z_m).mp fun a ha => hz_m_kill a (unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c.neg ha)
        have hz_p_unip : IsUnipotentPoint z_p :=
          (hIu_kills z_p).mp fun a ha => hz_p_kill a (unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c ha)
        have hu_m_unip : IsUnipotentPoint u_m :=
          (hIu_kills u_m).mp fun a ha => hu_m a (unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c.neg ha)
        have hu_p_unip : IsUnipotentPoint u_p :=
          (hIu_kills u_p).mp fun a ha => hu_p a (unipotentPartIdeal_le_dynamicUnipotentIdeal_of_solvable hsolv c ha)
        let z : WithConv (A →ₐ[k] k) := z_m * z_p
        have hz_unip : IsUnipotentPoint z := hIu_mul z_m z_p hz_m_unip hz_p_unip
        have hφ_z : t₁⁻¹ * z * t₁ * z⁻¹ = u_m * u_p := by
          have h1 : IsUnipotentPoint (t₁⁻¹ * z_p * t₁) := by
            simpa [inv_inv] using hIu_conj t₁⁻¹ z_p hz_p_unip
          have h2 : IsUnipotentPoint z_m⁻¹ := hIu_inv z_m hz_m_unip
          have h3 : IsUnipotentPoint z_p⁻¹ := hIu_inv z_p hz_p_unip
          calc
            t₁⁻¹ * (z_m * z_p) * t₁ * (z_m * z_p)⁻¹
                = (t₁⁻¹ * z_m * t₁) * (t₁⁻¹ * z_p * t₁) * (z_p⁻¹ * z_m⁻¹) := by group
            _ = (t₁⁻¹ * z_m * t₁) * ((t₁⁻¹ * z_p * t₁) * z_p⁻¹) * z_m⁻¹ := by group
            _ = (t₁⁻¹ * z_m * t₁) * (z_m⁻¹ * ((t₁⁻¹ * z_p * t₁) * z_p⁻¹)) := by
                  rw [mul_assoc, hU_comm _ z_m⁻¹ (hIu_mul _ _ h1 h3) h2]
            _ = (t₁⁻¹ * z_m * t₁ * z_m⁻¹) * (t₁⁻¹ * z_p * t₁ * z_p⁻¹) := by group
            _ = u_m * u_p := by rw [hz_m_eq, hz_p_eq]
        have hzt2 : z * t₂ * z⁻¹ = t₁ * z₀_inv⁻¹ := by
          have ht₂_eq : t₂ = t₁ * w := (mul_inv_cancel_left t₁ t₂).symm
          have hzw_comm : w * z⁻¹ = z⁻¹ * w := hU_comm w z⁻¹ hw_unip (hIu_inv z hz_unip)
          have hstep1 : z * t₂ * z⁻¹ = t₁ * ((t₁⁻¹ * z * t₁ * z⁻¹) * w) := by
            rw [ht₂_eq]
            calc
              z * (t₁ * w) * z⁻¹ = z * t₁ * (w * z⁻¹) := by group
              _ = z * t₁ * (z⁻¹ * w) := by rw [hzw_comm]
              _ = t₁ * ((t₁⁻¹ * z * t₁ * z⁻¹) * w) := by group
          rw [hstep1, hφ_z]
          have hw_eq : w = u_p⁻¹ * z₀_inv⁻¹ * u_m⁻¹ := by
            have := congrArg Inv.inv hw_inv_fac
            simpa [inv_inv, mul_inv_rev, mul_assoc] using this
          rw [hw_eq]
          have hup_comm : u_p * (u_p⁻¹ * z₀_inv⁻¹) = z₀_inv⁻¹ := by group
          have h1 : (u_m * u_p) * (u_p⁻¹ * z₀_inv⁻¹ * u_m⁻¹) = u_m * (z₀_inv⁻¹ * u_m⁻¹) := by group
          rw [h1, hU_comm z₀_inv⁻¹ u_m⁻¹ (hIu_inv z₀_inv hz₀_inv_unip) (hIu_inv u_m hu_m_unip)]
          group
        -- By `jordan_unique`, `z₀_inv⁻¹ = 1` and `z * t₂ * z⁻¹ = t₁`!
        have hz_t2_eq_t1 : z * t₂ * z⁻¹ = t₁ := by
          have hzt2_ss : IsSemisimplePoint (z * t₂ * z⁻¹) := by
            have hconj_eq : z * t₂ * z⁻¹ = kPointsPullHom (k := k) (conjBialgEquiv z).toBialgHom t₂ := by
              apply WithConv.ofConv_injective; exact (comp_conjAlgEquiv t₂ z).symm
            rw [hconj_eq]
            exact isSemisimplePoint_kPointsPullHom (conjBialgEquiv z).toBialgHom
              (isSemisimplePoint_of_killsIdeal_isTorus I₂ hT₂ ht₂_T₂)
          have hcomm_tz : Commute t₁ z₀_inv⁻¹ := by
            have hkill_C : KillsIdeal k A (centralizerIdeal k A I₁) z₀_inv := hc_eq.symm ▸ hz₀_levi
            have h1 := ((killsIdeal_centralizerIdeal_iff k A I₁ z₀_inv).mp hkill_C) k (AlgHom.id k k) t₁ ht₁_T₁
            have hid : WithConv.toConv ((AlgHom.id k k).comp z₀_inv.ofConv) = z₀_inv := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rfl
            rw [hid] at h1
            have hcomm0 : z₀_inv * t₁ = t₁ * z₀_inv := eq_mul_of_mul_inv_eq h1
            change t₁ * z₀_inv⁻¹ = z₀_inv⁻¹ * t₁
            calc
              t₁ * z₀_inv⁻¹ = z₀_inv⁻¹ * (z₀_inv * t₁) * z₀_inv⁻¹ := by group
              _ = z₀_inv⁻¹ * (t₁ * z₀_inv) * z₀_inv⁻¹ := by rw [hcomm0]
              _ = z₀_inv⁻¹ * t₁ := by group
          have huniq := jordan_unique ht₁_ss (hIu_inv z₀_inv hz₀_inv_unip) hcomm_tz hzt2
          rw [← hzt2_ss] at huniq
          exact huniq.1.symm
        -- Step 2.5: Conjugate `T₂` by `z` to `T₂'`, both `T₁` and `T₂'` lie in `C_B(t₁)°`, with `algDim C_B(t₁)° < algDim B`!
        have ⟨hI2'_hopf, hI2'_dom, hI2'_torus, hI2'_dim, hI2'_kills⟩ := hconj_torus z I₂ hT₂
        let I₂' : Ideal A := Ideal.comap (conjAlgEquiv z).toRingHom I₂
        let I_Ct : Ideal A := centralizerSetIdeal k A {t₁}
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
        -- Prove `algDim (A ⧸ I_C0) ≤ algDim (A ⧸ dynamicLeviIdeal k A c) < algDim A`!
        have hIC0_lt : algDim (A ⧸ I_C0) < algDim A := by
          have hkill_le : pointDerivationKill (k := k) I_C0 ≤
              pointDerivationKill (k := k) (dynamicLeviIdeal k A c) := by
            intro D hD
            rw [mem_pointDerivationKill_dynamicLevi_iff]
            intro m hm0
            by_cases hmS : m ∈ S
            · -- `D.toDualAlgHom` kills `I_Ct`, so `g_D * t₁_dual * g_D⁻¹ = t₁_dual`!
              let gD : WithConv (A →ₐ[k] DualNumbers k) := WithConv.toConv D.toDualAlgHom
              have hgD_kill : KillsIdeal k A I_Ct gD := fun a ha => by
                apply TrivSqZeroExt.ext
                · rw [D.toDualAlgHom_fst]
                  exact Submodule.IsCoideal.counit_eq_zero (I := I_Ct.restrictScalars k) ha
                · rw [D.toDualAlgHom_snd]
                  exact hD a (hrad_le_C0 (Ideal.le_radical ha))
              have hcomm_D := (killsIdeal_centralizerSetIdeal_iff k A {t₁} gD).mp hgD_kill t₁ rfl
              let t₁D : WithConv (A →ₐ[k] DualNumbers k) := convPost k A (Algebra.ofId k (DualNumbers k)) t₁
              have ht₁D_eq : WithConv.toConv ((Algebra.ofId k (DualNumbers k)).comp t₁.ofConv) = t₁D := by
                apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rw [convPost_ofConv_apply]; rfl
              rw [ht₁D_eq] at hcomm_D
              have hconj_eq : t₁D * gD * t₁D⁻¹ = gD :=
                (fun {G : Type u} [Group G] (a b : G) (h : a * b * a⁻¹ = b) =>
                  show b * a * b⁻¹ = a by rw [← eq_mul_of_mul_inv_eq h, mul_inv_cancel_right])
                  gD t₁D hcomm_D
              ext a
              have hval := congrArg (fun f : A →ₐ[k] DualNumbers k => TrivSqZeroExt.snd (f (dynCoeff k c m a)))
                (congrArg WithConv.ofConv hconj_eq)
              have hwt := cocharEval_conj_dynCoeff (k := k) (T := DualNumbers k) c lam m a gD
              change TrivSqZeroExt.snd ((t₁D * gD * t₁D⁻¹).ofConv (dynCoeff k c m a)) =
                TrivSqZeroExt.snd (gD.ofConv (dynCoeff k c m a)) at hval
              rw [hwt, TrivSqZeroExt.snd_smul, smul_eq_mul] at hval
              simp only [gD, PointDerivation.toDualAlgHom_snd] at hval
              have hsub : ((lam : k) ^ m - 1) * pdWeightProj c m D a = 0 := by
                rw [pdWeightProj_apply]; linear_combination hval
              exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hlam m hmS hm0))
            · exact hS D m hmS
          have _ : _root_.IsReduced (A ⧸ dynamicLeviIdeal k A c) := isReduced_dynamicLevi c
          have _ : Algebra.FiniteType k (A ⧸ dynamicLeviIdeal k A c) :=
            Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
          have hdimC0 := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I_C0)
          have hfinL : Module.Finite k (PointDerivation k (A ⧸ dynamicLeviIdeal k A c)) := inferInstance
          have hdimL := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ dynamicLeviIdeal k A c)
          let eC0 := pointDerivationQuotEquiv (k := k) I_C0
          let eL := pointDerivationQuotEquiv (k := k) (dynamicLeviIdeal k A c)
          have _ : Module.Finite k (pointDerivationKill (k := k) (dynamicLeviIdeal k A c)) :=
            Module.Finite.equiv eL
          have hfin_le : Module.finrank k (pointDerivationKill (k := k) I_C0) ≤
              Module.finrank k (pointDerivationKill (k := k) (dynamicLeviIdeal k A c)) :=
            Submodule.finrank_mono hkill_le
          have hdim_le : algDim (A ⧸ I_C0) ≤ algDim (A ⧸ dynamicLeviIdeal k A c) := by
            rw [← hdimC0, ← hdimL, eC0.finrank_eq, eL.finrank_eq]; exact hfin_le
          omega
        -- Both `T₁` and `T₂'` commute with `t₁`, hence lie in `C_B(t₁)°` (`I_C0 ≤ I₁` and `I_C0 ≤ I₂'`)!
        have hIC0_le_1 : I_C0 ≤ I₁ := by
          refine hC0_le_of_prime I₁ ?_ ((Ideal.Quotient.isDomain_iff_prime I₁).mp inferInstance)
            (fun a ha => Submodule.IsCoideal.counit_eq_zero (I := I₁.restrictScalars k) ha)
          have hraw : I_Ct ≤ I₁ := by
            intro a ha
            have _ : Algebra.FiniteType k (A ⧸ I₁) :=
              Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I₁) Ideal.Quotient.mk_surjective
            have hnil : IsNilpotent (Ideal.Quotient.mk I₁ a) := by
              refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
              let s : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I₁))
              have hs : KillsIdeal k A I₁ s := fun x hx => by
                change f (Ideal.Quotient.mk I₁ x) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
              have hs_Ct : KillsIdeal k A I_Ct s := (killsIdeal_centralizerSetIdeal_iff k A {t₁} s).mpr fun y hy => by
                rw [Set.mem_singleton_iff.mp hy]
                have hid : WithConv.toConv ((Algebra.ofId k k).comp t₁.ofConv) = t₁ := by
                  apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rfl
                rw [hid, hT₁_comm s t₁ hs ht₁_T₁, mul_inv_cancel_right]
              exact hs_Ct a ha
            exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
          have hrad := Ideal.radical_mono hraw
          rwa [((Ideal.Quotient.isDomain_iff_prime I₁).mp inferInstance).radical] at hrad
        have hIC0_le_2' : I_C0 ≤ I₂' := by
          have hT₂_comm : ∀ x y : WithConv (A →ₐ[k] k), KillsIdeal k A I₂ x → KillsIdeal k A I₂ y → x * y = y * x := by
            obtain ⟨r₂, ⟨e₂⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hT₂
            intro s₁ s₂ h₁ h₂
            let x₁ : WithConv ((A ⧸ I₂) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I₂ s₁.ofConv h₁)
            let x₂ : WithConv ((A ⧸ I₂) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I₂ s₂.ofConv h₂)
            have hcomm_x : x₁ * x₂ = x₂ * x₁ := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro y
              rw [← e₂.symm_apply_apply y]; generalize e₂ y = f
              induction f using AddMonoidAlgebra.induction_linear with
              | zero => simp
              | add f₁ f₂ ha hb => simp only [map_add, ha, hb]
              | single v r =>
                have hcom_f : Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r) =
                    r • (AddMonoidAlgebra.single v (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single v (1 : k)) := by
                  have hsr : AddMonoidAlgebra.single v r = r • AddMonoidAlgebra.single v (1 : k) := by
                    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
                  rw [hsr, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
                    Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
                have hcom : Coalgebra.comul (R := k) (e₂.symm (AddMonoidAlgebra.single v r)) =
                    r • (e₂.symm (AddMonoidAlgebra.single v (1 : k)) ⊗ₜ[k]
                      e₂.symm (AddMonoidAlgebra.single v (1 : k))) := by
                  have h1 := LinearMap.congr_fun e₂.symm.toBialgHom.map_comp_comul (AddMonoidAlgebra.single v r)
                  simp only [LinearMap.comp_apply] at h1
                  change TensorProduct.map e₂.symm.toBialgHom.toLinearMap e₂.symm.toBialgHom.toLinearMap
                    (Coalgebra.comul (R := k) (AddMonoidAlgebra.single v r)) =
                    Coalgebra.comul (R := k) (e₂.symm (AddMonoidAlgebra.single v r)) at h1
                  rw [← h1, hcom_f, map_smul, TensorProduct.map_tmul]; rfl
                change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₁.ofConv x₂.ofConv)
                  (Coalgebra.comul (R := k) (e₂.symm (AddMonoidAlgebra.single v r)))) =
                  (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x₂.ofConv x₁.ofConv)
                  (Coalgebra.comul (R := k) (e₂.symm (AddMonoidAlgebra.single v r))))
                rw [hcom, map_smul, map_smul, map_smul, map_smul, Algebra.TensorProduct.map_tmul,
                  Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
                  Algebra.TensorProduct.lmul'_apply_tmul, mul_comm]
            have h12 := congrArg (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I₂)) hcomm_x
            rw [map_mul, map_mul] at h12
            have hx₁ : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I₂) x₁ = s₁ := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
            have hx₂ : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I₂) x₂ = s₂ := by
              apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
            rwa [hx₁, hx₂] at h12
          refine hC0_le_of_prime I₂' ?_ ((Ideal.Quotient.isDomain_iff_prime I₂').mp inferInstance)
            (fun a ha => Submodule.IsCoideal.counit_eq_zero (I := I₂'.restrictScalars k) ha)
          have hraw : I_Ct ≤ I₂' := by
            intro a ha
            have _ : Algebra.FiniteType k (A ⧸ I₂') :=
              Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I₂') Ideal.Quotient.mk_surjective
            have hnil : IsNilpotent (Ideal.Quotient.mk I₂' a) := by
              refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
              let s : WithConv (A →ₐ[k] k) := WithConv.toConv (f.comp (Ideal.Quotient.mkₐ k I₂'))
              have hs' : KillsIdeal k A I₂' s := fun x hx => by
                change f (Ideal.Quotient.mk I₂' x) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
              have hs_Ct : KillsIdeal k A I_Ct s := (killsIdeal_centralizerSetIdeal_iff k A {t₁} s).mpr fun y hy => by
                rw [Set.mem_singleton_iff.mp hy]
                have hid : WithConv.toConv ((Algebra.ofId k k).comp t₁.ofConv) = t₁ := by
                  apply WithConv.ofConv_injective; apply AlgHom.ext; intro x; rfl
                rw [hid, ← hz_t2_eq_t1]
                have hcomm_s2 : (z⁻¹ * s * z) * t₂ = t₂ * (z⁻¹ * s * z) :=
                  hT₂_comm _ t₂ ((hI2'_kills s).mp hs') ht₂_T₂
                calc
                  s * (z * t₂ * z⁻¹) * s⁻¹ = z * ((z⁻¹ * s * z) * t₂) * (z⁻¹ * s⁻¹) := by group
                  _ = z * (t₂ * (z⁻¹ * s * z)) * (z⁻¹ * s⁻¹) := by rw [hcomm_s2]
                  _ = z * t₂ * z⁻¹ := by group
              exact hs_Ct a ha
            exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
          have hrad := Ideal.radical_mono hraw
          rwa [((Ideal.Quotient.isDomain_iff_prime I₂').mp inferInstance).radical] at hrad
        -- Apply IH in `C_B(t₁)° = Spec (A ⧸ I_C0)`!
        obtain ⟨v, hv_unip, hv_conj⟩ :=
          hdescend_ih I_C0 hIC0_lt hIC0_le_1 I₂' hI2'_torus (hI2'_dim.trans hdim₂) hIC0_le_2'
        refine ⟨v * z, hIu_mul v z hv_unip hz_unip, ?_⟩
        have ⟨_, hI2vz_dom, _, _, hI2vz_kills⟩ := hconj_torus (v * z) I₂ hT₂
        refine heq_of_same_pts (Ideal.comap (conjAlgEquiv (v * z)).toRingHom I₂) I₁ fun g => ?_
        rw [hI2vz_kills]
        have h1 : KillsIdeal k A I₂' (v⁻¹ * g * v) ↔ KillsIdeal k A I₁ g := by
          rw [← hv_conj]
          constructor
          · intro hg a ha
            have h2 := AlgHom.congr_fun (comp_conjAlgEquiv_symm g v) (conjAlgEquiv v a)
            change g.ofConv ((conjAlgEquiv v).symm (conjAlgEquiv v a)) = (v⁻¹ * g * v).ofConv (conjAlgEquiv v a) at h2
            rw [AlgEquiv.symm_apply_apply] at h2; rw [h2]; exact hg _ ha
          · intro hg a ha
            have h2 := AlgHom.congr_fun (comp_conjAlgEquiv_symm g v) a
            change g.ofConv ((conjAlgEquiv v).symm a) = (v⁻¹ * g * v).ofConv a at h2
            rw [← h2]; exact hg _ (by change conjAlgEquiv v ((conjAlgEquiv v).symm a) ∈ I₂'; rwa [AlgEquiv.apply_symm_apply])
        rw [← h1, hI2'_kills]
        have heq_g : (v * z)⁻¹ * g * (v * z) = z⁻¹ * (v⁻¹ * g * v) * z := by group
        rw [heq_g]

/-- Corollary: any two inclusion-maximal tori of a connected solvable algebraic group `B = Spec A`
are conjugate by a unipotent element `u ∈ B_u(k)`. -/
theorem maximalTori_conjugate_in_solvable_of_maximal {A : Type u}
    [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hsolv : Group.IsSolvable (WithConv (A →ₐ[k] k)))
    (I₁ : Ideal A) [I₁.IsHopfIdeal k] [IsDomain (A ⧸ I₁)]
    (hT₁ : IsTorus k ((Spec ↧(A ⧸ I₁)).asOver (Spec ↧k)))
    (hmax₁ : ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
      IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) → J ≤ I₁ → J = I₁)
    (I₂ : Ideal A) [I₂.IsHopfIdeal k] [IsDomain (A ⧸ I₂)]
    (hT₂ : IsTorus k ((Spec ↧(A ⧸ I₂)).asOver (Spec ↧k)))
    (hmax₂ : ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
      IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) → J ≤ I₂ → J = I₂) :
    ∃ u : WithConv (A →ₐ[k] k), IsUnipotentPoint u ∧
      Ideal.comap (conjAlgEquiv u).toRingHom I₂ = I₁ := by
  obtain ⟨J₁, _, _, hJ₁_split, hJ₁_le, hJ₁_dim⟩ := exists_maximalTorus_le_of_solvable_torus hsolv I₁ hT₁
  obtain ⟨J₂, _, _, hJ₂_split, hJ₂_le, hJ₂_dim⟩ := exists_maximalTorus_le_of_solvable_torus hsolv I₂ hT₂
  have h1 : J₁ = I₁ := hmax₁ J₁ ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJ₁_split) hJ₁_le
  have h2 : J₂ = I₂ := hmax₂ J₂ ((isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr hJ₂_split) hJ₂_le
  exact maximalTori_conjugate_in_solvable hsolv I₁ hT₁ (h1 ▸ hJ₁_dim) I₂ hT₂ (h2 ▸ hJ₂_dim)

end SolvableToriConjugacy

end GroupScheme
end AlgebraicGeometry
