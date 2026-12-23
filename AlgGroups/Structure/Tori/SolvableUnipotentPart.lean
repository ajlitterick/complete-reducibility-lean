/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Borel.BorelFixedPoint
import AlgGroups.Structure.Dynamic.DynamicCell

/-!
# The unipotent part of a connected solvable group

For a connected solvable group `B`, the unipotent part `B_u` is connected and normal, and `B / B_u` is a split torus
(`isDomain_unipotentPartIdeal_and_torus_quotient_of_solvable`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme
/-! ### Connectedness of `B_u` and the Split Torus Quotient `B / B_u` -/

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
    -- Show strictly upper triangular `N = M - 1` satisfies `N ^ n = 0`.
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
lemma comodule_toAutHom_apply_basis {A V : Type u} [CommRing A] [HopfAlgebra k A]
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
  -- Key characterisation: `IsUnipotentPoint g ↔ ∀ i, g(c i i) = 1`.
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
  -- Diagonal entries multiply as characters: `g ↦ (i ↦ g(c i i))` is a group hom to `Fin n → kˣ`.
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
    IsUnipotent k (Spec[k] (A ⧸ unipotentPartIdeal k A)) := by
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
      IsSplitTorus k (Spec[k] Q) ∧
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
  -- Every commutator `⁅g₁, g₂⁆` kills `J₀` (since `[B, B]` is connected and lies in `B_u`).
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
  -- Form the affine quotient `Q = B / U₀`.
  obtain ⟨Q, _, _, _, _, incl, hincl_inj, hπ_surj, hπ_ker, hdim_Q⟩ :=
    exists_affine_quotient_of_normal (k := k) (A := A) J₀ hJ₀_norm
  have hQ_dom : IsDomain Q := Function.Injective.isDomain incl.toAlgHom.toRingHom hincl_inj
  -- `Q(k)` is commutative (since `[B, B] ≤ U₀ = ker π` and `π` is surjective).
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
  -- Decompose connected commutative `Q ≃ Q_s × Q_u` and prove `Q_u = 1`.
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
  -- finite quotient `U(k) / U₀(k)`.
  have hfin_Qu : Finite ((Q ⧸ IuQ) →ₐ[k] k) := by
    have hfin_idx : Finite (Points (Spec[k] (A ⧸ Iu)) (baseSpec k) ⧸
        (identityComponent k (A ⧸ Iu)).pointsSubgroup (baseSpec k)) :=
      finite_quotient_identityComponent (k := k) (A := A ⧸ Iu)
    -- Build a surjection from the finite quotient `(A ⧸ Iu)(k) / (A ⧸ Iu)°(k)` onto the image of `U(k)` in `Q(k)`,
    -- and an injection from `(Q ⧸ IuQ →ₐ[k] k)` into that image.
    let mkIu : A →ₐc[k] (A ⧸ Iu) := Bialgebra.Quotient.mkBialgHom Iu
    let toQ : Points (Spec[k] (A ⧸ Iu)) (baseSpec k) → WithConv (Q →ₐ[k] k) :=
      fun pt => WithConv.toConv (((affinePointsEquiv.symm pt).ofConv.comp mkIu.toAlgHom).comp incl.toAlgHom)
    have htoQ_well : ∀ p₁ p₂ : Points (Spec[k] (A ⧸ Iu)) (baseSpec k),
        (QuotientGroup.mk p₁ : Points (Spec[k] (A ⧸ Iu)) (baseSpec k) ⧸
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
        -- Push `u₁⁻¹ * u₂` along `mkIu` gives `g₁⁻¹ * g₂`.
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
    -- Build an injective map `(Q ⧸ IuQ →ₐ[k] k) → (A ⧸ Iu)(k) / (A ⧸ Iu)°(k)`.
    let mkIuQ : Q →ₐc[k] (Q ⧸ IuQ) := Bialgebra.Quotient.mkBialgHom IuQ
    have hlift_pt : ∀ f : (Q ⧸ IuQ) →ₐ[k] k,
        ∃ q : Points (Spec[k] (A ⧸ Iu)) (baseSpec k) ⧸
            (identityComponent k (A ⧸ Iu)).pointsSubgroup (baseSpec k),
          Quotient.liftOn' q toQ (fun _ _ h => htoQ_well _ _ (Quotient.sound h)) =
            WithConv.toConv (f.comp mkIuQ.toAlgHom) := by
      intro f
      let y : WithConv (Q →ₐ[k] k) := WithConv.toConv (f.comp mkIuQ.toAlgHom)
      -- Show `IsUnipotentPoint y`.
      have hy_unip : IsUnipotentPoint y := by
        have h1 := hπu y
        -- `hπu y` says `y ∘ πu = jordanUnipotent y`, and `y` factors through `Q ⧸ IuQ = Q ⧸ ker πu`.
        -- `πu` is idempotent on `Q` modulo `IuQ`: for any `q`, `πu (πu q) - πu q` vanishes on all `k`-points
        -- because `(y ∘ πu) ∘ πu = jordanUnipotent (jordanUnipotent y) = jordanUnipotent y = y ∘ πu`.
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
  -- Since `Q ⧸ IuQ` is a finite-type domain with finitely many `k`-points, every `k`-point is `1`.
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
  -- hence maps to `1`, hence kills `J₀`. So `Iu = J₀` and `IsDomain (A ⧸ Iu)`.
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
  have hQ_torus : IsSplitTorus k (Spec[k] Q) :=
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

end GroupScheme

end AlgebraicGeometry
