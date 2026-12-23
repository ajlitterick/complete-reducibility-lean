/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic
import AlgGroups.Foundations.ClassicalGroups

/-!
# Reductivity from a semisimple faithful module

If a smooth affine group `G = Spec B` over `k = k̄` has a faithful finite-dimensional representation
`V` which is semisimple as a `G(k)`-module (every `G(k)`-stable subspace has a `G(k)`-stable
complement), then `G` is reductive.  The argument works in every characteristic: `N = R_u(G)(k)`
is a normal subgroup of unipotent elements, so by Kolchin's theorem `V^N` is nonzero on every
nonzero stable subspace; `V^N` is stable, so its stable complement is zero, whence `N` acts
trivially and `N = 1`.

* `unipotentRadicalPoints_normal_and_unipotent`: the points of
  the unipotent radical form a normal subgroup of unipotent points;
* `unipotentRadicalPoints_eq_bot_of_semisimple`: the generic statement for a comodule;
* `stdComodule`: the natural comodule `k^n` of a quotient Hopf algebra of `GLHopf k n`;
* `isReductive_of_semisimple_natural`: for a reduced Hopf ideal `I` of `GLHopf k n`, if `k^n` is
  semisimple as a module for the points of `GLHopf k n ⧸ I` then `GLHopf k n ⧸ I` is reductive.
-/

universe u

namespace AlgebraicGeometry

namespace GroupScheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory MonObj

variable {k : Type u} [Field k] [IsAlgClosed k]

section Generic

variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  [_root_.IsReduced B]

omit [_root_.IsReduced B] in
/-- The `k`-points of the unipotent radical form a normal subgroup of `G(k)`, and each of them is a
unipotent point. -/
lemma unipotentRadicalPoints_normal_and_unipotent :
    (unipotentRadicalPoints k B).Normal ∧
      ∀ g ∈ unipotentRadicalPoints k B, IsUnipotentPoint g := by
  let Idx := NormalUnipotentIdeals k B
  let I : Idx → Ideal B := fun h => h.ideal
  let N : Idx → Subgroup (WithConv (B →ₐ[k] k)) := fun h =>
    ((ClosedSubgroupScheme.ofHopfIdeal k B (I h)).pointsSubgroup (baseSpec k)).comap
      (affinePointsEquiv (R := k) (A := B) (T := k)).toMonoidHom
  have hN_norm : ∀ h : Idx, (N h).Normal := fun h => by
    have : ((ClosedSubgroupScheme.ofHopfIdeal k B (I h)).pointsSubgroup (baseSpec k)).Normal :=
      h.isNormal.normal_points (baseSpec k)
    infer_instance
  have hpts_iSup : unipotentRadicalPoints k B = ⨆ h : Idx, N h := by
    rw [Subgroup.iSup_eq_closure]
    apply congrArg Subgroup.closure; ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe, N]
    rfl
  have hN_unip : ∀ h : Idx, ∀ u ∈ N h, IsUnipotentPoint u := by
    intro h u hu
    have hu_kill : ∀ a ∈ I h, u.ofConv a = 0 := by
      intro a ha
      have h1 := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff (I h) _).mp hu a ha
      change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv u)).ofConv) a = 0 at h1
      rwa [MulEquiv.symm_apply_apply] at h1
    let uQ : WithConv ((B ⧸ I h) →ₐ[k] k) :=
      WithConv.toConv (Ideal.Quotient.liftₐ (I h) u.ofConv hu_kill)
    have huQ_unip : IsUnipotentPoint uQ :=
      isUnipotent_iff_forall_isUnipotentPoint.mp h.isUnipotent uQ
    have hmap2 : jordanUnipotent (WithConv.toConv (uQ.ofConv.comp (Ideal.Quotient.mkₐ k (I h)))) =
        WithConv.toConv ((jordanUnipotent uQ).ofConv.comp (Ideal.Quotient.mkₐ k (I h))) :=
      (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom (R := k) (I h)) uQ).2
    have hu_eq : u = WithConv.toConv (uQ.ofConv.comp (Ideal.Quotient.mkₐ k (I h))) := by
      apply WithConv.ofConv_injective; ext a; rfl
    rw [hu_eq, IsUnipotentPoint, hmap2, ← huQ_unip]
  refine ⟨?_, ?_⟩
  · rw [hpts_iSup]
    refine ⟨fun x hx y => ?_⟩
    rw [Subgroup.iSup_eq_closure] at hx ⊢
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · intro z hz
      obtain ⟨h, hzN⟩ := Set.mem_iUnion.mp hz
      exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨h, (hN_norm h).conj_mem z hzN y⟩)
    · simp
    · intro z₁ z₂ _ _ h₁ h₂
      have heq : y * (z₁ * z₂) * y⁻¹ = (y * z₁ * y⁻¹) * (y * z₂ * y⁻¹) := by group
      rw [heq]; exact Subgroup.mul_mem _ h₁ h₂
    · intro z _ hz
      have heq : y * z⁻¹ * y⁻¹ = (y * z * y⁻¹)⁻¹ := by group
      rw [heq]; exact Subgroup.inv_mem _ hz
  · rw [hpts_iSup]
    exact isUnipotentPoint_of_mem_iSup_normal N hN_unip

/-- **The unipotent radical is trivial if `G` has a faithful semisimple representation.**
Let `ρ` be a faithful finite-dimensional comodule of `B` such that every `G(k)`-stable subspace
of `V` has a `G(k)`-stable complement.  Then `R_u(G)(k) = 1`, in every characteristic. -/
theorem unipotentRadicalPoints_eq_bot_of_semisimple
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Comodule k B V) (hfaith : Function.Injective ρ.toAutHom)
    (hss : ∀ W : Submodule k V, (∀ g, ∀ w ∈ W, ρ.toAutHom g w ∈ W) →
      ∃ W' : Submodule k V, IsCompl W W' ∧ ∀ g, ∀ w ∈ W', ρ.toAutHom g w ∈ W') :
    unipotentRadicalPoints k B = ⊥ := by
  classical
  obtain ⟨hNnorm, hNunip⟩ := unipotentRadicalPoints_normal_and_unipotent (k := k) (B := B)
  set N := unipotentRadicalPoints k B with hN
  let r := ρ.toAutHom
  -- the fixed space of `N`
  let V0 : Submodule k V :=
    { carrier := {v | ∀ g ∈ N, r g v = v}
      add_mem' := fun {a b} ha hb g hg => by rw [map_add, ha g hg, hb g hg]
      zero_mem' := fun g _ => map_zero _
      smul_mem' := fun c v hv g hg => by rw [map_smul, hv g hg] }
  have hV0 : ∀ g, ∀ w ∈ V0, r g w ∈ V0 := by
    intro h v hv g hg
    have hconj : h⁻¹ * g * h⁻¹⁻¹ ∈ N := hNnorm.conj_mem g hg h⁻¹
    have h1 := hv _ hconj
    have h2 : r h⁻¹ (r g (r h v)) = v := by
      have h1' : r (h⁻¹ * g * h⁻¹⁻¹) v = v := h1
      rw [inv_inv, map_mul, map_mul] at h1'
      exact h1'
    have e : ∀ y, r h (r h⁻¹ y) = y := fun y => by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
    have h3 : r g (r h v) = r h v := by
      have := congrArg (r h) h2
      rwa [e] at this
    exact h3
  obtain ⟨C, hCcompl, hC⟩ := hss V0 hV0
  have hCbot : C = ⊥ := by
    by_contra hne
    have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hne
    let rC : WithConv (B →ₐ[k] k) → (C ≃ₗ[k] C) := fun g =>
      LinearEquiv.ofSubmodules (r g) C C (by
        apply le_antisymm
        · rintro _ ⟨w, hw, rfl⟩
          exact hC g w hw
        · intro w hw
          refine ⟨(r g⁻¹) w, hC g⁻¹ w hw, ?_⟩
          change (r g) ((r g⁻¹) w) = w
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    have hrC_val : ∀ g (c : C), ((rC g c : C) : V) = r g (c : V) := fun g c => rfl
    obtain ⟨v, hv0, hvfix⟩ := kolchin_exists_common_fixed_vec (Set.range fun g : N => rC g)
      (by
        rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
        refine ⟨g * h, ?_⟩
        ext c
        change ((rC (g * h : N) c : C) : V) = ((rC g (rC h c) : C) : V)
        simp only [hrC_val, Subgroup.coe_mul, map_mul]
        rfl)
      (by
        rintro _ ⟨g, rfl⟩
        obtain ⟨m, hm⟩ := (isUnipotentPoint_iff_of_faithful ρ hfaith g).mp (hNunip g g.2)
        refine ⟨m, ?_⟩
        have key : ∀ j : ℕ, ∀ c : C,
            ((((rC g).toLinearMap - 1) ^ j) c : C) = ((((r g).toLinearMap - 1) ^ j) (c : V)) := by
          intro j
          induction j with
          | zero => intro c; rfl
          | succ j ih =>
            intro c
            rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih c]
            rfl
        have hpow : ((r g).toLinearMap - 1) ^ m = 0 := hm
        apply LinearMap.ext
        intro c
        apply Subtype.ext
        rw [key m c, hpow]
        rfl)
    have hvV0 : (v : V) ∈ V0 := fun g hg => by
      have := congrArg Subtype.val (hvfix (rC g) ⟨⟨g, hg⟩, rfl⟩)
      exact this
    have h0 : (v : V) = 0 :=
      Submodule.disjoint_def.mp hCcompl.disjoint _ hvV0 v.2
    exact hv0 (Subtype.ext h0)
  have hV0top : V0 = ⊤ := by
    have := hCcompl.sup_eq_top
    rwa [hCbot, sup_bot_eq] at this
  refine le_antisymm (fun g hg => ?_) bot_le
  rw [Subgroup.mem_bot]
  apply hfaith
  rw [map_one]
  ext v
  have hv : v ∈ V0 := by rw [hV0top]; trivial
  exact hv g hg

end Generic

section Natural

variable {n : Type} [Fintype n] [DecidableEq n]
  {B : Type u} [CommRing B] [HopfAlgebra k B]

/-- The natural comodule `k^n` of a Hopf algebra `B` equipped with a bialgebra map
`f : GLHopf k n → B`: `e_j ↦ ∑ i, e_i ⊗ f(x_ij)`. -/
noncomputable def stdComodule (f : GLHopf k n →ₐc[k] B) : Comodule k B (n → k) :=
  let eStd : Module.Basis n k (n → k) := Pi.basisFun k n
  { coact := eStd.constr k fun j => ∑ i, eStd i ⊗ₜ[k] f (glX k n i j)
    coassoc := by
      apply eStd.ext; intro j
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_sum,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomul : Coalgebra.comul (R := k) (f (glX k n i j)) =
          ∑ l, f (glX k n i l) ⊗ₜ[k] f (glX k n l j) := by
        have := congrArg (fun F => F (glX k n i j)) f.toCoalgHom.map_comp_comul
        simp only [LinearMap.comp_apply] at this
        have h2 : Coalgebra.comul (R := k) (glX k n i j) =
            ∑ l, glX k n i l ⊗ₜ[k] glX k n l j := glComul_glX k n i j
        refine (this.symm.trans ?_)
        change TensorProduct.map f.toCoalgHom.toLinearMap f.toCoalgHom.toLinearMap
            (Coalgebra.comul (R := k) (glX k n i j)) = _
        rw [h2, map_sum]
        simp
      rw [hcomul, TensorProduct.tmul_sum]
      simp [eStd]
    counit := by
      apply eStd.ext; intro j
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, map_sum,
        LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
        LinearMap.id_apply]
      have hc : ∀ i, Coalgebra.counit (R := k) (f (glX k n i j)) =
          glCounit k n (glX k n i j) := fun i =>
        LinearMap.congr_fun f.counit_comp (glX k n i j)
      simp only [hc, glCounit_glX]
      simp [eStd] }

omit [IsAlgClosed k] in
lemma stdComodule_toMatrix (f : GLHopf k n →ₐc[k] B) (g : WithConv (B →ₐ[k] k)) (i j : n) :
    LinearMap.toMatrix (Pi.basisFun k n) (Pi.basisFun k n) ((stdComodule f).toAutHom g).toLinearMap
      i j = g.ofConv (f (glX k n i j)) := by
  rw [LinearMap.toMatrix_apply]
  have hval : ((stdComodule f).toAutHom g) (Pi.basisFun k n j) =
      (TensorProduct.rid k (n → k))
        (g.ofConv.toLinearMap.lTensor (n → k) (∑ l, Pi.basisFun k n l ⊗ₜ[k] f (glX k n l j))) := by
    change (TensorProduct.rid k (n → k))
        (g.ofConv.toLinearMap.lTensor (n → k) ((stdComodule f).coact (Pi.basisFun k n j))) = _
    simp [stdComodule]
  change (Pi.basisFun k n).repr (((stdComodule f).toAutHom g) (Pi.basisFun k n j)) i = _
  rw [hval]
  simp [map_sum, TensorProduct.rid_tmul, Pi.single_apply]

lemma stdComodule_faithful (f : GLHopf k n →ₐc[k] B) (hf : Function.Surjective f) :
    Function.Injective (stdComodule f).toAutHom := by
  intro g₁ g₂ hEq
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro b
  obtain ⟨a, rfl⟩ := hf b
  have : g₁.ofConv.comp f.toAlgHom = g₂.ofConv.comp f.toAlgHom := by
    apply glHopf_algHom_ext k n
    intro i j
    have hm := congrArg (fun E => LinearMap.toMatrix (Pi.basisFun k n) (Pi.basisFun k n)
      E.toLinearMap i j) hEq
    simp only [stdComodule_toMatrix] at hm
    exact hm
  exact AlgHom.congr_fun this a

/-- The matrix of a point of `GL_n`: `x_ij ↦ g(x_ij)`. -/
noncomputable def pointMatrix (g : WithConv (GLHopf k n →ₐ[k] k)) : Matrix n n k :=
  Matrix.of fun i j => g.ofConv (glX k n i j)

/-- **Reductivity from a semisimple natural module.**  Let `I` be a reduced Hopf ideal of
`GLHopf k n`, so `G = Spec (GLHopf k n ⧸ I)` is a closed subgroup of `GL_n`.  If every subspace of
`k^n` stable under the points of `G` has a complement stable under the points of `G`
(`k^n` is a semisimple `G(k)`-module), then `G` is reductive, in every characteristic. -/
theorem isReductive_of_semisimple_natural (I : Ideal (GLHopf k n)) [I.IsHopfIdeal k]
    [_root_.IsReduced (GLHopf k n ⧸ I)]
    (hss : ∀ W : Submodule k (n → k),
      (∀ g : WithConv (GLHopf k n →ₐ[k] k), KillsIdeal k (GLHopf k n) I g →
        ∀ w ∈ W, (pointMatrix g).mulVec w ∈ W) →
      ∃ W' : Submodule k (n → k), IsCompl W W' ∧
        ∀ g : WithConv (GLHopf k n →ₐ[k] k), KillsIdeal k (GLHopf k n) I g →
          ∀ w ∈ W', (pointMatrix g).mulVec w ∈ W') :
    IsReductive k (Spec[k] (GLHopf k n ⧸ I)) := by
  classical
  let f : GLHopf k n →ₐc[k] (GLHopf k n ⧸ I) := Bialgebra.Quotient.mkBialgHom (R := k) I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  let ρ := stdComodule f
  -- the matrix of a point of the quotient
  have hmv : ∀ (g : WithConv ((GLHopf k n ⧸ I) →ₐ[k] k)) (w : n → k),
      ρ.toAutHom g w =
        (pointMatrix (WithConv.toConv (g.ofConv.comp (Ideal.Quotient.mkₐ k I)))).mulVec w := by
    intro g w
    have hM : LinearMap.toMatrix' (ρ.toAutHom g).toLinearMap =
        pointMatrix (WithConv.toConv (g.ofConv.comp (Ideal.Quotient.mkₐ k I))) := by
      ext i j
      rw [← LinearMap.toMatrix_eq_toMatrix', stdComodule_toMatrix]
      rfl
    rw [← hM, LinearMap.toMatrix'_mulVec]
    rfl
  have hkill : ∀ g : WithConv ((GLHopf k n ⧸ I) →ₐ[k] k),
      KillsIdeal k (GLHopf k n) I (WithConv.toConv (g.ofConv.comp (Ideal.Quotient.mkₐ k I))) :=
    fun g a ha => by
      change g.ofConv (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hlift : ∀ g : WithConv (GLHopf k n →ₐ[k] k), KillsIdeal k (GLHopf k n) I g →
      ∃ g' : WithConv ((GLHopf k n ⧸ I) →ₐ[k] k),
        WithConv.toConv (g'.ofConv.comp (Ideal.Quotient.mkₐ k I)) = g := fun g hg =>
    ⟨WithConv.toConv (Ideal.Quotient.liftₐ I g.ofConv hg), by
      apply WithConv.ofConv_injective; ext a; rfl⟩
  have hbot : unipotentRadicalPoints k (GLHopf k n ⧸ I) = ⊥ := by
    refine unipotentRadicalPoints_eq_bot_of_semisimple ρ (stdComodule_faithful f hf) ?_
    intro W hW
    obtain ⟨W', hc, hW'⟩ := hss W (fun g hg w hw => by
      obtain ⟨g', rfl⟩ := hlift g hg
      rw [← hmv]; exact hW g' w hw)
    exact ⟨W', hc, fun g w hw => by rw [hmv]; exact hW' _ (hkill g) w hw⟩
  rw [isReductive_iff_unipotentRadicalIdealOf_eq]
  have hB := (unipotentRadicalPoints_eq_bot_iff (k := k) (B := GLHopf k n ⧸ I)).mp hbot
  have hc : ∀ a : GLHopf k n,
      Bialgebra.counitAlgHom k (GLHopf k n ⧸ I) (Ideal.Quotient.mk I a) =
        Bialgebra.counitAlgHom k (GLHopf k n) a := fun a => by
    change Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) = Coalgebra.counit (R := k) a
    rw [Bialgebra.Quotient.counit_mk]
  ext a
  rw [unipotentRadicalIdealOf, Ideal.mem_comap, hB, RingHom.mem_ker, RingHom.mem_ker]
  exact (hc a ▸ Iff.rfl)

end Natural

end GroupScheme

end AlgebraicGeometry
