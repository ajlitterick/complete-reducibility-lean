/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Classical.OrthogonalReductive

/-!
# `SO_{2n+1}` is reductive in characteristic 2

In characteristic 2 the natural module `k^{2n+1}` of `SO_{2n+1}` is **not** semisimple: the polar
radical `R = k e_0` is a stable line (with `q e_0 = 1`) and `V / R` is irreducible.  So
`isReductive_of_semisimple_natural` does not apply, and we argue with a two-layer variant:

* `unipotentRadicalPoints_trivial_mod`: if `U ≠ V` is stable and every stable `W ⊇ U` with
  `W ≠ U` is `V`, then `R_u(G)(k)` acts trivially on `V / U` (Kolchin on `V / U`).
* `unipotentRadicalPoints_eq_bot_of_two_layer`: if `V` is faithful, `R = k e` is stable, every stable
  subspace not contained in `R` is `V`, and an element `g` with `(g - 1) V ≤ R` is trivial, then
  `R_u(G)(k) = 1`.  (Kolchin on `V / R` gives a stable subspace `⊄ R` on which `R_u` acts trivially
  modulo `R`.)
* `soStable_eq_top_B_char2`: a `SO_{2n+1}`-stable subspace not contained in `k e_0` is everything
  (characteristic 2).
* `isReductive_soB_char2`: `SO_{2n+1}` is reductive in characteristic 2, and
  `isReductive_soB_all` for every characteristic.
-/

universe u

open Matrix Polynomial QuadraticMap AlgebraicGeometry GroupScheme ClassicalForms

namespace AlgebraicGeometry.GroupScheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory MonObj

section Generic

variable {k : Type u} [Field k] [IsAlgClosed k]
  {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [_root_.IsReduced B]

/-- **Kolchin on a quotient layer.** Let `ρ` be a comodule `V`, `R ≠ V` a stable subspace such that
every stable `W ⊇ R` with `W ≠ R` is `V`. Then every unipotent-radical point acts trivially on
`V / R`. -/
theorem unipotentRadicalPoints_trivial_mod
    {k : Type u} [Field k] [IsAlgClosed k]
    {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [_root_.IsReduced B]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Comodule k B V) (hfaith : Function.Injective ρ.toAutHom) (R : Submodule k V)
    (hRne : R ≠ ⊤) (hRst : ∀ g, ∀ w ∈ R, ρ.toAutHom g w ∈ R)
    (htop : ∀ W : Submodule k V, (∀ g, ∀ w ∈ W, ρ.toAutHom g w ∈ W) → R ≤ W →
      (∃ v ∈ W, v ∉ R) → W = ⊤) :
    ∀ g ∈ unipotentRadicalPoints k B, ∀ v, ρ.toAutHom g v - v ∈ R := by
  classical
  obtain ⟨hNnorm, hNunip⟩ := unipotentRadicalPoints_normal_and_unipotent (k := k) (B := B)
  set N := unipotentRadicalPoints k B with hN
  let r := ρ.toAutHom
  have hmulr : ∀ g h x, r (g * h) x = r g (r h x) := fun g h x => by rw [map_mul]; rfl
  have hinv : ∀ g x, r g (r g⁻¹ x) = x := fun g x => by
    rw [← hmulr, mul_inv_cancel, map_one]; rfl
  let V1 : Submodule k V :=
    { carrier := {v | ∀ g ∈ N, r g v - v ∈ R}
      add_mem' := fun {a b} ha hb g hg => by
        have := R.add_mem (ha g hg) (hb g hg)
        rwa [map_add, show r g a + r g b - (a + b) = (r g a - a) + (r g b - b) by abel]
      zero_mem' := fun g _ => by simp
      smul_mem' := fun c v hv g hg => by
        have := R.smul_mem c (hv g hg)
        rwa [map_smul, ← smul_sub] }
  have hV1st : ∀ h, ∀ w ∈ V1, r h w ∈ V1 := by
    intro h v hv g hg
    have hconj : h⁻¹ * g * h⁻¹⁻¹ ∈ N := hNnorm.conj_mem g hg h⁻¹
    have h1 := hv _ hconj
    rw [inv_inv] at h1
    have h2 := hRst h _ h1
    have e1 : r h (r (h⁻¹ * g * h) v) = r g (r h v) := by
      rw [← hmulr, show h * (h⁻¹ * g * h) = g * h by group, hmulr]
    rwa [map_sub, e1] at h2
  have hRV1 : R ≤ V1 := fun v hv g _ => R.sub_mem (hRst g v hv) hv
  have hV1top : V1 = ⊤ := by
    by_cases hex : ∃ v ∈ V1, v ∉ R
    · exact htop V1 hV1st hRV1 hex
    · push Not at hex
      have hRtop := hRne
      · exfalso
        have hlt : R < ⊤ := lt_top_iff_ne_top.2 hRtop
        have : Nontrivial (V ⧸ R) := Submodule.Quotient.nontrivial_iff.mpr hRtop
        have hmap : ∀ g, R.map (r g).toLinearMap = R := by
          intro g
          apply le_antisymm
          · rintro _ ⟨w, hw, rfl⟩
            exact hRst g w hw
          · intro w hw
            exact ⟨r g⁻¹ w, hRst g⁻¹ w hw, hinv g w⟩
        let rQ : WithConv (B →ₐ[k] k) → ((V ⧸ R) ≃ₗ[k] (V ⧸ R)) := fun g =>
          Submodule.Quotient.equiv R R (r g) (hmap g)
        have hrQ : ∀ g (x : V), rQ g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (r g x) :=
          fun g x => rfl
        obtain ⟨v, hv0, hvfix⟩ := kolchin_exists_common_fixed_vec (Set.range fun g : N => rQ g)
          (by
            rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
            refine ⟨g * h, ?_⟩
            ext c
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R c
            change rQ ((g * h : N) : WithConv (B →ₐ[k] k)) (Submodule.Quotient.mk x) =
              rQ g (rQ h (Submodule.Quotient.mk x))
            rw [hrQ, hrQ, hrQ, Subgroup.coe_mul, hmulr])
          (by
            rintro _ ⟨g, rfl⟩
            obtain ⟨m, hm⟩ := (isUnipotentPoint_iff_of_faithful ρ hfaith g).mp (hNunip g g.2)
            refine ⟨m, ?_⟩
            have key : ∀ j : ℕ, ∀ x : V,
                (((rQ g).toLinearMap - 1) ^ j) (Submodule.Quotient.mk x) =
                  Submodule.Quotient.mk ((((r g).toLinearMap - 1) ^ j) x) := by
              intro j
              induction j with
              | zero => intro x; rfl
              | succ j ih =>
                intro x
                rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
                rfl
            have hpow : ((r g).toLinearMap - 1) ^ m = 0 := hm
            apply LinearMap.ext
            intro c
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R c
            rw [key m x, hpow]
            rfl)
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R v
        have hxR : x ∉ R := fun hx => hv0 ((Submodule.Quotient.mk_eq_zero R).2 hx)
        apply hxR
        apply hex x
        intro g hg
        have h1 := hvfix (rQ g) ⟨⟨g, hg⟩, rfl⟩
        rw [hrQ] at h1
        exact (Submodule.Quotient.eq R).1 h1
  intro g hg v
  exact (show v ∈ V1 from by rw [hV1top]; trivial) g hg

/-- **Two-layer criterion for `R_u(G) = 1`.**  Let `ρ` be a faithful comodule `V` with a stable line
`k e`.  If every stable subspace not contained in `k e` is `V`, and every `g` with `(g - 1) V ≤ k e`
acts trivially, then `R_u(G)(k) = 1`, in every characteristic. -/
theorem unipotentRadicalPoints_eq_bot_of_two_layer
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Comodule k B V) (hfaith : Function.Injective ρ.toAutHom) (e : V)
    (hstab : ∀ g, ρ.toAutHom g e ∈ Submodule.span k {e})
    (htop : ∀ W : Submodule k V, (∀ g, ∀ w ∈ W, ρ.toAutHom g w ∈ W) →
      (∃ v ∈ W, v ∉ Submodule.span k {e}) → W = ⊤)
    (hq : ∀ g, (∀ v, ρ.toAutHom g v - v ∈ Submodule.span k {e}) → ∀ v, ρ.toAutHom g v = v) :
    unipotentRadicalPoints k B = ⊥ := by
  refine le_antisymm (fun g hg => ?_) bot_le
  rw [Subgroup.mem_bot]
  apply hfaith
  rw [map_one]
  refine LinearEquiv.ext fun v => hq g ?_ v
  by_cases hR : Submodule.span k {e} = ⊤
  · exact fun w => hR ▸ Submodule.mem_top
  refine unipotentRadicalPoints_trivial_mod ρ hfaith _ hR (fun g w hw => ?_) (fun W hW _ => htop W hW) g hg
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_smul]
  exact Submodule.smul_mem _ c (hstab g)

end Generic

end AlgebraicGeometry.GroupScheme

namespace AlgebraicGeometry.GroupScheme.Orth

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory MonObj

section Pres

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}

/-- The points of `SO_{2n+1}` (in `GL`) preserve `q_B`, in every characteristic. -/
lemma pointMatrix_qB (g : WithConv (GLHopf k (Option (Fin n ⊕ Fin n)) →ₐ[k] k))
    (hg : KillsIdeal k (GLHopf k (Option (Fin n ⊕ Fin n))) (soB.{u} k n) g)
    (v : Option (Fin n ⊕ Fin n) → k) :
    qB (Fin n) k ((pointMatrix g).mulVec v) = qB (Fin n) k v := by
  let ε : Option (Fin n ⊕ Fin n) → GLHopf k (Option (Fin n ⊕ Fin n)) := fun a =>
    ∑ j, glX k _ a j * algebraMap k _ (v j)
  let F : GLHopf k (Option (Fin n ⊕ Fin n)) :=
    ε none ^ 2 + ∑ i, ε (some (Sum.inl i)) * ε (some (Sum.inr i)) - algebraMap k _ (qB (Fin n) k v)
  have hev : ∀ p : WithConv (GLHopf k (Option (Fin n ⊕ Fin n)) →ₐ[k] k),
      p.ofConv F = qB (Fin n) k ((pointMatrix p).mulVec v) - qB (Fin n) k v := by
    intro p
    simp only [F, ε, map_sub, map_add, map_pow, map_mul, map_sum, AlgHom.commutes, qB_apply,
      Matrix.mulVec, dotProduct, pointMatrix, Matrix.of_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
  have hFo : F ∈ oIdeal k (Option (Fin n ⊕ Fin n)) (qB (Fin n) k) := by
    refine (mem_vanishingIdeal_iff k _ _ F).2 fun p hp => ?_
    obtain ⟨g0, hg0, rfl⟩ := hp
    rw [hev, sub_eq_zero]
    have hM : pointMatrix ((GLHopf.pointsEquiv k k _).symm g0) = (g0 : Matrix _ _ k) := by
      ext i j
      have := congrArg (fun g : Matrix.GeneralLinearGroup (Option (Fin n ⊕ Fin n)) k =>
        (g : Matrix _ _ k) i j) (MulEquiv.apply_symm_apply (GLHopf.pointsEquiv k k _) g0)
      exact this
    have : (GLHopf.pointsEquiv k k _).symm.toMonoidHom g0 =
        (GLHopf.pointsEquiv k k _).symm g0 := rfl
    rw [this, hM]
    exact (mem_oGroup_iff _ _).1 hg0 v
  have hFs : F ∈ soB.{u} k n := by
    have := matrixGroupIdeal_le_matrixIdentityIdeal k _ (oGroup k _ (qB (Fin n) k)) hFo
    exact this
  have h0 := hg F hFs
  rw [hev, sub_eq_zero] at h0
  exact h0

end Pres

section Char2

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}

omit [IsAlgClosed k] in
/-- A `q_B`-isometry of `k^{2n+1}` (characteristic 2) preserves the polar radical `k e_0`. -/
lemma isometry_stab_e0 (h2 : (2 : k) = 0)
    (φ : (Option (Fin n ⊕ Fin n) → k) ≃ₗ[k] (Option (Fin n ⊕ Fin n) → k))
    (hφ : ∀ v, qB (Fin n) k (φ v) = qB (Fin n) k v) :
    φ (Pi.single none 1) ∈ Submodule.span k {(Pi.single none 1 : Option (Fin n ⊕ Fin n) → k)} := by
  set x := φ (Pi.single none 1) with hx
  have hpol : ∀ w, polar (qB (Fin n) k) x w = 0 := by
    intro w
    obtain ⟨y, rfl⟩ := φ.surjective w
    have h1 : polar (qB (Fin n) k) x (φ y) =
        polar (qB (Fin n) k) (Pi.single none 1 : Option (Fin n ⊕ Fin n) → k) y := by
      simp only [polar, hx, ← map_add, hφ]
    rw [h1, polar_qB]
    simp [h2]
  have hsome : ∀ a, x (some a) = 0 := by
    intro a
    have := hpol (Pi.single (some a.swap) 1)
    rw [polar_qB] at this
    rcases a with i | i <;>
      simpa [h2, Pi.single_apply, Finset.sum_add_distrib] using this
  refine Submodule.mem_span_singleton.2 ⟨x none, ?_⟩
  funext a
  rcases a with _ | a
  · simp
  · simp [hsome a]

omit [IsAlgClosed k] in
/-- A `q_B`-isometry (characteristic 2) which is trivial modulo `k e_0` is the identity. -/
lemma isometry_eq_one (h2 : (2 : k) = 0)
    (φ : (Option (Fin n ⊕ Fin n) → k) ≃ₗ[k] (Option (Fin n ⊕ Fin n) → k))
    (hφ : ∀ v, qB (Fin n) k (φ v) = qB (Fin n) k v)
    (h : ∀ v, φ v - v ∈ Submodule.span k {(Pi.single none 1 : Option (Fin n ⊕ Fin n) → k)}) :
    ∀ v, φ v = v := by
  intro v
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h v)
  have hv : φ v = v + c • (Pi.single none 1 : Option (Fin n ⊕ Fin n) → k) := by
    rw [hc]; abel
  have h1 := hφ v
  rw [hv, qB_apply, qB_apply] at h1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] at h1
  simp at h1
  have hc0 : c ^ 2 = 0 := by
    have : (v none + c) ^ 2 = v none ^ 2 + c ^ 2 := by
      linear_combination (v none * c) * h2
    linear_combination h1 - this
  have hc0' : c = 0 := pow_eq_zero_iff (two_ne_zero' ℕ) |>.1 hc0
  rw [hv, hc0']; simp

end Char2

section Stable

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}

/-- **Stable subspaces of `k^{2n+1}` under `SO_{2n+1}`, characteristic 2 (in fact any).**  A stable subspace not
contained in the polar radical `k e_0` is everything. -/
theorem soStable_eq_top_B_char2
    {W : Submodule k (Option (Fin n ⊕ Fin n) → k)} (hW : SOStable (qB (Fin n) k) W)
    (hex : ∃ v ∈ W, v ∉ Submodule.span k
      {(Pi.single none 1 : Option (Fin n ⊕ Fin n) → k)}) : W = ⊤ := by
  classical
  obtain ⟨v, hvW, hv⟩ := hex
  obtain ⟨a, ha⟩ : ∃ a, v (some a) ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    refine Submodule.mem_span_singleton.2 ⟨v none, ?_⟩
    funext x
    rcases x with _ | x
    · simp
    · simp [h x]
  have hsep := sep_of_weights hW (orthWeightsB n) (soIdeal_qB_le_wtTorusIdeal k n)
    (orthWeightsB_injective n)
  have hea : (Pi.single (some a) 1 : Option (Fin n ⊕ Fin n) → k) ∈ W :=
    single_one_mem ha (single_mem_of_sep hsep hvW (some a))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  have hs0 : s ≠ 0 := fun e => hs (by simp [e])
  have hs1 : s ≠ 1 := fun e => hs (by simp [e])
  have hcurve : ∀ t : k, (Pi.single (some a) 1 + Pi.single none t +
      Pi.single (some a.swap) (-(t ^ 2)) : Option (Fin n ⊕ Fin n) → k) ∈ W := by
    intro t
    have := hW.curve (isCurveIn_oGroup_rootBs a.swap) t hea
    rw [mulVec_rootBs_curve] at this
    simpa using this
  have hcs : (s ^ 2 - s) • (Pi.single (some a.swap) 1 : Option (Fin n ⊕ Fin n) → k) ∈ W := by
    have h1 := W.sub_mem (hcurve 1) hea
    have h3 := W.sub_mem (hcurve s) hea
    have := W.sub_mem (W.smul_mem s h1) h3
    convert this using 1
    funext x
    rcases x with _ | x
    · simp
    · simp [Pi.single_apply]
      split_ifs <;> ring
  have hec : (Pi.single (some a.swap) 1 : Option (Fin n ⊕ Fin n) → k) ∈ W := by
    have := W.smul_mem (s ^ 2 - s)⁻¹ hcs
    rwa [smul_smul, inv_mul_cancel₀ (by
      intro e
      exact mul_ne_zero hs0 (sub_ne_zero.2 hs1) (by linear_combination e)), one_smul] at this
  have he0 : (Pi.single none 1 : Option (Fin n ⊕ Fin n) → k) ∈ W := by
    have h1 := W.sub_mem (hcurve 1) hea
    have := W.add_mem h1 hec
    convert this using 1
    funext x
    rcases x with _ | x
    · simp
    · simp [Pi.single_apply]
      split_ifs <;> ring
  have hall : ∀ b : Option (Fin n ⊕ Fin n), (Pi.single b 1 : Option (Fin n ⊕ Fin n) → k) ∈ W := by
    intro b
    rcases b with _ | b
    · exact he0
    by_cases hba : b = a
    · rw [hba]; exact hea
    by_cases hba' : b = a.swap
    · rw [hba']; exact hec
    have := hW.curve (isCurveIn_oGroup_rootBl hba) 1 hea
    rw [mulVec_rootBl_curve] at this
    have hne : b.swap ≠ a := fun e => hba' (by rw [← e, Sum.swap_swap])
    have h4 := W.sub_mem this hea
    convert h4 using 1
    funext x
    rcases x with _ | x
    · simp
    · simp [Pi.single_apply, hne]
  refine eq_top_of_sep_reach hsep (fun _ b _ => hall b) ?_
  intro hbot
  have := he0
  rw [hbot, Submodule.mem_bot] at this
  simpa using congrFun this none

end Stable

section Main

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **`SO_{2n+1}` is reductive in characteristic 2.**  The natural module is not semisimple, but
`R_u(SO_{2n+1}) = 1`: see `unipotentRadicalPoints_eq_bot_of_two_layer`. -/
theorem isReductive_soB_char2 (n : ℕ) (h2 : (2 : k) = 0) :
    IsReductive k (Spec[k] (GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ soB.{u} k n)) := by
  classical
  let I : Ideal (GLHopf k (Option (Fin n ⊕ Fin n))) := soB.{u} k n
  let f : GLHopf k (Option (Fin n ⊕ Fin n)) →ₐc[k] (GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ I) :=
    Bialgebra.Quotient.mkBialgHom (R := k) I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  let ρ := stdComodule f
  have hmv : ∀ (g : WithConv ((GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ I) →ₐ[k] k))
      (w : Option (Fin n ⊕ Fin n) → k),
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
  have hkill : ∀ g : WithConv ((GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ I) →ₐ[k] k),
      KillsIdeal k (GLHopf k (Option (Fin n ⊕ Fin n))) I
        (WithConv.toConv (g.ofConv.comp (Ideal.Quotient.mkₐ k I))) :=
    fun g a ha => by
      change g.ofConv (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hlift : ∀ g : WithConv (GLHopf k (Option (Fin n ⊕ Fin n)) →ₐ[k] k),
      KillsIdeal k (GLHopf k (Option (Fin n ⊕ Fin n))) I g →
      ∃ g' : WithConv ((GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ I) →ₐ[k] k),
        WithConv.toConv (g'.ofConv.comp (Ideal.Quotient.mkₐ k I)) = g := fun g hg =>
    ⟨WithConv.toConv (Ideal.Quotient.liftₐ I g.ofConv hg), by
      apply WithConv.ofConv_injective; ext a; rfl⟩
  have hpres : ∀ g v, qB (Fin n) k (ρ.toAutHom g v) = qB (Fin n) k v := fun g v => by
    rw [hmv]; exact pointMatrix_qB _ (hkill g) v
  have hbot : unipotentRadicalPoints k (GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ I) = ⊥ := by
    refine unipotentRadicalPoints_eq_bot_of_two_layer ρ (stdComodule_faithful f hf)
      (Pi.single none 1) (fun g => isometry_stab_e0 h2 (ρ.toAutHom g) (hpres g)) ?_
      (fun g hg => isometry_eq_one h2 (ρ.toAutHom g) (hpres g) hg)
    intro W hW hex
    refine soStable_eq_top_B_char2 (fun g hg w hw => ?_) hex
    obtain ⟨g', rfl⟩ := hlift g hg
    rw [← hmv]; exact hW g' w hw
  rw [isReductive_iff_unipotentRadicalIdealOf_eq]
  have hB := (unipotentRadicalPoints_eq_bot_iff (k := k)
    (B := GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ I)).mp hbot
  have hc : ∀ a : GLHopf k (Option (Fin n ⊕ Fin n)),
      Bialgebra.counitAlgHom k (GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ I) (Ideal.Quotient.mk I a) =
        Bialgebra.counitAlgHom k (GLHopf k (Option (Fin n ⊕ Fin n))) a := fun a => by
    change Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) = Coalgebra.counit (R := k) a
    rw [Bialgebra.Quotient.counit_mk]
  ext a
  rw [unipotentRadicalIdealOf, Ideal.mem_comap, hB, RingHom.mem_ker, RingHom.mem_ker]
  exact (hc a ▸ Iff.rfl)

/-- **`SO_{2n+1}` is reductive in every characteristic.** -/
theorem isReductive_soB_all (n : ℕ) :
    IsReductive k (Spec[k] (GLHopf k (Option (Fin n ⊕ Fin n)) ⧸ soB.{u} k n)) := by
  by_cases h2 : (2 : k) = 0
  · exact isReductive_soB_char2 n h2
  · exact isReductive_soB' n h2

end Main

end AlgebraicGeometry.GroupScheme.Orth
