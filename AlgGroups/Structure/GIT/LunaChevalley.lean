/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.GIT.KostantRosenlicht

/-!
# Luna's proof of Chevalley's theorem

* `luna_unipotent_le_all_borels`: a connected unipotent subgroup contained in every Borel subgroup containing a maximal torus `T` lies in every Borel
  subgroup.
* `luna_unipotent_eq_trivial_of_isReductive`: for `G` reductive such a subgroup is trivial.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Luna's Proof of Chevalley's Theorem -/

section LunaChevalley

omit [IsAlgClosed k] in
/-- A `k`-point lies in `Spec (A ⧸ I)` iff it kills `I`. -/
private lemma affinePointsEquiv_mem_ofHopfIdeal_iff {A : Type u} [CommRing A] [HopfAlgebra k A]
    (I : Ideal A) [I.IsHopfIdeal k] (g : WithConv (A →ₐ[k] k)) :
    affinePointsEquiv g ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) ↔
      KillsIdeal k A I g := by
  rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
  refine forall₂_congr fun a _ => ?_
  change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv g)).ofConv) a = 0 ↔ _
  rw [MulEquiv.symm_apply_apply]

omit [IsAlgClosed k] in
private lemma killsIdeal_mul' {A : Type u} [CommRing A] [HopfAlgebra k A]
    (I : Ideal A) [I.IsHopfIdeal k] {g h : WithConv (A →ₐ[k] k)}
    (hg : KillsIdeal k A I g) (hh : KillsIdeal k A I h) : KillsIdeal k A I (g * h) := by
  have h1 := ((ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k)).mul_mem
    ((affinePointsEquiv_mem_ofHopfIdeal_iff I g).mpr hg)
    ((affinePointsEquiv_mem_ofHopfIdeal_iff I h).mpr hh)
  rw [← map_mul] at h1
  exact (affinePointsEquiv_mem_ofHopfIdeal_iff I _).mp h1

omit [IsAlgClosed k] in
private lemma killsIdeal_inv' {A : Type u} [CommRing A] [HopfAlgebra k A]
    (I : Ideal A) [I.IsHopfIdeal k] {g : WithConv (A →ₐ[k] k)}
    (hg : KillsIdeal k A I g) : KillsIdeal k A I g⁻¹ := by
  have h1 := ((ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k)).inv_mem
    ((affinePointsEquiv_mem_ofHopfIdeal_iff I g).mpr hg)
  rw [← map_inv] at h1
  exact (affinePointsEquiv_mem_ofHopfIdeal_iff I _).mp h1

omit [IsAlgClosed k] in
/-- Any rational representation `σ : Comodule k (DiagHopf k M) (Fin m → k)` of a diagonalisable
group `Spec k[M]` decomposes into weight spaces and therefore admits a simultaneous weight basis
`b : Module.Basis (Fin m) k (Fin m → k)` with explicit weights `wt : Fin m → M`. -/
private lemma diagComodule_weight_eigenbasis {M : Type u} [AddCommGroup M]
    {m : ℕ} (σ : Comodule k (DiagHopf k M) (Fin m → k)) :
    ∃ (b : Module.Basis (Fin m) k (Fin m → k)) (wt : Fin m → M),
      ∀ (t : WithConv (DiagHopf k M →ₐ[k] k)) (i : Fin m),
        σ.toAutHom t (b i) = t.ofConv (AddMonoidAlgebra.single (wt i) (1 : k)) • b i := by
  classical
  let eStd := Pi.basisFun k (Fin m)
  let cMat : Fin m → Fin m → DiagHopf k M := fun i j => σ.matrixCoeff eStd i j
  let S_wt : Finset M := Finset.univ.biUnion fun i : Fin m =>
    Finset.univ.biUnion fun j : Fin m => (cMat i j).coeff.support
  have hsum_single : ∀ x : DiagHopf k M,
      ∑ w ∈ x.coeff.support, AddMonoidAlgebra.single w (x.coeff w) = x := fun x => by
    apply AddMonoidAlgebra.coeff_injective
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [AddMonoidAlgebra.coeff_single]
    exact Finsupp.sum_single x.coeff
  -- Define weight projection `P_μ : (Fin m → k) →ₗ[k] (Fin m → k)` for each `μ : M`.
  let P : M → (Fin m → k) →ₗ[k] (Fin m → k) := fun w =>
    { toFun := fun v i => ∑ j : Fin m, (cMat i j).coeff w * v j
      map_add' := fun u v => funext fun i => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => funext fun i => by
        simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
  have hP_sum : ∀ v : Fin m → k, ∑ w ∈ S_wt, P w v = v := fun v => funext fun i => by
    rw [Finset.sum_apply]
    change ∑ w ∈ S_wt, ∑ j : Fin m, (cMat i j).coeff w * v j = v i
    rw [Finset.sum_comm]
    have hcoeff_sum : ∀ j : Fin m, ∑ w ∈ S_wt, (cMat i j).coeff w = if i = j then 1 else 0 := fun j => by
      have hc := σ.counit_matrixCoeff eStd i j
      have hc2 : Coalgebra.counit (R := k) (cMat i j) = ∑ w ∈ (cMat i j).coeff.support, (cMat i j).coeff w := by
        conv_lhs => rw [← hsum_single (cMat i j)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        exact AddMonoidAlgebra.counit_single w _
      rw [← hc, hc2]
      symm
      refine Finset.sum_subset (fun w hw => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hw⟩⟩) fun w _ hwn => ?_
      exact Finsupp.notMem_support_iff.mp hwn
    calc ∑ j : Fin m, ∑ w ∈ S_wt, (cMat i j).coeff w * v j
        = ∑ j : Fin m, (∑ w ∈ S_wt, (cMat i j).coeff w) * v j :=
            Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j : Fin m, (if i = j then (1 : k) else 0) * v j :=
            Finset.sum_congr rfl fun j _ => by rw [hcoeff_sum j]
      _ = v i := by simp
  have hP_comp : ∀ (w₁ w₂ : M) (v : Fin m → k), P w₁ (P w₂ v) = if w₁ = w₂ then P w₁ v else 0 := by
    intro w₁ w₂ v
    -- Compute the `(w₁, w₂)` coefficient of `comul (cMat i l) = ∑ j, cMat i j ⊗ cMat j l`.
    have hcoeff_mul : ∀ i l : Fin m,
        ∑ j : Fin m, (cMat i j).coeff w₁ * (cMat j l).coeff w₂ =
          if w₁ = w₂ then (cMat i l).coeff w₁ else 0 := fun i l => by
      let ev₁ : DiagHopf k M →ₗ[k] k :=
        { toFun := fun x => x.coeff w₁
          map_add' := fun x y => by simp
          map_smul' := fun r x => by simp }
      let ev₂ : DiagHopf k M →ₗ[k] k :=
        { toFun := fun x => x.coeff w₂
          map_add' := fun x y => by simp
          map_smul' := fun r x => by simp }
      let evPair : (DiagHopf k M ⊗[k] DiagHopf k M) →ₗ[k] k :=
        (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map ev₁ ev₂)
      have hL : evPair (Coalgebra.comul (R := k) (cMat i l)) =
          if w₁ = w₂ then (cMat i l).coeff w₁ else 0 := by
        conv_lhs => rw [← hsum_single (cMat i l)]
        rw [map_sum, map_sum]
        have hterm : ∀ w : M, evPair (Coalgebra.comul (R := k) (AddMonoidAlgebra.single w ((cMat i l).coeff w))) =
            if w = w₁ ∧ w = w₂ then (cMat i l).coeff w else 0 := fun w => by
          have hsr : AddMonoidAlgebra.single w ((cMat i l).coeff w) =
              (cMat i l).coeff w • AddMonoidAlgebra.single w (1 : k) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hsr, map_smul, map_smul, AddMonoidAlgebra.comul_single, Bialgebra.comul_one,
            Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
          change (cMat i l).coeff w * ((AddMonoidAlgebra.single w (1 : k)).coeff w₁ *
            (AddMonoidAlgebra.single w (1 : k)).coeff w₂) = _
          simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          by_cases h1 : w = w₁ <;> by_cases h2 : w = w₂
          · subst h1 h2; simp
          · subst h1; simp [h2, Ne.symm h2]
          · subst h2; simp [h1, Ne.symm h1]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
        have hsum := Finset.sum_congr rfl fun w (_ : w ∈ (cMat i l).coeff.support) => hterm w
        rw [hsum]
        by_cases h12 : w₁ = w₂
        · subst h12
          simp only [and_self, ↓reduceIte]
          by_cases hmem : w₁ ∈ (cMat i l).coeff.support
          · rw [Finset.sum_eq_single w₁ (fun w _ hne => ite_eq_right hne) (fun h => absurd hmem h), ite_eq_left rfl]
          · rw [Finset.sum_eq_zero (fun w hw => ite_eq_right fun h : w = w₁ => hmem (h ▸ hw)),
              Finsupp.notMem_support_iff.mp hmem]
        · rw [ite_eq_right h12]
          exact Finset.sum_eq_zero fun w _ => ite_eq_right fun ⟨h1, h2⟩ => h12 (h1.symm.trans h2)
      have hR : evPair (∑ j : Fin m, cMat i j ⊗ₜ[k] cMat j l) =
          ∑ j : Fin m, (cMat i j).coeff w₁ * (cMat j l).coeff w₂ := by
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        change (cMat i j).coeff w₁ * (cMat j l).coeff w₂ = _; rfl
      rw [← hR, ← σ.comul_matrixCoeff eStd i l, hL]
    ext i
    change ∑ j : Fin m, (cMat i j).coeff w₁ * (∑ l : Fin m, (cMat j l).coeff w₂ * v l) = _
    calc ∑ j : Fin m, (cMat i j).coeff w₁ * (∑ l : Fin m, (cMat j l).coeff w₂ * v l)
        = ∑ j : Fin m, ∑ l : Fin m, ((cMat i j).coeff w₁ * (cMat j l).coeff w₂) * v l := by
            refine Finset.sum_congr rfl fun j _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l : Fin m, (∑ j : Fin m, (cMat i j).coeff w₁ * (cMat j l).coeff w₂) * v l := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ l : Fin m, (if w₁ = w₂ then (cMat i l).coeff w₁ else 0) * v l :=
            Finset.sum_congr rfl fun l _ => by rw [hcoeff_mul i l]
      _ = (if w₁ = w₂ then P w₁ v else 0) i := by
            split_ifs with h12
            · rfl
            · simp
  have hact_P : ∀ (t : WithConv (DiagHopf k M →ₐ[k] k)) (w : M) (v : Fin m → k),
      σ.toAutHom t (P w v) = t.ofConv (AddMonoidAlgebra.single w (1 : k)) • P w v := by
    intro t w v
    ext i
    rw [← eval_orbitCoord σ (P w v) t i, orbitCoord, map_sum]
    have hcoord : ∀ j : Fin m, t.ofConv (cMat i j) =
        ∑ w' ∈ S_wt, (cMat i j).coeff w' * t.ofConv (AddMonoidAlgebra.single w' (1 : k)) := fun j => by
      conv_lhs => rw [← hsum_single (cMat i j)]
      rw [map_sum]
      have hterm : ∀ w' : M, t.ofConv (AddMonoidAlgebra.single w' ((cMat i j).coeff w')) =
          (cMat i j).coeff w' * t.ofConv (AddMonoidAlgebra.single w' (1 : k)) := fun w' => by
        have hsr : AddMonoidAlgebra.single w' ((cMat i j).coeff w') =
            (cMat i j).coeff w' • AddMonoidAlgebra.single w' (1 : k) := by
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsr, map_smul, smul_eq_mul]
      rw [Finset.sum_congr rfl fun w' _ => hterm w']
      refine Finset.sum_subset (fun w' hw' => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hw'⟩⟩) fun w' _ hwn => ?_
      rw [Finsupp.notMem_support_iff.mp hwn, zero_mul]
    calc ∑ j : Fin m, t.ofConv (cMat i j * algebraMap k (DiagHopf k M) (P w v j))
        = ∑ j : Fin m, P w v j * t.ofConv (cMat i j) := by
            refine Finset.sum_congr rfl fun j _ => by
              rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
      _ = ∑ j : Fin m, ∑ w' ∈ S_wt, t.ofConv (AddMonoidAlgebra.single w' (1 : k)) *
            ((cMat i j).coeff w' * P w v j) := by
            refine Finset.sum_congr rfl fun j _ => by
              rw [hcoord j, Finset.mul_sum]; refine Finset.sum_congr rfl fun w' _ => by ring
      _ = ∑ w' ∈ S_wt, t.ofConv (AddMonoidAlgebra.single w' (1 : k)) * P w' (P w v) i := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w' _ => by
              rw [← Finset.mul_sum]; rfl
      _ = t.ofConv (AddMonoidAlgebra.single w (1 : k)) * P w v i := by
            by_cases hw : w ∈ S_wt
            · rw [Finset.sum_eq_single w]
              · rw [hP_comp w w v, ite_eq_left rfl]
              · intro w' _ hne; rw [hP_comp w' w v, ite_eq_right hne, Pi.zero_apply, mul_zero]
              · intro h; exact absurd hw h
            · have hPw0 : P w v = 0 := by
                funext l
                change ∑ j : Fin m, (cMat l j).coeff w * v j = 0
                refine Finset.sum_eq_zero fun j _ => ?_
                have hnot : w ∉ (cMat l j).coeff.support := fun hm =>
                  hw (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l,
                    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hm⟩⟩)
                rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
              rw [hPw0, Pi.zero_apply, mul_zero]
              exact Finset.sum_eq_zero fun w' _ => by rw [map_zero, Pi.zero_apply, mul_zero]
  -- Assemble the direct sum basis from bases of `LinearMap.range (P w)` for `w ∈ S_wt`.
  let Vw : S_wt → Submodule k (Fin m → k) := fun w => LinearMap.range (P w.1)
  have hiSup_eq : (⨆ w : S_wt, Vw w) = ⊤ := by
    rw [eq_top_iff]; intro v _
    rw [← hP_sum v]
    refine Submodule.sum_mem _ fun w hw => Submodule.mem_iSup_of_mem ⟨w, hw⟩ ⟨v, rfl⟩
  have hindep : iSupIndep Vw := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s f hf hsum w hw
    have happly := congrArg (P w.1) hsum
    rw [map_sum, map_zero] at happly
    rw [Finset.sum_eq_single w] at happly
    · obtain ⟨u, hu⟩ := hf w hw
      rw [← hu, hP_comp w.1 w.1 u, ite_eq_left rfl, hu] at happly
      exact happly
    · intro w' hw' hne
      obtain ⟨u, hu⟩ := hf w' hw'
      rw [← hu, hP_comp w.1 w'.1 u, ite_eq_right (fun h => hne (Subtype.ext h.symm))]
    · intro hwn; exact absurd hw hwn
  let bSub : ∀ w : S_wt, Module.Basis (Fin (Module.finrank k (Vw w))) k (Vw w) :=
    fun w => Module.finBasis k (Vw w)
  have hint : DirectSum.IsInternal Vw := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨hindep, hiSup_eq⟩
  let bColl := hint.collectedBasis bSub
  have hcard : Fintype.card (Σ w : S_wt, Fin (Module.finrank k (Vw w))) = m := by
    have h1 := Module.finrank_eq_card_basis bColl
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let eIdx : (Σ w : S_wt, Fin (Module.finrank k (Vw w))) ≃ Fin m := Fintype.equivFinOfCardEq hcard
  refine ⟨bColl.reindex eIdx, fun i => (eIdx.symm i).1.1, fun t i => ?_⟩
  rw [Module.Basis.reindex_apply]
  have hmem : bColl (eIdx.symm i) ∈ Vw (eIdx.symm i).1 := by
    rw [DirectSum.IsInternal.collectedBasis_coe]; exact (bSub _ _).2
  obtain ⟨u, hu⟩ := hmem
  rw [← hu]
  exact hact_P t (eIdx.symm i).1.1 u

/-- Base-`B` separation of finitely many integer vectors: given `wt : Fin d → DiagM r`, there
exists a cocharacter vector `ℓ : Fin r → ℤ` such that the pairings `∑ s, (wt i).down s * ℓ s`
distinguish distinct weights `wt i ≠ wt j`. -/
private lemma exists_separating_cochar_vec {r d : ℕ} (wt : Fin d → DiagM.{u} r) :
    ∃ ℓ : Fin r → ℤ,
      ∀ i j : Fin d, (∑ s : Fin r, (wt i).down s * ℓ s = ∑ s : Fin r, (wt j).down s * ℓ s) ↔
        wt i = wt j := by
  classical
  let M : ℕ := Finset.univ.sup fun i : Fin d => Finset.univ.sup fun s : Fin r => ((wt i).down s).natAbs
  let B : ℤ := 2 * (M : ℤ) + 1
  have hB_pos : 0 < B := by omega
  let ℓ : Fin r → ℤ := fun s => B ^ s.1
  refine ⟨ℓ, fun i j => ⟨fun heq => ?_, fun h => by rw [h]⟩⟩
  have hdiff : ∑ s : Fin r, ((wt i).down s - (wt j).down s) * B ^ s.1 = 0 := by
    have hsub := sub_eq_zero.mpr heq
    rw [← Finset.sum_sub_distrib] at hsub
    simpa only [sub_mul] using hsub
  have hbd : ∀ s : Fin r, |((wt i).down s - (wt j).down s)| < B := fun s => by
    have hi : ((wt i).down s).natAbs ≤ M :=
      (Finset.le_sup (f := fun s => ((wt i).down s).natAbs) (Finset.mem_univ s)).trans
        (Finset.le_sup (f := fun i => Finset.univ.sup fun s => ((wt i).down s).natAbs) (Finset.mem_univ i))
    have hj : ((wt j).down s).natAbs ≤ M :=
      (Finset.le_sup (f := fun s => ((wt j).down s).natAbs) (Finset.mem_univ s)).trans
        (Finset.le_sup (f := fun i => Finset.univ.sup fun s => ((wt i).down s).natAbs) (Finset.mem_univ j))
    have hi' : |(wt i).down s| ≤ M := by
      have : |(wt i).down s| = (((wt i).down s).natAbs : ℤ) := Int.abs_eq_natAbs _
      omega
    have hj' : |(wt j).down s| ≤ M := by
      have : |(wt j).down s| = (((wt j).down s).natAbs : ℤ) := Int.abs_eq_natAbs _
      omega
    have htri := abs_sub ((wt i).down s) ((wt j).down s)
    omega
  -- Prove by induction on `n ≤ r` that `(wt i).down s = (wt j).down s` for all `s.1 < n`.
  have hzero_all : ∀ n : ℕ, ∀ s : Fin r, s.1 < n → (wt i).down s = (wt j).down s := by
    intro n
    induction n with
    | zero => intro s hs; omega
    | succ n ih =>
      intro s hs
      by_cases hlt : s.1 < n
      · exact ih s hlt
      · have hsn : s.1 = n := by omega
        -- Factor out `B ^ n` from `hdiff`: all terms with `t.1 < n` vanish by `ih`.
        have hrem : ∑ t : Fin r, (if n ≤ t.1 then ((wt i).down t - (wt j).down t) * B ^ (t.1 - n) else 0) = 0 := by
          have hmul : B ^ n * ∑ t : Fin r,
              (if n ≤ t.1 then ((wt i).down t - (wt j).down t) * B ^ (t.1 - n) else 0) = 0 := by
            rw [Finset.mul_sum]
            refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hdiff
            split_ifs with hnt
            · calc B ^ n * (((wt i).down t - (wt j).down t) * B ^ (t.1 - n))
                  = ((wt i).down t - (wt j).down t) * (B ^ (t.1 - n) * B ^ n) := by ring
                _ = ((wt i).down t - (wt j).down t) * B ^ t.1 := by
                    rw [← pow_add, Nat.sub_add_cancel hnt]
            · rw [ih t (by omega), sub_self, zero_mul, mul_zero]
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero n hB_pos.ne')
        -- Taking mod `B`, all terms with `t.1 > n` are divisible by `B`, leaving only `t = s`.
        have hdvd : B ∣ ((wt i).down s - (wt j).down s) := by
          have hsplit : ((wt i).down s - (wt j).down s) +
              ∑ t ∈ Finset.univ.erase s,
                (if n ≤ t.1 then ((wt i).down t - (wt j).down t) * B ^ (t.1 - n) else 0) = 0 := by
            have h1 := Finset.add_sum_erase Finset.univ
              (fun t : Fin r => if n ≤ t.1 then ((wt i).down t - (wt j).down t) * B ^ (t.1 - n) else 0)
              (Finset.mem_univ s)
            rw [hrem] at h1
            simpa [hsn] using h1
          have hdvd_rest : B ∣ ∑ t ∈ Finset.univ.erase s,
              (if n ≤ t.1 then ((wt i).down t - (wt j).down t) * B ^ (t.1 - n) else 0) := by
            refine Finset.dvd_sum fun t ht => ?_
            split_ifs with hnt
            · have hne : t ≠ s := (Finset.mem_erase.mp ht).1
              have hgt : n < t.1 := lt_of_le_of_ne hnt fun heq => hne (Fin.ext (heq.symm.trans hsn.symm))
              have hpos : 1 ≤ t.1 - n := by omega
              obtain ⟨q, hq⟩ : ∃ q, t.1 - n = q + 1 := ⟨t.1 - n - 1, by omega⟩
              rw [hq, pow_succ]
              exact dvd_mul_of_dvd_right (dvd_mul_left B _) _
            · exact dvd_zero B
          have hneg : ((wt i).down s - (wt j).down s) =
              -(∑ t ∈ Finset.univ.erase s,
                (if n ≤ t.1 then ((wt i).down t - (wt j).down t) * B ^ (t.1 - n) else 0)) := by
            omega
          rw [hneg]; exact dvd_neg.mpr hdvd_rest
        obtain ⟨q, hq⟩ := hdvd
        have hq0 : q = 0 := by
          have h1 := hbd s
          rw [hq, abs_mul, abs_of_pos hB_pos] at h1
          by_contra hqne
          have hqge : 1 ≤ |q| := Int.one_le_abs hqne
          nlinarith
        rw [hq0, mul_zero] at hq
        exact sub_eq_zero.mp hq
  exact ULift.ext (funext fun s => hzero_all r s s.2)

/-- **1-variable polynomial contraction lemma**: given a diagonal action of `kˣ` on `Fin d → k`
with integer weights `wDeg : Fin d → ℤ` (minimum `m_min`) preserving a projective Zariski-closed
cone `Z ⊆ Fin d → k`, the minimal-weight projection `v_min` of any `v ∈ Z` (if nonzero) also
lies in `Z`. -/
private lemma min_weight_proj_mem_of_isProjectiveClosed {d : ℕ}
    {Z : Set (Fin d → k)} (hZ : IsProjectiveClosed Z)
    (wDeg : Fin d → ℤ) (m_min : ℤ)
    (hZ_scale : ∀ (t : kˣ) (v : Fin d → k), v ∈ Z → (fun i => (t : k) ^ (wDeg i) * v i) ∈ Z)
    {v : Fin d → k} (hv : v ∈ Z)
    (hmin : ∀ i : Fin d, v i ≠ 0 → m_min ≤ wDeg i)
    (hv_min_ne : (fun i => if wDeg i = m_min then v i else 0) ≠ 0) :
    (fun i => if wDeg i = m_min then v i else 0) ∈ Z := by
  classical
  let v_min : Fin d → k := fun i => if wDeg i = m_min then v i else 0
  obtain ⟨F, hF⟩ := hZ.exists_polys
  rw [hF v_min hv_min_ne]
  intro f hfF
  let γ : Fin d → Polynomial k := fun i =>
    Polynomial.C (v i) * Polynomial.X ^ (wDeg i - m_min).toNat
  let q : Polynomial k := MvPolynomial.aeval γ f
  have hq_eval : ∀ c : k, q.eval c = MvPolynomial.eval (fun i => v i * c ^ (wDeg i - m_min).toNat) f := fun c => by
    have hcomp : (Polynomial.aeval c).comp (MvPolynomial.aeval γ) =
        MvPolynomial.aeval (fun i => v i * c ^ (wDeg i - m_min).toNat) := by
      apply MvPolynomial.algHom_ext; intro i
      simp [γ]
    exact AlgHom.congr_fun hcomp f
  have hq_zero_ne : ∀ c : k, c ≠ 0 → q.eval c = 0 := fun c hc => by
    rw [hq_eval c]
    let t : kˣ := Units.mk0 c hc
    have hmem : (fun i => (t : k) ^ (wDeg i) * v i) ∈ Z := hZ_scale t v hv
    have hsmul : (t : k) ^ (-m_min) • (fun i => (t : k) ^ (wDeg i) * v i) ∈ Z :=
      hZ.smul_mem _ (zpow_ne_zero (-m_min) hc) _ hmem
    have heq : (t : k) ^ (-m_min) • (fun i => (t : k) ^ (wDeg i) * v i) =
        fun i => v i * c ^ (wDeg i - m_min).toNat := funext fun i => by
      dsimp only [t]
      simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0]
      by_cases hvi : v i = 0
      · simp [hvi]
      · rw [← mul_assoc, ← zpow_add₀ hc, neg_add_eq_sub]
        have hnn : ((wDeg i - m_min).toNat : ℤ) = wDeg i - m_min :=
          Int.toNat_of_nonneg (sub_nonneg.mpr (hmin i hvi))
        rw [mul_comm, ← zpow_natCast, hnn]
    rw [heq] at hsmul
    exact (hF _ (hZ.ne_zero _ hsmul)).mp hsmul f hfF
  -- Since `k` is infinite (`IsAlgClosed k`), a polynomial vanishing on `k \ {0}` is identically `0`.
  have hq0 : q = 0 := by
    by_contra hne
    have hinf : Set.Infinite {c : k | c ≠ 0} := (Set.finite_singleton (0 : k)).infinite_compl
    have hsub : {c : k | c ≠ 0} ⊆ (q.roots.toFinset : Set k) := fun c hc =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hq_zero_ne c hc))
    exact hinf ((q.roots.toFinset.finite_toSet).subset hsub)
  have h0 := hq_eval 0
  rw [hq0, Polynomial.eval_zero] at h0
  have hv_min_eq : (fun i => v i * (0 : k) ^ (wDeg i - m_min).toNat) = v_min := funext fun i => by
    dsimp only [v_min]
    by_cases hvi : v i = 0
    · simp [hvi]
    · by_cases he : wDeg i = m_min
      · rw [ite_eq_left he, he, sub_self]; simp
      · rw [ite_eq_right he]
        have hpos : 0 < (wDeg i - m_min).toNat := by
          have := hmin i hvi; omega
        rw [zero_pow hpos.ne', mul_zero]
  rw [hv_min_eq] at h0
  exact h0.symm

/-- A group that embeds in a solvable group is solvable (explicit-argument form). -/
private lemma Group.isSolvable_of_injective {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    (hf : Function.Injective f) (h : Group.IsSolvable G') : Group.IsSolvable G :=
  Group.isSolvable_of_isSolvable_injective hf

/-- Conjugation by a `k`-point preserves `IsBorelIdeal`. -/
lemma isBorelIdeal_conj {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] {I_B : Ideal A} (hB : IsBorelIdeal k A I_B)
    (g : WithConv (A →ₐ[k] k)) :
    IsBorelIdeal k A (Ideal.comap (conjAlgEquiv g).toRingHom I_B) := by
  obtain ⟨hBH, hBD, hBS, hBM⟩ := hB
  obtain ⟨hH, hD, _, _, hS_imp, _⟩ := conj_hopfIdeal_properties g I_B
  refine ⟨hH, hD, hS_imp hBS, fun J hJH hJD hJS hJle => ?_⟩
  obtain ⟨hJH', hJD', _, _, hJS_imp, _⟩ := conj_hopfIdeal_properties g⁻¹ J
  let J' : Ideal A := Ideal.comap (conjAlgEquiv g⁻¹).toRingHom J
  have hJ'_le : J' ≤ I_B := fun a ha => by
    have h1 := hJle ha
    change conjAlgEquiv g (conjAlgEquiv g⁻¹ a) ∈ I_B at h1
    rwa [conjAlgEquiv_apply_inv] at h1
  have hJ'_eq : J' = I_B := hBM J' (hJS_imp hJS) hJ'_le
  apply le_antisymm hJle
  intro a ha
  have h1 : conjAlgEquiv g a ∈ J' := hJ'_eq.symm ▸ ha
  change conjAlgEquiv g⁻¹ (conjAlgEquiv g a) ∈ J at h1
  rwa [conjAlgEquiv_inv_apply] at h1

/-- Any eigenvalue of a `k`-point of a connected unipotent group acting via a comodule is `1`. -/
private lemma isUnipotent_eigenvalue_eq_one {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] (I_U : Ideal A) [I_U.IsHopfIdeal k] [IsDomain (A ⧸ I_U)]
    (hU : IsUnipotent k (Spec[k] (A ⧸ I_U)))
    {m : ℕ} (ρ : Comodule k A (Fin m → k))
    (u : WithConv (A →ₐ[k] k)) (hu : KillsIdeal k A I_U u)
    (v : Fin m → k) (hv : v ≠ 0) (c : k) (hcv : ρ.toAutHom u v = c • v) :
    c = 1 := by
  have _ : Algebra.FiniteType k (A ⧸ I_U) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_U) Ideal.Quotient.mk_surjective
  let mkU : A →ₐc[k] (A ⧸ I_U) := Bialgebra.Quotient.mkBialgHom I_U
  let ρU : Comodule k (A ⧸ I_U) (Fin m → k) := comoduleMap ρ mkU
  let uU : WithConv ((A ⧸ I_U) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_U u.ofConv hu)
  have hu_pull : WithConv.toConv (uU.ofConv.comp mkU.toAlgHom) = u := by
    apply WithConv.ofConv_injective; ext a; rfl
  have huU_unip : IsUnipotentPoint uU :=
    (isUnipotent_iff_forall_isUnipotentPoint (k := k) (A := A ⧸ I_U)).mp hU uU
  have hnil : IsNilpotent (((ρU.toAutHom uU).toLinearMap : Module.End k (Fin m → k)) - 1) := by
    have h1 := (jordan_comodule ρU uU).2.1
    rw [← huU_unip] at h1
    exact h1
  obtain ⟨N, hN⟩ := hnil
  have hact : ρU.toAutHom uU v = c • v := by rw [comoduleMap_toAutHom, hu_pull]; exact hcv
  have hpow : ∀ n : ℕ, ((((ρU.toAutHom uU).toLinearMap : Module.End k (Fin m → k)) - 1) ^ n) v =
      (c - 1) ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
      simp only [LinearMap.sub_apply, LinearEquiv.coe_toLinearMap, hact, one_apply_eq_self]
      rw [pow_succ', mul_comm (c - 1), mul_smul, sub_smul, one_smul]
  have h0 : (c - 1) ^ N • v = 0 := by rw [← hpow N, hN, LinearMap.zero_apply]
  have hc1 : (c - 1) ^ N = 0 := (smul_eq_zero.mp h0).resolve_right hv
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hc1)

set_option maxHeartbeats 4000000 in
-- The proof is long and does not elaborate within the default limit.
/-- **Luna's Master Theorem (Chevalley's Theorem)**: let `G = Spec A` be a connected affine
algebraic group over `k = k̄`, `I_T` a maximal torus, `I_B₀ ≤ I_T` a Borel subgroup, and `I_U`
any connected unipotent closed subgroup (`IsDomain (A ⧸ I_U)`, `IsUnipotent`) contained in
every Borel subgroup `I_B` containing `I_T`. Then `I_U` is contained in *every* `G(k)`-conjugate
of `I_B₀` (i.e., in every Borel subgroup of `G`). -/
theorem luna_unipotent_le_all_borels {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
    (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsMaxTorusIdeal k A I_T)
    (I_B₀ : Ideal A) (hB₀ : IsBorelIdeal k A I_B₀) (hB₀T : I_B₀ ≤ I_T)
    (I_U : Ideal A) [I_U.IsHopfIdeal k] [IsDomain (A ⧸ I_U)]
    (hU_unip : IsUnipotent k (Spec[k] (A ⧸ I_U)))
    (hU_le : ∀ I_B : Ideal A, IsBorelIdeal k A I_B → I_B ≤ I_T → I_B ≤ I_U) :
    ∀ g : WithConv (A →ₐ[k] k), Ideal.comap (conjAlgEquiv g).toRingHom I_B₀ ≤ I_U := by
  classical
  have hB₀_hopf : I_B₀.IsHopfIdeal k := hB₀.1
  have hB₀_dom : IsDomain (A ⧸ I_B₀) := hB₀.2.1
  -- Trivial case: `G` is solvable (`I_B₀ = ⊥`), so `comap (conj g) ⊥ = ⊥ ≤ I_U`.
  by_cases hG_solv : Group.IsSolvable (WithConv (A →ₐ[k] k))
  · have hB₀_bot : I_B₀ = ⊥ := by
      have hbot_hopf : (⊥ : Ideal A).IsHopfIdeal k := by
        have : RingHom.ker (BialgHom.id k A).toAlgHom.toRingHom = ⊥ := by ext a; simp
        exact this ▸ isHopfIdeal_ker_bialgHom (BialgHom.id k A)
      have hbot_dom : IsDomain (A ⧸ (⊥ : Ideal A)) :=
        Function.Injective.isDomain (RingEquiv.quotientBot A).toRingHom (RingEquiv.quotientBot A).injective
      have hbot_solv : Group.IsSolvable (WithConv ((A ⧸ (⊥ : Ideal A)) →ₐ[k] k)) := by
        let eBotAlg : (A ⧸ (⊥ : Ideal A)) ≃ₐ[k] A :=
          AlgEquiv.ofCommutes (RingEquiv.quotientBot A) (fun _ => rfl)
        let eB : (A ⧸ (⊥ : Ideal A)) ≃ₐc[k] A :=
          { __ := eBotAlg
            map_smul' := map_smul eBotAlg
            counit_comp := by
              apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              change Coalgebra.counit (R := k) a = Coalgebra.counit (R := k) (Ideal.Quotient.mk ⊥ a)
              rw [Bialgebra.Quotient.counit_mk]
            map_comp_comul := by
              apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              simp only [LinearMap.comp_apply]
              change TensorProduct.map eBotAlg.toLinearMap eBotAlg.toLinearMap
                  (Coalgebra.comul (R := k) (Ideal.Quotient.mk ⊥ a)) = Coalgebra.comul (R := k) a
              rw [Bialgebra.Quotient.comul_mk]
              have hc : TensorProduct.map eBotAlg.toLinearMap eBotAlg.toLinearMap ∘ₗ
                  TensorProduct.map (Ideal.Quotient.mkₐ k (⊥ : Ideal A)).toLinearMap
                    (Ideal.Quotient.mkₐ k (⊥ : Ideal A)).toLinearMap = LinearMap.id := by
                apply TensorProduct.ext'; intro x y; rfl
              exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
        exact Group.isSolvable_of_surjective (f := kPointsPullHom (k := k) eB.toBialgHom) fun y =>
          ⟨kPointsPullHom (k := k) eB.symm.toBialgHom y, by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            change y.ofConv (eB.symm (eB z)) = y.ofConv z; rw [eB.symm_apply_apply]⟩
      exact (hB₀.2.2.2 ⊥ hbot_solv bot_le).symm
    intro g; rw [hB₀_bot]; exact fun a ha => by
      change conjAlgEquiv g a ∈ (⊥ : Ideal A) at ha
      rw [Ideal.mem_bot] at ha
      rw [(conjAlgEquiv g).injective (ha.trans (map_zero _).symm)]
      exact Ideal.zero_mem I_U
  -- Main case: `G` is not solvable, so any faithful representation has `2 ≤ n`.
  obtain ⟨n, ρ_faith, hfaith⟩ := exists_faithful_fin_comodule (k := k) (A := A)
  have hn : 2 ≤ n := by
    by_contra hlt
    apply hG_solv
    refine Group.isSolvable_of_comm fun g₁ g₂ => hfaith ?_
    ext v i
    have hi : ∀ j : Fin n, j = i := fun j => Fin.ext (by omega)
    have hlin : ∀ (f : (Fin n → k) ≃ₗ[k] (Fin n → k)) (u : Fin n → k),
        f u i = u i * f (Pi.single i 1) i := fun f u => by
      have hu : u = u i • Pi.single i 1 := funext fun j => by rw [hi j]; simp
      conv_lhs => rw [hu, map_smul, Pi.smul_apply, smul_eq_mul]
    have e1 := hlin (ρ_faith.toAutHom g₁) (ρ_faith.toAutHom g₂ v)
    have e2 := hlin (ρ_faith.toAutHom g₂) (ρ_faith.toAutHom g₁ v)
    have e3 := hlin (ρ_faith.toAutHom g₁) v
    have e4 := hlin (ρ_faith.toAutHom g₂) v
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, e1, e2, e3, e4]
    ring
  -- Step 1: Build a closed `G`-orbit `O_F` in the flag variety whose line stabiliser has identity component `I_B₀`.
  obtain ⟨hZ_cl, hZ_inv, hZ_solv⟩ := flagCone_properties (k := k) hn ρ_faith hfaith
  let ρF := flagTensorComoduleFin ρ_faith
  obtain ⟨v₁, hv₁_Z, hO₁_cl, _, hO₁_inv⟩ :=
    exists_closed_orbit_of_isProjectiveClosed ρF hZ_cl hZ_inv
  let I_H₁ : Ideal A := stabLineHopfIdeal A ρF v₁
  have _ : Algebra.FiniteType k (A ⧸ I_H₁) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H₁) Ideal.Quotient.mk_surjective
  obtain ⟨hIB₁_hopf, hIB₁_dom, hIH₁_le_IB₁, _, hIB₁_le_prime⟩ :=
    identityComponentPull_properties (k := k) I_H₁
  let I_B₁ : Ideal A := Ideal.comap (Ideal.Quotient.mk I_H₁) (identityComponentIdeal k (A ⧸ I_H₁))
  have hIB₁_borel : IsBorelIdeal k A I_B₁ := by
    have hIB₁_solv : Group.IsSolvable (WithConv ((A ⧸ I_B₁) →ₐ[k] k)) := by
      have _ : Group.IsSolvable (stabLineSubgroup ρF v₁) := hZ_solv v₁ hv₁_Z
      let emb : WithConv ((A ⧸ I_B₁) →ₐ[k] k) →* stabLineSubgroup ρF v₁ :=
        { toFun := fun x =>
            ⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B₁) x,
              (killsIdeal_stabLineHopfIdeal_iff ρF (hZ_cl.ne_zero v₁ hv₁_Z) _).mp fun a ha => by
                change x.ofConv (Ideal.Quotient.mk I_B₁ a) = 0
                rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIH₁_le_IB₁ ha), map_zero]⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun x y => Subtype.ext (map_mul _ x y) }
      have hemb_inj : Function.Injective emb := fun x y hxy => by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact AlgHom.congr_fun (congrArg (fun p : stabLineSubgroup ρF v₁ => p.1.ofConv) hxy) a
      exact Group.isSolvable_of_isSolvable_injective hemb_inj
    -- Every connected solvable subgroup `J` fixes a point in `O₁`, hence is conjugate into `I_B₁`, so `I_B₁` is minimal.
    refine ⟨hIB₁_hopf, hIB₁_dom, hIB₁_solv, fun J _ _ hJ_solv hJ_le => ?_⟩
    have _ : Algebra.FiniteType k (A ⧸ J) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
    obtain ⟨w, hw_O₁, hw_fix⟩ := borel_fixed_point hJ_solv
      (comoduleMap ρF (Bialgebra.Quotient.mkBialgHom J)) hO₁_cl
      (fun h u hu => by rw [comoduleMap_toAutHom]; exact hO₁_inv _ u hu)
    obtain ⟨c, g₁, hc, rfl⟩ := hw_O₁
    have hJ_dim_le : algDim (A ⧸ J) ≤ algDim (A ⧸ I_B₁) := by
      let I_H₁' : Ideal A := Ideal.comap (conjAlgEquiv g₁).toRingHom I_H₁
      have hconj_le : I_H₁' ≤ J := by
        intro a ha
        have hnil : IsNilpotent (Ideal.Quotient.mk J a) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => ?_
          let x : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp (Ideal.Quotient.mkₐ k J))
          obtain ⟨d, hd0, hdx⟩ := hw_fix (WithConv.toConv ψ)
          rw [comoduleMap_toAutHom] at hdx
          have hst : g₁⁻¹ * x * g₁ ∈ stabLineSubgroup ρF v₁ := by
            refine ⟨d, hd0, ?_⟩
            have h1 : ρF.toAutHom x (ρF.toAutHom g₁ v₁) = d • ρF.toAutHom g₁ v₁ := by
              have hsc := congrArg (c⁻¹ • ·) hdx
              change c⁻¹ • (ρF.toAutHom x (c • ρF.toAutHom g₁ v₁)) =
                c⁻¹ • (d • (c • ρF.toAutHom g₁ v₁)) at hsc
              rw [map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
                smul_smul, smul_smul, mul_comm c⁻¹ d, mul_assoc, inv_mul_cancel₀ hc, mul_one] at hsc
              exact hsc
            rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h1, map_smul,
              ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
          have hk := (killsIdeal_stabLineHopfIdeal_iff ρF (hZ_cl.ne_zero v₁ hv₁_Z) (g₁⁻¹ * x * g₁)).mpr hst
          have hev := AlgHom.congr_fun (comp_conjAlgEquiv x g₁⁻¹) (conjAlgEquiv g₁ a)
          change x.ofConv (conjAlgEquiv g₁⁻¹ (conjAlgEquiv g₁ a)) =
            (g₁⁻¹ * x * g₁⁻¹⁻¹).ofConv (conjAlgEquiv g₁ a) at hev
          rw [conjAlgEquiv_inv_apply, inv_inv] at hev
          change x.ofConv a = 0
          rw [hev]; exact hk _ ha
        exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
      let eH₁' : (A ⧸ I_H₁') ≃+* (A ⧸ I_H₁) :=
        Ideal.quotientEquiv I_H₁' I_H₁ (conjAlgEquiv g₁).toRingEquiv (by
          apply le_antisymm
          · intro a ha
            have hinv : conjAlgEquiv g₁ (conjAlgEquiv g₁⁻¹ a) = a := conjAlgEquiv_apply_inv g₁ a
            have hmem : conjAlgEquiv g₁⁻¹ a ∈ I_H₁' := by
              change conjAlgEquiv g₁ (conjAlgEquiv g₁⁻¹ a) ∈ I_H₁
              rwa [hinv]
            rw [← hinv]
            exact Ideal.mem_map_of_mem _ hmem
          · exact Ideal.map_le_iff_le_comap.mpr (fun a ha => ha))
      have hdim_I : algDim (A ⧸ I_H₁') = algDim (A ⧸ I_H₁) := algDim_eq_of_ringEquiv eH₁'
      have hdim_B₁ : algDim (A ⧸ I_B₁) = algDim (A ⧸ I_H₁) :=
        (identityComponentPull_properties (k := k) I_H₁).2.2.2.1
      have hJ_ne_top : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
      have hIH₁'_nt : Nontrivial (A ⧸ I_H₁') :=
        (Ideal.Quotient.nontrivial_iff (I := I_H₁')).mpr fun htop =>
          hJ_ne_top (eq_top_iff.mpr (htop ▸ hconj_le))
      have hle_dim : algDim (A ⧸ J) ≤ algDim (A ⧸ I_H₁') := by
        have _ : Algebra.FiniteType k (A ⧸ I_H₁') :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H₁') Ideal.Quotient.mk_surjective
        have hlt := algDim_quotient_le (k := k) (A := A ⧸ I_H₁')
          (Ideal.map (Ideal.Quotient.mk I_H₁') J) (by
            intro htop
            have h1 : (1 : A ⧸ I_H₁') ∈ Ideal.map (Ideal.Quotient.mk I_H₁') J :=
              htop ▸ Submodule.mem_top
            rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
            obtain ⟨b, hb, hb1⟩ := h1
            have hsub : b - 1 ∈ I_H₁' :=
              Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, hb1, sub_self])
            exact hJ_ne_top (Ideal.eq_top_of_isUnit_mem J (by simpa using Ideal.sub_mem J hb (hconj_le hsub)) isUnit_one))
        rwa [algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hconj_le)] at hlt
      omega
    by_contra hne
    let Jbar : Ideal (A ⧸ J) := Ideal.map (Ideal.Quotient.mk J) I_B₁
    have hJb_ne_bot : Jbar ≠ ⊥ := by
      intro hbot; apply hne; apply le_antisymm hJ_le
      intro a ha
      have hm : Ideal.Quotient.mk J a ∈ Jbar := Ideal.mem_map_of_mem _ ha
      rw [hbot] at hm; exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hm)
    have hJb_ne_top : Jbar ≠ ⊤ := by
      intro htop
      have h1 : (1 : A ⧸ J) ∈ Jbar := htop ▸ Submodule.mem_top
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
      obtain ⟨a, ha, ha1⟩ := h1
      have hsub : a - 1 ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, ha1, sub_self])
      exact (Ideal.Quotient.nontrivial_iff.mp inferInstance)
        (Ideal.eq_top_of_isUnit_mem I_B₁ (by simpa using Ideal.sub_mem I_B₁ ha (hJ_le hsub)) isUnit_one)
    have hlt := algDim_quotient_lt_of_ne_bot (k := k) (A := A ⧸ J) hJb_ne_bot hJb_ne_top
    rw [algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hJ_le)] at hlt
    omega
  -- Conjugate `v₁` to `v₀ := ρF g_conj v₁` so that `(stabLine v₀)° = I_B₀`.
  obtain ⟨g_conj, hg_conj⟩ := borelIdeals_conjugate hIB₁_borel hB₀
  let v₀ := ρF.toAutHom g_conj v₁
  have hv₀_O₁ : v₀ ∈ { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρF.toAutHom g v₁ } :=
    ⟨1, g_conj, one_ne_zero, by simp [v₀]⟩
  have hO_eq : { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρF.toAutHom g v₀ } =
      { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρF.toAutHom g v₁ } := by
    ext u; constructor
    · rintro ⟨c, g, hc, rfl⟩
      exact ⟨c, g * g_conj, hc, by rw [map_mul, mul_apply_eq_comp]⟩
    · rintro ⟨c, g, hc, rfl⟩
      refine ⟨c, g * g_conj⁻¹, hc, ?_⟩
      dsimp only [v₀]
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right]
  -- Step 2: Restrict `ρF` to the nondegenerate span `W = span_k (G · v₀)` and choose a `T`-eigenbasis.
  let W_sub : Submodule k (Fin (Fintype.card (FlagIdx n)) → k) :=
    Submodule.span k (Set.range fun g : WithConv (A →ₐ[k] k) => ρF.toAutHom g v₀)
  have hW_inv : ∀ (g : WithConv (A →ₐ[k] k)), ∀ u ∈ W_sub, ρF.toAutHom g u ∈ W_sub := by
    intro g u hu
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hu
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨g * h, by
      change ρF.toAutHom (g * h) v₀ = ρF.toAutHom g (ρF.toAutHom h v₀)
      rw [map_mul]; rfl⟩
  let W : ρF.Subcomodule :=
    { toSubmodule := W_sub
      coact_mem := subcomodule_of_invariant_kPoints ρF W_sub hW_inv }
  let d : ℕ := Module.finrank k W.toSubmodule
  let bW0 : Module.Basis (Fin d) k W.toSubmodule := Module.finBasis k W.toSubmodule
  let ρW0 : Comodule k A (Fin d → k) := subcomoduleCoords W bW0
  obtain ⟨r, ⟨eT⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus (k := k) hT.isTorus
  let φT : A →ₐc[k] DiagHopf k (DiagM r) := eT.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom I_T)
  obtain ⟨bT_coord, wt, hbT_spec⟩ := diagComodule_weight_eigenbasis (comoduleMap ρW0 φT)
  -- Compose `bW0` with `bT_coord` to get a `T`-eigenbasis `bT : Basis (Fin d) k W.toSubmodule`.
  let bT : Module.Basis (Fin d) k W.toSubmodule := bT_coord.map bW0.equivFun.symm
  let ρ : Comodule k A (Fin d → k) := subcomoduleCoords W bT
  let ρDual : Comodule k A (Fin d → k) := dualComodule ρ
  have hv₀_W : v₀ ∈ W.toSubmodule := Submodule.subset_span ⟨1, by
    change ρF.toAutHom 1 v₀ = v₀; rw [map_one]; rfl⟩
  let vW : Fin d → k := bT.equivFun ⟨v₀, hv₀_W⟩
  have hvW_coe : ((bT.equivFun.symm vW : W.toSubmodule) : Fin (Fintype.card (FlagIdx n)) → k) = v₀ := by
    dsimp only [vW]; rw [LinearEquiv.symm_apply_apply]
  let O : Set (Fin d → k) := { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρ.toAutHom g vW }
  have hO_eq_res : O = { x : Fin d → k | (bT.equivFun.symm x : Fin (Fintype.card (FlagIdx n)) → k) ∈
      { u | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ u = c • ρF.toAutHom g v₁ } } := by
    rw [← hO_eq]
    ext x; constructor
    · rintro ⟨c, g, hc, rfl⟩
      refine ⟨c, g, hc, ?_⟩
      show ((bT.equivFun.symm (c • ρ.toAutHom g vW) : W.toSubmodule) : Fin (Fintype.card (FlagIdx n)) → k) =
        c • ρF.toAutHom g v₀
      rw [map_smul, Submodule.coe_smul_of_tower, subcomoduleCoords_toAutHom W bT g vW, hvW_coe]
    · rintro ⟨c, g, hc, hx⟩
      refine ⟨c, g, hc, ?_⟩
      apply bT.equivFun.symm.injective; apply Subtype.ext
      show ((bT.equivFun.symm x : W.toSubmodule) : Fin (Fintype.card (FlagIdx n)) → k) =
        ((bT.equivFun.symm (c • ρ.toAutHom g vW) : W.toSubmodule) : Fin (Fintype.card (FlagIdx n)) → k)
      rw [map_smul, Submodule.coe_smul_of_tower, subcomoduleCoords_toAutHom W bT g vW, hvW_coe, hx]
  have hO_cl : IsProjectiveClosed O := by
    rw [hO_eq_res]
    exact isProjectiveClosed_restrict hO₁_cl bT ⟨⟨v₀, hv₀_W⟩, hv₀_O₁⟩
  have hO_inv : ∀ (g : WithConv (A →ₐ[k] k)) (u : Fin d → k), u ∈ O → ρ.toAutHom g u ∈ O := by
    rintro g _ ⟨c, h, hc, rfl⟩
    exact ⟨c, g * h, hc, by rw [map_smul, map_mul, mul_apply_eq_comp]⟩
  have hO_span : Submodule.span k O = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hxW : ((bT.equivFun.symm x : W.toSubmodule) : Fin (Fintype.card (FlagIdx n)) → k) ∈ W_sub :=
      (bT.equivFun.symm x).2
    have hmap : ∀ w : Fin (Fintype.card (FlagIdx n)) → k, w ∈ W_sub →
        ∃ (hw : w ∈ W_sub), bT.equivFun ⟨w, hw⟩ ∈ Submodule.span k O := fun w hw => by
      refine Submodule.span_induction ?_
        ⟨Submodule.zero_mem _, by
          change bT.equivFun (0 : W.toSubmodule) ∈ Submodule.span k O
          rw [map_zero]; exact Submodule.zero_mem _⟩
        (fun a b ha hb ⟨ha', hma⟩ ⟨hb', hmb⟩ => ⟨Submodule.add_mem _ ha' hb', by
          have : bT.equivFun ⟨a + b, Submodule.add_mem _ ha' hb'⟩ =
              bT.equivFun ⟨a, ha'⟩ + bT.equivFun ⟨b, hb'⟩ := by rw [← map_add]; rfl
          rw [this]; exact Submodule.add_mem _ hma hmb⟩)
        (fun c a ha ⟨ha', hma⟩ => ⟨Submodule.smul_mem _ c ha', by
          have : bT.equivFun ⟨c • a, Submodule.smul_mem _ c ha'⟩ = c • bT.equivFun ⟨a, ha'⟩ := by
            rw [← map_smul]; rfl
          rw [this]; exact Submodule.smul_mem _ c hma⟩) hw
      rintro _ ⟨g, rfl⟩
      refine ⟨hW_inv g v₀ hv₀_W, Submodule.subset_span ⟨1, g, one_ne_zero, ?_⟩⟩
      rw [one_smul]; apply bT.equivFun.symm.injective; apply Subtype.ext
      rw [LinearEquiv.symm_apply_apply]
      exact ((subcomoduleCoords_toAutHom W bT g vW).trans (by rw [hvW_coe])).symm
    obtain ⟨hw', hmem⟩ := hmap _ hxW
    have hsub : (⟨_, hw'⟩ : W.toSubmodule) = bT.equivFun.symm x := Subtype.ext rfl
    rw [hsub, LinearEquiv.apply_symm_apply] at hmem
    exact hmem
  -- Verify `T` acts diagonally on `ρ` via `wt`.
  let χT : DiagM r → WithConv (A →ₐ[k] k) → k := fun m t =>
    if ht : KillsIdeal k A I_T t then
      (Ideal.Quotient.liftₐ I_T t.ofConv (fun a ha => ht a ha)) (eT.symm (AddMonoidAlgebra.single m (1 : k)))
    else 1
  have hT_diag : ∀ (t : WithConv (A →ₐ[k] k)), KillsIdeal k A I_T t →
      ∀ (u : Fin d → k) (i : Fin d), ρ.toAutHom t u i = χT (wt i) t * u i := by
    intro t ht u i
    let tM : WithConv (DiagHopf k (DiagM r) →ₐ[k] k) :=
      WithConv.toConv ((Ideal.Quotient.liftₐ I_T t.ofConv (fun a ha => ht a ha)).comp eT.symm.toAlgEquiv.toAlgHom)
    have ht_pull : WithConv.toConv (tM.ofConv.comp φT.toAlgHom) = t := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      change (Ideal.Quotient.liftₐ I_T t.ofConv (fun x hx => ht x hx))
        (eT.symm (eT (Ideal.Quotient.mk I_T a))) = t.ofConv a
      rw [eT.symm_apply_apply]; rfl
    have hbasis_act : ∀ j : Fin d, ρ.toAutHom t (Pi.single j (1 : k)) = χT (wt j) t • Pi.single j (1 : k) := by
      intro j
      apply bT.equivFun.symm.injective; apply Subtype.ext
      rw [subcomoduleCoords_toAutHom W bT t, map_smul, Submodule.coe_smul_of_tower]
      have hsingle_bT : bT.equivFun.symm (Pi.single j (1 : k)) = bT j := by
        apply bT.equivFun.injective; rw [LinearEquiv.apply_symm_apply]; ext l; simp [Pi.single_apply, eq_comm]
      rw [hsingle_bT]
      have hbT_j : bT j = bW0.equivFun.symm (bT_coord j) := rfl
      rw [hbT_j, ← subcomoduleCoords_toAutHom W bW0 t (bT_coord j)]
      have hmap_t : ρW0.toAutHom t (bT_coord j) = (comoduleMap ρW0 φT).toAutHom tM (bT_coord j) := by
        rw [comoduleMap_toAutHom, ht_pull]
      rw [hmap_t, hbT_spec tM j, map_smul, Submodule.coe_smul_of_tower]
      congr 1; dsimp only [χT]; rw [dite_eq_left ht]; rfl
    have hu_sum : u = ∑ j : Fin d, u j • Pi.single j (1 : k) := by
      ext l; rw [Finset.sum_apply, Finset.sum_eq_single l]
      · simp
      · intro j _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ l) h
    conv_lhs => rw [hu_sum, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · rw [map_smul, hbasis_act i, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    · intro j _ hji; rw [map_smul, hbasis_act j, Pi.smul_apply, Pi.smul_apply,
        Pi.single_eq_of_ne (Ne.symm hji), smul_zero, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hTd_diag : ∀ (t : WithConv (A →ₐ[k] k)), KillsIdeal k A I_T t →
      ∀ (φ : Fin d → k) (i : Fin d), ρDual.toAutHom t φ i = (χT (wt i) t)⁻¹ * φ i := by
    intro t ht φ i
    have hdot := dualComodule_toAutHom_dotProduct ρ t φ (Pi.single i (1 : k))
    have ht_inv : KillsIdeal k A I_T t⁻¹ := fun a ha => by
      change t.ofConv (HopfAlgebra.antipode k a) = 0
      exact ht _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
    have hχ_inv : χT (wt i) t⁻¹ = (χT (wt i) t)⁻¹ := by
      have hmul : χT (wt i) t * χT (wt i) t⁻¹ = 1 := by
        have h1 := hT_diag t ht (ρ.toAutHom t⁻¹ (Pi.single i 1)) i
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, Pi.single_eq_same] at h1
        rw [hT_diag t⁻¹ ht_inv (Pi.single i 1) i, Pi.single_eq_same, mul_one] at h1
        exact h1.symm
      exact eq_inv_of_mul_eq_one_right hmul
    have hL : dotProduct (ρDual.toAutHom t φ) (Pi.single i (1 : k)) = ρDual.toAutHom t φ i := by
      rw [dotProduct_single, mul_one]
    have hR : dotProduct φ (ρ.toAutHom t⁻¹ (Pi.single i (1 : k))) = (χT (wt i) t)⁻¹ * φ i := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single i]
      · rw [hT_diag t⁻¹ ht_inv (Pi.single i 1) i, Pi.single_eq_same, mul_one, hχ_inv, mul_comm]
      · intro j _ hji; rw [hT_diag t⁻¹ ht_inv (Pi.single i 1) j, Pi.single_eq_of_ne hji, mul_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [← hL, ← hR]; exact hdot
  -- Helper: any `g ∈ G(k)` stabilising the line `k · vW` satisfies: `g ∈ stabLineSubgroup ρF v₀`,
  -- and any connected subgroup stabilising `k · vW` lies inside `I_B₀`.
  have hstab_vW_eq : ∀ g : WithConv (A →ₐ[k] k),
      (∃ c : k, c ≠ 0 ∧ ρ.toAutHom g vW = c • vW) ↔ g ∈ stabLineSubgroup ρF v₀ := fun g => by
    constructor
    · rintro ⟨c, hc, hcg⟩
      refine ⟨c, hc, ?_⟩
      have h1 := congrArg (fun x : Fin d → k => ((bT.equivFun.symm x : W.toSubmodule) :
        Fin (Fintype.card (FlagIdx n)) → k)) hcg
      rw [subcomoduleCoords_toAutHom W bT g vW, map_smul, Submodule.coe_smul_of_tower, hvW_coe] at h1
      exact h1
    · rintro ⟨c, hc, hcg⟩
      refine ⟨c, hc, ?_⟩
      apply bT.equivFun.symm.injective; apply Subtype.ext
      show ((bT.equivFun.symm (ρ.toAutHom g vW) : W.toSubmodule) : Fin (Fintype.card (FlagIdx n)) → k) =
        ((bT.equivFun.symm (c • vW) : W.toSubmodule) : Fin (Fintype.card (FlagIdx n)) → k)
      rw [subcomoduleCoords_toAutHom W bT g vW, map_smul, Submodule.coe_smul_of_tower, hvW_coe]
      exact hcg
  have hB₀_stab_vW : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B₀ g →
      ∃ c : k, c ≠ 0 ∧ ρ.toAutHom g vW = c • vW := fun g hg => by
    rw [hstab_vW_eq g]
    have hg1 : KillsIdeal k A I_B₁ (g_conj⁻¹ * g * g_conj) :=
      ((conj_hopfIdeal_properties g_conj I_B₁).2.2.2.1 g).mp (hg_conj ▸ hg)
    have hH1 : g_conj⁻¹ * g * g_conj ∈ stabLineSubgroup ρF v₁ :=
      (killsIdeal_stabLineHopfIdeal_iff ρF (hZ_cl.ne_zero v₁ hv₁_Z) _).mp
        (fun a ha => hg1 a (hIH₁_le_IB₁ ha))
    obtain ⟨c, hc, hcg⟩ := hH1
    refine ⟨c, hc, ?_⟩
    have h1 := congrArg (ρF.toAutHom g_conj) hcg
    rw [map_smul] at h1
    have h2 : ρF.toAutHom g_conj (ρF.toAutHom (g_conj⁻¹ * g * g_conj) v₁) = ρF.toAutHom g v₀ := by
      dsimp only [v₀]; rw [← mul_apply_eq_comp, ← map_mul, show g_conj * (g_conj⁻¹ * g * g_conj) = g * g_conj by group,
        map_mul, mul_apply_eq_comp]
    rwa [h2] at h1
  have hconn_stab_le_B₀ : ∀ (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)],
      (∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A I x → ∃ c : k, c ≠ 0 ∧ ρ.toAutHom x vW = c • vW) →
      I_B₀ ≤ I := fun I _ _ hstab => by
    let I' : Ideal A := Ideal.comap (conjAlgEquiv g_conj⁻¹).toRingHom I
    obtain ⟨hI'_hopf, hI'_dom, _, hI'_kills, _, _⟩ := conj_hopfIdeal_properties g_conj⁻¹ I
    have hH₁_le_I' : I_H₁ ≤ I' := by
      intro a ha
      have _ : Algebra.FiniteType k (A ⧸ I') :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I') Ideal.Quotient.mk_surjective
      have hnil : IsNilpotent (Ideal.Quotient.mk I' a) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => ?_
        let y : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp (Ideal.Quotient.mkₐ k I'))
        have hy_I' : KillsIdeal k A I' y := fun u hu => by
          change ψ (Ideal.Quotient.mk I' u) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hu, map_zero]
        have hy_I : KillsIdeal k A I (g_conj * y * g_conj⁻¹) := by
          have h1 := (hI'_kills y).mp hy_I'; simpa using h1
        obtain ⟨c, hc, hcy⟩ := (hstab_vW_eq _).mp (hstab _ hy_I)
        have hy_v₁ : y ∈ stabLineSubgroup ρF v₁ := by
          refine ⟨c, hc, ?_⟩
          have h1 := congrArg (ρF.toAutHom g_conj⁻¹) hcy
          rw [map_smul] at h1
          have hL : ρF.toAutHom g_conj⁻¹ (ρF.toAutHom (g_conj * y * g_conj⁻¹) v₀) = ρF.toAutHom y v₁ := by
            dsimp only [v₀]
            rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
              show g_conj⁻¹ * (g_conj * y * g_conj⁻¹) * g_conj = y by group]
          have hR : ρF.toAutHom g_conj⁻¹ v₀ = v₁ := by
            dsimp only [v₀]; rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
          rwa [hL, hR] at h1
        exact (killsIdeal_stabLineHopfIdeal_iff ρF (hZ_cl.ne_zero v₁ hv₁_Z) y).mpr hy_v₁ a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
    have hB₁_le_I' : I_B₁ ≤ I' :=
      hIB₁_le_prime I' hH₁_le_I' ((Ideal.Quotient.isDomain_iff_prime I').mp hI'_dom)
        (fun a ha => Submodule.IsCoideal.counit_eq_zero (I := I'.restrictScalars k) ha)
    rw [← hg_conj]
    intro a ha
    have h1 := hB₁_le_I' ha
    change conjAlgEquiv g_conj⁻¹ (conjAlgEquiv g_conj a) ∈ I at h1
    rwa [conjAlgEquiv_inv_apply] at h1
  -- Step 3: Show `O^T` consists of finitely many lines (parametrised by `N_G(T)/C_G(T)`).
  have hT_fix_O : ∀ u ∈ O, (∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t → ∃ c : k, c ≠ 0 ∧ ρ.toAutHom t u = c • u) →
      ∃ (n_elt : WithConv (A →ₐ[k] k)) (c : k), c ≠ 0 ∧
        Ideal.comap (conjAlgEquiv n_elt).toRingHom I_T = I_T ∧ u = c • ρ.toAutHom n_elt vW := by
    rintro u ⟨c, g, hc, rfl⟩ hu_T
    -- `T` stabilises the line `g · [vW]`, so `g⁻¹ T g` stabilises `[vW]`, hence `g⁻¹ T g ≤ I_B₀`.
    let I_T' : Ideal A := Ideal.comap (conjAlgEquiv g⁻¹).toRingHom I_T
    obtain ⟨hT'_hopf, hT'_dom, _, hT'_kills, _, hT'_tor_imp⟩ := conj_hopfIdeal_properties g⁻¹ I_T
    have hB₀_le_T' : I_B₀ ≤ I_T' := by
      refine hconn_stab_le_B₀ I_T' fun x hx => ?_
      have hxT : KillsIdeal k A I_T (g * x * g⁻¹) := by simpa using (hT'_kills x).mp hx
      obtain ⟨d0, hd0, hdx⟩ := hu_T (g * x * g⁻¹) hxT
      refine ⟨d0, hd0, ?_⟩
      have h1 := congrArg (fun y => c⁻¹ • ρ.toAutHom g⁻¹ y) hdx
      simp only [map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
      have hL : ρ.toAutHom g⁻¹ (ρ.toAutHom (g * x * g⁻¹) (ρ.toAutHom g vW)) = ρ.toAutHom x vW := by
        rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
          show g⁻¹ * (g * x * g⁻¹) * g = x by group]
      have hR : ρ.toAutHom g⁻¹ (ρ.toAutHom g vW) = vW := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hL, hR] at h1
      rw [h1]; congr 1; field_simp
    -- Both `I_T` and `I_T'` are maximal tori inside `B₀ = A ⧸ I_B₀`, so conjugate by `b ∈ B₀(k)`.
    have hT'_tor : IsTorus k (Spec[k] (A ⧸ I_T')) := hT'_tor_imp hT.isTorus
    have hT'_max : ∀ (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)],
        IsTorus k (Spec[k] (A ⧸ K)) → K ≤ I_T' → K = I_T' := by
      intro K _ _ hK hKle
      obtain ⟨hK₀_hopf, hK₀_dom, _, _, _, hK₀_tor_imp⟩ := conj_hopfIdeal_properties g K
      let K₀ : Ideal A := Ideal.comap (conjAlgEquiv g).toRingHom K
      have hK₀_le : K₀ ≤ I_T := fun a ha => by
        have h1 := hKle ha; change conjAlgEquiv g⁻¹ (conjAlgEquiv g a) ∈ I_T at h1
        rwa [conjAlgEquiv_inv_apply] at h1
      have hK₀_eq : K₀ = I_T := hT.forall_eq K₀ (hK₀_tor_imp hK) hK₀_le
      apply le_antisymm hKle
      intro a ha
      have h1 : conjAlgEquiv g⁻¹ a ∈ K₀ := hK₀_eq.symm ▸ ha
      change conjAlgEquiv g (conjAlgEquiv g⁻¹ a) ∈ K at h1
      rwa [conjAlgEquiv_apply_inv] at h1
    obtain ⟨b, hb_B₀, hb_conj_T'⟩ := exists_killsIdeal_comap_conj_eq_of_maximal I_B₀ I_T hB₀T hT
      I_T' hB₀_le_T' ((isMaxTorusIdeal_iff _).2 ⟨hT'_tor, hT'_max⟩)
    -- `n_elt := g * b⁻¹` normalises `I_T` and satisfies `ρ n_elt vW = d0 • ρ g vW`.
    let n_elt : WithConv (A →ₐ[k] k) := g * b⁻¹
    have hn_T : Ideal.comap (conjAlgEquiv n_elt).toRingHom I_T = I_T := by
      have hcomp : ∀ u : A, conjAlgEquiv g⁻¹ (conjAlgEquiv b u) = conjAlgEquiv n_elt⁻¹ u := fun u => by
        have hnil : IsNilpotent (conjAlgEquiv g⁻¹ (conjAlgEquiv b u) - conjAlgEquiv n_elt⁻¹ u) := by
          refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => ?_
          let x : WithConv (A →ₐ[k] k) := WithConv.toConv φ
          rw [map_sub, sub_eq_zero]
          have h1 := AlgHom.congr_fun (comp_conjAlgEquiv x g⁻¹) (conjAlgEquiv b u)
          have h2 := AlgHom.congr_fun (comp_conjAlgEquiv (g⁻¹ * x * g) b) u
          have h3 := AlgHom.congr_fun (comp_conjAlgEquiv x n_elt⁻¹) u
          change (x.ofConv.comp (conjAlgEquiv g⁻¹).toAlgHom) (conjAlgEquiv b u) =
            (x.ofConv.comp (conjAlgEquiv n_elt⁻¹).toAlgHom) u
          rw [h1, h3]
          change ((g⁻¹ * x * g⁻¹⁻¹).ofConv.comp (conjAlgEquiv b).toAlgHom) u = _
          rw [inv_inv, h2]
          have hgrp : b * (g⁻¹ * x * g) * b⁻¹ = n_elt⁻¹ * x * n_elt⁻¹⁻¹ := by dsimp only [n_elt]; group
          rw [hgrp]
        exact sub_eq_zero.mp hnil.eq_zero
      have hinv_eq : Ideal.comap (conjAlgEquiv n_elt⁻¹).toRingHom I_T = I_T := by
        ext a; change conjAlgEquiv n_elt⁻¹ a ∈ I_T ↔ a ∈ I_T
        rw [← hcomp a]
        exact SetLike.ext_iff.mp hb_conj_T' a
      ext a
      have h1 := SetLike.ext_iff.mp hinv_eq (conjAlgEquiv n_elt a)
      change conjAlgEquiv n_elt⁻¹ (conjAlgEquiv n_elt a) ∈ I_T ↔ conjAlgEquiv n_elt a ∈ I_T at h1
      rw [conjAlgEquiv_inv_apply] at h1
      exact h1.symm
    have hb_inv_B₀ : KillsIdeal k A I_B₀ b⁻¹ := fun a ha => by
      change b.ofConv (HopfAlgebra.antipode k a) = 0
      exact hb_B₀ _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
    obtain ⟨cb, hcb0, hcb⟩ := hB₀_stab_vW b⁻¹ hb_inv_B₀
    refine ⟨n_elt, c * cb⁻¹, mul_ne_zero hc (inv_ne_zero hcb0), hn_T, ?_⟩
    dsimp only [n_elt]
    rw [map_mul, mul_apply_eq_comp, hcb, map_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hcb0, mul_one]
  -- Extract a finite set `F_norm` of normaliser representatives covering all lines `{ρ n vW | n ∈ N_G(T)}`.
  have hfin_N : ∃ F_norm : Finset (WithConv (A →ₐ[k] k)),
      (∀ n ∈ F_norm, Ideal.comap (conjAlgEquiv n).toRingHom I_T = I_T) ∧
      ∀ n : WithConv (A →ₐ[k] k), Ideal.comap (conjAlgEquiv n).toRingHom I_T = I_T →
        ∃ n₀ ∈ F_norm, ∃ c : k, c ≠ 0 ∧ ρ.toAutHom n vW = c • ρ.toAutHom n₀ vW := by
    have hfinQ := finite_normaliser_quot_centraliser I_T eT
    let Npts := (normaliserScheme k A I_T).pointsSubgroup (baseSpec k)
    let Cpts := (centraliserScheme k A I_T).pointsSubgroup (baseSpec k)
    let Csub : Subgroup Npts := Cpts.subgroupOf Npts
    have _ : Fintype (Npts ⧸ Csub) := Fintype.ofFinite _
    let pick : (Npts ⧸ Csub) → WithConv (A →ₐ[k] k) := fun q =>
      (affinePointsEquiv (R := k) (A := A) (T := k)).symm (Quotient.out q).1
    have hpick_norm : ∀ q : Npts ⧸ Csub, Ideal.comap (conjAlgEquiv (pick q)).toRingHom I_T = I_T := by
      intro q
      have hqN : KillsIdeal k A (normaliserIdeal k A I_T) (pick q) := by
        have hmem : (Quotient.out q).1 ∈ (normaliserScheme k A I_T).pointsSubgroup (baseSpec k) :=
          (Quotient.out q).2
        have h2 : (affinePointsEquiv (R := k) (A := A) (T := k)) (pick q) = (Quotient.out q).1 :=
          (affinePointsEquiv (R := k) (A := A) (T := k)).apply_symm_apply _
        rw [← h2] at hmem
        exact (affinePointsEquiv_mem_ofHopfIdeal_iff (normaliserIdeal k A I_T) (pick q)).mp hmem
      have hiff := (killsIdeal_normaliserIdeal_kPoints_iff k A I_T (pick q)).mp hqN
      have hI_dom : IsDomain (A ⧸ Ideal.comap (conjAlgEquiv (pick q)).toRingHom I_T) :=
        (conj_hopfIdeal_properties (pick q) I_T).2.1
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
      ext a
      rw [hnil_iff _ a, hnil_iff I_T a]
      constructor
      · intro h x hx
        exact h x (((conj_hopfIdeal_properties (pick q) I_T).2.2.2.1 x).mpr (hiff x hx).2)
      · intro h x hx
        have hconj := ((conj_hopfIdeal_properties (pick q) I_T).2.2.2.1 x).mp hx
        have hxT : KillsIdeal k A I_T x := by
          have h1 := (hiff ((pick q)⁻¹ * x * pick q) hconj).1
          have hgrp : pick q * ((pick q)⁻¹ * x * pick q) * (pick q)⁻¹ = x := by group
          rwa [hgrp] at h1
        exact h x hxT
    refine ⟨Finset.univ.image pick, ?_, ?_⟩
    · intro x hx
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
      exact hpick_norm q
    · intro n hn_T
      have hn_N : KillsIdeal k A (normaliserIdeal k A I_T) n := by
        rw [killsIdeal_normaliserIdeal_kPoints_iff]
        intro y hy
        constructor
        · have h1 := (conj_hopfIdeal_properties n I_T).2.2.2.1 (n * y * n⁻¹)
          rw [hn_T] at h1
          have hgrp : n⁻¹ * (n * y * n⁻¹) * n = y := by group
          rw [hgrp] at h1
          exact h1.mpr hy
        · have h1 := (conj_hopfIdeal_properties n I_T).2.2.2.1 y
          rw [hn_T] at h1
          exact h1.mp hy
      let nP : Npts := ⟨affinePointsEquiv (R := k) (A := A) (T := k) n, by
        exact (affinePointsEquiv_mem_ofHopfIdeal_iff (normaliserIdeal k A I_T) n).mpr hn_N⟩
      let q : Npts ⧸ Csub := QuotientGroup.mk nP
      refine ⟨pick q, Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩, ?_⟩
      have hrel : (Quotient.out q)⁻¹ * nP ∈ Csub := by
        have hmk : QuotientGroup.mk (s := Csub) (Quotient.out q) = q := Quotient.out_eq q
        exact (QuotientGroup.eq.mp hmk)
      have hC_kill : KillsIdeal k A (centraliserIdeal k A I_T) ((pick q)⁻¹ * n) := by
        have hmem : ((Quotient.out q)⁻¹ * nP).1 ∈
            (ClosedSubgroupScheme.ofHopfIdeal k A (centraliserIdeal k A I_T)).pointsSubgroup (baseSpec k) := hrel
        have h2 : (affinePointsEquiv (R := k) (A := A) (T := k)) ((pick q)⁻¹ * n) = ((Quotient.out q)⁻¹ * nP).1 := by
          rw [map_mul, map_inv]
          change ((affinePointsEquiv (R := k) (A := A) (T := k)) (pick q))⁻¹ * nP.1 = _
          rw [(affinePointsEquiv (R := k) (A := A) (T := k)).apply_symm_apply]; rfl
        rw [← h2] at hmem
        exact (affinePointsEquiv_mem_ofHopfIdeal_iff (centraliserIdeal k A I_T) _).mp hmem
      have hB₀_kill : KillsIdeal k A I_B₀ ((pick q)⁻¹ * n) :=
        fun a ha => hC_kill a (centraliser_maximalTorus_le_borel I_T hT I_B₀ hB₀ hB₀T ha)
      obtain ⟨c, hc0, hc⟩ := hB₀_stab_vW ((pick q)⁻¹ * n) hB₀_kill
      refine ⟨c, hc0, ?_⟩
      have h1 := congrArg (ρ.toAutHom (pick q)) hc
      rw [map_smul, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] at h1
      exact h1
  obtain ⟨F_norm, hF_norm_T, hF_norm_cov⟩ := hfin_N
  -- Step 4: Choose a separating cocharacter `ℓ`, find the unique minimal-weight index `i₀ : Fin d`,
  -- and prove `e_{i₀} := Pi.single i₀ 1 ∈ O`.
  obtain ⟨ℓ, hℓ_sep⟩ := exists_separating_cochar_vec wt
  let wDeg : Fin d → ℤ := fun i => ∑ s : Fin r, (wt i).down s * ℓ s
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hne : vW ≠ 0 := hO_cl.ne_zero vW ⟨1, 1, one_ne_zero, by rw [one_smul, map_one]; rfl⟩
    apply hne; ext i; exact absurd i.2 (by omega)
  have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  let m_min : ℤ := Finset.univ.inf' huniv_ne wDeg
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_mem_eq_inf' huniv_ne wDeg
  have hwDeg_ge : ∀ i : Fin d, m_min ≤ wDeg i := fun i => Finset.inf'_le wDeg (Finset.mem_univ i)
  -- Construct the 1-parameter subgroup `lam : kˣ → T(k)` for `ℓ`.
  let χlam : kˣ → (Multiplicative (DiagM r) →* k) := fun t =>
    { toFun := fun m => (t : k) ^ (∑ s : Fin r, (Multiplicative.toAdd m).down s * ℓ s)
      map_one' := by simp
      map_mul' := fun m₁ m₂ => by
        simp only [toAdd_mul, ULift.add_down, Pi.add_apply, add_mul, Finset.sum_add_distrib,
          zpow_add₀ t.ne_zero] }
  let tMlam : kˣ → WithConv (DiagHopf k (DiagM r) →ₐ[k] k) := fun t =>
    WithConv.toConv (AddMonoidAlgebra.lift k k (DiagM r) (χlam t))
  let lam : kˣ → WithConv (A →ₐ[k] k) := fun t => kPointsPullHom (k := k) φT (tMlam t)
  have hlam_T : ∀ t : kˣ, KillsIdeal k A I_T (lam t) := fun t a ha => by
    change (tMlam t).ofConv (eT (Ideal.Quotient.mk I_T a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
  have hlam_χ : ∀ (t : kˣ) (i : Fin d), χT (wt i) (lam t) = (t : k) ^ (wDeg i) := fun t i => by
    dsimp only [χT]
    rw [dite_eq_left (hlam_T t)]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (eT.symm (AddMonoidAlgebra.single (wt i) (1 : k)))
    rw [← ha]
    change (tMlam t).ofConv (eT (Ideal.Quotient.mk I_T a)) = _
    rw [ha, eT.apply_symm_apply]
    change AddMonoidAlgebra.lift k k (DiagM r) (χlam t) (AddMonoidAlgebra.single (wt i) (1 : k)) = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    rfl
  have hO_scale : ∀ (t : kˣ) (u : Fin d → k), u ∈ O → (fun i => (t : k) ^ (wDeg i) * u i) ∈ O := fun t u hu => by
    have heq : (fun i => (t : k) ^ (wDeg i) * u i) = ρ.toAutHom (lam t) u := funext fun i => by
      rw [hT_diag (lam t) (hlam_T t) u i, hlam_χ t i]
    rw [heq]; exact hO_inv (lam t) u hu
  -- Show that for every `u ∈ O`, its minimal-weight projection `u_min` lies in a SINGLE line `k · w_min`.
  let projMin : (Fin d → k) → (Fin d → k) := fun u i => if wDeg i = m_min then u i else 0
  let F_min : Finset (WithConv (A →ₐ[k] k)) :=
    F_norm.filter (fun n₀ => projMin (ρ.toAutHom n₀ vW) = ρ.toAutHom n₀ vW ∧ ρ.toAutHom n₀ vW ≠ 0)
  have hprojMin_O : ∀ u ∈ O, projMin u ≠ 0 → ∃ n₀ ∈ F_min, ∃ c : k, c ≠ 0 ∧
      projMin u = c • ρ.toAutHom n₀ vW := fun u hu hne => by
    have hmem : projMin u ∈ O :=
      min_weight_proj_mem_of_isProjectiveClosed hO_cl wDeg m_min hO_scale hu
        (fun i _ => hwDeg_ge i) hne
    have hfixT : ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t →
        ∃ c : k, c ≠ 0 ∧ ρ.toAutHom t (projMin u) = c • projMin u := fun t ht => by
      have hχne : χT (wt i₀) t ≠ 0 := by
        have h1 := hT_diag t ht (Pi.single i₀ 1) i₀
        have ht_inv : KillsIdeal k A I_T t⁻¹ := fun a ha => by
          change t.ofConv (HopfAlgebra.antipode k a) = 0
          exact ht _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
        intro h0
        have h2 := hT_diag t⁻¹ ht_inv (ρ.toAutHom t (Pi.single i₀ 1)) i₀
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
          Pi.single_eq_same] at h2
        rw [h1, h0, zero_mul, mul_zero] at h2
        exact one_ne_zero h2
      refine ⟨χT (wt i₀) t, hχne, funext fun i => ?_⟩
      rw [hT_diag t ht (projMin u) i, Pi.smul_apply, smul_eq_mul]
      dsimp only [projMin]
      split_ifs with hi
      · have hwt : wt i = wt i₀ := (hℓ_sep i i₀).mp (hi.trans hi₀_min)
        rw [hwt]
      · rw [mul_zero, mul_zero]
    obtain ⟨n_elt, c₁, hc₁, hn_T, hneq⟩ := hT_fix_O (projMin u) hmem hfixT
    obtain ⟨n₀, hn₀, c₂, hc₂, hn₀_eq⟩ := hF_norm_cov n_elt hn_T
    have hsc : projMin u = (c₁ * c₂) • ρ.toAutHom n₀ vW := by rw [hneq, hn₀_eq, smul_smul]
    have hc12 : c₁ * c₂ ≠ 0 := mul_ne_zero hc₁ hc₂
    have hn₀_in : n₀ ∈ F_min := by
      refine Finset.mem_filter.mpr ⟨hn₀, ?_, ?_⟩
      · ext i
        have h1 : ρ.toAutHom n₀ vW = (c₁ * c₂)⁻¹ • projMin u := by
          rw [hsc, smul_smul, inv_mul_cancel₀ hc12, one_smul]
        rw [h1]; dsimp only [projMin]
        by_cases hi : wDeg i = m_min
        · simp [hi]
        · simp [hi]
      · intro h0; rw [h0, smul_zero] at hsc; exact hne hsc
    exact ⟨n₀, hn₀_in, c₁ * c₂, hc12, hsc⟩
  -- Deduce using `IsDomain A` that there is a unique minimal-weight index `i_min : Fin d`,
  -- and `Pi.single i_min 1 ∈ O`.
  have hex_n0 : ∃ n₀ ∈ F_min, ∀ g : WithConv (A →ₐ[k] k), ∀ i j : Fin d,
      wDeg i = m_min → wDeg j = m_min →
      ρ.toAutHom g vW i * ρ.toAutHom n₀ vW j - ρ.toAutHom g vW j * ρ.toAutHom n₀ vW i = 0 := by
    by_contra hall; push Not at hall
    let minorA : WithConv (A →ₐ[k] k) → Fin d → Fin d → A := fun n₀ i j =>
      orbitCoord ρ vW i * algebraMap k A (ρ.toAutHom n₀ vW j) -
        orbitCoord ρ vW j * algebraMap k A (ρ.toAutHom n₀ vW i)
    have hminor_eval : ∀ n₀ i j g, g.ofConv (minorA n₀ i j) =
        ρ.toAutHom g vW i * ρ.toAutHom n₀ vW j - ρ.toAutHom g vW j * ρ.toAutHom n₀ vW i := fun n₀ i j g => by
      simp only [minorA, map_sub, map_mul, eval_orbitCoord, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply]
    have hnz : ∀ n₀ ∈ F_min, ∃ a : A, a ≠ 0 ∧ ∀ g : WithConv (A →ₐ[k] k),
        (∃ c : k, c ≠ 0 ∧ projMin (ρ.toAutHom g vW) = c • ρ.toAutHom n₀ vW) → g.ofConv a = 0 := by
      intro n₀ hn₀
      obtain ⟨g, i, j, hi, hj, hne⟩ := hall n₀ hn₀
      refine ⟨minorA n₀ i j, fun h0 => hne (by rw [← hminor_eval n₀ i j g, h0, map_zero]), ?_⟩
      rintro g' ⟨c, _, hc⟩
      rw [hminor_eval n₀ i j g']
      have hi' : ρ.toAutHom g' vW i = c * ρ.toAutHom n₀ vW i := by
        have := congrFun hc i; simpa [projMin, hi] using this
      have hj' : ρ.toAutHom g' vW j = c * ρ.toAutHom n₀ vW j := by
        have := congrFun hc j; simpa [projMin, hj] using this
      rw [hi', hj']; ring
    have horb_i₀_ne : orbitCoord ρ vW i₀ ≠ 0 := by
      intro h0
      have hvan : ∀ u ∈ O, u i₀ = 0 := by
        rintro _ ⟨c, g, _, rfl⟩
        rw [Pi.smul_apply, smul_eq_mul, ← eval_orbitCoord ρ vW g i₀, h0, map_zero, mul_zero]
      have htop : (Pi.single i₀ (1 : k) : Fin d → k) ∈ Submodule.span k O := hO_span.symm ▸ Submodule.mem_top
      have hzero : (Pi.single i₀ (1 : k) : Fin d → k) i₀ = 0 :=
        Submodule.span_induction (p := fun u _ => u i₀ = 0)
          hvan rfl (fun x y _ _ hx hy => by simp [hx, hy]) (fun c x _ hx => by simp [hx]) htop
      rw [Pi.single_eq_same] at hzero; exact one_ne_zero hzero
    let prodA : A := orbitCoord ρ vW i₀ * ∏ n₀ ∈ F_min.attach, (hnz n₀.1 n₀.2).choose
    have hprod_ne : prodA ≠ 0 := by
      refine mul_ne_zero horb_i₀_ne ?_
      rw [Finset.prod_ne_zero_iff]
      intro n₀ _; exact (hnz n₀.1 n₀.2).choose_spec.1
    obtain ⟨φ, hφ⟩ : ∃ φ : A →ₐ[k] k, φ prodA ≠ 0 := by
      by_contra h; push Not at h
      exact hprod_ne (isNilpotent_of_forall_algHom_eq_zero (k := k) h).eq_zero
    have hφ' : φ (orbitCoord ρ vW i₀) * φ (∏ n₀ ∈ F_min.attach, (hnz n₀.1 n₀.2).choose) ≠ 0 := by
      rw [← map_mul]; exact hφ
    let g : WithConv (A →ₐ[k] k) := WithConv.toConv φ
    have hgi₀ : ρ.toAutHom g vW i₀ ≠ 0 := by
      rw [← eval_orbitCoord ρ vW g i₀]
      exact left_ne_zero_of_mul hφ'
    have hproj_ne : projMin (ρ.toAutHom g vW) ≠ 0 := fun h0 => by
      have h1 := congrFun h0 i₀
      change (if wDeg i₀ = m_min then ρ.toAutHom g vW i₀ else 0) = 0 at h1
      exact hgi₀ ((ite_eq_left (show wDeg i₀ = m_min from hi₀_min.symm)).symm.trans h1)
    obtain ⟨n₀, hn₀, c, hc0, hc⟩ := hprojMin_O (ρ.toAutHom g vW) ⟨1, g, one_ne_zero, by rw [one_smul]⟩ hproj_ne
    have hvan : g.ofConv (hnz n₀ hn₀).choose = 0 := (hnz n₀ hn₀).choose_spec.2 g ⟨c, hc0, hc⟩
    apply right_ne_zero_of_mul hφ'
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_attach F_min ⟨n₀, hn₀⟩) hvan
  obtain ⟨n_min, hn_min_F, hn_min_det⟩ := hex_n0
  have hn_min_norm : Ideal.comap (conjAlgEquiv n_min).toRingHom I_T = I_T :=
    hF_norm_T n_min (Finset.mem_filter.mp hn_min_F).1
  let w_min : Fin d → k := ρ.toAutHom n_min vW
  have hw_min_proj : projMin w_min = w_min := (Finset.mem_filter.mp hn_min_F).2.1
  have hw_min_ne : w_min ≠ 0 := (Finset.mem_filter.mp hn_min_F).2.2
  obtain ⟨i_min, hi_min_nz⟩ : ∃ i_min : Fin d, w_min i_min ≠ 0 := by
    by_contra h; push Not at h; exact hw_min_ne (funext h)
  have hi_min_deg : wDeg i_min = m_min := by
    by_contra hne
    have := congrFun hw_min_proj i_min
    simp [projMin, hne] at this
    exact hi_min_nz this.symm
  have hi_min_uniq : ∀ j : Fin d, wDeg j = m_min ↔ j = i_min := fun j => by
    refine ⟨fun hj => ?_, fun h => h ▸ hi_min_deg⟩
    by_contra hne
    have hvan : ∀ u ∈ O, u j * w_min i_min - u i_min * w_min j = 0 := by
      rintro _ ⟨c, g, _, rfl⟩
      have hdet := hn_min_det g j i_min hj hi_min_deg
      change (c * ρ.toAutHom g vW j) * w_min i_min - (c * ρ.toAutHom g vW i_min) * w_min j = 0
      calc (c * ρ.toAutHom g vW j) * w_min i_min - (c * ρ.toAutHom g vW i_min) * w_min j
          = c * (ρ.toAutHom g vW j * w_min i_min - ρ.toAutHom g vW i_min * w_min j) := by ring
        _ = c * 0 := by rw [hdet]
        _ = 0 := mul_zero c
    have htop : (Pi.single j (1 : k) : Fin d → k) ∈ Submodule.span k O := hO_span.symm ▸ Submodule.mem_top
    have hzero : (Pi.single j (1 : k) : Fin d → k) j * w_min i_min -
        (Pi.single j (1 : k) : Fin d → k) i_min * w_min j = 0 :=
      Submodule.span_induction (p := fun u _ => u j * w_min i_min - u i_min * w_min j = 0)
        hvan (by simp) (fun x y _ _ hx hy => by simp only [Pi.add_apply]; linear_combination hx + hy)
        (fun c x _ hx => by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hx) htop
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne), one_mul, zero_mul, sub_zero] at hzero
    exact hi_min_nz hzero
  let e_min : Fin d → k := Pi.single i_min (1 : k)
  have hw_min_eq : w_min = w_min i_min • e_min := funext fun j => by
    simp only [e_min, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hj : j = i_min
    · subst hj; simp
    · rw [ite_eq_right hj, mul_zero]
      have hdeg_ne : wDeg j ≠ m_min := fun h => hj ((hi_min_uniq j).mp h)
      have := congrFun hw_min_proj j
      simpa [projMin, hdeg_ne] using this.symm
  have he_min_O : e_min ∈ O := by
    have hwO : w_min ∈ O := ⟨(1 : k), n_min, one_ne_zero, (one_smul k _).symm⟩
    have hsc := hO_cl.smul_mem (w_min i_min)⁻¹ (inv_ne_zero hi_min_nz) w_min hwO
    have h2 : (w_min i_min)⁻¹ • w_min = e_min :=
      (congrArg ((w_min i_min)⁻¹ • ·) hw_min_eq).trans
        (by rw [smul_smul, inv_mul_cancel₀ hi_min_nz, one_smul])
    rwa [h2] at hsc
  -- Step 5a: Closed dual orbit `O*` in `ℙ(W*)`, `e_star ∈ O*`, and Borel `I_B_star ≤ I_T` stabilising `k · e_star`.
  let e_star : Fin d → k := Pi.single i_min (1 : k)
  have he_star_ne : e_star ≠ 0 := by
    intro h
    have h1 : (Pi.single i_min (1 : k) : Fin d → k) i_min = 0 := congrFun h i_min
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  let Z_star : Set (Fin d → k) := { φ : Fin d → k | φ ≠ 0 }
  have hZ_star_cl : IsProjectiveClosed Z_star :=
    ⟨⟨e_star, he_star_ne⟩, fun _ h => h, fun c hc _ h => smul_ne_zero hc h,
      ⟨∅, fun _ h => by simp [Z_star, h]⟩⟩
  have hZ_star_inv : ∀ (g : WithConv (A →ₐ[k] k)) (φ : Fin d → k), φ ∈ Z_star → ρDual.toAutHom g φ ∈ Z_star := by
    intro g φ hφ h0
    exact hφ ((ρDual.toAutHom g).injective (h0.trans (map_zero _).symm))
  obtain ⟨φ₀, hφ₀_Z, hO_star_cl, _, hO_star_inv⟩ :=
    exists_closed_orbit_of_isProjectiveClosed ρDual hZ_star_cl hZ_star_inv
  let O_star : Set (Fin d → k) :=
    { φ | ∃ (c : k) (g : WithConv (A →ₐ[k] k)), c ≠ 0 ∧ φ = c • ρDual.toAutHom g φ₀ }
  have hφ₁_ex : ∃ φ₁ ∈ O_star, φ₁ i_min ≠ 0 := by
    have hex_u : ∃ u ∈ O, dotProduct φ₀ u ≠ 0 := by
      by_contra h; push Not at h
      obtain ⟨j, hj⟩ : ∃ j : Fin d, φ₀ j ≠ 0 := by
        by_contra h0; push Not at h0; exact hφ₀_Z (funext h0)
      have htop : (Pi.single j (1 : k) : Fin d → k) ∈ Submodule.span k O := hO_span.symm ▸ Submodule.mem_top
      have hzero : dotProduct φ₀ (Pi.single j (1 : k)) = 0 :=
        Submodule.span_induction (p := fun u _ => dotProduct φ₀ u = 0)
          h (by simp [dotProduct])
          (fun x y _ _ hx hy => by simp only [dotProduct_add, hx, hy, add_zero])
          (fun c x _ hx => by simp only [dotProduct_smul, smul_eq_mul, hx, mul_zero]) htop
      rw [dotProduct_single, mul_one] at hzero
      exact hj hzero
    obtain ⟨u, ⟨c, g, hc, rfl⟩, hdot⟩ := hex_u
    have hvW_eq : vW = w_min i_min • ρ.toAutHom n_min⁻¹ e_min := by
      have h1 := congrArg (ρ.toAutHom n_min⁻¹) hw_min_eq
      dsimp only [w_min] at h1
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, map_smul] at h1
      exact h1
    refine ⟨ρDual.toAutHom (g * n_min⁻¹)⁻¹ φ₀, ⟨1, (g * n_min⁻¹)⁻¹, one_ne_zero, by rw [one_smul]⟩, ?_⟩
    intro h0
    apply hdot
    rw [dotProduct_smul, smul_eq_mul, hvW_eq, map_smul, ← mul_apply_eq_comp, ← map_mul,
      dotProduct_smul, smul_eq_mul]
    have hdual := dualComodule_toAutHom_dotProduct ρ (g * n_min⁻¹)⁻¹ φ₀ e_min
    rw [inv_inv] at hdual
    have hL : dotProduct (ρDual.toAutHom (g * n_min⁻¹)⁻¹ φ₀) e_min = 0 := by
      rw [dotProduct_single, mul_one]; exact h0
    rw [← hdual, hL, mul_zero, mul_zero]
  obtain ⟨φ₁, hφ₁_O, hφ₁_ne⟩ := hφ₁_ex
  have hO_star_scale : ∀ (t : kˣ) (φ : Fin d → k), φ ∈ O_star →
      (fun i => (t : k) ^ (wDeg i) * φ i) ∈ O_star := fun t φ hφ => by
    have heq : (fun i => (t : k) ^ (wDeg i) * φ i) = ρDual.toAutHom (lam t⁻¹) φ := funext fun i => by
      rw [hTd_diag (lam t⁻¹) (hlam_T t⁻¹) φ i, hlam_χ t⁻¹ i]
      simp only [Units.val_inv_eq_inv_val, inv_zpow, inv_inv]
    rw [heq]; exact hO_star_inv (lam t⁻¹) φ hφ
  have he_star_O : e_star ∈ O_star := by
    have hproj_ne : projMin φ₁ ≠ 0 := fun h => by
      have := congrFun h i_min; simp [projMin, hi_min_deg] at this; exact hφ₁_ne this
    have hproj_mem : projMin φ₁ ∈ O_star :=
      min_weight_proj_mem_of_isProjectiveClosed hO_star_cl wDeg m_min hO_star_scale hφ₁_O
        (fun i _ => hwDeg_ge i) hproj_ne
    have hproj_eq : projMin φ₁ = φ₁ i_min • e_star := funext fun i => by
      dsimp only [projMin, e_star]
      by_cases hi : i = i_min
      · subst hi; simp [hi_min_deg]
      · have hne : wDeg i ≠ m_min := fun h => hi ((hi_min_uniq i).mp h)
        simp [hne, Pi.single_eq_of_ne hi]
    have hsc := hO_star_cl.smul_mem (φ₁ i_min)⁻¹ (inv_ne_zero hφ₁_ne) _ hproj_mem
    rwa [hproj_eq, smul_smul, inv_mul_cancel₀ hφ₁_ne, one_smul] at hsc
  -- Obtain a Borel subgroup `I_B_star ≤ I_T` stabilising `k · e_star`.
  have hB_star_ex : ∃ I_B_star : Ideal A, IsBorelIdeal k A I_B_star ∧ I_B_star ≤ I_T ∧
      ∀ b : WithConv (A →ₐ[k] k), KillsIdeal k A I_B_star b →
        ∃ c : k, c ≠ 0 ∧ ρDual.toAutHom b e_star = c • e_star := by
    have := hB₀.1
    have := hB₀.2.1
    have _ : Algebra.FiniteType k (A ⧸ I_B₀) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B₀) Ideal.Quotient.mk_surjective
    let mkB₀ : A →ₐc[k] (A ⧸ I_B₀) := Bialgebra.Quotient.mkBialgHom I_B₀
    obtain ⟨φ_fix, hφ_fix_O, hφ_fix_B₀⟩ := borel_fixed_point hB₀.2.2.1
      (comoduleMap ρDual mkB₀) hO_star_cl
      (fun b φ hφ => by rw [comoduleMap_toAutHom]; exact hO_star_inv _ φ hφ)
    -- Express `φ_fix = c_s • ρDual g_s e_star`.
    obtain ⟨c₁, g₁, hc₁, hφ₁_eq⟩ := hφ_fix_O
    obtain ⟨c₂, g₂, hc₂, he_eq⟩ := he_star_O
    let g_s : WithConv (A →ₐ[k] k) := g₁ * g₂⁻¹
    have hφ_fix_eq : φ_fix = (c₁ * c₂⁻¹) • ρDual.toAutHom g_s e_star := by
      rw [hφ₁_eq, he_eq, map_smul, ← mul_apply_eq_comp, ← map_mul,
        show g_s * g₂ = g₁ by dsimp only [g_s]; group, smul_smul, mul_assoc, inv_mul_cancel₀ hc₂, mul_one]
    let I_B₁ : Ideal A := Ideal.comap (conjAlgEquiv g_s⁻¹).toRingHom I_B₀
    have hB₁ : IsBorelIdeal k A I_B₁ := isBorelIdeal_conj hB₀ g_s⁻¹
    have hB₁_stab : ∀ b : WithConv (A →ₐ[k] k), KillsIdeal k A I_B₁ b →
        ∃ c : k, c ≠ 0 ∧ ρDual.toAutHom b e_star = c • e_star := by
      intro b hb
      have hgb : KillsIdeal k A I_B₀ (g_s * b * g_s⁻¹) := by
        have h1 := ((conj_hopfIdeal_properties g_s⁻¹ I_B₀).2.2.2.1 b).mp hb
        simpa using h1
      let bQ : WithConv ((A ⧸ I_B₀) →ₐ[k] k) :=
        WithConv.toConv (Ideal.Quotient.liftₐ I_B₀ (g_s * b * g_s⁻¹).ofConv hgb)
      have hbQ_pull : WithConv.toConv (bQ.ofConv.comp mkB₀.toAlgHom) = g_s * b * g_s⁻¹ := by
        apply WithConv.ofConv_injective; ext a; rfl
      obtain ⟨c, hc0, hcb⟩ := hφ_fix_B₀ bQ
      rw [comoduleMap_toAutHom, hbQ_pull, hφ_fix_eq, map_smul, smul_smul, mul_comm _ (c₁ * c₂⁻¹),
        ← smul_smul] at hcb
      have hsc_ne : c₁ * c₂⁻¹ ≠ 0 := mul_ne_zero hc₁ (inv_ne_zero hc₂)
      have hcb2 := congrArg (fun x => ρDual.toAutHom g_s⁻¹ ((c₁ * c₂⁻¹)⁻¹ • x)) hcb
      simp only [smul_smul, inv_mul_cancel₀ hsc_ne, one_smul, map_smul] at hcb2
      have hL : ρDual.toAutHom g_s⁻¹ (ρDual.toAutHom (g_s * b * g_s⁻¹) (ρDual.toAutHom g_s e_star)) =
          ρDual.toAutHom b e_star := by
        rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
          show g_s⁻¹ * (g_s * b * g_s⁻¹) * g_s = b by group]
      have hR : ρDual.toAutHom g_s⁻¹ (ρDual.toAutHom g_s e_star) = e_star := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
      rw [hL, hR] at hcb2
      refine ⟨c, hc0, hcb2.trans ?_⟩
      congr 1; field_simp
    -- Take the identity component `I_H₀` of `I_H := stabLineHopfIdeal A ρDual e_star`.
    let I_H : Ideal A := stabLineHopfIdeal A ρDual e_star
    have _ : Algebra.FiniteType k (A ⧸ I_H) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H) Ideal.Quotient.mk_surjective
    obtain ⟨hIH₀_hopf, hIH₀_dom, hIH_le_IH₀, _, hIH₀_le_prime⟩ :=
      identityComponentPull_properties (k := k) I_H
    let I_H₀ : Ideal A := Ideal.comap (Ideal.Quotient.mk I_H) (identityComponentIdeal k (A ⧸ I_H))
    have hIH_le_conn : ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        (∀ x : WithConv (A →ₐ[k] k), KillsIdeal k A J x →
          ∃ c : k, c ≠ 0 ∧ ρDual.toAutHom x e_star = c • e_star) →
        I_H₀ ≤ J := fun J _ _ hJstab => by
      have hHJ : I_H ≤ J := fun a ha => by
        have _ : Algebra.FiniteType k (A ⧸ J) :=
          Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
        have hnil : IsNilpotent (Ideal.Quotient.mk J a) :=
          isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => by
            let x : WithConv (A →ₐ[k] k) := WithConv.toConv (ψ.comp (Ideal.Quotient.mkₐ k J))
            have hxJ : KillsIdeal k A J x := fun u hu => by
              change ψ (Ideal.Quotient.mk J u) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hu, map_zero]
            exact (killsIdeal_stabLineHopfIdeal_iff ρDual he_star_ne x).mpr (hJstab x hxJ) a ha
        exact Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
      exact hIH₀_le_prime J hHJ ((Ideal.Quotient.isDomain_iff_prime J).mp inferInstance)
        (fun a ha => Submodule.IsCoideal.counit_eq_zero (I := J.restrictScalars k) ha)
    have := hB₁.1
    have := hB₁.2.1
    have hIH₀_le_B₁ : I_H₀ ≤ I_B₁ := hIH_le_conn I_B₁ hB₁_stab
    have hIH₀_le_T : I_H₀ ≤ I_T := hIH_le_conn I_T fun t ht => by
      have hχne : χT (wt i_min) t ≠ 0 := by
        have ht_inv : KillsIdeal k A I_T t⁻¹ := fun a ha => by
          change t.ofConv (HopfAlgebra.antipode k a) = 0
          exact ht _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
        intro h0
        have h1 := hT_diag t ht (Pi.single i_min 1) i_min
        have h2 := hT_diag t⁻¹ ht_inv (ρ.toAutHom t (Pi.single i_min 1)) i_min
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
          Pi.single_eq_same] at h2
        rw [h1, h0, zero_mul, mul_zero] at h2; exact one_ne_zero h2
      refine ⟨(χT (wt i_min) t)⁻¹, inv_ne_zero hχne, funext fun i => ?_⟩
      rw [hTd_diag t ht e_star i, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = i_min
      · subst hi; simp [e_star]
      · simp [e_star, Pi.single_eq_of_ne hi]
    -- Work inside the connected group `H₀ := A ⧸ I_H₀`.
    let H₀ := A ⧸ I_H₀
    have _ : Algebra.FiniteType k H₀ :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_H₀) Ideal.Quotient.mk_surjective
    -- Helper: pushing ideals `I ≥ I_H₀` down to `H₀` gives bialg-isomorphic quotients.
    have hpush : ∀ (I : Ideal A) [I.IsHopfIdeal k], I_H₀ ≤ I →
        let J : Ideal H₀ := Ideal.map (Ideal.Quotient.mk I_H₀) I
        ∃ (_ : J.IsHopfIdeal k), Nonempty ((H₀ ⧸ J) ≃ₐc[k] (A ⧸ I)) := fun I _ hle => by
      let J : Ideal H₀ := Ideal.map (Ideal.Quotient.mk I_H₀) I
      let π_alg : H₀ →ₐ[k] (A ⧸ I) := Ideal.Quotient.factorₐ k hle
      let π : H₀ →ₐc[k] (A ⧸ I) :=
        { __ := π_alg
          map_smul' := map_smul π_alg
          counit_comp := by
            apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            change Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) =
              Coalgebra.counit (R := k) (Ideal.Quotient.mk I_H₀ a)
            rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
          map_comp_comul := by
            apply LinearMap.ext; intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            simp only [LinearMap.comp_apply]
            change TensorProduct.map π_alg.toLinearMap π_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk I_H₀ a)) =
              Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)
            rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
            have hc : TensorProduct.map π_alg.toLinearMap π_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_H₀).toLinearMap (Ideal.Quotient.mkₐ k I_H₀).toLinearMap =
                TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap := by
              apply TensorProduct.ext'; intro x y; rfl
            exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
      have hkerJ : RingHom.ker π.toAlgHom.toRingHom = J := by
        ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Ideal.Quotient.mk I a = 0 ↔ Ideal.Quotient.mk I_H₀ a ∈ J
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
        constructor
        · exact fun ha => ⟨a, ha, rfl⟩
        · rintro ⟨a', ha', heq⟩
          have hsub : a - a' ∈ I_H₀ := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, heq, sub_self])
          simpa using Ideal.add_mem I (hle hsub) ha'
      have hJ_hopf : J.IsHopfIdeal k := hkerJ ▸ isHopfIdeal_ker_bialgHom π
      let eJ_alg : (H₀ ⧸ J) ≃ₐ[k] (A ⧸ I) :=
        (Ideal.quotientEquivAlgOfEq k hkerJ.symm).trans
          (Ideal.quotientKerAlgEquivOfSurjective (f := π.toAlgHom) (Ideal.Quotient.factor_surjective hle))
      let eJ : (H₀ ⧸ J) ≃ₐc[k] (A ⧸ I) :=
        { __ := eJ_alg
          map_smul' := map_smul eJ_alg
          counit_comp := by
            apply LinearMap.ext; intro z; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) =
              Coalgebra.counit (R := k) (Ideal.Quotient.mk J (Ideal.Quotient.mk I_H₀ a))
            rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
          map_comp_comul := by
            apply LinearMap.ext; intro z; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            simp only [LinearMap.comp_apply]
            change TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk J (Ideal.Quotient.mk I_H₀ a))) =
              Coalgebra.comul (R := k) (Ideal.Quotient.mk I a)
            rw [Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk, Bialgebra.Quotient.comul_mk]
            have hc : TensorProduct.map eJ_alg.toLinearMap eJ_alg.toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap ∘ₗ
                TensorProduct.map (Ideal.Quotient.mkₐ k I_H₀).toLinearMap (Ideal.Quotient.mkₐ k I_H₀).toLinearMap =
                TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap := by
              apply TensorProduct.ext'; intro x y; rfl
            exact LinearMap.congr_fun hc (Coalgebra.comul (R := k) a) }
      exact ⟨hJ_hopf, ⟨eJ⟩⟩
    -- Helper: pulling ideals `K` of `H₀` back to `A` gives bialg-isomorphic quotients.
    have hpull : ∀ (K : Ideal H₀) [K.IsHopfIdeal k],
        let KA : Ideal A := Ideal.comap (Ideal.Quotient.mk I_H₀) K
        ∃ (_ : KA.IsHopfIdeal k), Nonempty ((A ⧸ KA) ≃ₐc[k] (H₀ ⧸ K)) := fun K _ => by
      let KA : Ideal A := Ideal.comap (Ideal.Quotient.mk I_H₀) K
      let φK : A →ₐc[k] (H₀ ⧸ K) := (Bialgebra.Quotient.mkBialgHom K).comp (Bialgebra.Quotient.mkBialgHom I_H₀)
      have hkerKA : RingHom.ker φK.toAlgHom.toRingHom = KA := by ext a; exact Ideal.Quotient.eq_zero_iff_mem
      have hKA_hopf : KA.IsHopfIdeal k := hkerKA ▸ isHopfIdeal_ker_bialgHom φK
      let eKA_alg : (A ⧸ KA) ≃ₐ[k] (H₀ ⧸ K) :=
        (Ideal.quotientEquivAlgOfEq k hkerKA.symm).trans
          (Ideal.quotientKerAlgEquivOfSurjective (f := φK.toAlgHom)
            (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))
      let eKA : (A ⧸ KA) ≃ₐc[k] (H₀ ⧸ K) :=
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
      exact ⟨hKA_hopf, ⟨eKA⟩⟩
    obtain ⟨hJT_hopf, ⟨eJT⟩⟩ := hpush I_T hIH₀_le_T
    obtain ⟨hJB₁_hopf, ⟨eJB₁⟩⟩ := hpush I_B₁ hIH₀_le_B₁
    have hJT_dom : IsDomain (H₀ ⧸ Ideal.map (Ideal.Quotient.mk I_H₀) I_T) :=
      Function.Injective.isDomain eJT.toAlgEquiv.toRingEquiv.toRingHom eJT.injective
    have hJB₁_dom : IsDomain (H₀ ⧸ Ideal.map (Ideal.Quotient.mk I_H₀) I_B₁) :=
      Function.Injective.isDomain eJB₁.toAlgEquiv.toRingEquiv.toRingHom eJB₁.injective
    have hJT_solv : Group.IsSolvable (WithConv ((H₀ ⧸ Ideal.map (Ideal.Quotient.mk I_H₀) I_T) →ₐ[k] k)) :=
      Group.isSolvable_of_injective (kPointsPullHom (k := k) eJT.symm.toBialgHom)
        (fun x y hxy => by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hxy) (eJT z)
          change x.ofConv (eJT.symm (eJT z)) = y.ofConv (eJT.symm (eJT z)) at h1
          simpa using h1)
        (torus_solvable I_T hT.isTorus)
    have hJB₁_solv : Group.IsSolvable (WithConv ((H₀ ⧸ Ideal.map (Ideal.Quotient.mk I_H₀) I_B₁) →ₐ[k] k)) :=
      Group.isSolvable_of_injective (kPointsPullHom (k := k) eJB₁.symm.toBialgHom)
        (fun x y hxy => by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hxy) (eJB₁ z)
          change x.ofConv (eJB₁.symm (eJB₁ z)) = y.ofConv (eJB₁.symm (eJB₁ z)) at h1
          simpa using h1)
        hB₁.2.2.1
    have hJB₁_borel : IsBorelIdeal k H₀ (Ideal.map (Ideal.Quotient.mk I_H₀) I_B₁) := by
      refine ⟨hJB₁_hopf, hJB₁_dom, hJB₁_solv, fun K hKH hKD hKS hKle => ?_⟩
      obtain ⟨hKA_hopf, ⟨eKA⟩⟩ := hpull K
      let KA : Ideal A := Ideal.comap (Ideal.Quotient.mk I_H₀) K
      have hKA_dom : IsDomain (A ⧸ KA) :=
        Function.Injective.isDomain eKA.toAlgEquiv.toRingEquiv.toRingHom eKA.injective
      have hKA_solv : Group.IsSolvable (WithConv ((A ⧸ KA) →ₐ[k] k)) :=
        Group.isSolvable_of_injective (kPointsPullHom (k := k) eKA.symm.toBialgHom)
          (fun x y hxy => by
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hxy) (eKA z)
            change x.ofConv (eKA.symm (eKA z)) = y.ofConv (eKA.symm (eKA z)) at h1
            simpa using h1) hKS
      have hKA_le : KA ≤ I_B₁ := fun a ha => by
        have h1 : Ideal.Quotient.mk I_H₀ a ∈ Ideal.map (Ideal.Quotient.mk I_H₀) I_B₁ := hKle ha
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
        obtain ⟨a', ha', heq⟩ := h1
        have hsub : a - a' ∈ I_H₀ := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, heq, sub_self])
        simpa using Ideal.add_mem I_B₁ (hIH₀_le_B₁ hsub) ha'
      have hKA_eq : KA = I_B₁ := hB₁.2.2.2 KA hKA_solv hKA_le
      apply le_antisymm hKle
      intro z hz; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
      obtain ⟨a', ha', heq⟩ := hz
      have hsub : a - a' ∈ I_H₀ := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, heq, sub_self])
      have ha_B₁ : a ∈ I_B₁ := by simpa using Ideal.add_mem I_B₁ (hIH₀_le_B₁ hsub) ha'
      have ha_KA : a ∈ KA := hKA_eq.symm ▸ ha_B₁
      exact ha_KA
    -- Find a Borel ideal `J_B ≤ J_T` of `H₀`, conjugate it to `J_B₁` for dimension, and pull back to `A`.
    obtain ⟨J_B, hJB_borel, hJB_le_JT⟩ := exists_borelIdeal_le_of_solvable (k := k) (A := H₀)
      (Ideal.map (Ideal.Quotient.mk I_H₀) I_T) hJT_solv
    have hJB_hopf : J_B.IsHopfIdeal k := hJB_borel.1
    have hJB_dom : IsDomain (H₀ ⧸ J_B) := hJB_borel.2.1
    obtain ⟨h_c, hh_c⟩ := borelIdeals_conjugate hJB_borel hJB₁_borel
    have hJB_dim : algDim (H₀ ⧸ J_B) = algDim (A ⧸ I_B₁) := by
      have h1 := (conj_hopfIdeal_properties h_c J_B).2.2.1
      rw [hh_c] at h1
      rw [← h1, algDim_eq_of_ringEquiv eJB₁.toAlgEquiv.toRingEquiv]
    obtain ⟨hIBs_hopf, ⟨eIBs⟩⟩ := hpull J_B
    let I_B_star : Ideal A := Ideal.comap (Ideal.Quotient.mk I_H₀) J_B
    have hIBs_dom : IsDomain (A ⧸ I_B_star) :=
      Function.Injective.isDomain eIBs.toAlgEquiv.toRingEquiv.toRingHom eIBs.injective
    have hIBs_solv : Group.IsSolvable (WithConv ((A ⧸ I_B_star) →ₐ[k] k)) :=
      Group.isSolvable_of_injective (kPointsPullHom (k := k) eIBs.symm.toBialgHom)
        (fun x y hxy => by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
          have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv hxy) (eIBs z)
          change x.ofConv (eIBs.symm (eIBs z)) = y.ofConv (eIBs.symm (eIBs z)) at h1
          simpa using h1) hJB_borel.2.2.1
    have hIBs_le_T : I_B_star ≤ I_T := fun a ha => by
      have h1 : Ideal.Quotient.mk I_H₀ a ∈ Ideal.map (Ideal.Quotient.mk I_H₀) I_T := hJB_le_JT ha
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
      obtain ⟨a', ha', heq⟩ := h1
      have hsub : a - a' ∈ I_H₀ := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, heq, sub_self])
      simpa using Ideal.add_mem I_T (hIH₀_le_T hsub) ha'
    have hIBs_dim : algDim (A ⧸ I_B_star) = algDim (A ⧸ I_B₁) := by
      rw [algDim_eq_of_ringEquiv eIBs.toAlgEquiv.toRingEquiv, hJB_dim]
    have hIBs_borel : IsBorelIdeal k A I_B_star := by
      refine ⟨hIBs_hopf, hIBs_dom, hIBs_solv, fun K hKH hKD hKS hKle => ?_⟩
      obtain ⟨K', hK'_borel, hK'_le_K⟩ := exists_borelIdeal_le_of_solvable (k := k) (A := A) K hKS
      have hK'_hopf : K'.IsHopfIdeal k := hK'_borel.1
      have hK'_dom : IsDomain (A ⧸ K') := hK'_borel.2.1
      obtain ⟨gK, hgK⟩ := borelIdeals_conjugate hK'_borel hB₁
      have hK'_dim : algDim (A ⧸ K') = algDim (A ⧸ I_B_star) := by
        have h1 := (conj_hopfIdeal_properties gK K').2.2.1
        rw [hgK] at h1; rw [← h1, hIBs_dim]
      have _ : Algebra.FiniteType k (A ⧸ K') :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k K') Ideal.Quotient.mk_surjective
      have hK'_le_s : K' ≤ I_B_star := hK'_le_K.trans hKle
      have hK'_eq : K' = I_B_star := by
        by_contra hne
        let Jbar : Ideal (A ⧸ K') := Ideal.map (Ideal.Quotient.mk K') I_B_star
        have hJb_ne_bot : Jbar ≠ ⊥ := fun hbot => hne (le_antisymm hK'_le_s fun a ha => by
          have hm : Ideal.Quotient.mk K' a ∈ Jbar := Ideal.mem_map_of_mem _ ha
          rw [hbot] at hm; exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hm))
        have hJb_ne_top : Jbar ≠ ⊤ := fun htop => by
          have h1 : (1 : A ⧸ K') ∈ Jbar := htop ▸ Submodule.mem_top
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
          obtain ⟨a, ha, ha1⟩ := h1
          have hsub : a - 1 ∈ K' := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, ha1, sub_self])
          exact (Ideal.Quotient.nontrivial_iff.mp inferInstance)
            (Ideal.eq_top_of_isUnit_mem I_B_star (by simpa using Ideal.sub_mem I_B_star ha (hK'_le_s hsub)) isUnit_one)
        have hlt := algDim_quotient_lt_of_ne_bot (k := k) (A := A ⧸ K') hJb_ne_bot hJb_ne_top
        rw [algDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hK'_le_s)] at hlt
        omega
      exact le_antisymm hKle (hK'_eq ▸ hK'_le_K)
    refine ⟨I_B_star, hIBs_borel, hIBs_le_T, fun b hb => ?_⟩
    have hb_H : KillsIdeal k A I_H b := fun a ha => hb a (by
      have ha0 : a ∈ I_H₀ := hIH_le_IH₀ ha
      change Ideal.Quotient.mk I_H₀ a ∈ J_B
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha0]; exact J_B.zero_mem)
    exact (killsIdeal_stabLineHopfIdeal_iff ρDual he_star_ne b).mp hb_H
  obtain ⟨I_B_star, hB_star, hB_star_T, hB_star_stab⟩ := hB_star_ex
  have hB_star_hopf : I_B_star.IsHopfIdeal k := hB_star.1
  have hB_star_dom : IsDomain (A ⧸ I_B_star) := hB_star.2.1
  -- Step 5b(1): For every `n ∈ N_G(T)`, `I_U` fixes `φ_n := ρDual n e_star` pointwise.
  have hU_fix_dual : ∀ n : WithConv (A →ₐ[k] k), Ideal.comap (conjAlgEquiv n).toRingHom I_T = I_T →
      ∀ u : WithConv (A →ₐ[k] k), KillsIdeal k A I_U u →
        ρDual.toAutHom u (ρDual.toAutHom n e_star) = ρDual.toAutHom n e_star := by
    intro n hn_T u hu
    let I_B_n : Ideal A := Ideal.comap (conjAlgEquiv n).toRingHom I_B_star
    have hBn_borel : IsBorelIdeal k A I_B_n := isBorelIdeal_conj hB_star n
    have hBn_T : I_B_n ≤ I_T := fun a ha => by
      rw [← hn_T]; exact hB_star_T ha
    have hBn_U : I_B_n ≤ I_U := hU_le I_B_n hBn_borel hBn_T
    have hu_Bn : KillsIdeal k A I_B_n u := fun a ha => hu a (hBn_U ha)
    have hconj_u : KillsIdeal k A I_B_star (n⁻¹ * u * n) :=
      ((conj_hopfIdeal_properties n I_B_star).2.2.2.1 u).mp hu_Bn
    obtain ⟨c, _, hc⟩ := hB_star_stab (n⁻¹ * u * n) hconj_u
    have heig : ρDual.toAutHom u (ρDual.toAutHom n e_star) = c • ρDual.toAutHom n e_star := by
      have h1 := congrArg (ρDual.toAutHom n) hc
      rw [map_smul] at h1
      have hL : ρDual.toAutHom n (ρDual.toAutHom (n⁻¹ * u * n) e_star) =
          ρDual.toAutHom u (ρDual.toAutHom n e_star) := by
        rw [← mul_apply_eq_comp, ← map_mul, show n * (n⁻¹ * u * n) = u * n by group,
          map_mul, mul_apply_eq_comp]
      rwa [hL] at h1
    have hne : ρDual.toAutHom n e_star ≠ 0 := fun h0 =>
      he_star_ne ((ρDual.toAutHom n).injective (h0.trans (map_zero _).symm))
    have hc1 : c = 1 := isUnipotent_eigenvalue_eq_one I_U hU_unip ρDual u hu _ hne c heig
    rw [heig, hc1, one_smul]
  have hU_dot_inv : ∀ n : WithConv (A →ₐ[k] k), Ideal.comap (conjAlgEquiv n).toRingHom I_T = I_T →
      ∀ u : WithConv (A →ₐ[k] k), KillsIdeal k A I_U u → ∀ x : Fin d → k,
        dotProduct (ρDual.toAutHom n e_star) (ρ.toAutHom u x) = dotProduct (ρDual.toAutHom n e_star) x := by
    intro n hn_T u hu x
    have hu_inv : KillsIdeal k A I_U u⁻¹ := fun a ha => by
      change u.ofConv (HopfAlgebra.antipode k a) = 0
      exact hu _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
    have h1 := dualComodule_toAutHom_dotProduct ρ u⁻¹ (ρDual.toAutHom n e_star) (ρ.toAutHom u x)
    rw [hU_fix_dual n hn_T u⁻¹ hu_inv, inv_inv] at h1
    -- Use `dualComodule_dotProduct_invariant` directly.
    have h2 := dualComodule_dotProduct_invariant ρ u (ρDual.toAutHom n e_star) x
    rwa [hU_fix_dual n hn_T u hu] at h2
  -- Step 5b(2): `N_G(T)`-covering property: for every `y ∈ O`, some `n ∈ N_G(T)` has `φ_n ⬝ᵥ y ≠ 0`.
  have hN_cover : ∀ y ∈ O, ∃ n : WithConv (A →ₐ[k] k),
      Ideal.comap (conjAlgEquiv n).toRingHom I_T = I_T ∧
      dotProduct (ρDual.toAutHom n e_star) y ≠ 0 := by
    intro y hy
    have hy_ne : y ≠ 0 := hO_cl.ne_zero y hy
    let suppY : Finset (Fin d) := Finset.univ.filter (fun i => y i ≠ 0)
    have hsupp_ne : suppY.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hy_ne; ext i
      by_contra hni
      have hm : i ∈ suppY := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩
      rw [h] at hm; exact Finset.notMem_empty i hm
    let m_y : ℤ := suppY.inf' hsupp_ne wDeg
    obtain ⟨i_y, hi_y_mem, hi_y_deg⟩ := Finset.exists_mem_eq_inf' hsupp_ne wDeg
    have hi_y_nz : y i_y ≠ 0 := (Finset.mem_filter.mp hi_y_mem).2
    let y_min : Fin d → k := fun i => if wDeg i = m_y then y i else 0
    have hy_min_ne : y_min ≠ 0 := fun h0 => by
      have h1 := congrFun h0 i_y
      change (if wDeg i_y = m_y then y i_y else 0) = 0 at h1
      exact hi_y_nz ((ite_eq_left (show wDeg i_y = m_y from hi_y_deg.symm)).symm.trans h1)
    have hy_min_O : y_min ∈ O :=
      min_weight_proj_mem_of_isProjectiveClosed hO_cl wDeg m_y hO_scale hy
        (fun i hi => Finset.inf'_le wDeg (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) hy_min_ne
    have hy_min_T : ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I_T t →
        ∃ c : k, c ≠ 0 ∧ ρ.toAutHom t y_min = c • y_min := fun t ht => by
      have hχne : χT (wt i_y) t ≠ 0 := by
        have ht_inv : KillsIdeal k A I_T t⁻¹ := fun a ha => by
          change t.ofConv (HopfAlgebra.antipode k a) = 0
          exact ht _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
        intro h0
        have h1 := hT_diag t ht (Pi.single i_y 1) i_y
        have h2 := hT_diag t⁻¹ ht_inv (ρ.toAutHom t (Pi.single i_y 1)) i_y
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
          Pi.single_eq_same] at h2
        rw [h1, h0, zero_mul, mul_zero] at h2; exact one_ne_zero h2
      refine ⟨χT (wt i_y) t, hχne, funext fun i => ?_⟩
      rw [hT_diag t ht y_min i, Pi.smul_apply, smul_eq_mul]
      dsimp only [y_min]
      split_ifs with hi
      · rw [(hℓ_sep i i_y).mp (hi.trans hi_y_deg)]
      · rw [mul_zero, mul_zero]
    obtain ⟨n₁, c₁, hc₁, hn₁_T, hy_min_eq⟩ := hT_fix_O y_min hy_min_O hy_min_T
    let n : WithConv (A →ₐ[k] k) := n₁ * n_min⁻¹
    have hn_T : Ideal.comap (conjAlgEquiv n).toRingHom I_T = I_T := by
      have hcomp : ∀ u : A, conjAlgEquiv n u = conjAlgEquiv n_min⁻¹ (conjAlgEquiv n₁ u) := fun u => by
        have hnil : IsNilpotent (conjAlgEquiv n u - conjAlgEquiv n_min⁻¹ (conjAlgEquiv n₁ u)) :=
          isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => by
            let x : WithConv (A →ₐ[k] k) := WithConv.toConv φ
            rw [map_sub, sub_eq_zero]
            have h1 := AlgHom.congr_fun (comp_conjAlgEquiv x n) u
            have h2 := AlgHom.congr_fun (comp_conjAlgEquiv x n_min⁻¹) (conjAlgEquiv n₁ u)
            have h3 := AlgHom.congr_fun (comp_conjAlgEquiv (n_min⁻¹ * x * n_min) n₁) u
            change (x.ofConv.comp (conjAlgEquiv n).toAlgHom) u =
              (x.ofConv.comp (conjAlgEquiv n_min⁻¹).toAlgHom) (conjAlgEquiv n₁ u)
            rw [h1, h2]
            change _ = ((n_min⁻¹ * x * n_min⁻¹⁻¹).ofConv.comp (conjAlgEquiv n₁).toAlgHom) u
            rw [inv_inv, h3]
            have hgrp : n * x * n⁻¹ = n₁ * (n_min⁻¹ * x * n_min) * n₁⁻¹ := by dsimp only [n]; group
            rw [hgrp]
        exact sub_eq_zero.mp hnil.eq_zero
      have hmin_inv : Ideal.comap (conjAlgEquiv n_min⁻¹).toRingHom I_T = I_T := by
        ext a
        have h1 := SetLike.ext_iff.mp hn_min_norm (conjAlgEquiv n_min⁻¹ a)
        change conjAlgEquiv n_min (conjAlgEquiv n_min⁻¹ a) ∈ I_T ↔ conjAlgEquiv n_min⁻¹ a ∈ I_T at h1
        rw [conjAlgEquiv_apply_inv] at h1
        exact h1.symm
      ext a
      change conjAlgEquiv n a ∈ I_T ↔ a ∈ I_T
      rw [hcomp a]
      exact (SetLike.ext_iff.mp hmin_inv (conjAlgEquiv n₁ a)).trans (SetLike.ext_iff.mp hn₁_T a)
    refine ⟨n, hn_T, ?_⟩
    let φ_n : Fin d → k := ρDual.toAutHom n e_star
    have hdot_min : dotProduct φ_n y_min ≠ 0 := by
      dsimp only [φ_n]
      rw [dualComodule_toAutHom_dotProduct, hy_min_eq, map_smul, dotProduct_smul, smul_eq_mul]
      have hact : ρ.toAutHom n⁻¹ (ρ.toAutHom n₁ vW) = w_min := by
        dsimp only [n, w_min]
        rw [← mul_apply_eq_comp, ← map_mul, show (n₁ * n_min⁻¹)⁻¹ * n₁ = n_min by group]
      rw [hact, dotProduct_comm, dotProduct_single, mul_one]
      exact mul_ne_zero hc₁ hi_min_nz
    -- Since `φ_n` is a `T`-eigenvector, every `i` with `φ_n i ≠ 0` has `wDeg i = m_y`,
    -- so `dotProduct φ_n y = dotProduct φ_n y_min ≠ 0`.
    obtain ⟨i₁, hi₁_nz⟩ : ∃ i₁ : Fin d, φ_n i₁ * y_min i₁ ≠ 0 := by
      by_contra h; push Not at h
      exact hdot_min (Finset.sum_eq_zero fun i _ => h i)
    have hi₁_φ : φ_n i₁ ≠ 0 := left_ne_zero_of_mul hi₁_nz
    have hi₁_deg : wDeg i₁ = m_y := by
      by_contra hne
      have h0 : y_min i₁ = 0 := by simp [y_min, hne]
      exact right_ne_zero_of_mul hi₁_nz h0
    have hφ_supp : ∀ i : Fin d, φ_n i ≠ 0 → wDeg i = m_y := by
      intro i hi_φ
      have hlam_eq : ∀ s : kˣ, (s : k) ^ (-wDeg i) = (s : k) ^ (-wDeg i₁) := fun s => by
        have hconj_T : KillsIdeal k A I_T (n⁻¹ * lam s * n) :=
          ((conj_hopfIdeal_properties n I_T).2.2.2.1 (lam s)).mp (by rw [hn_T]; exact hlam_T s)
        have hact_φ : ρDual.toAutHom (lam s) φ_n = (χT (wt i_min) (n⁻¹ * lam s * n))⁻¹ • φ_n := by
          dsimp only [φ_n]
          have h1 : ρDual.toAutHom (lam s) (ρDual.toAutHom n e_star) =
              ρDual.toAutHom n (ρDual.toAutHom (n⁻¹ * lam s * n) e_star) := by
            rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
              show lam s * n = n * (n⁻¹ * lam s * n) by group]
          rw [h1]
          have h2 : ρDual.toAutHom (n⁻¹ * lam s * n) e_star =
              (χT (wt i_min) (n⁻¹ * lam s * n))⁻¹ • e_star := funext fun j => by
            rw [hTd_diag _ hconj_T e_star j, Pi.smul_apply, smul_eq_mul]
            by_cases hj : j = i_min
            · subst hj; simp [e_star]
            · simp [e_star, Pi.single_eq_of_ne hj]
          rw [h2, map_smul]
        have hcoord : ∀ j : Fin d, (s : k) ^ (-wDeg j) * φ_n j =
            (χT (wt i_min) (n⁻¹ * lam s * n))⁻¹ * φ_n j := fun j => by
          have hL := hTd_diag (lam s) (hlam_T s) φ_n j
          rw [hlam_χ s j, ← zpow_neg] at hL
          have hR := congrFun hact_φ j
          rw [Pi.smul_apply, smul_eq_mul] at hR
          exact hL.symm.trans hR
        have hci := mul_right_cancel₀ hi_φ (hcoord i)
        have hci₁ := mul_right_cancel₀ hi₁_φ (hcoord i₁)
        exact hci.trans hci₁.symm
      rw [← hi₁_deg]
      by_contra hne
      let D : ℕ := (wDeg i₁ - wDeg i).natAbs
      have hD_pos : 0 < D := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
      let p : Polynomial k := Polynomial.X ^ D - 1
      have hp_ne : p ≠ 0 := by
        have h0 := Polynomial.X_pow_sub_C_ne_zero hD_pos (1 : k)
        rw [Polynomial.C_1] at h0
        exact h0
      have hp_van : ∀ c : k, c ≠ 0 → p.eval c = 0 := fun c hc => by
        let s : kˣ := Units.mk0 c hc
        have h1 := hlam_eq s
        have h2 : (s : k) ^ (wDeg i₁ - wDeg i) = 1 := by
          have hs0 : (s : k) ≠ 0 := s.ne_zero
          rw [sub_eq_add_neg, zpow_add₀ hs0, h1, ← zpow_add₀ hs0, add_neg_cancel, zpow_zero]
        have h3 : c ^ D = 1 := by
          rcases Int.natAbs_eq (wDeg i₁ - wDeg i) with hpos | hneg
          · have : ((D : ℤ)) = wDeg i₁ - wDeg i := hpos.symm
            rw [← zpow_natCast, this]; exact h2
          · have : (-(D : ℤ)) = wDeg i₁ - wDeg i := by omega
            have h4 : (c ^ D)⁻¹ = 1 := by
              rw [← zpow_natCast, ← zpow_neg, this]; exact h2
            exact inv_eq_one.mp h4
        simp [p, h3]
      have hinf : Set.Infinite {c : k | c ≠ 0} := (Set.finite_singleton (0 : k)).infinite_compl
      have hsub : {c : k | c ≠ 0} ⊆ (p.roots.toFinset : Set k) := fun c hc =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (hp_van c hc))
      exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)
    have hdot_eq : dotProduct φ_n y = dotProduct φ_n y_min := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : φ_n i = 0
      · simp [hi]
      · simp [y_min, hφ_supp i hi]
    rw [hdot_eq]; exact hdot_min
  -- Step 5b(3): Finale — for every `g ∈ G(k)`, `I_U` fixes `x₀ := ρ g vW` pointwise.
  intro g
  let x₀ : Fin d → k := ρ.toAutHom g vW
  have hx₀_O : x₀ ∈ O := ⟨1, g, one_ne_zero, by simp [x₀]⟩
  have hU_fix_x₀ : ∀ u : WithConv (A →ₐ[k] k), KillsIdeal k A I_U u → ρ.toAutHom u x₀ = x₀ := by
    -- Build the projective Zariski closure `Z_U` of `{ c • ρ u x₀ | c ≠ 0, u ∈ U(k) }`.
    let F_U : Set (MvPolynomial (Fin d) k) :=
      { f | ∀ (c : k), c ≠ 0 → ∀ u : WithConv (A →ₐ[k] k), KillsIdeal k A I_U u →
          MvPolynomial.eval (c • ρ.toAutHom u x₀) f = 0 }
    let Z_U : Set (Fin d → k) :=
      { z : Fin d → k | z ≠ 0 ∧ ∀ f ∈ F_U, MvPolynomial.eval z f = 0 }
    have hx₀_Z : x₀ ∈ Z_U := ⟨hO_cl.ne_zero x₀ hx₀_O, fun f hf => by
      have h1 := hf 1 one_ne_zero 1 (fun a ha => Submodule.IsCoideal.counit_eq_zero (I := I_U.restrictScalars k) ha)
      simpa using h1⟩
    have hZ_U_cl : IsProjectiveClosed Z_U := by
      refine ⟨⟨x₀, hx₀_Z⟩, fun _ h => h.1, fun c hc z hz => ⟨smul_ne_zero hc hz.1, fun f hf => ?_⟩,
        ⟨F_U, fun z hz => ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩⟩⟩
      let fc : MvPolynomial (Fin d) k := MvPolynomial.aeval (fun i => MvPolynomial.C c * MvPolynomial.X i) f
      have hfc_eval : ∀ v : Fin d → k, MvPolynomial.eval v fc = MvPolynomial.eval (c • v) f := fun v => by
        have hcomp : (MvPolynomial.aeval v).comp
            (MvPolynomial.aeval (fun i => MvPolynomial.C c * MvPolynomial.X i)) =
            MvPolynomial.aeval (c • v) := by
          apply MvPolynomial.algHom_ext; intro i; simp
        exact AlgHom.congr_fun hcomp f
      have hfc_mem : fc ∈ F_U := fun c' hc' u hu => by
        rw [hfc_eval, smul_smul]; exact hf (c * c') (mul_ne_zero hc hc') u hu
      rw [← hfc_eval]; exact hz.2 fc hfc_mem
    have hZ_U_sub_O : Z_U ⊆ O := by
      obtain ⟨F_O, hF_O⟩ := hO_cl.exists_polys
      intro z hz
      rw [hF_O z hz.1]
      intro f hf
      refine hz.2 f fun c hc u hu => ?_
      have hmem : c • ρ.toAutHom u x₀ ∈ O := hO_cl.smul_mem c hc _ (hO_inv u x₀ hx₀_O)
      exact (hF_O _ (hO_cl.ne_zero _ hmem)).mp hmem f hf
    have hZ_U_inv : ∀ u₀ : WithConv (A →ₐ[k] k), KillsIdeal k A I_U u₀ →
        ∀ z ∈ Z_U, ρ.toAutHom u₀ z ∈ Z_U := by
      intro u₀ hu₀ z hz
      refine ⟨fun h0 => hz.1 ((ρ.toAutHom u₀).injective (h0.trans (map_zero _).symm)), fun f hf => ?_⟩
      let fu : MvPolynomial (Fin d) k :=
        MvPolynomial.aeval (fun i => ∑ j : Fin d,
          MvPolynomial.C (ρ.toAutHom u₀ (Pi.single j 1) i) * MvPolynomial.X j) f
      have hfu_eval : ∀ v : Fin d → k, MvPolynomial.eval v fu = MvPolynomial.eval (ρ.toAutHom u₀ v) f := fun v => by
        have hcomp : (MvPolynomial.aeval v).comp
            (MvPolynomial.aeval (fun i => ∑ j : Fin d,
              MvPolynomial.C (ρ.toAutHom u₀ (Pi.single j 1) i) * MvPolynomial.X j)) =
            MvPolynomial.aeval (ρ.toAutHom u₀ v) := by
          apply MvPolynomial.algHom_ext; intro i
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C,
            Algebra.algebraMap_self, RingHom.id_apply]
          have hv_sum : v = ∑ j : Fin d, v j • Pi.single j (1 : k) := by
            ext l; rw [Finset.sum_apply, Finset.sum_eq_single l]
            · simp
            · intro j _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ l) h
          conv_rhs => rw [hv_sum, map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => by
            rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        exact AlgHom.congr_fun hcomp f
      have hfu_mem : fu ∈ F_U := fun c hc u hu => by
        rw [hfu_eval, map_smul, ← mul_apply_eq_comp, ← map_mul]
        have hmul : KillsIdeal k A I_U (u₀ * u) := killsIdeal_mul' I_U hu₀ hu
        exact hf c hc (u₀ * u) hmul
      rw [← hfu_eval]; exact hz.2 fu hfu_mem
    -- Apply `borel_fixed_point` to `I_U` acting on `Z_U`.
    have _ : Algebra.FiniteType k (A ⧸ I_U) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_U) Ideal.Quotient.mk_surjective
    let mkU : A →ₐc[k] (A ⧸ I_U) := Bialgebra.Quotient.mkBialgHom I_U
    let ρU : Comodule k (A ⧸ I_U) (Fin d → k) := comoduleMap ρ mkU
    have hU_solv : Group.IsSolvable (WithConv ((A ⧸ I_U) →ₐ[k] k)) :=
      isSolvable_of_isUnipotent hU_unip
    obtain ⟨z₀, hz₀_Z, hz₀_fix_raw⟩ := borel_fixed_point hU_solv ρU hZ_U_cl
      (fun uU z hz => by
        rw [comoduleMap_toAutHom]
        exact hZ_U_inv (kPointsPullHom (k := k) mkU uU) (fun a ha => by
          change uU.ofConv (Ideal.Quotient.mk I_U a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]) z hz)
    have hz₀_fix : ∀ u : WithConv (A →ₐ[k] k), KillsIdeal k A I_U u → ρ.toAutHom u z₀ = z₀ := by
      intro u hu
      let uU : WithConv ((A ⧸ I_U) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_U u.ofConv hu)
      have hu_pull : WithConv.toConv (uU.ofConv.comp mkU.toAlgHom) = u := by
        apply WithConv.ofConv_injective; ext a; rfl
      obtain ⟨c, _, hc⟩ := hz₀_fix_raw uU
      rw [comoduleMap_toAutHom, hu_pull] at hc
      have hc1 := isUnipotent_eigenvalue_eq_one I_U hU_unip ρ u hu z₀ hz₀_Z.1 c hc
      rw [hc, hc1, one_smul]
    -- Cover `z₀ ∈ Z_U ⊆ O` by some `φ_n = ρDual n e_star` with `n ∈ N_G(T)`.
    obtain ⟨n, hn_T, hdot_z₀⟩ := hN_cover z₀ (hZ_U_sub_O hz₀_Z)
    let φ_n : Fin d → k := ρDual.toAutHom n e_star
    let L_n : MvPolynomial (Fin d) k := ∑ i : Fin d, MvPolynomial.C (φ_n i) * MvPolynomial.X i
    have hL_eval : ∀ v : Fin d → k, MvPolynomial.eval v L_n = dotProduct φ_n v := fun v => by
      simp [L_n, dotProduct]
    have hdot_x₀ : dotProduct φ_n x₀ ≠ 0 := by
      intro h0
      have hLn_mem : L_n ∈ F_U := fun c _ u hu => by
        rw [hL_eval, dotProduct_smul, smul_eq_mul, hU_dot_inv n hn_T u hu x₀, h0, mul_zero]
      have hz := hz₀_Z.2 L_n hLn_mem
      rw [hL_eval] at hz
      exact hdot_z₀ hz
    -- Rescale `z₀` to `z₁ := (dotProduct φ_n x₀ * (dotProduct φ_n z₀)⁻¹) • z₀`.
    let α : k := dotProduct φ_n x₀ * (dotProduct φ_n z₀)⁻¹
    have hα_ne : α ≠ 0 := mul_ne_zero hdot_x₀ (inv_ne_zero hdot_z₀)
    let z₁ : Fin d → k := α • z₀
    have hz₁_Z : z₁ ∈ Z_U := hZ_U_cl.smul_mem α hα_ne z₀ hz₀_Z
    have hz₁_dot : dotProduct φ_n z₁ = dotProduct φ_n x₀ := by
      dsimp only [z₁, α]
      rw [dotProduct_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hdot_z₀, mul_one]
    have hz₁_fix : ∀ u : WithConv (A →ₐ[k] k), KillsIdeal k A I_U u → ρ.toAutHom u z₁ = z₁ := by
      intro u hu; dsimp only [z₁]; rw [map_smul, hz₀_fix u hu]
    -- Apply `kostant_rosenlicht` to `ρU` at `x₀` and `z₁` by homogenising with `L_n`.
    have hhit : ∃ uU : WithConv ((A ⧸ I_U) →ₐ[k] k), ρU.toAutHom uU x₀ = z₁ := by
      refine kostant_rosenlicht hU_unip ρU x₀ z₁ fun p hp => ?_
      let a : k := dotProduct φ_n x₀
      let N : ℕ := p.totalDegree
      let p_hom : MvPolynomial (Fin d) k :=
        ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) *
          (∏ i : Fin d, MvPolynomial.X i ^ m i) *
          (MvPolynomial.C a⁻¹ * L_n) ^ (N - ∑ i : Fin d, m i)
      have hp_hom_eval : ∀ (c : k) (v : Fin d → k), dotProduct φ_n v = a →
          MvPolynomial.eval (c • v) p_hom = c ^ N * MvPolynomial.eval v p := by
        intro c v hv
        simp only [p_hom, map_sum, map_mul, map_pow, map_prod, MvPolynomial.eval_C,
          MvPolynomial.eval_X, hL_eval, dotProduct_smul, smul_eq_mul, hv, Pi.smul_apply]
        rw [MvPolynomial.eval_eq', Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hdeg_le : ∑ i : Fin d, m i ≤ N := by
          have h1 : m.sum (fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
          simpa [Finsupp.sum_fintype] using h1
        have hprod : (∏ i : Fin d, (c * v i) ^ m i) = c ^ (∑ i : Fin d, m i) * ∏ i : Fin d, v i ^ m i := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        have hlin : a⁻¹ * (c * a) = c := by rw [← mul_assoc, mul_comm a⁻¹ c, mul_assoc, inv_mul_cancel₀ hdot_x₀, mul_one]
        rw [hprod, hlin]
        have hpow_add : c ^ (∑ i : Fin d, m i) * c ^ (N - ∑ i : Fin d, m i) = c ^ N := by
          rw [← pow_add, Nat.add_sub_of_le hdeg_le]
        calc p.coeff m * (c ^ (∑ i : Fin d, m i) * ∏ i : Fin d, v i ^ m i) * c ^ (N - ∑ i : Fin d, m i)
            = (c ^ (∑ i : Fin d, m i) * c ^ (N - ∑ i : Fin d, m i)) * (p.coeff m * ∏ i : Fin d, v i ^ m i) := by ring
          _ = c ^ N * (p.coeff m * ∏ i : Fin d, v i ^ m i) := by rw [hpow_add]
      have hp_hom_mem : p_hom ∈ F_U := fun c _ u hu => by
        rw [hp_hom_eval c (ρ.toAutHom u x₀) (hU_dot_inv n hn_T u hu x₀)]
        let uU : WithConv ((A ⧸ I_U) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_U u.ofConv hu)
        have hpu := hp uU
        have hu_pull : WithConv.toConv (uU.ofConv.comp mkU.toAlgHom) = u := by
          apply WithConv.ofConv_injective; ext x; rfl
        rw [comoduleMap_toAutHom, hu_pull] at hpu
        rw [hpu, mul_zero]
      have hz₁_van := hz₁_Z.2 p_hom hp_hom_mem
      have h1 := hp_hom_eval 1 z₁ hz₁_dot
      rw [one_smul, one_pow, one_mul] at h1
      rw [← h1]; exact hz₁_van
    obtain ⟨uU, huU⟩ := hhit
    let u_hit : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) mkU uU
    have hu_hit_kill : KillsIdeal k A I_U u_hit := fun a ha => by
      change uU.ofConv (Ideal.Quotient.mk I_U a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hu_hit_eq : ρ.toAutHom u_hit x₀ = z₁ := by
      rwa [comoduleMap_toAutHom] at huU
    -- Since `z₁` is fixed by `U(k)`, `x₀ = u_hit⁻¹ · z₁` is ALSO fixed by `U(k)`.
    intro u hu
    apply (ρ.toAutHom u_hit).injective
    have hconj_kill : KillsIdeal k A I_U (u_hit * u * u_hit⁻¹) :=
      killsIdeal_mul' I_U (killsIdeal_mul' I_U hu_hit_kill hu) (killsIdeal_inv' I_U hu_hit_kill)
    have hL : ρ.toAutHom u_hit (ρ.toAutHom u x₀) =
        ρ.toAutHom (u_hit * u * u_hit⁻¹) (ρ.toAutHom u_hit x₀) := by
      have hgrp : u_hit * u = u_hit * u * u_hit⁻¹ * u_hit := by group
      calc ρ.toAutHom u_hit (ρ.toAutHom u x₀) = ρ.toAutHom (u_hit * u) x₀ := by
            rw [map_mul]; rfl
        _ = ρ.toAutHom (u_hit * u * u_hit⁻¹ * u_hit) x₀ :=
            congrArg (fun w => ρ.toAutHom w x₀) hgrp
        _ = ρ.toAutHom (u_hit * u * u_hit⁻¹) (ρ.toAutHom u_hit x₀) := by
            rw [map_mul ρ.toAutHom (u_hit * u * u_hit⁻¹) u_hit]; rfl
    rw [hL, hu_hit_eq, hz₁_fix _ hconj_kill]
  -- Transfer `I_U` stabilising `k · (ρ g vW)` to `Ideal.comap (conjAlgEquiv g).toRingHom I_B₀ ≤ I_U`.
  let I_U' : Ideal A := Ideal.comap (conjAlgEquiv g⁻¹).toRingHom I_U
  obtain ⟨hIU'_hopf, hIU'_dom, _, hIU'_kills, _, _⟩ := conj_hopfIdeal_properties g⁻¹ I_U
  have hB₀_le_IU' : I_B₀ ≤ I_U' := by
    refine hconn_stab_le_B₀ I_U' fun x hx => ?_
    have hgx : KillsIdeal k A I_U (g * x * g⁻¹) := by
      have h1 := (hIU'_kills x).mp hx; simpa using h1
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    have h1 := congrArg (ρ.toAutHom g⁻¹) (hU_fix_x₀ (g * x * g⁻¹) hgx)
    dsimp only [x₀] at h1
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul,
      show g⁻¹ * (g * x * g⁻¹) * g = x by group,
      ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at h1
    exact h1
  intro a ha
  have h1 : conjAlgEquiv g a ∈ I_U' := hB₀_le_IU' ha
  change conjAlgEquiv g⁻¹ (conjAlgEquiv g a) ∈ I_U at h1
  rwa [conjAlgEquiv_inv_apply] at h1

/-- Conjugates of unipotent points are unipotent. -/
private lemma isUnipotentPoint_conj' {A : Type u} [CommRing A] [HopfAlgebra k A]
    (g h : WithConv (A →ₐ[k] k)) (hh : IsUnipotentPoint h) : IsUnipotentPoint (g * h * g⁻¹) := by
  change g * h * g⁻¹ = jordanUnipotent (g * h * g⁻¹)
  rw [(jordan_conj g h).2, ← hh]

set_option maxHeartbeats 1000000 in
-- The proof is long and does not elaborate within the default limit.
/-- **Luna's Theorem for connected reductive groups**: if `G = Spec A` is connected reductive
over `k = k̄` and `I_U` is a connected unipotent subgroup contained in every Borel subgroup
containing a maximal torus `I_T`, then `I_U` is trivial (`I_U = ker counit`). -/
theorem luna_unipotent_eq_trivial_of_isReductive {A : Type u} [CommRing A] [IsDomain A]
    [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hred : IsReductive k (Spec[k] A))
    (I_T : Ideal A) [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)]
    (hT : IsMaxTorusIdeal k A I_T)
    (I_U : Ideal A) [I_U.IsHopfIdeal k] [IsDomain (A ⧸ I_U)]
    (hU_unip : IsUnipotent k (Spec[k] (A ⧸ I_U)))
    (hU_le : ∀ I_B : Ideal A, IsBorelIdeal k A I_B → I_B ≤ I_T → I_B ≤ I_U) :
    I_U = RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by
  classical
  -- Pick a Borel subgroup `I_B₀ ≤ I_T`.
  obtain ⟨I_B₀, hB₀, hB₀T⟩ := exists_borelIdeal_le_of_solvable (k := k) (A := A) I_T (torus_solvable I_T hT.isTorus)
  have hU_all := luna_unipotent_le_all_borels I_T hT I_B₀ hB₀ hB₀T I_U hU_unip hU_le
  -- Generate the connected normal subgroup `I_N` from all `G(k)`-conjugates `J g := g I_U g⁻¹`.
  let J : WithConv (A →ₐ[k] k) → Ideal A := fun g => Ideal.comap (conjAlgEquiv g).toRingHom I_U
  have hJ_hopf : ∀ g, (J g).IsHopfIdeal k := fun g => (conj_hopfIdeal_properties g I_U).1
  have hJ_dom : ∀ g, IsDomain (A ⧸ J g) := fun g => (conj_hopfIdeal_properties g I_U).2.1
  have hB₀_le_J : ∀ g, I_B₀ ≤ J g := fun g a ha => by
    change conjAlgEquiv g a ∈ I_U
    exact hU_all g⁻¹ (by
      change conjAlgEquiv g⁻¹ (conjAlgEquiv g a) ∈ I_B₀
      rwa [conjAlgEquiv_inv_apply])
  have _ : ∀ g, (J g).IsHopfIdeal k := hJ_hopf
  have _ : ∀ g, IsDomain (A ⧸ J g) := hJ_dom
  have hgen := subgroup_generated_by_connected_subgroups (k := k) (A := A) J
  let Γ : Subgroup (WithConv (A →ₐ[k] k)) :=
    Subgroup.closure
      {x | ∃ g : WithConv (A →ₐ[k] k),
        affinePointsEquiv x ∈ (ClosedSubgroupScheme.ofHopfIdeal k A (J g)).pointsSubgroup (baseSpec k)}
  let I_N : Ideal A := vanishingIdeal k A Γ
  have hIN_dom : IsDomain (A ⧸ I_N) := hgen.1
  have hIN_hopf : I_N.IsHopfIdeal k := isHopfIdeal_vanishingIdeal k A Γ
  -- Show every `x ∈ Γ` lies in `B₀(k)` and is unipotent.
  obtain ⟨hB₀_hopf, hB₀_dom, hB₀_solv, _⟩ := hB₀
  have _ : Algebra.FiniteType k (A ⧸ I_B₀) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B₀) Ideal.Quotient.mk_surjective
  have ⟨_, _, _, hB₀_umul, hB₀_uinv, _, _⟩ :=
    unipotentPartIdeal_properties_of_solvable (k := k) (A := A ⧸ I_B₀) hB₀_solv
  have hΓ_in_B₀_unip : ∀ x ∈ Γ, KillsIdeal k A I_B₀ x ∧ IsUnipotentPoint x := by
    intro x hx
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨g, hg⟩
      have hy_Jg : KillsIdeal k A (J g) y := (affinePointsEquiv_mem_ofHopfIdeal_iff (J g) y).mp hg
      have hy_B₀ : KillsIdeal k A I_B₀ y := fun a ha => hy_Jg a (hB₀_le_J g ha)
      have hy_conjU : KillsIdeal k A I_U (g⁻¹ * y * g) :=
        ((conj_hopfIdeal_properties g I_U).2.2.2.1 y).mp hy_Jg
      let uU : WithConv ((A ⧸ I_U) →ₐ[k] k) :=
        WithConv.toConv (Ideal.Quotient.liftₐ I_U (g⁻¹ * y * g).ofConv hy_conjU)
      have _ : Algebra.FiniteType k (A ⧸ I_U) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_U) Ideal.Quotient.mk_surjective
      have huU_unip : IsUnipotentPoint uU :=
        (isUnipotent_iff_forall_isUnipotentPoint (k := k) (A := A ⧸ I_U)).mp hU_unip uU
      have hconj_unip : IsUnipotentPoint (g⁻¹ * y * g) := by
        have heq : g⁻¹ * y * g = kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_U) uU := by
          apply WithConv.ofConv_injective; ext a; rfl
        have h := isUnipotentPoint_kPointsPullHom (Bialgebra.Quotient.mkBialgHom I_U) huU_unip
        exact heq.symm ▸ h
      have hy_unip : IsUnipotentPoint y := by
        have h1 := isUnipotentPoint_conj' g (g⁻¹ * y * g) hconj_unip
        have hgrp : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
        rwa [hgrp] at h1
      exact ⟨hy_B₀, hy_unip⟩
    · exact ⟨fun a ha => Submodule.IsCoideal.counit_eq_zero (I := I_B₀.restrictScalars k) ha,
        isUnipotentPoint_one⟩
    · rintro y₁ y₂ _ _ ⟨hB₁, hu₁⟩ ⟨hB₂, hu₂⟩
      have hB12 : KillsIdeal k A I_B₀ (y₁ * y₂) := killsIdeal_mul' I_B₀ hB₁ hB₂
      -- Lift `y₁, y₂` to `B₀(k)` where unipotent elements are closed under multiplication.
      let mkB₀ : A →ₐc[k] (A ⧸ I_B₀) := Bialgebra.Quotient.mkBialgHom I_B₀
      let b₁ : WithConv ((A ⧸ I_B₀) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_B₀ y₁.ofConv hB₁)
      let b₂ : WithConv ((A ⧸ I_B₀) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_B₀ y₂.ofConv hB₂)
      have hb_unip : ∀ (y : WithConv (A →ₐ[k] k)) (hyB : KillsIdeal k A I_B₀ y),
          IsUnipotentPoint y →
          IsUnipotentPoint (WithConv.toConv (Ideal.Quotient.liftₐ I_B₀ y.ofConv hyB)) := by
        intro y hyB hyu
        let b : WithConv ((A ⧸ I_B₀) →ₐ[k] k) := WithConv.toConv (Ideal.Quotient.liftₐ I_B₀ y.ofConv hyB)
        have hmap := (jordan_map_bialgHom mkB₀ b).2
        have hpull : kPointsPullHom (k := k) mkB₀ b = y := by
          apply WithConv.ofConv_injective; ext a; rfl
        have heq : kPointsPullHom (k := k) mkB₀ b = kPointsPullHom (k := k) mkB₀ (jordanUnipotent b) := by
          calc kPointsPullHom (k := k) mkB₀ b = y := hpull
            _ = jordanUnipotent y := hyu
            _ = jordanUnipotent (kPointsPullHom (k := k) mkB₀ b) := by rw [hpull]
            _ = kPointsPullHom (k := k) mkB₀ (jordanUnipotent b) := hmap
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact AlgHom.congr_fun (congrArg WithConv.ofConv heq) a
      have hb12_unip : IsUnipotentPoint (b₁ * b₂) := hB₀_umul b₁ b₂ (hb_unip y₁ hB₁ hu₁) (hb_unip y₂ hB₂ hu₂)
      have hpull12 : kPointsPullHom (k := k) mkB₀ (b₁ * b₂) = y₁ * y₂ := by
        rw [map_mul]; congr 1
      exact ⟨hB12, hpull12 ▸ isUnipotentPoint_kPointsPullHom mkB₀ hb12_unip⟩
    · rintro y _ ⟨hB, hu⟩
      have hBinv : KillsIdeal k A I_B₀ y⁻¹ := fun a ha => by
        change y.ofConv (HopfAlgebra.antipode k a) = 0
        exact hB _ (Ideal.IsHopfIdeal.antipode_mem (R := k) ha)
      exact ⟨hBinv, isUnipotentPoint_inv hu⟩
  -- `Γ` is normal in `G(k)`.
  have hΓ_normal : Γ.Normal := by
    refine ⟨fun x hx y => ?_⟩
    refine Subgroup.closure_induction ?_ (by simp)
      (fun a b _ _ ha hb => by
        have h1 : y * (a * b) * y⁻¹ = (y * a * y⁻¹) * (y * b * y⁻¹) := by group
        rw [h1]; exact Subgroup.mul_mem _ ha hb)
      (fun a _ ha => by
        have h1 : y * a⁻¹ * y⁻¹ = (y * a * y⁻¹)⁻¹ := by group
        rw [h1]; exact Subgroup.inv_mem _ ha) hx
    rintro z ⟨g, hg⟩
    refine Subgroup.subset_closure ⟨y * g, ?_⟩
    have hz_Jg : KillsIdeal k A (J g) z := (affinePointsEquiv_mem_ofHopfIdeal_iff (J g) z).mp hg
    have hz_U : KillsIdeal k A I_U (g⁻¹ * z * g) :=
      ((conj_hopfIdeal_properties g I_U).2.2.2.1 z).mp hz_Jg
    have hyz_J : KillsIdeal k A (J (y * g)) (y * z * y⁻¹) :=
      ((conj_hopfIdeal_properties (y * g) I_U).2.2.2.1 (y * z * y⁻¹)).mpr (by
        have hgrp : (y * g)⁻¹ * (y * z * y⁻¹) * (y * g) = g⁻¹ * z * g := by group
        rwa [hgrp])
    exact (affinePointsEquiv_mem_ofHopfIdeal_iff (J (y * g)) _).mpr hyz_J
  -- `ofHopfIdeal k A I_N` is normal and unipotent.
  have hIN_norm : (ClosedSubgroupScheme.ofHopfIdeal k A I_N).IsNormal := by
    rw [ClosedSubgroupScheme.isNormal_ofHopfIdeal_iff_kPoints (k := k) (A := A) I_N]
    refine ⟨fun h hh g => ?_⟩
    let gA := affinePointsEquiv.symm g
    let hA := affinePointsEquiv.symm h
    have hh_Γ : hA ∈ Γ := hgen.2.1 hA (by rwa [MulEquiv.apply_symm_apply])
    have hconj_Γ : gA * hA * gA⁻¹ ∈ Γ := hΓ_normal.conj_mem hA hh_Γ gA
    have hmem : affinePointsEquiv (gA * hA * gA⁻¹) ∈
        (ClosedSubgroupScheme.ofHopfIdeal k A I_N).pointsSubgroup (baseSpec k) :=
      (affinePointsEquiv_mem_ofHopfIdeal_iff I_N _).mpr (fun a ha => ha _ hconj_Γ)
    have heq : affinePointsEquiv (gA * hA * gA⁻¹) = g * h * g⁻¹ := by
      simp [gA, hA, map_mul, map_inv]
    rwa [heq] at hmem
  have hIN_unip : IsUnipotent k (ClosedSubgroupScheme.ofHopfIdeal k A I_N).carrier := by
    change IsUnipotent k (Spec[k] (A ⧸ I_N))
    have _ : Algebra.FiniteType k (A ⧸ I_N) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_N) Ideal.Quotient.mk_surjective
    rw [isUnipotent_iff_forall_isUnipotentPoint]
    intro x
    let mkN : A →ₐc[k] (A ⧸ I_N) := Bialgebra.Quotient.mkBialgHom I_N
    let gx : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) mkN x
    have hgx_Γ : gx ∈ Γ := hgen.2.1 gx
      ((affinePointsEquiv_mem_ofHopfIdeal_iff I_N gx).mpr (fun a ha => by
        change x.ofConv (Ideal.Quotient.mk I_N a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]))
    have hgx_u : IsUnipotentPoint gx := (hΓ_in_B₀_unip gx hgx_Γ).2
    have hmap := (jordan_map_bialgHom mkN x).2
    have heq : kPointsPullHom (k := k) mkN x = kPointsPullHom (k := k) mkN (jordanUnipotent x) := by
      calc kPointsPullHom (k := k) mkN x = gx := rfl
        _ = jordanUnipotent gx := hgx_u
        _ = kPointsPullHom (k := k) mkN (jordanUnipotent x) := hmap
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact AlgHom.congr_fun (congrArg WithConv.ofConv heq) a
  -- By `unipotentRadical_spec` and `isReductive_iff_unipotentRadical_trivial`, `I_N = ker counit`.
  have hle_Ru := (unipotentRadical_spec (k := k) (A := A)).2.2.2 I_N hIN_dom hIN_norm hIN_unip
  have hRu_le_IN : unipotentRadicalIdeal k A ≤ I_N :=
    (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mp hle_Ru
  have hRu_ker : unipotentRadicalIdeal k A = RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom :=
    (isReductive_iff_unipotentRadical_trivial (k := k) (A := A)).mp hred
  have hIN_le_IU : I_N ≤ I_U := by
    have h1 := (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mp (hgen.2.2 1)
    have hone : ∀ a : A, conjAlgEquiv (1 : WithConv (A →ₐ[k] k)) a = a := fun a => by
      have hnil : IsNilpotent (conjAlgEquiv (1 : WithConv (A →ₐ[k] k)) a - a) := by
        refine isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
        let h : WithConv (A →ₐ[k] k) := WithConv.toConv f
        have hL := AlgHom.congr_fun (comp_conjAlgEquiv h 1) a
        rw [map_sub, sub_eq_zero]
        change (h.ofConv.comp (conjAlgEquiv 1).toAlgHom) a = h.ofConv a
        rw [hL, one_mul, inv_one, mul_one]
      exact sub_eq_zero.mp hnil.eq_zero
    have hJ1 : J 1 = I_U := by
      ext a
      change conjAlgEquiv 1 a ∈ I_U ↔ a ∈ I_U
      rw [hone a]
    rwa [hJ1] at h1
  apply le_antisymm
  · exact fun a ha => Submodule.IsCoideal.counit_eq_zero (I := I_U.restrictScalars k) ha
  · exact hRu_ker ▸ hRu_le_IN.trans hIN_le_IU

end LunaChevalley

end GroupScheme

end AlgebraicGeometry
