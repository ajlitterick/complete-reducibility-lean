/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Isogeny.Cocharacters
import CompleteReducibility.LeviConjugate
import CompleteReducibility.CitedProducts
import CompleteReducibility.ProjectionCocharacter
import AlgGroups.Structure.Weyl.WeylForm
import AlgGroups.Structure.RootSubgroups.G2Calculus
import CompleteReducibility.SurjectiveCR

/-!
# Complete reducibility and the simple factors

Bate, Martin and Röhrle, *Complete reducibility and commuting subgroups*, J. reine angew. Math. 621 (2008), Lemma 4.2.

* `isGCompletelyReducible_iff_forall_connectedProjection`: a closed connected subgroup `X` of a connected reductive group `H` is `H`-cr iff every
  connected projection `π_C(X)` to a simple factor `H_C` is `H_C`-cr. Reductivity of `X` is not needed.
* `productCRViaIsogeny`: the proposition `ProductCRViaIsogeny k A` of `CompleteReducibility.CitedProducts` holds.

Proof: the forward direction uses the cocharacter of `H_C` which witnesses that `π_C(X)` is not `H_C`-cr. For the converse,
given `X ≤ P_λ`, a multiple of `λ` is projected to the coroots of each component, and the conjugating elements of the simple
factors are multiplied together.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme

section
variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- `cocharRestrict` is a section of `Cocharacter.map`. -/
lemma cocharacterMap_cocharRestrict (J : Ideal A) [J.IsHopfIdeal k]
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough J c) :
    Cocharacter.map k (ofBialgHom (Bialgebra.Quotient.mkBialgHom (R := k) J)) (cocharRestrict J c hc) =
      c := by
  apply Cocharacter.ext k
  rw [← mapMulEquiv_cocharAlg k c, ← mapMulEquiv_cocharAlg k, cocharAlg_map]
  congr 2
  exact AlgHom.ext fun a => cocharAlg_cocharRestrict J c hc a

end

namespace ProductCR

section
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-! ### Cocharacter lattice: projecting to the span of the coroots of a component -/

theorem clear_denoms (W : AddSubgroup (CocharLattice k I)) (p : CharLattice k I →+ ℚ)
    (hp : p ∈ Submodule.span ℚ ((cocharToRat (k := k) (I := I)) '' (W : Set (CocharLattice k I)))) :
    ∃ (n : ℕ) (z : CocharLattice k I), 0 < n ∧ z ∈ W ∧ ∀ α, (z α : ℚ) = n * p α := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨1, z, one_pos, hz, fun α => by simp [cocharToRat]⟩
  | zero => exact ⟨1, 0, one_pos, W.zero_mem, fun α => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, z, hn, hz, h⟩ := hx
    obtain ⟨m, w, hm, hw, h'⟩ := hy
    refine ⟨n * m, m • z + n • w, Nat.mul_pos hn hm, W.add_mem (W.nsmul_mem hz _) (W.nsmul_mem hw _),
      fun α => ?_⟩
    simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
    push_cast
    rw [h, h']; ring
  | smul q x _ hx =>
    obtain ⟨n, z, hn, hz, h⟩ := hx
    refine ⟨n * q.den, q.num • z, Nat.mul_pos hn q.den_pos, W.zsmul_mem hz _, fun α => ?_⟩
    have e : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
    have e2 : (q • x) α = q * x α := rfl
    have e3 : (((q.num • z) α : ℤ) : ℚ) = q.num * z α := by simp
    rw [e3, h, e2, e]; push_cast; ring

theorem finDim_rat (hT' : IsTorus k (Spec[k] (A ⧸ I))) :
    FiniteDimensional ℚ (CharLattice k I →+ ℚ) := by
  have hfin : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT'
  obtain ⟨s, hs⟩ := hfin.fg_top
  let f : (CharLattice k I →+ ℚ) →ₗ[ℚ] (s → ℚ) :=
    { toFun := fun v i => v i.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective f fun v w h => ?_
  have h2 : v.toIntLinearMap = w.toIntLinearMap := by
    refine LinearMap.ext_on hs fun x hx => ?_
    exact congrFun h ⟨x, hx⟩
  ext x
  exact DFunLike.congr_fun h2 x

/-- The set of coroots of the component `C`. -/
def corootsOf (C : GroupRootComponent I hred hT) : Set (CocharLattice k I) :=
  {w : CocharLattice k I | ∃ (α : CharLattice k I)
        (hα : α ∈ rootSet I hT.isTorus), rootCompOf I hred hT hα = C ∧
          w = (weylRootDatum I hred hT).coroot α}

/-- A multiple of `y` agrees on the roots of `C` with an integral combination of the coroots
of `C` (orthogonal projection for the Weyl-invariant form). -/
theorem lattice_proj (y : CocharLattice k I) (C : GroupRootComponent I hred hT) :
    ∃ (n : ℕ) (z : CocharLattice k I), 0 < n ∧
      z ∈ AddSubgroup.closure (corootsOf I hred hT C) ∧
      ∀ (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus),
        rootCompOf I hred hT hα = C → z α = n * y α := by
  set W := AddSubgroup.closure (corootsOf I hred hT C) with hW
  set S := Submodule.span ℚ ((cocharToRat (k := k) (I := I)) '' (W : Set (CocharLattice k I)))
  set B := weylInvariantForm hT with hB
  have := finDim_rat (k := k) I hT.isTorus
  have hBs : B.IsSymm := weylInvariantForm_isSymm hT
  have hpd : ∀ u, u ≠ 0 → 0 < B u u := fun u hu => weylInvariantForm_self_pos hT hu
  have hnd : (B.restrict S).Nondegenerate := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
    · by_contra hne
      have h1 := hpd x.1 (fun h => hne (Subtype.ext h))
      have h2 : B x.1 x.1 = 0 := hx x
      exact h1.ne' h2
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hBs.isRefl hnd
  have hy : cocharToRat y ∈ S ⊔ B.orthogonal S := by rw [hc.sup_eq_top]; trivial
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hy
  obtain ⟨n, z, hn, hz, h⟩ := clear_denoms I W p hp
  refine ⟨n, z, hn, hz, fun α hα hαC => ?_⟩
  have hr : cocharToRat ((weylRootDatum I hred hT).coroot α) ∈ S :=
    Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨α, hα, hαC, rfl⟩, rfl⟩
  have h1 : B q (cocharToRat ((weylRootDatum I hred hT).coroot α)) = 0 := by
    have h0 : B (cocharToRat ((weylRootDatum I hred hT).coroot α)) q = 0 := hq _ hr
    exact hBs.isRefl _ _ h0
  have h2 := weylInvariantForm_coroot_right hred hT hα q
  have hne : cocharToRat ((weylRootDatum I hred hT).coroot α) ≠ 0 := by
    intro h0
    have h3 := DFunLike.congr_fun h0 α
    have h4 : (weylRootDatum I hred hT).coroot α α = 2 := (weylRootDatum I hred hT).coroot_self hα
    simp [cocharToRat, h4] at h3
  have hpos := hpd _ hne
  have hqα : q α = 0 := by
    rw [← hB, h1] at h2
    rcases mul_eq_zero.mp h2.symm with h5 | h5
    · linarith
    · exact h5
  have h6 : p α + q α = (y α : ℚ) := by
    have := DFunLike.congr_fun hpq α
    simpa [cocharToRat] using this
  have h7 := h α
  rw [show p α = y α by linarith] at h7
  exact_mod_cast h7

/-! ### Cocharacters of `T` and their Levi subgroups -/

/-- `α^∨(t) ∈ H_C` for `α ∈ C`. -/
theorem coroot_mem {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    {e : Cocharacter k (Spec[k] A)} (he : CocharFactorsThrough I e)
    (h : cocharLatticeOf I e he = (weylRootDatum I hred hT).coroot α) (t : kˣ) :
    cocharEval (k := k) e t ∈ simpleFactorPoints I hred hT (rootCompOf I hred hT hα) := by
  obtain ⟨c, hc, hm, hs⟩ := exists_steinM_mem_normaliserPoints I hred hT hα
  have hx : ∀ b, rootPt I hred hT hα b ∈ simpleFactorPoints I hred hT (rootCompOf I hred hT hα) :=
    fun b => rootPt_mem_simpleFactorPoints I hred hT hα b
  have hnegC : rootCompOf I hred hT (neg_mem_rootSet I hred hT hα) = rootCompOf I hred hT hα := by
    apply rootCompOf_eq_of_coroot_ne_zero
    have h4 : (weylRootDatum I hred hT).coroot α α = 2 := (weylRootDatum I hred hT).coroot_self hα
    simp [h4]
  have hy : ∀ b, steinY I hred hT hα c b ∈ simpleFactorPoints I hred hT (rootCompOf I hred hT hα) := by
    intro b
    have := rootPt_mem_simpleFactorPoints I hred hT (neg_mem_rootSet I hred hT hα) (c * b)
    rw [hnegC] at this
    exact this
  have hM : ∀ s, steinM I hred hT hα c s ∈ simpleFactorPoints I hred hT (rootCompOf I hred hT hα) :=
    fun s => mul_mem (mul_mem (hx _) (hy _)) (hx _)
  rw [← steinM_mul_inv_steinM_one I hred hT hα c hm hs.2 he h t]
  exact mul_mem (hM _) (inv_mem (hM _))

include hT in
/-- Evaluation is additive in the class of the cocharacter. -/
theorem eval_add {e a b : Cocharacter k (Spec[k] A)}
    (he : CocharFactorsThrough I e) (ha : CocharFactorsThrough I a) (hb : CocharFactorsThrough I b)
    (h : cocharLatticeOf I e he = cocharLatticeOf I a ha + cocharLatticeOf I b hb) (t : kˣ) :
    cocharEval (k := k) e t = cocharEval (k := k) a t * cocharEval (k := k) b t := by
  have := cocharEval_zpow_eq_mul I hT.isTorus he ha hb 1 1 (fun x => by simp [h]) t
  simpa using this

theorem eval_mem (C : GroupRootComponent I hred hT) {z : CocharLattice k I}
    (hz : z ∈ AddSubgroup.closure (corootsOf I hred hT C)) :
    ∀ (e : Cocharacter k (Spec[k] A)) (he : CocharFactorsThrough I e),
      cocharLatticeOf I e he = z → ∀ t : kˣ,
        cocharEval (k := k) e t ∈ simpleFactorPoints I hred hT C := by
  have hzero : ∀ (e : Cocharacter k (Spec[k] A)) (he : CocharFactorsThrough I e),
      cocharLatticeOf I e he = 0 → ∀ t : kˣ, cocharEval (k := k) e t = 1 := by
    intro e he h t
    have := eval_add I hT he he he (by simp [h]) t
    exact (mul_eq_left (a := cocharEval (k := k) e t)).mp this.symm
  induction hz using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨α, hα, rfl, rfl⟩ := hw
    exact fun e he h t => coroot_mem I hred hT hα he h t
  | zero => intro e he h t; rw [hzero e he h t]; exact one_mem _
  | add x y _ _ hx hy =>
    intro e he h t
    obtain ⟨a, ha, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus x
    obtain ⟨b, hb, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
    rw [eval_add I hT he ha hb h t]
    exact mul_mem (hx a ha rfl t) (hy b hb rfl t)
  | neg x _ hx =>
    intro e he h t
    obtain ⟨a, ha, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus x
    obtain ⟨o, ho, ho0⟩ := exists_cocharLatticeOf_eq I hT.isTorus 0
    have h1 := eval_add I hT ho he ha (by rw [ho0, h]; simp) t
    rw [hzero o ho ho0 t] at h1
    rw [eq_inv_of_mul_eq_one_left h1.symm]
    exact inv_mem (hx a ha rfl t)

theorem closure_apply_eq_zero (C : GroupRootComponent I hred hT) {z : CocharLattice k I}
    (hz : z ∈ AddSubgroup.closure (corootsOf I hred hT C)) {α : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus) (hne : rootCompOf I hred hT hα ≠ C) : z α = 0 := by
  induction hz using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨β, hβ, rfl, rfl⟩ := hw
    exact coroot_apply_eq_zero_of_rootCompOf_ne hα hβ hne
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | neg x _ hx => simp [hx]

theorem mem_levi_iff (c : Cocharacter k (Spec[k] A)) (x : WithConv (A →ₐ[k] k)) :
    x ∈ leviSubgroup k k c ↔ ∀ t : kˣ, cocharEval (k := k) c t * x = x * cocharEval (k := k) c t := by
  rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_iff_commute]

include hT in
theorem torus_le_levi {c : Cocharacter k (Spec[k] A)}
    (hc : CocharFactorsThrough I c) : killSubgroup (k := k) I ≤ leviSubgroup k k c := by
  intro x hx
  rw [mem_levi_iff]
  intro t
  exact mul_comm_of_mem_killSubgroup_torus I hT.isTorus
    ((mem_killSubgroup_iff I _).mpr (cocharEval_kills I c hc t)) hx

/-- `H_C ≤ L_r` if `r` kills the roots of `C`. -/
theorem factor_le_levi (C : GroupRootComponent I hred hT)
    {r : Cocharacter k (Spec[k] A)} (hr : CocharFactorsThrough I r)
    (h : ∀ (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus),
        rootCompOf I hred hT hα = C → cocharLatticeOf I r hr α = 0) :
    simpleFactorPoints I hred hT C ≤ leviSubgroup k k r := by
  unfold simpleFactorPoints
  rw [Subgroup.closure_le]
  rintro _ ⟨α, hα, b, hC, rfl⟩
  exact rootPt_mem_leviSubgroup_of_eq_zero I hred hT hα hr (h α hα hC) b

include hred in
/-- `L_r = H` if `r` kills all roots. -/
theorem top_le_levi {r : Cocharacter k (Spec[k] A)} (hr : CocharFactorsThrough I r)
    (h : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I r hr α = 0) (x : WithConv (A →ₐ[k] k)) :
    x ∈ leviSubgroup k k r := by
  have : (⊤ : Subgroup (WithConv (A →ₐ[k] k))) ≤ leviSubgroup k k r := by
    rw [← closure_killSubgroup_union_rootPtSet_eq_top I hred hT, Subgroup.closure_le]
    rintro y (hy | ⟨α, hα, b, rfl⟩)
    · exact torus_le_levi I hT hr hy
    · exact rootPt_mem_leviSubgroup_of_eq_zero I hred hT hα hr (h α hα) b
  exact this trivial

include hT in
theorem levi_sum {J : Type*} (s : Finset J) (z : J → CocharLattice k I) (r : CocharLattice k I)
    (x : WithConv (A →ₐ[k] k))
    (h : ∀ i, ∀ (e : Cocharacter k (Spec[k] A)) (he : CocharFactorsThrough I e),
      cocharLatticeOf I e he = z i → x ∈ leviSubgroup k k e)
    (hr : ∀ (e : Cocharacter k (Spec[k] A)) (he : CocharFactorsThrough I e),
      cocharLatticeOf I e he = r → x ∈ leviSubgroup k k e) :
    ∀ (e : Cocharacter k (Spec[k] A)) (he : CocharFactorsThrough I e),
      cocharLatticeOf I e he = ∑ i ∈ s, z i + r → x ∈ leviSubgroup k k e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    intro e he h1
    rw [Finset.sum_insert ha, add_assoc] at h1
    obtain ⟨e1, he1, h2⟩ := exists_cocharLatticeOf_eq I hT.isTorus (z a)
    obtain ⟨e2, he2, h3⟩ := exists_cocharLatticeOf_eq I hT.isTorus (∑ i ∈ s, z i + r)
    have h4 := (mem_levi_iff e1 x).mp (h a e1 he1 h2)
    have h5 := (mem_levi_iff e2 x).mp (ih e2 he2 h3)
    rw [mem_levi_iff]
    intro t
    rw [eval_add I hT he he1 he2 (by rw [h1, h2, h3]) t, mul_assoc, h5, ← mul_assoc, h4, mul_assoc]

/-- The components `d C ∈ Y(H_C)` of (a multiple of) a cocharacter `c` of `H`. -/
theorem cochar_components (c : Cocharacter k (Spec[k] A)) :
    ∃ d : GroupRootComponent I hred hT → Cocharacter k (Spec[k] A),
      (∀ C t, cocharEval (k := k) (d C) t ∈ simpleFactorPoints I hred hT C) ∧
      (∀ C, parSubgroup k k c ≤ parSubgroup k k (d C)) ∧
      (∀ C, simpleFactorPoints I hred hT C ⊓ parSubgroup k k (d C) ≤ parSubgroup k k c) ∧
      (∀ x, (∀ C, x ∈ leviSubgroup k k (d C)) → x ∈ leviSubgroup k k c) := by
  classical
  have := Fintype.ofFinite (GroupRootComponent I hred hT)
  obtain ⟨g, hg⟩ := exists_cocharFactorsThrough_cocharConj c hT
  set c' := cocharConj g c with hc'
  set y := cocharLatticeOf I c' hg with hy
  choose n z hn hz hzy using lattice_proj I hred hT y
  let N := ∏ C, n C
  have hN : 0 < N := Finset.prod_pos fun C _ => hn C
  let w : GroupRootComponent I hred hT → CocharLattice k I := fun C => (N / n C) • z C
  have hw : ∀ C, w C ∈ AddSubgroup.closure (corootsOf I hred hT C) := fun C =>
    AddSubgroup.nsmul_mem _ (hz C) _
  have hwy : ∀ C (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus),
      rootCompOf I hred hT hα = C → w C α = N * y α := by
    intro C α hα h
    have h1 : N / n C * n C = N := Nat.div_mul_cancel (Finset.dvd_prod_of_mem n (Finset.mem_univ C))
    have h2 : ((N / n C : ℕ) : ℤ) * (n C : ℤ) = N := by exact_mod_cast h1
    change ((N / n C) • z C) α = _
    rw [AddMonoidHom.nsmul_apply, hzy C α hα h, nsmul_eq_mul, ← mul_assoc, h2]
  choose e he hew using fun C => exists_cocharLatticeOf_eq I hT.isTorus (w C)
  obtain ⟨σ, hσ, hσy⟩ := exists_cocharLatticeOf_eq I hT.isTorus (N • y)
  have hpow : IsCocharPow σ c' N := isCocharPow_of_cocharLatticeOf I hT.isTorus hσ hg N
    (fun x => by rw [hσy, AddMonoidHom.nsmul_apply, nsmul_eq_mul])
  have hinv : ∀ C, ∀ x, x ∈ parSubgroup k k (cocharConj g⁻¹ (e C)) ↔
      g * x * g⁻¹ ∈ parSubgroup k k (e C) := by
    intro C x; rw [mem_parSubgroup_conj_iff, inv_inv]
  have hinv' : ∀ x, g * x * g⁻¹ ∈ parSubgroup k k c' ↔ x ∈ parSubgroup k k c := by
    intro x; rw [hc', mem_parSubgroup_conj_iff]
    rw [show g⁻¹ * (g * x * g⁻¹) * g = x by group]
  refine ⟨fun C => cocharConj g⁻¹ (e C), fun C t => ?_, fun C x hx => ?_, fun C x hx => ?_,
    fun x hx => ?_⟩
  · rw [cocharEval_cocharConj]
    exact (simpleFactorPoints_normal I hred hT C).conj_mem _
      (eval_mem I hred hT C (hw C) (e C) (he C) (hew C) t) _
  · rw [hinv]
    have h1 := (hinv' x).mpr hx
    have hle : dynamicParabolicIdeal k A (e C) ≤ dynamicParabolicIdeal k A c' := by
      rw [dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff I hT.isTorus (e C) c' (he C) hg]
      intro α hα h0
      rw [hew]
      by_cases h : rootCompOf I hred hT hα = C
      · rw [hwy C α hα h]; exact mul_nonneg (by positivity) h0
      · rw [closure_apply_eq_zero I hred hT C (hw C) hα h]
    rw [← killsIdeal_parabolic_iff] at h1 ⊢
    exact fun a ha => h1 a (hle ha)
  · obtain ⟨hxC, hxP0⟩ := hx
    have hxP := (hinv C x).mp hxP0
    rw [← hinv']
    have hxC' : g * x * g⁻¹ ∈ simpleFactorPoints I hred hT C :=
      (simpleFactorPoints_normal I hred hT C).conj_mem _ hxC _
    obtain ⟨r, hr, hry⟩ := exists_cocharLatticeOf_eq I hT.isTorus (N • y - w C)
    have hxr := leviSubgroup_le_parSubgroup r k (factor_le_levi I hred hT C hr (by
      intro α hα h
      rw [hry, AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, hwy C α hα h, nsmul_eq_mul,
        sub_self]) hxC')
    have hcomm : ∀ s t : kˣ, cocharEval (k := k) (e C) s * cocharEval (k := k) r t =
        cocharEval (k := k) r t * cocharEval (k := k) (e C) s := fun s t =>
      mul_comm_of_mem_killSubgroup_torus I hT.isTorus
        ((mem_killSubgroup_iff I _).mpr (cocharEval_kills I _ (he C) s))
        ((mem_killSubgroup_iff I _).mpr (cocharEval_kills I _ hr t))
    obtain ⟨_, _, hcc, _⟩ := exists_sigma_of_commute (e C) r hcomm
    have hcomb := BMR.isComb_one_of_cocharEval (e C) r σ
      (eval_add I hT hσ (he C) hr (by rw [hσy, hew, hry]; abel))
    rw [← hpow.mem_parSubgroup_iff hN]
    rw [← killsIdeal_parabolic_iff] at hxP hxr ⊢
    exact (BMR.killsIdeal_parabolic_sigma hcc hcomb hxP hxr).1
  · have hx' : ∀ C, g * x * g⁻¹ ∈ leviSubgroup k k (e C) := by
      intro C
      have := hx C
      rw [mem_leviSubgroup_conj_iff, inv_inv] at this
      exact this
    have key : g * x * g⁻¹ ∈ leviSubgroup k k σ := by
      refine levi_sum I hT Finset.univ w (N • y - ∑ C, w C) _ ?_ ?_ σ hσ (by rw [hσy]; abel)
      · intro C e' he' h'
        rw [mem_levi_iff]
        intro t
        obtain ⟨o, ho, ho0⟩ := exists_cocharLatticeOf_eq I hT.isTorus 0
        have h1 := eval_add I hT he' (he C) ho (by rw [h', hew, ho0, add_zero]) t
        have h2 := eval_add I hT (he C) (he C) ho (by rw [ho0, add_zero]) t
        rw [h1, ← h2]
        exact (mem_levi_iff _ _).mp (hx' C) t
      · intro r hr hrr
        refine top_le_levi I hred hT hr (fun α hα => ?_) _
        have hsum : (∑ C, w C) α = ∑ C, w C α := map_sum (AddMonoidHom.eval α) w Finset.univ
        rw [hrr, AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, hsum,
          Finset.sum_eq_single (rootCompOf I hred hT hα), hwy _ α hα rfl, nsmul_eq_mul, sub_self]
        · intro C _ hne
          exact closure_apply_eq_zero I hred hT C (hw C) hα hne.symm
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpow.leviSubgroup_eq hN, hc', mem_leviSubgroup_conj_iff] at key
    rwa [show g⁻¹ * (g * x * g⁻¹) * g = x by group] at key

/-! ### Conjugating elements -/

/-- Gluing the conjugating elements of the simple factors. -/
theorem glue (u : GroupRootComponent I hred hT → WithConv (A →ₐ[k] k))
    (hu : ∀ C, u C ∈ simpleFactorPoints I hred hT C) (P : Subgroup (WithConv (A →ₐ[k] k)))
    (hP : ∀ C, u C ∈ P) :
    ∃ U ∈ P, ∀ C, ∃ m ∈ complementPoints I hred hT C, U = u C * m := by
  classical
  have := Fintype.ofFinite (GroupRootComponent I hred hT)
  have key : ∀ s : Finset (GroupRootComponent I hred hT), ∃ U ∈ P,
      (∀ C ∈ s, ∃ m ∈ complementPoints I hred hT C, U = u C * m) ∧
      (∀ C ∉ s, U ∈ complementPoints I hred hT C) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp, fun C _ => one_mem _⟩
    | insert a s ha ih =>
      obtain ⟨U, hUP, h1, h2⟩ := ih
      refine ⟨u a * U, mul_mem (hP a) hUP, fun C hC => ?_, fun C hC => ?_⟩
      · by_cases hCa : C = a
        · subst hCa; exact ⟨U, h2 _ ha, rfl⟩
        · obtain ⟨m, hm, rfl⟩ := h1 C ((Finset.mem_insert.mp hC).resolve_left hCa)
          have hua : u a ∈ complementPoints I hred hT C :=
            simpleFactorPoints_le_complementPoints I hred hT (Ne.symm hCa) (hu a)
          refine ⟨u a * m, mul_mem hua hm, ?_⟩
          have := (commute_of_mem_simpleFactorPoints_of_mem_complementPoints I hred hT (hu C) hua).eq
          rw [← mul_assoc, ← mul_assoc, this]
      · rw [Finset.mem_insert, not_or] at hC
        exact mul_mem (simpleFactorPoints_le_complementPoints I hred hT (Ne.symm hC.1) (hu a))
          (h2 C hC.2)
  obtain ⟨U, hU, h, _⟩ := key Finset.univ
  exact ⟨U, hU, fun C => h C (Finset.mem_univ C)⟩

theorem par_decomp (c : Cocharacter k (Spec[k] A)) {p : WithConv (A →ₐ[k] k)}
    (hp : p ∈ parSubgroup k k c) :
    ∃ l ∈ leviSubgroup k k c, ∃ v ∈ uniSubgroup k k c, p = l * v := by
  obtain ⟨⟨⟨l, hl⟩, ⟨v, hv⟩⟩, h, -⟩ :=
    dynamicParabolic_decomp k A c ((mem_dynamicParabolic_mapMulEquiv_iff k A c p).mpr hp)
  obtain ⟨l, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective l
  obtain ⟨v, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective v
  refine ⟨l, (mem_dynamicLevi_mapMulEquiv_iff k A c l).mp hl, v,
    (mem_dynamicUnipotent_mapMulEquiv_iff k A c v).mp hv, ?_⟩
  apply (Spec.mapMulEquiv (R := k) (S := A) (T := k)).injective
  rw [map_mul]; exact h

/-- Transport of a conjugating element from a closed subgroup `Spec (A ⧸ J)`. -/
theorem quot_conj (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (hJ : IsReductive k (Spec[k] (A ⧸ J)))
    (Y : Subgroup (WithConv ((A ⧸ J) →ₐ[k] k)))
    (h : IsGCompletelyReducible k (A ⧸ J)
        (Y.map (Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := k)).toMonoidHom))
    (d : Cocharacter k (Spec[k] A)) (hd : CocharFactorsThrough J d)
    (hY : Y.map (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J)) ≤ parSubgroup k k d) :
    ∃ u, KillsIdeal k A J u ∧ u ∈ parSubgroup k k d ∧
      ∀ y ∈ Y.map (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J)),
        u⁻¹ * y * u ∈ leviSubgroup k k d := by
  have hcm := cocharacterMap_cocharRestrict J d hd
  have hYP : Y ≤ parSubgroup k k (cocharRestrict J d hd) := by
    intro y hy
    have h1 := kPointsPullHom_mem_parSubgroup_cocharPush_iff
      (f := Bialgebra.Quotient.mkBialgHom (R := k) J) Ideal.Quotient.mk_surjective
      (cocharRestrict J d hd) y
    rw [cocharPush, hcm] at h1
    exact h1.mp (hY ⟨y, hy, rfl⟩)
  obtain ⟨v, hv, hvL⟩ :=
    exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hJ _ hYP h
  refine ⟨kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) v, ?_, ?_, ?_⟩
  · intro a ha
    change v.ofConv (Ideal.Quotient.mk _ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · have := kPointsPullHom_mem_parSubgroup (f := Bialgebra.Quotient.mkBialgHom (R := k) J)
      (uniSubgroup_le_parSubgroup _ k hv)
    rwa [hcm] at this
  · rintro _ ⟨y', hy', rfl⟩
    have := kPointsPullHom_mem_leviSubgroup (f := Bialgebra.Quotient.mkBialgHom (R := k) J)
      (hvL y' hy')
    rw [hcm, map_mul, map_mul, map_inv] at this
    exact this

/-- If `π_C(X)` is `H_C`-cr and `X ≤ P_d` with `d ∈ Y(H_C)`, some `u ∈ H_C ∩ P_d` conjugates
`π_C(X)` into `L_d`. -/
theorem component_conj (C : GroupRootComponent I hred hT) (X : Subgroup (WithConv (A →ₐ[k] k)))
    (hX : IsConnectedClosedPoints X)
    (h : IsGCompletelyReducible k (A ⧸ simpleFactorIdeal I hred hT C)
        ((connectedProjectionInFactor I hred hT C X).map
          (Spec.mapMulEquiv (R := k) (S := A ⧸ simpleFactorIdeal I hred hT C)
            (T := k)).toMonoidHom))
    (d : Cocharacter k (Spec[k] A))
    (hd1 : ∀ t, cocharEval (k := k) d t ∈ simpleFactorPoints I hred hT C)
    (hXP : X ≤ parSubgroup k k d) :
    ∃ u, u ∈ simpleFactorPoints I hred hT C ∧ u ∈ parSubgroup k k d ∧
      ∀ y ∈ killSubgroup (k := k) (connectedProjection I hred hT C X),
        u⁻¹ * y * u ∈ leviSubgroup k k d := by
  have hML := complementPoints_le_leviSubgroup I hred hT C hd1
  have hdC : CocharFactorsThrough (simpleFactorIdeal I hred hT C) d := by
    rw [cocharFactorsThrough_iff_forall_cocharEval]
    intro t
    exact (killsIdeal_simpleFactorIdeal_iff I hred hT C _).mpr (hd1 t)
  have hπP : killSubgroup (k := k) (connectedProjection I hred hT C X) ≤ parSubgroup k k d :=
    (killSubgroup_connectedProjection_le_projectionImage I hred hT C hX.1).trans
      ((projectionImage_le_sup_complementPoints I hred hT C _).trans
        (sup_le hXP (hML.trans (leviSubgroup_le_parSubgroup d k))))
  have hmap := map_connectedProjectionInFactor I hred hT C X
  obtain ⟨u, hu1, hu2, hu3⟩ := quot_conj (simpleFactorIdeal I hred hT C)
    (isReductive_simpleFactor I hred hT C) _ h d hdC (hmap.le.trans hπP)
  exact ⟨u, (killsIdeal_simpleFactorIdeal_iff I hred hT C _).mp hu1, hu2,
    fun y hy => hu3 y (hmap.ge hy)⟩

/-- `X` `H`-cr implies `π_C(X)` `H_C`-cr. -/
theorem forward (C : GroupRootComponent I hred hT) (X : Subgroup (WithConv (A →ₐ[k] k)))
    (hX : IsConnectedClosedPoints X)
    (h : IsGCompletelyReducible k A
      (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k (A ⧸ simpleFactorIdeal I hred hT C)
        ((connectedProjectionInFactor I hred hT C X).map
          (Spec.mapMulEquiv (R := k) (S := A ⧸ simpleFactorIdeal I hred hT C)
            (T := k)).toMonoidHom) := by
  by_contra hn
  obtain ⟨c, hcC, hP, hno, hrest⟩ :=
    exists_cochar_of_not_isGCompletelyReducible_connectedProjectionInFactor I hred hT C hX hn
  obtain ⟨v, hv, hvL⟩ :=
    exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred c hP h
  refine hno v⁻¹ ?_ ?_
  · rw [killsIdeal_unipotent_iff_mem, mem_dynamicUnipotent_mapMulEquiv_iff]
    exact inv_mem hv
  · rintro _ ⟨x, hx, rfl⟩
    have := hvL x hx
    simpa [MulAut.conj_apply] using this

/-- If every `π_C(X)` is `H_C`-cr then `X` is `H`-cr. -/
theorem backward (X : Subgroup (WithConv (A →ₐ[k] k))) (hX : IsConnectedClosedPoints X)
    (h : ∀ C, IsGCompletelyReducible k (A ⧸ simpleFactorIdeal I hred hT C)
        ((connectedProjectionInFactor I hred hT C X).map
          (Spec.mapMulEquiv (R := k) (S := A ⧸ simpleFactorIdeal I hred hT C)
            (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A
      (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  apply isGCompletelyReducible_of_forall_conj_le_leviSubgroup
  intro c hXP
  obtain ⟨d, hd1, hd2, hd3, hd4⟩ := cochar_components I hred hT c
  choose u hu1 hu2 hu3 using fun C =>
    component_conj I hred hT C X hX (h C) (d C) (hd1 C) (hXP.trans (hd2 C))
  obtain ⟨U, hUP, hU⟩ := glue I hred hT u hu1 _ (fun C => hd3 C ⟨hu1 C, hu2 C⟩)
  have hUL : ∀ x ∈ X, U⁻¹ * x * U ∈ leviSubgroup k k c := by
    intro x hx
    apply hd4
    intro C
    have hML := complementPoints_le_leviSubgroup I hred hT C (hd1 C)
    obtain ⟨m, hm, hUm⟩ := hU C
    have hnorm := complementPoints_normal I hred hT C
    obtain ⟨y, hy, m', hm', rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (le_connectedProjection_sup_complementPoints I hred hT C hX hx)
    have hcomm := (commute_of_mem_simpleFactorPoints_of_mem_complementPoints I hred hT
      (hu1 C) hm').eq
    have e : U⁻¹ * (y * m') * U = m⁻¹ * ((u C)⁻¹ * y * u C) * m' * m := by
      rw [hUm, mul_inv_rev]
      simp only [mul_assoc]
      rw [← mul_assoc m' (u C), ← hcomm, mul_assoc]
    rw [e]
    exact mul_mem (mul_mem (mul_mem (inv_mem (hML hm)) (hu3 C y hy)) (hML hm')) (hML hm)
  obtain ⟨l, hl, v, hv, hlv⟩ := par_decomp c (inv_mem hUP)
  refine ⟨v, hv, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change v * x * v⁻¹ ∈ _
  have hv' : v = l⁻¹ * U⁻¹ := by rw [hlv]; group
  have e : v * x * v⁻¹ = l⁻¹ * (U⁻¹ * x * U) * l := by rw [hv']; group
  rw [e]
  exact mul_mem (mul_mem (inv_mem hl) (hUL x hx)) hl

end


end ProductCR

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- **Bate–Martin–Röhrle, Lemma 4.2, for the simple factors.** Let `H = Spec A` be connected reductive over `k = k̄`, with maximal torus
`T = Spec (A ⧸ I)` and simple factors `H_C`, `C` running over the irreducible components of the root system. Let `X = Spec (A ⧸ K)` be a closed
connected subgroup of `H`, not necessarily reductive. Then `X` is `H`-completely reducible iff, for every `C`, the connected projection `π_C(X)`
(`connectedProjectionInFactor`, a subgroup of `H_C(k)`) is `H_C`-completely reducible. -/
theorem isGCompletelyReducible_iff_forall_connectedProjection (hred : IsReductive k (Spec[k] A))
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    (K : Ideal A) [K.IsHopfIdeal k] [IsDomain (A ⧸ K)] :
    IsGCompletelyReducible k A ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
      ∀ C : GroupRootComponent I hred hT, IsGCompletelyReducible k _
        ((connectedProjectionInFactor I hred hT C (killSubgroup (k := k) K)).map (Spec.mapMulEquiv (R := k) (S := A ⧸ simpleFactorIdeal I hred hT C) (T := k)).toMonoidHom) := by
  have hKp : K.IsPrime := (Ideal.Quotient.isDomain_iff_prime K).mp inferInstance
  have hX := isConnectedClosedPoints_killSubgroup (k := k) K
  exact ⟨fun h C => ProductCR.forward I hred hT C _ hX h, ProductCR.backward I hred hT _ hX⟩

/-- `ProductCRViaIsogeny` holds (Bate, Martin and Röhrle, *Complete reducibility and commuting subgroups*, J. reine angew. Math. 621 (2008), Lemma 4.2,
second assertion). -/
theorem productCRViaIsogeny (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A] : ProductCRViaIsogeny k A :=
  fun hred I _ _ hT K _ _ _ => isGCompletelyReducible_iff_forall_connectedProjection hred I hT K

end GroupScheme
end AlgebraicGeometry
