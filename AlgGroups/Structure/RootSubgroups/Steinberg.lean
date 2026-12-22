import AlgGroups.Structure.RootSubgroups.Bruhat

/-!
# Steinberg calculus on `k`-points in `C_α` (P4)

Setting: `k = k̄`, `G = Spec A` connected reductive, `T = Spec (A ⧸ I)` a maximal torus, `α` a root,
`x_α = rootPt`, `x_{-α}` the root map of `-α`, `C_α = Spec (A ⧸ rootLeviIdeal I hT α)`, and `α^∨` the
coroot of `rootDatum`, realised by a cocharacter `γ` through `T` with `cocharLatticeOf γ = α^∨`
(`exists_cocharLatticeOf_eq`); we write `α^∨(t) = cocharEval γ t`.

For `c ∈ k` put `y(b) = x_{-α}(c b)` (`steinY`) and `m(t) = x_α(t) y(-t⁻¹) x_α(t)` (`steinM`),
`m = m(1) = x_α(1) y(-1) x_α(1)`. Conventions are those of `SL₂` with `x_α(a) = [[1,a],[0,1]]`,
`y(b) = [[1,0],[b,1]]`, `α^∨(t) = diag(t, t⁻¹)`: then `m = [[0,1],[-1,0]]`.

## Main results

* `rootPt_add`, `rootPt_neg`: `x_α` is a homomorphism `k → G(k)`.
* `exists_steinM_mem_normalizerPoints`, `exists_steinberg_normalised` (a): there is `c ≠ 0`
  such that `m ∈ N_G(T)(k) ∩ C_α(k)` represents `s_α`, `m x_α(a) m⁻¹ = y(-a)` and
  `m y(b) m⁻¹ = x_α(-b)` (the conjugation formulas for any such `c`:
  `steinM_mul_rootPt_mul_inv`, `steinM_mul_steinY_mul_inv`).
* `weyl_mul_coroot_mul_inv`: `n α^∨(r) n⁻¹ = α^∨(r)⁻¹` for `n` representing `s_α`.
* `steinM_mul_inv_steinM_one`, `steinM_mem_normalizerPoints` (b): for such `c` and `t ∈ kˣ`,
  `m(t) ∈ N_G(T)(k)` and `m(t) m(1)⁻¹ = α^∨(t)`.
* `rootPt_mul_steinY` (c): for such `c` and `1 + ab ≠ 0`,
  `x_α(a) y(b) = y(b/(1+ab)) α^∨(1+ab) x_α(a/(1+ab))`.
* `steinberg_calculus`: (a), (b), (c) together for one `c`.

## Route

(a) `x_{-α}(1) ∉ B = C_α ∩ P_G(μ)` (`U_{-α} ∩ B = 1`), so by the rank-one Bruhat decomposition
(`rankOne_bruhat`) and `B(k) = T(k) U_α(k)` (Levi decomposition of `P_G(μ)`),
`m₀ = x_α(p) x_{-α}(1) x_α(q) ∈ n T(k)` for the Weyl element `n`. Uniqueness of `p` (from
`U_{-α} ∩ B = 1`) applied to `m₀` and to `t₀ m₀⁻¹ t₀⁻¹` with `α(t₀) = -1` gives `p = q`; `p ≠ 0` since
otherwise `x_{-α}(1)` would normalise `T` and swap `U_{±α}`. Conjugating by `t` with `α(t) = p⁻¹`
gives `m` with `c = -p`. (b) `m(t) = τ m τ⁻¹` for `τ = α^∨(r)`, `r² = t`, and `m α^∨(r) m⁻¹ =
α^∨(r)⁻¹` since `s_α α^∨ = -α^∨`. (c) Writing `y(b) = x_α(1/b) α^∨(-1/b) m x_α(1/b)` (from (b)),
both sides reduce to `m α^∨(w) m⁻¹ = α^∨(w)⁻¹`. The conjugation formulas of (a) then follow from
(c) by a direct computation.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section Basics

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

omit [IsAlgClosed k] in
/-- In `𝔾ₐ(k)`, `ev_a * ev_b = ev_{a+b}`. -/
lemma gaHopf_toConv_aeval_mul (a b : k) :
    (WithConv.toConv (GaHopf.aeval k a) : WithConv (GaHopf k →ₐ[k] k)) *
      WithConv.toConv (GaHopf.aeval k b) = WithConv.toConv (GaHopf.aeval k (a + b)) := by
  apply WithConv.ofConv_injective
  apply GaHopf.algHom_ext k
  change Algebra.TensorProduct.lmul' k (S := k) (Algebra.TensorProduct.map
    (GaHopf.aeval k a) (GaHopf.aeval k b) (Coalgebra.comul (R := k) (GaHopf.X k))) =
      GaHopf.aeval k (a + b) (GaHopf.X k)
  rw [GaHopf.comul_X]
  simp

omit [IsDomain (A ⧸ I)] in
/-- `x_α(a + b) = x_α(a) x_α(b)`. -/
theorem rootPt_add (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (a b : k) :
    rootPt I hred hT hα (a + b) = rootPt I hred hT hα a * rootPt I hred hT hα b := by
  let ψ : A →ₐc[k] GaHopf k :=
    ((rootSubgroupBialgEquiv I hred hT hα).symm.toBialgHom : A ⧸ rootSubgroupIdeal I hT α →ₐc[k] GaHopf k).comp
      (Bialgebra.Quotient.mkBialgHom (rootSubgroupIdeal I hT α))
  have h : ∀ c : k, rootPt I hred hT hα c =
      kPointsPullHom (k := k) ψ (WithConv.toConv (GaHopf.aeval k c)) := fun c => rfl
  rw [h, h, h, ← map_mul, gaHopf_toConv_aeval_mul]

omit [IsDomain (A ⧸ I)] in
/-- `x_α(-a) = x_α(a)⁻¹`. -/
theorem rootPt_neg (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (a : k) :
    rootPt I hred hT hα (-a) = (rootPt I hred hT hα a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rootPt_add, neg_add_cancel, rootPt_zero]

/-- `t x_{-α}(b) t⁻¹ = x_{-α}(α(t)⁻¹ b)` for `t ∈ T(k)`. -/
theorem torusPt_mul_rootPt_neg_mul_inv (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) (b : k) :
    t * rootPt I hred hT (neg_mem_rootSet I hred hT hα) b * t⁻¹ =
      rootPt I hred hT (neg_mem_rootSet I hred hT hα)
        ((torusPtChar I t ht (Multiplicative.ofAdd α))⁻¹ * b) := by
  rw [torusPt_mul_rootPt_mul_inv, ofAdd_neg, map_inv]

end Basics


section Calculus

open ReflectionParabolic

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)

/-- The renormalised negative root map `y(b) = x_{-α}(c b)`. -/
noncomputable def steinY (c b : k) : WithConv (A →ₐ[k] k) :=
  rootPt I hred hT (neg_mem_rootSet I hred hT hα) (c * b)

/-- `m(t) = x_α(t) y(-t⁻¹) x_α(t)` with `y = steinY c`. -/
noncomputable def steinM (c t : k) : WithConv (A →ₐ[k] k) :=
  rootPt I hred hT hα t * steinY I hred hT hα c (-t⁻¹) * rootPt I hred hT hα t

lemma steinY_add (c a b : k) :
    steinY I hred hT hα c (a + b) = steinY I hred hT hα c a * steinY I hred hT hα c b := by
  rw [steinY, steinY, steinY, mul_add, rootPt_add]

lemma steinY_zero (c : k) : steinY I hred hT hα c 0 = 1 := by
  rw [steinY, mul_zero, rootPt_zero]

lemma steinY_neg (c b : k) : steinY I hred hT hα c (-b) = (steinY I hred hT hα c b)⁻¹ := by
  rw [steinY, steinY, mul_neg, rootPt_neg]

/-- `t y(b) t⁻¹ = y(α(t)⁻¹ b)` for `t ∈ T(k)`. -/
lemma torusPt_mul_steinY_mul_inv (c : k) (t : WithConv (A →ₐ[k] k))
    (ht : ∀ a ∈ I, t.ofConv a = 0) (b : k) :
    t * steinY I hred hT hα c b * t⁻¹ =
      steinY I hred hT hα c ((torusPtChar I t ht (Multiplicative.ofAdd α))⁻¹ * b) := by
  rw [steinY, steinY, torusPt_mul_rootPt_neg_mul_inv I hred hT hα t ht]
  congr 1; ring

/-- `m(1)⁻¹ = m(-1)`. -/
lemma steinM_one_inv (c : k) :
    (steinM I hred hT hα c 1)⁻¹ = steinM I hred hT hα c (-1) := by
  rw [steinM, steinM, mul_inv_rev, mul_inv_rev, ← rootPt_neg I hred hT hα,
    ← steinY_neg I hred hT hα]
  norm_num [mul_assoc]

include hα in
/-- `α(α^∨(r)) = r²`. -/
lemma torusPtChar_coroot {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hγ : CocharFactorsThrough I γ)
    (hγα : cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α)
    (r : kˣ) :
    torusPtChar I (cocharEval (k := k) γ r) (cocharEval_kills I γ hγ r)
      (Multiplicative.ofAdd α) = (r : k) ^ 2 := by
  rw [torusPtChar_cocharEval I γ hγ, hγα, (rootDatum I hred hT (hasReflections I hred hT)).coroot_self hα]
  norm_num

/-- `α^∨(s)⁻¹ x_α(v) α^∨(s) = x_α(v / s²)`, in the form `x_α(v) α^∨(s) = α^∨(s) x_α(v / s²)`. -/
lemma rootPt_mul_coroot {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hγ : CocharFactorsThrough I γ)
    (hγα : cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α)
    (s : kˣ) (v : k) :
    rootPt I hred hT hα v * cocharEval (k := k) γ s =
      cocharEval (k := k) γ s * rootPt I hred hT hα (v / (s : k) ^ 2) := by
  have h := torusPt_mul_rootPt_mul_inv I hred hT hα _ (cocharEval_kills I γ hγ s⁻¹) v
  rw [torusPtChar_coroot I hred hT hα hγ hγα, cocharEval_inv, inv_inv] at h
  have e : rootPt I hred hT hα (v / (s : k) ^ 2) = rootPt I hred hT hα (((s⁻¹ : kˣ) : k) ^ 2 * v) := by
    congr 1
    rw [Units.val_inv_eq_inv_val, inv_pow, div_eq_mul_inv, mul_comm]
  rw [e, ← h]
  group

include hα in
/-- **Weyl action on the coroot.** If `n ∈ N_G(T)(k)` represents `s_α`, then
`n α^∨(r) n⁻¹ = α^∨(r)⁻¹` (as `s_α α^∨ = -α^∨`). -/
theorem weyl_mul_coroot_mul_inv (n : normalizerPoints k I)
    (hn : (QuotientGroup.mk n : WeylGroup k I) = (rootDatum I hred hT (hasReflections I hred hT)).s α)
    {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ : CocharFactorsThrough I γ)
    (hγα : cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α)
    (r : kˣ) :
    n.1 * cocharEval (k := k) γ r * n.1⁻¹ = (cocharEval (k := k) γ r)⁻¹ := by
  rw [← cocharEval_neg]
  refine (cocharEval_eq_conj_of_cocharLatticeOf_eq_smul I hT.isTorus n γ γ.neg hγ
    (cocharFactorsThrough_neg I hγ) ?_ r).symm
  refine AddMonoidHom.ext fun x => ?_
  rw [cocharLatticeOf_neg I γ hγ, weylGroup_smul_cocharLattice_apply, hn, hγα,
    (rootDatum I hred hT (hasReflections I hred hT)).s_inv_smul hα,
    (rootDatum I hred hT (hasReflections I hred hT)).s_smul hα, map_sub, map_zsmul,
    (rootDatum I hred hT (hasReflections I hred hT)).coroot_self hα]
  simp only [smul_eq_mul]
  ring

include hred hT in
/-- `T(k) ⊆ N_G(T)(k)`. -/
lemma mem_normalizerPoints_of_torus {t : WithConv (A →ₐ[k] k)} (ht : KillsIdeal k A I t) :
    t ∈ normalizerPoints k I := by
  have h : t ∈ centralizerPoints k I := by
    rw [centralizerPoints_eq_killSubgroup_of_isReductive I hred hT, mem_killSubgroup_iff]
    exact ht
  rw [centralizerPoints, mem_killSubgroup_iff] at h
  rw [normalizerPoints, mem_killSubgroup_iff]
  exact fun z hz => h z (normalizerIdeal_le_centralizerIdeal k A I hz)

include hred hT in
/-- A point of `T(k)` has trivial class in `W(G, T)`. -/
lemma mk_eq_one_of_torus (t : normalizerPoints k I) (ht : KillsIdeal k A I t.1) :
    (QuotientGroup.mk t : WeylGroup k I) = 1 := by
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
    centralizerPoints_eq_killSubgroup_of_isReductive I hred hT, mem_killSubgroup_iff]
  exact ht

include hred hT hα in
/-- `s_α⁻¹ = s_α` in `W(G, T)`. -/
lemma rootDatum_s_inv :
    ((rootDatum I hred hT (hasReflections I hred hT)).s α)⁻¹ =
      (rootDatum I hred hT (hasReflections I hred hT)).s α := by
  have _ : FaithfulSMul (WeylGroup k I) (CocharLattice k I) :=
    faithfulSMul_weylGroup_cocharLattice I hT.isTorus
  apply eq_of_smul_eq_smul (α := CocharLattice k I)
  intro y
  refine AddMonoidHom.ext fun x => ?_
  rw [weylGroup_smul_cocharLattice_apply, weylGroup_smul_cocharLattice_apply, inv_inv,
    (rootDatum I hred hT (hasReflections I hred hT)).s_inv_smul hα]

/-- **(a) Normalisation.** There is `c ≠ 0` such that, with `y(b) = x_{-α}(c b)`, the element
`m = x_α(1) y(-1) x_α(1)` lies in `N_G(T)(k) ∩ C_α(k)` and represents `s_α`. -/
theorem exists_steinM_mem_normalizerPoints :
    ∃ c : k, c ≠ 0 ∧ ∃ hm : steinM I hred hT hα c 1 ∈ normalizerPoints k I,
      KillsIdeal k A (rootLeviIdeal I hT α) (steinM I hred hT hα c 1) ∧
      (QuotientGroup.mk (⟨_, hm⟩ : normalizerPoints k I) : WeylGroup k I) =
        (rootDatum I hred hT (hasReflections I hred hT)).s α := by
  obtain ⟨μ, hμ, hμL, hpos, n₀, hnJ, hs, hbr⟩ := rankOne_bruhat I hred hT hα
  set J := rootLeviIdeal I hT α with hJdef
  set D := rootDatum I hred hT (hasReflections I hred hT) with hD
  have hα' : -α ∈ rootSet I hT.isTorus := neg_mem_rootSet I hred hT hα
  set x := rootPt I hred hT hα with hxdef
  set z := rootPt I hred hT hα' with hzdef
  have xadd : ∀ a b, x (a + b) = x a * x b := fun a b => rootPt_add I hred hT hα a b
  have xneg : ∀ a, x (-a) = (x a)⁻¹ := fun a => rootPt_neg I hred hT hα a
  have zneg : ∀ a, z (-a) = (z a)⁻¹ := fun a => rootPt_neg I hred hT hα' a
  have x0 : x 0 = 1 := rootPt_zero I hred hT hα
  have z0 : z 0 = 1 := rootPt_zero I hred hT hα'
  have xinj : Function.Injective x := rootPt_injective I hred hT hα
  have zinj : Function.Injective z := rootPt_injective I hred hT hα'
  have xT : ∀ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) (a : k),
      t * x a * t⁻¹ = x (torusPtChar I t ht (Multiplicative.ofAdd α) * a) :=
    fun t ht a => torusPt_mul_rootPt_mul_inv I hred hT hα t ht a
  have zT : ∀ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) (a : k),
      t * z a * t⁻¹ = z ((torusPtChar I t ht (Multiplicative.ofAdd α))⁻¹ * a) :=
    fun t ht a => torusPt_mul_rootPt_neg_mul_inv I hred hT hα t ht a
  -- `B(k)` and `C_α(k)` as subgroups
  let HB : Subgroup (WithConv (A →ₐ[k] k)) :=
    killSubgroup (k := k) J ⊓ killSubgroup (k := k) (dynamicParabolicIdeal k A μ)
  have hHB : ∀ g, g ∈ HB ↔ KillsIdeal k A (J ⊔ dynamicParabolicIdeal k A μ) g := by
    intro g
    rw [CommutingCocharacters.killsIdeal_sup_iff (R := k) (T := k), Subgroup.mem_inf,
      mem_killSubgroup_iff, mem_killSubgroup_iff]
  have hJmem : ∀ g, g ∈ killSubgroup (k := k) J ↔ KillsIdeal k A J g :=
    fun g => mem_killSubgroup_iff _ g
  have hUmem : ∀ g, g ∈ killSubgroup (k := k) (rootSubgroupIdeal I hT (-α)) ↔
      KillsIdeal k A (rootSubgroupIdeal I hT (-α)) g := fun g => mem_killSubgroup_iff _ g
  -- `U_{-α}(k) ∩ B(k) = 1`
  have hneg : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (rootSubgroupIdeal I hT (-α)) g →
      g ∈ HB → g = 1 := by
    intro g hg hgB
    rw [hHB] at hgB
    have hμn := cocharFactorsThrough_neg I hμ
    have hposn : 0 < cocharLatticeOf I μ.neg hμn (-α) := by
      rw [cocharLatticeOf_neg, map_neg, neg_neg]; exact hpos
    rw [← rootSubgroupIdealOf_eq_rootSubgroupIdeal I hred hT hα' μ.neg hμn hposn] at hg
    apply eq_one_of_mem_uniSubgroup_neg_of_mem_parSubgroup μ
    · rw [← killsIdeal_unipotent_iff]
      exact fun w hw => hg w (Ideal.mem_sup_right hw)
    · rw [← killsIdeal_parabolic_iff]
      exact fun w hw => hgB w (Ideal.mem_sup_right hw)
  have hUB : ∀ a, x a ∈ HB := fun a => (hHB _).mpr
    (killsIdeal_rootLevi_sup_of_killsIdeal_rootSubgroup I hred hT hα μ hμ hpos
      (killsIdeal_rootPt I hred hT hα a))
  have hTB : ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I t → t ∈ HB := fun t ht =>
    (hHB _).mpr (killsIdeal_rootLevi_sup_of_torus I hT α μ hμL ht)
  have hTJ : ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I t → KillsIdeal k A J t :=
    fun t ht w hw => ht w (rootLeviIdeal_le I hT α hw)
  -- admissible Weyl elements swap `U_α` and `U_{-α}`
  have hsw : ∀ M : normalizerPoints k I, KillsIdeal k A J M.1 →
      (QuotientGroup.mk M : WeylGroup k I) = D.s α →
      ∀ v, KillsIdeal k A (rootSubgroupIdeal I hT (-α)) (M.1⁻¹ * x v * M.1) := by
    intro M hMJ hMs v
    have hw' : (QuotientGroup.mk M⁻¹ : WeylGroup k I) • α = -α := by
      rw [QuotientGroup.mk_inv, hMs, rootDatum_s_inv I hred hT hα]
      exact D.s_smul_self hα
    have hMJ' : KillsIdeal k A J (M⁻¹ : normalizerPoints k I).1 := by
      rw [← hJmem] at hMJ ⊢
      exact inv_mem hMJ
    have h := killsIdeal_conj_rootSubgroupIdeal I hred hT hα M⁻¹ hMJ' hw'
      (killsIdeal_rootPt I hred hT hα v)
    simpa only [Subgroup.coe_inv, inv_inv] using h
  -- the class of an element of `T(k)` in `W` is trivial; equal classes differ by `T(k)`
  have hTcl : ∀ M M' : normalizerPoints k I,
      (QuotientGroup.mk M : WeylGroup k I) = QuotientGroup.mk M' →
      KillsIdeal k A I (M.1⁻¹ * M'.1) := by
    intro M M' h
    have h1 := QuotientGroup.eq.mp h
    rw [Subgroup.mem_subgroupOf, centralizerPoints_eq_killSubgroup_of_isReductive I hred hT,
      mem_killSubgroup_iff] at h1
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using h1
  -- uniqueness of the first coordinate in `x_α(p) M x_α(q)`
  have huniq : ∀ (p q p' q' : k) (M M' : normalizerPoints k I), KillsIdeal k A J M.1 →
      (QuotientGroup.mk M : WeylGroup k I) = D.s α →
      (QuotientGroup.mk M' : WeylGroup k I) = D.s α →
      x p * M.1 * x q = x p' * M'.1 * x q' → p = p' := by
    intro p q p' q' M M' hMJ hMs hM's h
    have e : M.1⁻¹ * x (p - p') * M.1 = (M.1⁻¹ * M'.1) * x (q' - q) := by
      rw [show p - p' = -p' + p by ring, show q' - q = q' + -q by ring, xadd, xadd, xneg, xneg]
      have h2 : x p * M.1 = x p' * M'.1 * x q' * (x q)⁻¹ := by rw [← h]; group
      calc M.1⁻¹ * ((x p')⁻¹ * x p) * M.1 = M.1⁻¹ * (x p')⁻¹ * (x p * M.1) := by group
        _ = _ := by rw [h2]; group
    have hB : M.1⁻¹ * x (p - p') * M.1 ∈ HB := by
      rw [e]
      exact mul_mem (hTB _ (hTcl M M' (hMs.trans hM's.symm))) (hUB _)
    have h1 := hneg _ (hsw M hMJ hMs (p - p')) hB
    have h3 : x (p - p') = x 0 := by
      rw [x0]
      calc x (p - p') = M.1 * (M.1⁻¹ * x (p - p') * M.1) * M.1⁻¹ := by group
        _ = 1 := by rw [h1]; group
    exact sub_eq_zero.mp (xinj h3)
  -- `x_{-α}(1) ∈ C_α(k) \ B(k)`
  have hz1J : KillsIdeal k A J (z 1) := by
    intro w hw
    apply killsIdeal_rootPt I hred hT hα' 1 w
    have hw' : w ∈ rootLeviIdeal I hT (-α) := by rw [rootLeviIdeal_neg]; exact hw
    exact Ideal.mem_sup_left hw'
  have hz1B : ¬ KillsIdeal k A (J ⊔ dynamicParabolicIdeal k A μ) (z 1) := by
    intro h
    have h1 := hneg _ (killsIdeal_rootPt I hred hT hα' 1) ((hHB _).mpr h)
    rw [← z0] at h1
    exact one_ne_zero (zinj h1)
  obtain ⟨⟨a, b⟩, ⟨hbB, hab⟩, -⟩ := (hbr (z 1) hz1J).resolve_left hz1B
  simp only at hbB hab
  -- `B(k) = T(k) U_α(k)`
  have hbP : KillsIdeal k A (dynamicParabolicIdeal k A μ) b :=
    fun w hw => hbB w (Ideal.mem_sup_right hw)
  have hbJ : KillsIdeal k A J b := fun w hw => hbB w (Ideal.mem_sup_left hw)
  obtain ⟨l, v, hl, hv, rfl⟩ := exists_levi_mul_unipotent μ hbP
  rw [hμL] at hl
  have hvJ : KillsIdeal k A J v := by
    rw [← hJmem] at hbJ ⊢
    have := mul_mem (inv_mem ((hJmem l).mpr (hTJ l hl))) hbJ
    rwa [inv_mul_cancel_left] at this
  have hvU : KillsIdeal k A (rootSubgroupIdeal I hT α) v := by
    rw [← rootSubgroupIdealOf_eq_rootSubgroupIdeal I hred hT hα μ hμ hpos]
    exact (CommutingCocharacters.killsIdeal_sup_iff (R := k) (T := k) _ _ v).mpr ⟨hvJ, hv⟩
  obtain ⟨d, rfl⟩ := exists_rootPt_eq_of_killsIdeal I hred hT hα hvU
  -- `M₀ = n₀ l = x_α(-a) x_{-α}(1) x_α(-d)`
  let L : normalizerPoints k I := ⟨l, mem_normalizerPoints_of_torus I hred hT hl⟩
  have hL1 : (QuotientGroup.mk L : WeylGroup k I) = 1 := mk_eq_one_of_torus I hred hT L hl
  set M₀ : normalizerPoints k I := n₀ * L with hM₀
  have hM₀s : (QuotientGroup.mk M₀ : WeylGroup k I) = D.s α := by
    rw [hM₀, QuotientGroup.mk_mul, hL1, mul_one, hs]
  have hM₀J : KillsIdeal k A J M₀.1 := by
    rw [← hJmem] at hnJ ⊢
    exact mul_mem hnJ ((hJmem l).mpr (hTJ l hl))
  have hz1 : z 1 = x a * M₀.1 * x d := by
    rw [hab]; simp only [hM₀, Subgroup.coe_mul, L, mul_assoc]; rfl
  have hM₀eq : M₀.1 = x (-a) * z 1 * x (-d) := by
    rw [hz1, xneg, xneg]; group
  generalize -a = p at hM₀eq
  generalize -d = q at hM₀eq
  -- `p = q`
  obtain ⟨t₀, ht₀, hαt₀⟩ := exists_torusPtChar_eq I hT.isTorus hα.1 (-1)
  let T₀ : normalizerPoints k I := ⟨t₀, mem_normalizerPoints_of_torus I hred hT ht₀⟩
  have hT₀1 : (QuotientGroup.mk T₀ : WeylGroup k I) = 1 := mk_eq_one_of_torus I hred hT T₀ ht₀
  set M₁ : normalizerPoints k I := T₀ * M₀⁻¹ * T₀⁻¹ with hM₁
  have hM₁s : (QuotientGroup.mk M₁ : WeylGroup k I) = D.s α := by
    rw [hM₁, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_inv, hT₀1, hM₀s, inv_one, one_mul, mul_one, rootDatum_s_inv I hred hT hα]
  have hM₁eq : M₁.1 = x q * z 1 * x p := by
    have e : M₁.1 = (t₀ * x (-q) * t₀⁻¹) * (t₀ * z (-1) * t₀⁻¹) * (t₀ * x (-p) * t₀⁻¹) := by
      simp only [hM₁, Subgroup.coe_mul, Subgroup.coe_inv, T₀]
      rw [hM₀eq, xneg, xneg, zneg]
      group
    rw [e, xT t₀ ht₀, zT t₀ ht₀, xT t₀ ht₀, hαt₀]
    simp
  have hpq : p = q := by
    have h1 : z 1 = x (-p) * M₀.1 * x (-q) := by rw [hM₀eq, xneg, xneg]; group
    have h2 : z 1 = x (-q) * M₁.1 * x (-p) := by rw [hM₁eq, xneg, xneg]; group
    have := huniq (-p) (-q) (-q) (-p) M₀ M₁ hM₀J hM₀s hM₁s (h1.symm.trans h2)
    exact neg_injective this
  rw [← hpq] at hM₀eq
  -- `p ≠ 0`
  have hp : p ≠ 0 := by
    intro hp0
    rw [hp0, x0, one_mul, mul_one] at hM₀eq
    have h1 := hsw M₀ hM₀J hM₀s 1
    rw [hM₀eq] at h1
    have h2 : KillsIdeal k A (rootSubgroupIdeal I hT (-α)) (x 1) := by
      rw [← hUmem] at h1 ⊢
      have hz : z 1 ∈ killSubgroup (k := k) (rootSubgroupIdeal I hT (-α)) :=
        (hUmem _).mpr (killsIdeal_rootPt I hred hT hα' 1)
      have := mul_mem (mul_mem hz h1) (inv_mem hz)
      rwa [show z 1 * ((z 1)⁻¹ * x 1 * z 1) * (z 1)⁻¹ = x 1 by group] at this
    have h3 := hneg _ h2 (hUB 1)
    rw [← x0] at h3
    exact one_ne_zero (xinj h3)
  -- rescale by `t₁` with `α(t₁) = p⁻¹`
  obtain ⟨t₁, ht₁, hαt₁⟩ := exists_torusPtChar_eq I hT.isTorus hα.1 (Units.mk0 p⁻¹ (inv_ne_zero hp))
  let T₁ : normalizerPoints k I := ⟨t₁, mem_normalizerPoints_of_torus I hred hT ht₁⟩
  have hT₁1 : (QuotientGroup.mk T₁ : WeylGroup k I) = 1 := mk_eq_one_of_torus I hred hT T₁ ht₁
  refine ⟨-p, neg_ne_zero.mpr hp, ?_⟩
  have heq : steinM I hred hT hα (-p) 1 = (T₁ * M₀ * T₁⁻¹).1 := by
    have e : (T₁ * M₀ * T₁⁻¹).1 =
        (t₁ * x p * t₁⁻¹) * (t₁ * z 1 * t₁⁻¹) * (t₁ * x p * t₁⁻¹) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, T₁]
      rw [hM₀eq]
      group
    rw [e, xT t₁ ht₁, zT t₁ ht₁, hαt₁, steinM, steinY]
    simp only [Units.val_mk0, inv_inv, mul_one, inv_one]
    rw [inv_mul_cancel₀ hp, neg_mul_neg, mul_one]
  have hm : steinM I hred hT hα (-p) 1 ∈ normalizerPoints k I := heq ▸ (T₁ * M₀ * T₁⁻¹).2
  refine ⟨hm, ?_, ?_⟩
  · rw [heq, ← hJmem]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, T₁]
    have h₁ := (hJmem t₁).mpr (hTJ t₁ ht₁)
    exact mul_mem (mul_mem h₁ ((hJmem _).mpr hM₀J)) (inv_mem h₁)
  · have e : (⟨_, hm⟩ : normalizerPoints k I) = T₁ * M₀ * T₁⁻¹ := Subtype.ext heq
    rw [e, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hT₁1, hM₀s,
      inv_one, one_mul, mul_one]

section Normalised

variable (c : k) (hm : steinM I hred hT hα c 1 ∈ normalizerPoints k I)
  (hms : (QuotientGroup.mk (⟨_, hm⟩ : normalizerPoints k I) : WeylGroup k I) =
    (rootDatum I hred hT (hasReflections I hred hT)).s α)
  {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hγ : CocharFactorsThrough I γ)
  (hγα : cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α)

include hms hγα in
/-- `m(t) = α^∨(t) m(1)`, provided `m(1) ∈ N_G(T)(k)` represents `s_α`. -/
theorem steinM_eq_coroot_mul (t : kˣ) :
    steinM I hred hT hα c t = cocharEval (k := k) γ t * steinM I hred hT hα c 1 := by
  obtain ⟨r, hr⟩ := exists_units_zpow_eq (k := k) (m := 2) (by norm_num) t
  have hr' : (r : k) ^ 2 = t := by rw [← hr]; norm_cast
  set τ := cocharEval (k := k) γ r with hτdef
  have hτ := cocharEval_kills I γ hγ r
  have hατ := torusPtChar_coroot I hred hT hα hγ hγα r
  have key : steinM I hred hT hα c t = τ * steinM I hred hT hα c 1 * τ⁻¹ := by
    have e : τ * steinM I hred hT hα c 1 * τ⁻¹ = (τ * rootPt I hred hT hα 1 * τ⁻¹) *
        (τ * steinY I hred hT hα c (-1⁻¹) * τ⁻¹) * (τ * rootPt I hred hT hα 1 * τ⁻¹) := by
      rw [steinM]; group
    rw [e, torusPt_mul_rootPt_mul_inv I hred hT hα τ hτ,
      torusPt_mul_steinY_mul_inv I hred hT hα c τ hτ, hατ, hr', steinM]
    congr 2
    · rw [mul_one]
    · congr 1; rw [inv_one]; ring
    · rw [mul_one]
  have hW := weyl_mul_coroot_mul_inv I hred hT hα ⟨_, hm⟩ hms hγ hγα r
  calc steinM I hred hT hα c t
      = τ * (steinM I hred hT hα c 1 * τ * (steinM I hred hT hα c 1)⁻¹)⁻¹ *
          steinM I hred hT hα c 1 := by rw [key]; group
    _ = τ * τ * steinM I hred hT hα c 1 := by rw [hW, inv_inv]
    _ = cocharEval (k := k) γ t * steinM I hred hT hα c 1 := by
        rw [hτdef, ← cocharEval_mul]
        congr 2
        ext
        rw [Units.val_mul, ← hr', sq]

include hms hγα in
/-- **(b) The coroot.** If `m = x_α(1) y(-1) x_α(1) ∈ N_G(T)(k)` represents `s_α` and
`γ` realises the coroot `α^∨`, then `m(t) m(1)⁻¹ = α^∨(t)` for `t ∈ kˣ`. -/
theorem steinM_mul_inv_steinM_one (t : kˣ) :
    steinM I hred hT hα c t * (steinM I hred hT hα c 1)⁻¹ = cocharEval (k := k) γ t := by
  rw [steinM_eq_coroot_mul I hred hT hα c hm hms hγ hγα, mul_inv_cancel_right]

include hms hγα in
/-- **(b)** `m(t) ∈ N_G(T)(k)` for `t ∈ kˣ`. -/
theorem steinM_mem_normalizerPoints (t : kˣ) :
    steinM I hred hT hα c t ∈ normalizerPoints k I := by
  rw [steinM_eq_coroot_mul I hred hT hα c hm hms hγ hγα]
  exact mul_mem (mem_normalizerPoints_of_torus I hred hT (cocharEval_kills I γ hγ t)) hm

include hms hγα in
/-- `y(b) = x_α(1/b) α^∨(-1/b) m x_α(1/b)` for `b ≠ 0`. -/
lemma steinY_eq_of_ne_zero {b : k} (hb : b ≠ 0) :
    steinY I hred hT hα c b = rootPt I hred hT hα (1 / b) *
      cocharEval (k := k) γ (Units.mk0 (-1 / b) (by simpa using hb)) *
        steinM I hred hT hα c 1 * rootPt I hred hT hα (1 / b) := by
  have e1 := steinM_eq_coroot_mul I hred hT hα c hm hms hγ hγα
    (Units.mk0 (-1 / b) (by simpa using hb))
  rw [steinM, Units.val_mk0, show -(-1 / b)⁻¹ = b by field_simp] at e1
  have e2 : rootPt I hred hT hα (1 / b) * rootPt I hred hT hα (-1 / b) = 1 := by
    rw [← rootPt_add, show 1 / b + -1 / b = 0 by ring, rootPt_zero]
  have e3 : rootPt I hred hT hα (-1 / b) * rootPt I hred hT hα (1 / b) = 1 := by
    rw [← rootPt_add, show -1 / b + 1 / b = 0 by ring, rootPt_zero]
  calc steinY I hred hT hα c b
      = (rootPt I hred hT hα (1 / b) * rootPt I hred hT hα (-1 / b)) *
          steinY I hred hT hα c b *
          (rootPt I hred hT hα (-1 / b) * rootPt I hred hT hα (1 / b)) := by rw [e2, e3]; group
    _ = rootPt I hred hT hα (1 / b) * (rootPt I hred hT hα (-1 / b) *
          steinY I hred hT hα c b * rootPt I hred hT hα (-1 / b)) *
          rootPt I hred hT hα (1 / b) := by group
    _ = _ := by rw [e1]; group

include hms hγα in
/-- **(c) Relation R.** If `m = x_α(1) y(-1) x_α(1) ∈ N_G(T)(k)` represents `s_α` and `γ`
realises `α^∨`, then for `1 + ab ≠ 0`:
`x_α(a) y(b) = y(b/(1+ab)) α^∨(1+ab) x_α(a/(1+ab))`. -/
theorem rootPt_mul_steinY (a b : k) (h : 1 + a * b ≠ 0) :
    rootPt I hred hT hα a * steinY I hred hT hα c b =
      steinY I hred hT hα c (b / (1 + a * b)) * cocharEval (k := k) γ (Units.mk0 _ h) *
        rootPt I hred hT hα (a / (1 + a * b)) := by
  by_cases hb : b = 0
  · subst hb
    have hu : Units.mk0 (1 + a * 0) h = 1 := by ext; simp
    rw [hu, cocharEval_one]
    simp [steinY_zero]
  set w := 1 + a * b with hwdef
  have hbw : b / w ≠ 0 := div_ne_zero hb h
  set m := steinM I hred hT hα c 1 with hmdef
  set W := Units.mk0 w h
  set S := Units.mk0 (-1 / b) (by simpa using hb)
  set S' := Units.mk0 (-1 / (b / w)) (by simpa using hbw)
  have F2 : cocharEval (k := k) γ S' = cocharEval (k := k) γ S * cocharEval (k := k) γ W := by
    rw [← cocharEval_mul]
    congr 1
    ext
    simp only [S', S, W, Units.val_mul, Units.val_mk0]
    field_simp
  have F3 : rootPt I hred hT hα (w / b) * cocharEval (k := k) γ W =
      cocharEval (k := k) γ W * rootPt I hred hT hα (1 / (w * b)) := by
    rw [rootPt_mul_coroot I hred hT hα hγ hγα]
    congr 2
    simp only [W, Units.val_mk0]
    field_simp
  have F4 : m * cocharEval (k := k) γ W = (cocharEval (k := k) γ W)⁻¹ * m := by
    have hW := weyl_mul_coroot_mul_inv I hred hT hα ⟨_, hm⟩ hms hγ hγα W
    rw [← hW]; simp only [hmdef]; group
  have F5 : rootPt I hred hT hα (1 / (w * b)) * rootPt I hred hT hα (a / w) =
      rootPt I hred hT hα (1 / b) := by
    rw [← rootPt_add]
    congr 1
    rw [hwdef]
    field_simp
  have F6 : rootPt I hred hT hα a * rootPt I hred hT hα (1 / b) =
      rootPt I hred hT hα (w / b) := by
    rw [← rootPt_add]
    congr 1
    rw [hwdef]
    field_simp
    ring
  rw [steinY_eq_of_ne_zero I hred hT hα c hm hms hγ hγα hb,
    steinY_eq_of_ne_zero I hred hT hα c hm hms hγ hγα hbw, one_div_div]
  change _ = rootPt I hred hT hα (w / b) * cocharEval (k := k) γ S' * m *
    rootPt I hred hT hα (w / b) * cocharEval (k := k) γ W * rootPt I hred hT hα (a / w)
  calc rootPt I hred hT hα a * (rootPt I hred hT hα (1 / b) * cocharEval (k := k) γ S * m *
        rootPt I hred hT hα (1 / b))
      = (rootPt I hred hT hα a * rootPt I hred hT hα (1 / b)) * cocharEval (k := k) γ S * m *
          rootPt I hred hT hα (1 / b) := by group
    _ = rootPt I hred hT hα (w / b) * cocharEval (k := k) γ S *
          (cocharEval (k := k) γ W * (cocharEval (k := k) γ W)⁻¹) * m *
          (rootPt I hred hT hα (1 / (w * b)) * rootPt I hred hT hα (a / w)) := by
        rw [F6, mul_inv_cancel, mul_one, F5]
    _ = rootPt I hred hT hα (w / b) * (cocharEval (k := k) γ S * cocharEval (k := k) γ W) *
          ((cocharEval (k := k) γ W)⁻¹ * m) * rootPt I hred hT hα (1 / (w * b)) *
          rootPt I hred hT hα (a / w) := by group
    _ = rootPt I hred hT hα (w / b) * (cocharEval (k := k) γ S * cocharEval (k := k) γ W) *
          m * (cocharEval (k := k) γ W * rootPt I hred hT hα (1 / (w * b))) *
          rootPt I hred hT hα (a / w) := by rw [← F4]; group
    _ = _ := by rw [← F3, ← F2]; group

include hms hγα in
lemma steinM_mul_rootPt_mul_inv_of_ne {u : k} (hu : 1 + u ≠ 0) :
    steinM I hred hT hα c 1 * rootPt I hred hT hα u * (steinM I hred hT hα c 1)⁻¹ =
      steinY I hred hT hα c (-u) := by
  have h1 : 1 + u * 1 ≠ 0 := by simpa using hu
  have h2 : 1 + 1 * (-u / (1 + u * 1)) ≠ 0 := by
    rw [show 1 + 1 * (-u / (1 + u * 1)) = 1 / (1 + u * 1) by field_simp; ring]
    exact one_div_ne_zero h1
  have R1 := rootPt_mul_steinY I hred hT hα c hm hms hγ hγα u 1 h1
  have R2 := rootPt_mul_steinY I hred hT hα c hm hms hγ hγα 1 (-u / (1 + u * 1)) h2
  rw [show -u / (1 + u * 1) / (1 + 1 * (-u / (1 + u * 1))) = -u by field_simp; ring,
    show 1 / (1 + 1 * (-u / (1 + u * 1))) = 1 + u * 1 by field_simp; ring] at R2
  have E1 : steinY I hred hT hα c (-1) * steinY I hred hT hα c (1 / (1 + u * 1)) =
      steinY I hred hT hα c (-u / (1 + u * 1)) := by
    rw [← steinY_add]; congr 1; field_simp; ring
  have E3 : rootPt I hred hT hα (1 + u * 1) * cocharEval (k := k) γ (Units.mk0 (1 + u * 1) h1) =
      cocharEval (k := k) γ (Units.mk0 (1 + u * 1) h1) * rootPt I hred hT hα (1 / (1 + u * 1)) := by
    rw [rootPt_mul_coroot I hred hT hα hγ hγα]
    congr 2
    rw [Units.val_mk0]
    field_simp
  have E4 : cocharEval (k := k) γ (Units.mk0 _ h2) * cocharEval (k := k) γ (Units.mk0 (1 + u * 1) h1) = 1 := by
    rw [← cocharEval_mul, ← cocharEval_one (k := k) γ]
    congr 1
    ext
    simp only [Units.val_mul, Units.val_mk0, Units.val_one]
    field_simp
    ring
  have E5 : rootPt I hred hT hα (1 / (1 + u * 1)) * rootPt I hred hT hα (u / (1 + u * 1)) *
      rootPt I hred hT hα (-1) = 1 := by
    rw [← rootPt_add, ← rootPt_add, ← rootPt_zero I hred hT hα]
    congr 1
    field_simp
    ring
  have E6 : rootPt I hred hT hα 1 * rootPt I hred hT hα u * rootPt I hred hT hα (-1) =
      rootPt I hred hT hα u := by
    rw [← rootPt_add, ← rootPt_add]
    congr 1
    ring
  have hm1 : steinM I hred hT hα c 1 = rootPt I hred hT hα 1 * steinY I hred hT hα c (-1) *
      rootPt I hred hT hα 1 := by
    rw [steinM, inv_one]
  have hm1' : (steinM I hred hT hα c 1)⁻¹ = rootPt I hred hT hα (-1) *
      steinY I hred hT hα c 1 * rootPt I hred hT hα (-1) := by
    rw [steinM_one_inv, steinM, show -(-1 : k)⁻¹ = 1 by norm_num]
  calc steinM I hred hT hα c 1 * rootPt I hred hT hα u * (steinM I hred hT hα c 1)⁻¹
      = rootPt I hred hT hα 1 * steinY I hred hT hα c (-1) *
          (rootPt I hred hT hα 1 * rootPt I hred hT hα u * rootPt I hred hT hα (-1)) *
          steinY I hred hT hα c 1 * rootPt I hred hT hα (-1) := by
        rw [hm1', hm1]; simp only [mul_assoc]
    _ = rootPt I hred hT hα 1 * steinY I hred hT hα c (-1) *
          (rootPt I hred hT hα u * steinY I hred hT hα c 1) * rootPt I hred hT hα (-1) := by
        rw [E6]; simp only [mul_assoc]
    _ = (rootPt I hred hT hα 1 * (steinY I hred hT hα c (-1) * steinY I hred hT hα c (1 / (1 + u * 1)))) *
          cocharEval (k := k) γ (Units.mk0 (1 + u * 1) h1) * rootPt I hred hT hα (u / (1 + u * 1)) *
          rootPt I hred hT hα (-1) := by rw [R1]; simp only [mul_assoc]
    _ = (rootPt I hred hT hα 1 * steinY I hred hT hα c (-u / (1 + u * 1))) *
          cocharEval (k := k) γ (Units.mk0 (1 + u * 1) h1) * rootPt I hred hT hα (u / (1 + u * 1)) *
          rootPt I hred hT hα (-1) := by rw [E1]
    _ = steinY I hred hT hα c (-u) * cocharEval (k := k) γ (Units.mk0 _ h2) *
          (rootPt I hred hT hα (1 + u * 1) * cocharEval (k := k) γ (Units.mk0 (1 + u * 1) h1)) *
          rootPt I hred hT hα (u / (1 + u * 1)) * rootPt I hred hT hα (-1) := by
        rw [R2]; simp only [mul_assoc]
    _ = steinY I hred hT hα c (-u) * (cocharEval (k := k) γ (Units.mk0 _ h2) *
          cocharEval (k := k) γ (Units.mk0 (1 + u * 1) h1)) * (rootPt I hred hT hα (1 / (1 + u * 1)) *
          rootPt I hred hT hα (u / (1 + u * 1)) * rootPt I hred hT hα (-1)) := by
        rw [E3]; simp only [mul_assoc]
    _ = steinY I hred hT hα c (-u) := by rw [E4, E5, mul_one, mul_one]

include hms hγα in
/-- **(a), conjugation of `U_α`.** `m x_α(u) m⁻¹ = y(-u)`. -/
theorem steinM_mul_rootPt_mul_inv (u : k) :
    steinM I hred hT hα c 1 * rootPt I hred hT hα u * (steinM I hred hT hα c 1)⁻¹ =
      steinY I hred hT hα c (-u) := by
  classical
  by_cases hu : 1 + u = 0
  · obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ({0, -1} : Finset k)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    have hv1 : 1 + v ≠ 0 := fun h => hv.2 (by linear_combination h)
    have huv : 1 + (u - v) ≠ 0 := fun h => hv.1 (by linear_combination hu - h)
    calc steinM I hred hT hα c 1 * rootPt I hred hT hα u * (steinM I hred hT hα c 1)⁻¹
        = (steinM I hred hT hα c 1 * rootPt I hred hT hα (u - v) *
            (steinM I hred hT hα c 1)⁻¹) * (steinM I hred hT hα c 1 * rootPt I hred hT hα v *
            (steinM I hred hT hα c 1)⁻¹) := by
          conv_lhs => rw [show u = (u - v) + v by ring, rootPt_add]
          simp only [mul_assoc, inv_mul_cancel_left]
      _ = steinY I hred hT hα c (-u) := by
          rw [steinM_mul_rootPt_mul_inv_of_ne I hred hT hα c hm hms hγ hγα huv,
            steinM_mul_rootPt_mul_inv_of_ne I hred hT hα c hm hms hγ hγα hv1, ← steinY_add]
          congr 1; ring
  · exact steinM_mul_rootPt_mul_inv_of_ne I hred hT hα c hm hms hγ hγα hu

include hms hγα in
/-- **(a), conjugation of `U_{-α}`.** `m y(b) m⁻¹ = x_α(-b)`. -/
theorem steinM_mul_steinY_mul_inv (b : k) :
    steinM I hred hT hα c 1 * steinY I hred hT hα c b * (steinM I hred hT hα c 1)⁻¹ =
      rootPt I hred hT hα (-b) := by
  set m := steinM I hred hT hα c 1 with hmdef
  set g := cocharEval (k := k) γ (-1)
  have hmi : m⁻¹ = g * m := by
    have h := steinM_eq_coroot_mul I hred hT hα c hm hms hγ hγα (-1)
    rw [show (((-1 : kˣ)) : k) = -1 by simp] at h
    rw [hmdef, steinM_one_inv, h]
  have hsq : m⁻¹ * m⁻¹ = g := by nth_rewrite 1 [hmi]; group
  have hy : steinY I hred hT hα c b = m * rootPt I hred hT hα (-b) * m⁻¹ := by
    rw [hmdef, steinM_mul_rootPt_mul_inv I hred hT hα c hm hms hγ hγα, neg_neg]
  have hc := rootPt_mul_coroot I hred hT hα hγ hγα (-1) (-b)
  calc m * steinY I hred hT hα c b * m⁻¹
      = (m⁻¹ * m⁻¹)⁻¹ * rootPt I hred hT hα (-b) * (m⁻¹ * m⁻¹) := by
        rw [hy]; simp only [mul_inv_rev, inv_inv, mul_assoc]
    _ = g⁻¹ * (rootPt I hred hT hα (-b) * g) := by rw [hsq, mul_assoc]
    _ = rootPt I hred hT hα (-b) := by
        rw [hc]
        simp only [Units.val_neg, Units.val_one, even_two, Even.neg_pow, one_pow, div_one]
        exact inv_mul_cancel_left _ _

end Normalised

/-- **(a) Steinberg normalisation.** There is `c ∈ kˣ` such that, with `y(b) = x_{-α}(c b)`,
`m = x_α(1) y(-1) x_α(1)` lies in `N_G(T)(k) ∩ C_α(k)`, represents `s_α`, and
`m x_α(a) m⁻¹ = y(-a)`, `m y(b) m⁻¹ = x_α(-b)` for all `a, b ∈ k`. -/
theorem exists_steinberg_normalised :
    ∃ c : k, c ≠ 0 ∧ ∃ hm : steinM I hred hT hα c 1 ∈ normalizerPoints k I,
      KillsIdeal k A (rootLeviIdeal I hT α) (steinM I hred hT hα c 1) ∧
      (QuotientGroup.mk (⟨_, hm⟩ : normalizerPoints k I) : WeylGroup k I) =
        (rootDatum I hred hT (hasReflections I hred hT)).s α ∧
      (∀ a : k, steinM I hred hT hα c 1 * rootPt I hred hT hα a * (steinM I hred hT hα c 1)⁻¹ =
        steinY I hred hT hα c (-a)) ∧
      (∀ b : k, steinM I hred hT hα c 1 * steinY I hred hT hα c b *
        (steinM I hred hT hα c 1)⁻¹ = rootPt I hred hT hα (-b)) := by
  obtain ⟨c, hc, hm, hmJ, hms⟩ := exists_steinM_mem_normalizerPoints I hred hT hα
  obtain ⟨γ, hγ, hγα⟩ := exists_cocharLatticeOf_eq I hT.isTorus
    ((rootDatum I hred hT (hasReflections I hred hT)).coroot α)
  exact ⟨c, hc, hm, hmJ, hms, steinM_mul_rootPt_mul_inv I hred hT hα c hm hms hγ hγα,
    steinM_mul_steinY_mul_inv I hred hT hα c hm hms hγ hγα⟩

/-- **Steinberg calculus in `C_α` (P4).** There is `c ∈ kˣ` such that, with `y(b) = x_{-α}(c b)`,
`m(t) = x_α(t) y(-t⁻¹) x_α(t)` and `m = m(1)`:
(a) `m ∈ N_G(T)(k) ∩ C_α(k)` represents `s_α`, `m x_α(a) m⁻¹ = y(-a)`, `m y(b) m⁻¹ = x_α(-b)`;
and for every cocharacter `γ` through `T` with class the coroot `α^∨` of `rootDatum`:
(b) `m(t) ∈ N_G(T)(k)` and `m(t) m⁻¹ = γ(t)` for `t ∈ kˣ`;
(c) `x_α(a) y(b) = y(b/(1+ab)) γ(1+ab) x_α(a/(1+ab))` whenever `1 + ab ≠ 0`. -/
theorem steinberg_calculus :
    ∃ c : k, c ≠ 0 ∧ ∃ hm : steinM I hred hT hα c 1 ∈ normalizerPoints k I,
      KillsIdeal k A (rootLeviIdeal I hT α) (steinM I hred hT hα c 1) ∧
      (QuotientGroup.mk (⟨_, hm⟩ : normalizerPoints k I) : WeylGroup k I) =
        (rootDatum I hred hT (hasReflections I hred hT)).s α ∧
      (∀ a : k, steinM I hred hT hα c 1 * rootPt I hred hT hα a * (steinM I hred hT hα c 1)⁻¹ =
        steinY I hred hT hα c (-a)) ∧
      (∀ b : k, steinM I hred hT hα c 1 * steinY I hred hT hα c b *
        (steinM I hred hT hα c 1)⁻¹ = rootPt I hred hT hα (-b)) ∧
      ∀ (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hγ : CocharFactorsThrough I γ),
        cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α →
        (∀ t : kˣ, steinM I hred hT hα c t ∈ normalizerPoints k I ∧
          steinM I hred hT hα c t * (steinM I hred hT hα c 1)⁻¹ = cocharEval (k := k) γ t) ∧
        ∀ (a b : k) (h : 1 + a * b ≠ 0),
          rootPt I hred hT hα a * steinY I hred hT hα c b =
            steinY I hred hT hα c (b / (1 + a * b)) * cocharEval (k := k) γ (Units.mk0 _ h) *
              rootPt I hred hT hα (a / (1 + a * b)) := by
  obtain ⟨c, hc, hm, hmJ, hms⟩ := exists_steinM_mem_normalizerPoints I hred hT hα
  obtain ⟨γ₀, hγ₀, hγα₀⟩ := exists_cocharLatticeOf_eq I hT.isTorus
    ((rootDatum I hred hT (hasReflections I hred hT)).coroot α)
  refine ⟨c, hc, hm, hmJ, hms, steinM_mul_rootPt_mul_inv I hred hT hα c hm hms hγ₀ hγα₀,
    steinM_mul_steinY_mul_inv I hred hT hα c hm hms hγ₀ hγα₀, fun γ hγ hγα => ⟨fun t => ⟨?_, ?_⟩,
      rootPt_mul_steinY I hred hT hα c hm hms hγ hγα⟩⟩
  · exact steinM_mem_normalizerPoints I hred hT hα c hm hms hγ hγα t
  · exact steinM_mul_inv_steinM_one I hred hT hα c hm hms hγ hγα t

end Calculus

end GroupScheme

end AlgebraicGeometry
