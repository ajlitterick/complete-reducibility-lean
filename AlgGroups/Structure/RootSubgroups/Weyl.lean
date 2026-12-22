import AlgGroups.Structure.Reflections
import AlgGroups.Structure.RootSubgroups.Coordinate
import AlgGroups.Structure.RootSubgroups.Product

/-!
# Weyl elements of the rank-one subgroups `C_α`

`k` is an algebraically closed field, `G = Spec A` a connected reductive group (`A` a commutative
Hopf domain of finite type) and `T = Spec (A ⧸ I)` a maximal torus of `G`. For a root `α` let
`C_α = Spec (A ⧸ J)`, `J = rootLeviIdeal I hT α`, be the Levi subgroup whose roots are `± α`.

## Main results

* `coroot_eq_of_smul_eq` (generic) and `eq_rootDatum_coroot`: **coroot uniqueness**. Two
  reflections `s, s'` for the same root `α`, `s x = x - a(x) α`, `s' x = x - a'(x) α` with
  `a(α) = a'(α) = 2`, have `a = a'`: `s s'` acts by `x ↦ x + (a' - a)(x) α`, which has finite
  order. Hence every coroot given by `HasReflections` is the coroot of `rootDatum`.
* `exists_weyl_rootLevi`: **a Weyl element in `C_α`**. There is `n ∈ N_G(T)(k) ∩ C_α(k)` whose
  class in `W(G, T)` is the reflection `s_α` of `rootDatum`, acting on `X(T)` by
  `x ↦ x - ⟨x, α^∨⟩ α`; in particular `s_α α = -α`.
* `exists_torusPtChar_eq`: **`α : T(k) → kˣ` is surjective**, for every nonzero character `α`.
* `rootPt_zero`, `rootPt_injective`, `exists_rootPt_eq_of_killsIdeal`: the root homomorphism
  `x_α : k → U_α(k)` is a bijection with `x_α(0) = 1`.
-/

open CategoryTheory AlgebraicGeometry
open ReflectionParabolic

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Coroot uniqueness, abstractly -/

section Abstract

variable {W X : Type*} [Group W] [AddCommGroup X] [MulAction W X]

/-- If `s, s'` act on `X` by `s x = x - a(x) α`, `s' x = x - a'(x) α` with `a(α) = a'(α) = 2`,
then `(s s')ᴺ x = x + N (a'(x) - a(x)) α`. -/
lemma pow_mul_smul_eq_of_reflections {α : X} {s s' : W} {a a' : X →+ ℤ} (ha : a α = 2)
    (ha' : a' α = 2) (hs : ∀ x, s • x = x - a x • α) (hs' : ∀ x, s' • x = x - a' x • α)
    (N : ℕ) (x : X) : (s * s') ^ N • x = x + ((N : ℤ) * (a' x - a x)) • α := by
  have hstep : ∀ y : X, (s * s') • y = y + (a' y - a y) • α := by
    intro y
    rw [mul_smul, hs', hs, map_sub, map_zsmul, ha, smul_eq_mul, sub_sub, ← add_smul,
      sub_eq_add_neg y, ← neg_smul]
    congr 2
    ring
  have hd : ∀ z : ℤ, a' (x + z • α) - a (x + z • α) = a' x - a x := fun z => by
    simp only [map_add, map_zsmul, ha, ha', smul_eq_mul]
    ring
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', mul_smul, ih, hstep, hd, add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

/-- **Coroot uniqueness.** Let a finite group `W` act on `X`, and let `α ∈ X` be detected by
some `y : X →+ ℤ` (`y α ≠ 0`). If `s, s' ∈ W` act by `s x = x - a(x) α` and `s' x = x - a'(x) α`
with `a(α) = a'(α) = 2`, then `a = a'`. -/
theorem coroot_eq_of_smul_eq [Finite W] {α : X} (hα : ∃ y : X →+ ℤ, y α ≠ 0) {s s' : W}
    {a a' : X →+ ℤ} (ha : a α = 2) (ha' : a' α = 2) (hs : ∀ x, s • x = x - a x • α)
    (hs' : ∀ x, s' • x = x - a' x • α) : a = a' := by
  obtain ⟨y, hy⟩ := hα
  ext x
  have h := pow_mul_smul_eq_of_reflections ha ha' hs hs' (orderOf (s * s')) x
  rw [pow_orderOf_eq_one, one_smul, left_eq_add] at h
  have h2 := congrArg y h
  rw [map_zsmul, map_zero, smul_eq_mul] at h2
  have hN : ((orderOf (s * s') : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos _).ne'
  have h3 := (mul_eq_zero.mp h2).resolve_right hy
  have h4 := (mul_eq_zero.mp h3).resolve_left hN
  exact (sub_eq_zero.mp h4).symm

end Abstract

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Coroot uniqueness for `rootDatum`, and a Weyl element in `C_α` -/

section WeylElement

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- **Coroot uniqueness** in `W(G, T)` acting on `X(T)`: two coroots for the same nonzero
`α`, attached to reflections `s, s'`, agree. -/
theorem coroot_eq_of_weyl_smul_eq
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) {α : CharLattice k I} (hα : α ≠ 0)
    {s s' : WeylGroup k I} {a a' : CharLattice k I →+ ℤ} (ha : a α = 2) (ha' : a' α = 2)
    (hs : ∀ x, s • x = x - a x • α) (hs' : ∀ x, s' • x = x - a' x • α) : a = a' := by
  have _ : Finite (WeylGroup k I) := finite_weylGroup I hT
  obtain ⟨y, hy⟩ := exists_cocharLattice_apply_ne_zero I hT hα
  exact coroot_eq_of_smul_eq ⟨y, hy⟩ ha ha' hs hs'

/-- **Coroot uniqueness**: every coroot for the root `α` (an `a` with `a(α) = 2` and a
reflection `s ∈ W(G, T)` acting by `x ↦ x - a(x) α`, as in `HasReflections`) is the coroot of
`rootDatum`, and then `s = s_α`. -/
theorem eq_rootDatum_coroot (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) (hrefl : HasReflections I hT.isTorus) {α : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus) {s : WeylGroup k I} {a : CharLattice k I →+ ℤ}
    (ha : a α = 2) (hs : ∀ x, s • x = x - a x • α) :
    a = (rootDatum I hred hT hrefl).coroot α ∧ s = (rootDatum I hred hT hrefl).s α := by
  have hcα : (rootDatum I hred hT hrefl).coroot α α = 2 :=
    (rootDatum I hred hT hrefl).coroot_self (α := α) hα
  have hsα : ∀ x, (rootDatum I hred hT hrefl).s α • x =
      x - (rootDatum I hred hT hrefl).coroot α x • α :=
    (rootDatum I hred hT hrefl).s_smul (α := α) hα
  have hcor := coroot_eq_of_weyl_smul_eq I hT.isTorus hα.1 ha hcα hs hsα
  refine ⟨hcor, ?_⟩
  have _ : FaithfulSMul (WeylGroup k I) (CocharLattice k I) :=
    faithfulSMul_weylGroup_cocharLattice I hT.isTorus
  have hx : ∀ x : CharLattice k I, s • x = (rootDatum I hred hT hrefl).s α • x := fun x => by
    rw [hs, hsα, hcor]
  apply eq_of_smul_eq_smul (α := CocharLattice k I)
  intro y
  refine AddMonoidHom.ext fun x => ?_
  rw [weylGroup_smul_cocharLattice_apply, weylGroup_smul_cocharLattice_apply]
  congr 1
  have h1 : s • ((rootDatum I hred hT hrefl).s α)⁻¹ • x = x := by
    rw [hx, smul_inv_smul]
  calc s⁻¹ • x = s⁻¹ • s • ((rootDatum I hred hT hrefl).s α)⁻¹ • x := by rw [h1]
    _ = ((rootDatum I hred hT hrefl).s α)⁻¹ • x := inv_smul_smul _ _

/-- **A Weyl element in `C_α`.** For a root `α` there is `n ∈ N_G(T)(k)` lying in
`C_α(k)` (killing `J = rootLeviIdeal I hT α`) whose class in `W(G, T)` is the reflection `s_α`
of `rootDatum`; it acts on `X(T)` by `x ↦ x - ⟨x, α^∨⟩ α`, and `s_α α = -α`. -/
theorem exists_weyl_rootLevi (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    ∃ n : normalizerPoints k I, KillsIdeal k A (rootLeviIdeal I hT α) n.1 ∧
      (QuotientGroup.mk n : WeylGroup k I) =
        (rootDatum I hred hT (hasReflections I hred hT)).s α ∧
      (∀ x : CharLattice k I, (QuotientGroup.mk n : WeylGroup k I) • x =
        x - (rootDatum I hred hT (hasReflections I hred hT)).coroot α x • α) ∧
      (QuotientGroup.mk n : WeylGroup k I) • α = -α := by
  obtain ⟨hc, -, hroot, hLie⟩ := rootLeviCochar_spec I hT α
  obtain ⟨s, hs, hsα⟩ := exists_mem_leviWeyl_smul_eq_neg I hred hT α hα (rootLeviCochar I hT α) hc
    (fun β hβ h => (hroot β hβ).mp h) hLie
  obtain ⟨a, ha, has⟩ := exists_coroot_of_forall_sub_smul_eq_zsmul I hT.isTorus hα.1 s hsα
    fun x => exists_sub_smul_eq_zsmul_of_mem_leviWeyl I hred hT α hα _ hc hLie hs x
  obtain ⟨hcor, hsR⟩ := eq_rootDatum_coroot I hred hT (hasReflections I hred hT) hα ha has
  obtain ⟨m, hm, rfl⟩ := hs
  refine ⟨m, (mem_killSubgroup_iff _ m.1).mp (Subgroup.mem_subgroupOf.mp hm), hsR, ?_, hsα⟩
  intro x
  rw [← hcor]
  exact has x

end WeylElement

/-! ### `α : T(k) → kˣ` is surjective -/

section TorusChar

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k]

omit [IsAlgClosed k] in
/-- A power `r ^ m` (`m ∈ ℤ`, `m > 0`) of a unit, as `(r : k) ^ m.toNat`. -/
lemma units_zpow_eq_pow_toNat (r : kˣ) {m : ℤ} (hm : 0 < m) :
    (r : k) ^ m = (r : k) ^ m.toNat := by
  rw [← zpow_natCast, Int.toNat_of_nonneg hm.le]

/-- Over `k = k̄`, every unit is an `m`-th power of a unit (`m ∈ ℤ`, `m > 0`). -/
lemma exists_units_zpow_eq {m : ℤ} (hm : 0 < m) (s : kˣ) : ∃ r : kˣ, (r : k) ^ m = s := by
  have hm' : 0 < m.toNat := by omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (s : k) hm'
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hm'.ne'] at hz
    exact s.ne_zero hz.symm
  refine ⟨Units.mk0 z hz0, ?_⟩
  rw [units_zpow_eq_pow_toNat _ hm, Units.val_mk0, hz]

omit [Algebra.FiniteType k A] [IsDomain A] in
/-- **`α : T(k) → kˣ` is surjective.** For a nonzero character `α` of the torus `T`
and `s ∈ kˣ` there is `t ∈ T(k)` with `α(t) = s`; `t` can be taken as `λ(r)` for a cocharacter
`λ` through `T`. -/
theorem exists_torusPtChar_eq (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {α : CharLattice k I} (hα : α ≠ 0) (s : kˣ) :
    ∃ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0),
      torusPtChar I t ht (Multiplicative.ofAdd α) = s := by
  obtain ⟨c, hc, hpos⟩ := exists_cochar_pos I hT α
  obtain ⟨r, hr⟩ := exists_units_zpow_eq (hpos hα) s
  exact ⟨cocharEval (k := k) c r, cocharEval_kills I c hc r,
    (torusPtChar_cocharEval I c hc r α).trans hr⟩

end TorusChar

/-! ### The root homomorphism `x_α` is a bijection onto `U_α(k)` -/

section RootPt

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k]

/-- `x_α(a)` lies in `U_α(k)`. -/
lemma killsIdeal_rootPt (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (a : k) :
    KillsIdeal k A (rootSubgroupIdeal I hT α) (rootPt I hred hT hα a) := by
  intro b hb
  change GaHopf.aeval k a ((rootSubgroupBialgEquiv I hred hT hα).symm
    (Ideal.Quotient.mk _ b)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero, map_zero]

/-- `x_α(a)` evaluated at a lift of the coordinate `x` of `U_α` is `a`. -/
lemma rootPt_apply_lift (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (a : k)
    {b : A} (hb : Ideal.Quotient.mk _ b = rootCoord I hred hT hα) :
    (rootPt I hred hT hα a).ofConv b = a := by
  change GaHopf.aeval k a ((rootSubgroupBialgEquiv I hred hT hα).symm
    (Ideal.Quotient.mk _ b)) = a
  rw [hb, rootCoord, BialgEquiv.symm_apply_apply, GaHopf.aeval_X]

/-- `x_α` is injective. -/
theorem rootPt_injective (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    Function.Injective (rootPt I hred hT hα) := by
  intro a a' h
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (rootCoord I hred hT hα)
  rw [← rootPt_apply_lift I hred hT hα a hb, ← rootPt_apply_lift I hred hT hα a' hb, h]

/-- `x_α(0) = 1`. -/
theorem rootPt_zero (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) :
    rootPt I hred hT hα 0 = 1 := by
  apply WithConv.ofConv_injective
  ext b
  change GaHopf.aeval k 0 ((rootSubgroupBialgEquiv I hred hT hα).symm
    (Ideal.Quotient.mk _ b)) = Coalgebra.counit (R := k) b
  rw [← Bialgebra.Quotient.counit_mk (rootSubgroupIdeal I hT α) b,
    ← CoalgHomClass.counit_comp_apply (rootSubgroupBialgEquiv I hred hT hα).symm]
  rfl

/-- Every `k`-point of `U_α` is `x_α(v)` for some `v ∈ k`. -/
theorem exists_rootPt_eq_of_killsIdeal (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    {y : WithConv (A →ₐ[k] k)} (hy : KillsIdeal k A (rootSubgroupIdeal I hT α) y) :
    ∃ v : k, y = rootPt I hred hT hα v := by
  set e := rootSubgroupBialgEquiv I hred hT hα
  let ŷ : (A ⧸ rootSubgroupIdeal I hT α) →ₐ[k] k := Ideal.Quotient.liftₐ _ y.ofConv hy
  refine ⟨ŷ (e (GaHopf.X k)), ?_⟩
  have h1 : ŷ.comp (e : GaHopf k →ₐ[k] A ⧸ rootSubgroupIdeal I hT α) =
      GaHopf.aeval k (ŷ (e (GaHopf.X k))) := by
    apply GaHopf.algHom_ext k
    rw [GaHopf.aeval_X]
    rfl
  apply WithConv.ofConv_injective
  ext b
  change y.ofConv b = GaHopf.aeval k _ (e.symm (Ideal.Quotient.mk _ b))
  rw [← h1]
  change y.ofConv b = ŷ (e (e.symm (Ideal.Quotient.mk _ b)))
  rw [BialgEquiv.apply_symm_apply]
  rfl

end RootPt

end GroupScheme

end AlgebraicGeometry
