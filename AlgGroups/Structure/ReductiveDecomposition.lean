import AlgGroups.Structure.CenterDerived
import AlgGroups.Structure.RootSubgroups.Steinberg
import AlgGroups.Structure.RootSubgroups.ProductIso
import AlgGroups.Structure.RootSubgroups.Commutator
import AlgGroups.Structure.UnipotentRadicalParabolic
import Mathlib.Algebra.Category.Grp.Injective

/-!
# The structure of a connected reductive group on `k`-points

Let `k` be an algebraically closed field and `G = Spec A` a connected reductive group over `k`
(`A` a commutative Hopf domain of finite type), with radical `R(G) = Z(G)°` (`radicalIdeal`,
`radicalIdeal_eq_identityComponent_center`) and derived subgroup `[G, G]`, whose `k`-points are
`D = [G(k), G(k)]` (`derivedPoints`, `killsIdeal_derivedIdeal_iff`).

## Main results

* `rootPt_mem_derivedPoints`: every root element `x_α(b)` lies in `[G(k), G(k)]`.
* `cocharEval_mem_derivedPoints_of_coroot`: so does `α^∨(t)` for every coroot `α^∨`.
* `exists_radical_mul_derived_of_torus`: `T(k) ⊆ R(G)(k) · [G(k), G(k)]`.
* `radicalPoints_sup_derivedPoints`, `exists_radical_mul_derived` (Borel 14.2):
  `G(k) = R(G)(k) · [G(k), G(k)]`.
* `commutator_derivedPoints_eq` (Borel Cor. 14.2): `⁅D, D⁆ = D`.
* `commute_of_mem_radicalPoints`, `exists_pow_eq_of_mem_radicalPoints`: `R(G)(k)` is commutative
  and divisible (every element has an `n`-th root for every `n ≠ 0`).
* `reductive_points_structure`: the four statements together.

The route follows Borel, *Linear Algebraic Groups*, 2nd ed., Prop. 14.2 and Cor. 14.2, and
Springer, *Linear Algebraic Groups*, 2nd ed., 8.1.5–8.1.6, but replaces the dimension count by the
root-group calculus available in the library: `x_α(b) = ⁅α^∨(s), x_α(b / (s² - 1))⁆`, and
`α^∨(t) = m(t) m(1)⁻¹` with `m(t)` a product of root elements (`steinberg_calculus`). Every
`g ∈ G(k)` is conjugate into a Borel subgroup `B = T U` (`exists_conj_mem_borel`), `U(k)` consists of
products of root elements, and `T(k) = R(G)(k) · ⟨α^∨(kˣ)⟩` by a character computation (the coroot
pairing is nondegenerate on `ℚΦ`, and `kˣ` is divisible).
-/

open CategoryTheory AlgebraicGeometry
open scoped commutatorElement

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section RootElements

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

/-- An algebraically closed field has a unit `s` with `s² ≠ 1`. -/
private lemma exists_units_sq_ne_one : ∃ s : kˣ, (s : k) ^ 2 ≠ 1 := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  refine ⟨Units.mk0 x hx.1, fun h => ?_⟩
  rw [Units.val_mk0, sq] at h
  rcases mul_self_eq_one_iff.mp h with h1 | h1
  · exact hx.2.1 h1
  · exact hx.2.2 h1

/-- **Root elements are commutators.** For a root `α` and `b ∈ k`, `x_α(b) ∈ [G(k), G(k)]`:
with `t = α^∨(s)` and `s² ≠ 1`, `⁅t, x_α(b / (s² - 1))⁆ = x_α(b)`. -/
theorem rootPt_mem_derivedPoints {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (b : k) :
    rootPt I hred hT hα b ∈ derivedPoints k A := by
  obtain ⟨γ, hγ, hγα⟩ := exists_cocharLatticeOf_eq I hT.isTorus
    ((rootDatum I hred hT (hasReflections I hred hT)).coroot α)
  obtain ⟨s, hs⟩ := exists_units_sq_ne_one (k := k)
  have ht := cocharEval_kills I γ hγ s
  have hlam := torusPtChar_coroot I hred hT hα hγ hγα s
  have hs1 : (s : k) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hs
  have key : ⁅cocharEval (k := k) γ s, rootPt I hred hT hα (b / ((s : k) ^ 2 - 1))⁆ =
      rootPt I hred hT hα b := by
    rw [commutatorElement_def, torusPt_mul_rootPt_mul_inv I hred hT hα _ ht, hlam,
      ← rootPt_neg I hred hT hα, ← rootPt_add I hred hT hα]
    congr 1
    field_simp
    ring
  rw [← key]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- **Coroot elements are products of commutators.** If the cocharacter `γ` through `T` realises
the coroot `α^∨`, then `γ(t) ∈ [G(k), G(k)]` for every `t ∈ kˣ`: `γ(t) = m(t) m(1)⁻¹` with
`m(t) = x_α(t) x_{-α}(-c t⁻¹) x_α(t)` (`steinberg_calculus`). -/
theorem cocharEval_mem_derivedPoints_of_coroot {α : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus) {γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hγ : CocharFactorsThrough I γ)
    (hγα : cocharLatticeOf I γ hγ = (rootDatum I hred hT (hasReflections I hred hT)).coroot α)
    (t : kˣ) : cocharEval (k := k) γ t ∈ derivedPoints k A := by
  obtain ⟨c, -, -, -, -, -, -, hb⟩ := steinberg_calculus I hred hT hα
  rw [← ((hb γ hγ hγα).1 t).2]
  have hM : ∀ u : k, steinM I hred hT hα c u ∈ derivedPoints k A := fun u =>
    mul_mem (mul_mem (rootPt_mem_derivedPoints I hred hT hα u)
      (rootPt_mem_derivedPoints I hred hT (neg_mem_rootSet I hred hT hα) _))
      (rootPt_mem_derivedPoints I hred hT hα u)
  exact mul_mem (hM _) (inv_mem (hM _))

end RootElements

section Lattice

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

/-- **Nondegeneracy of the coroot pairing on `ℚΦ`.** If `n • χ ∈ ℤΦ` for some `n ≠ 0` and
`⟨χ, α^∨⟩ = 0` for every root `α`, then `χ = 0`: the root form `Σ_α ⟨n χ, α^∨⟩²` vanishes at
`n χ ∈ ℤΦ`, and `X(T)` is torsion-free. -/
private lemma eq_zero_of_coroot_apply_eq_zero {χ : CharLattice k I} {n : ℕ} (hn : n ≠ 0)
    (hχ : n • χ ∈ rootSpanSubgroup I hT.isTorus)
    (h0 : ∀ α ∈ rootSet I hT.isTorus,
      (rootDatum I hred hT (hasReflections I hred hT)).coroot α χ = 0) :
    χ = 0 := by
  classical
  let : Fintype (rootSet I hT.isTorus) :=
    @Fintype.ofFinite _ (finite_rootSet_subtype I hT)
  have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  set P := reductiveRootDatum I hred hT
  have hmem : n • χ ∈ P.rootSpan ℤ := by
    rw [rootSpanSubgroup_eq_rootDatum_rootSpan I hred hT] at hχ
    exact hχ
  have hform : P.RootForm (n • χ) (n • χ) = 0 := by
    rw [RootPairing.rootForm_apply_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : P.coroot' i (n • χ) = 0 := by
      rw [map_nsmul]
      change n • (rootDatum I hred hT (hasReflections I hred hT)).coroot i.1 χ = 0
      rw [h0 i.1 i.2, smul_zero]
    rw [this, zero_mul]
  have h1 := P.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero hmem hform
  rw [← Nat.cast_smul_eq_nsmul ℤ] at h1
  exact (smul_eq_zero.mp h1).resolve_left (by exact_mod_cast hn)

end Lattice

section Divisible

/-- `kˣ` is a divisible group (`k` algebraically closed). -/
private lemma divisibleByUnitsInt : IsDivisibleBy (Additive kˣ) ℤ :=
  (isDivisibleBy_iff_smul_surjective (Additive kˣ) ℤ).2 fun {n} hn x => by
    rcases lt_or_gt_of_ne hn with h | h
    · obtain ⟨r, hr⟩ := exists_units_zpow_eq (k := k) (m := -n) (by omega) (Additive.toMul x)
      refine ⟨Additive.ofMul r⁻¹, ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul]
      ext
      rw [← hr, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, inv_zpow, zpow_neg]
    · obtain ⟨r, hr⟩ := exists_units_zpow_eq (k := k) (m := n) h (Additive.toMul x)
      refine ⟨Additive.ofMul r, ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul]
      ext
      rw [← hr, Units.val_zpow_eq_zpow_val]

private lemma divisibleByUnits : IsDivisibleBy (Additive kˣ) ℕ :=
  ⟨fun a {n} hn => by
    obtain ⟨m, hm⟩ := (divisibleByUnitsInt (k := k)).exists_div a (n := (n : ℤ))
      (by exact_mod_cast hn)
    exact ⟨m, by simpa using hm⟩⟩

/-- Homomorphisms into `kˣ` extend along injective maps (`kˣ` is divisible, hence an injective
`ℤ`-module). -/
private lemma exists_extend_units {M N : Type u} [AddCommGroup M] [AddCommGroup N] (f : M →+ N)
    (hf : Function.Injective f) (ξ : M →+ Additive kˣ) :
    ∃ η : N →+ Additive kˣ, η.comp f = ξ :=
  letI := divisibleByUnits (k := k)
  (Module.Baer.of_isDivisibleBy (Additive kˣ)).extension_property_addMonoidHom f hf ξ

end Divisible

section Torus

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
variable (I : Ideal A) [I.IsHopfIdeal k]

/-- The `k`-point of the torus `T = Spec (A ⧸ I)` with character values `χ(t) = f(χ)`. -/
private noncomputable def torusPtOf (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (f : CharLattice k I →+ Additive kˣ) : WithConv (A →ₐ[k] k) :=
  diagPoint (torusChar I hT) ((Units.coeHom k).comp (AddMonoidHom.toMultiplicativeLeft f))

private lemma torusPtOf_add (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (f g : CharLattice k I →+ Additive kˣ) :
    torusPtOf I hT (f + g) = torusPtOf I hT f * torusPtOf I hT g := by
  rw [torusPtOf, torusPtOf, torusPtOf, diagPoint_mul]
  congr 1

private lemma torusPtOf_zero (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    torusPtOf I hT 0 = 1 := by
  have h1 : (Units.coeHom k).comp (AddMonoidHom.toMultiplicativeLeft
      (0 : CharLattice k I →+ Additive kˣ)) = 1 := by
    ext χ
    simp [AddMonoidHom.coe_toMultiplicativeLeft]
  rw [torusPtOf, h1, diagPoint_one]

private lemma torusPtOf_sum (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {ι : Type*} (s : Finset ι) (f : ι → CharLattice k I →+ Additive kˣ) (K : Subgroup (WithConv (A →ₐ[k] k)))
    (hf : ∀ i ∈ s, torusPtOf I hT (f i) ∈ K) : torusPtOf I hT (∑ i ∈ s, f i) ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, torusPtOf_zero]; exact one_mem K
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, torusPtOf_add]
    exact mul_mem (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- The point `t` itself, from its character values. -/
private lemma torusPtOf_torusPtChar (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0) :
    torusPtOf I hT (AddMonoidHom.toMultiplicativeLeft.symm (torusPtChar I t ht).toHomUnits) = t := by
  rw [torusPtOf, Equiv.apply_symm_apply]
  conv_rhs => rw [← diagPoint_torusPtChar I hT t ht]
  congr 1

variable [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)

include hred hT in
/-- **Torus points.** Every `t ∈ T(k)` is `z d` with `z ∈ R(G)(k)` and `d ∈ [G(k), G(k)]`.

Write `S ≤ X(T)` for the characters with a multiple in `ℤΦ`, so that `R(G) = D_k(X(T) ⧸ S)`
(`ker_kerCharHom_modTors_eq_radicalIdeal`). The coroot map `F : X(T) → ℤ^Φ`,
`χ ↦ (⟨χ, α^∨⟩)_α`, is injective on `S` (`eq_zero_of_coroot_apply_eq_zero`), so the character
values of `t` on `S` extend along `F` (`kˣ` is divisible) to `η : ℤ^Φ → kˣ`. Then
`d = ∏_α α^∨(η(e_α))` has the same values as `t` on `S` and lies in `[G(k), G(k)]`
(`cocharEval_mem_derivedPoints_of_coroot`), and `z = t d⁻¹` is trivial on `S`, i.e. `z ∈ R(G)(k)`. -/
theorem exists_radical_mul_derived_of_torus (t : WithConv (A →ₐ[k] k))
    (ht : ∀ a ∈ I, t.ofConv a = 0) :
    ∃ z ∈ radicalPoints k A, ∃ d ∈ derivedPoints k A, t = z * d := by
  classical
  let : Fintype (rootSet I hT.isTorus) := @Fintype.ofFinite _ (finite_rootSet_subtype I hT)
  set D := rootDatum I hred hT (hasReflections I hred hT) with hD
  let Q := CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus
  have : (AddCommGroup.torsion Q).Normal :=
    ⟨fun n hn g => by rwa [add_comm g n, add_neg_cancel_right]⟩
  let πQ : CharLattice k I →+ Q ⧸ AddCommGroup.torsion Q :=
    (QuotientAddGroup.mk' (AddCommGroup.torsion Q)).comp
      (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus))
  let F : CharLattice k I →+ (rootSet I hT.isTorus → ℤ) :=
    { toFun := fun χ α => D.coroot α.1 χ
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  have hF : ∀ χ α, F χ α = D.coroot α.1 χ := fun _ _ => rfl
  -- `F` is injective on `S = ker πQ`.
  have hFinj : Function.Injective (F.comp πQ.ker.subtype) := by
    refine (injective_iff_map_eq_zero _).mpr fun ⟨χ, hχ⟩ h0 => ?_
    have hχ' : QuotientAddGroup.mk' (AddCommGroup.torsion Q)
        (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus) χ) = 0 := hχ
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hχ'
    obtain ⟨n, hn, hnχ⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hχ'
    have hmem : n • χ ∈ rootSpanSubgroup I hT.isTorus := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
      exact hnχ
    have hχ0 : χ = 0 := eq_zero_of_coroot_apply_eq_zero I hred hT hn.ne' hmem fun α hα => by
      have := congrFun h0 ⟨α, hα⟩
      simpa [hF] using this
    exact Subtype.ext hχ0
  -- Character values of `t`, and their extension `η` along `F`.
  set ξ : CharLattice k I →+ Additive kˣ :=
    AddMonoidHom.toMultiplicativeLeft.symm (torusPtChar I t ht).toHomUnits with hξ
  obtain ⟨η, hη⟩ := exists_extend_units (k := k) (F.comp πQ.ker.subtype) hFinj
    (ξ.comp πQ.ker.subtype)
  set θ : CharLattice k I →+ Additive kˣ := η.comp F with hθ
  have htzd : t = torusPtOf I hT.isTorus (ξ - θ) * torusPtOf I hT.isTorus θ := by
    have e : ξ - θ + θ = ξ := by ext χ; simp
    rw [← torusPtOf_add, e, hξ, torusPtOf_torusPtChar]
  refine ⟨_, ?_, _, ?_, htzd⟩
  · -- `z = t d⁻¹` is trivial on `S`, so it is a point of `R(G) = D_k(X(T) ⧸ S)`.
    have hS : ∀ χ, πQ χ = 0 → (ξ - θ) χ = 0 := fun χ hχ => by
      have := congrArg (fun f => f ⟨χ, hχ⟩) hη
      simp only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype] at this
      rw [AddMonoidHom.sub_apply, hθ, AddMonoidHom.comp_apply, this, sub_self]
    let ψ₁ : Q →+ Additive kˣ := QuotientAddGroup.lift _ (ξ - θ) fun χ hχ => by
      refine hS χ ?_
      change QuotientAddGroup.mk' _ (QuotientAddGroup.mk' _ χ) = 0
      rw [QuotientAddGroup.mk'_apply (rootSpanSubgroup I hT.isTorus),
        (QuotientAddGroup.eq_zero_iff χ).mpr hχ, map_zero]
    let ψ : Q ⧸ AddCommGroup.torsion Q →+ Additive kˣ := QuotientAddGroup.lift _ ψ₁ fun q hq => by
      obtain ⟨χ, rfl⟩ := QuotientAddGroup.mk'_surjective (rootSpanSubgroup I hT.isTorus) q
      change ψ₁ (QuotientAddGroup.mk χ) = 0
      simp only [ψ₁]
      refine hS χ ?_
      change QuotientAddGroup.mk' _ (QuotientAddGroup.mk' _ χ) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr hq
    have hψ : ∀ χ, ψ (πQ χ) = (ξ - θ) χ := fun χ => rfl
    rw [← killsIdeal_radicalIdeal_iff]
    intro a ha
    have hrad := ker_kerCharHom_modTors_eq_radicalIdeal I hred hT
    simp only at hrad
    rw [← hrad] at ha
    have ha0 : kerCharHom I hT.isTorus πQ a = 0 := RingHom.mem_ker.mp ha
    have hcomp : (AddMonoidAlgebra.lift k k (Q ⧸ AddCommGroup.torsion Q)
        ((Units.coeHom k).comp (AddMonoidHom.toMultiplicativeLeft ψ))).comp
          (AddMonoidAlgebra.mapDomainAlgHom k k πQ) =
        AddMonoidAlgebra.lift k k (CharLattice k I)
          ((Units.coeHom k).comp (AddMonoidHom.toMultiplicativeLeft (ξ - θ))) := by
      apply AddMonoidAlgebra.algHom_ext
      · intro χ
        simp [AddMonoidHom.coe_toMultiplicativeLeft, hψ]
      · exact Subsingleton.elim _ _
    change (AddMonoidAlgebra.lift k k (CharLattice k I)
      ((Units.coeHom k).comp (AddMonoidHom.toMultiplicativeLeft (ξ - θ))))
        (torusChar I hT.isTorus a) = 0
    rw [← hcomp, AlgHom.comp_apply, ← kerCharHom_apply, ha0, map_zero]
  · -- `d = ∏_α α^∨(η(e_α))` lies in `[G(k), G(k)]`.
    have hγ := fun α : rootSet I hT.isTorus => exists_cocharLatticeOf_eq I hT.isTorus (D.coroot α.1)
    choose γ hγ hγα using hγ
    let θα : rootSet I hT.isTorus → CharLattice k I →+ Additive kˣ := fun α =>
      (zmultiplesHom (Additive kˣ) (η (Pi.single α 1))).comp (D.coroot α.1)
    have hsum : θ = ∑ α, θα α := by
      refine AddMonoidHom.ext fun χ => ?_
      rw [AddMonoidHom.finsetSum_apply, hθ, AddMonoidHom.comp_apply]
      conv_lhs => rw [← Finset.univ_sum_single (F χ)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have : Pi.single α (F χ α) = (F χ α) • (Pi.single α 1 : rootSet I hT.isTorus → ℤ) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_zsmul]
      rfl
    rw [hsum]
    refine torusPtOf_sum I hT.isTorus _ _ _ fun α _ => ?_
    set s : kˣ := Additive.toMul (η (Pi.single α 1))
    have hpt : torusPtOf I hT.isTorus (θα α) = cocharEval (k := k) (γ α) s := by
      rw [torusPtOf]
      conv_rhs => rw [← diagPoint_torusPtChar I hT.isTorus _ (cocharEval_kills I (γ α) (hγ α) s)]
      congr 1
      refine MonoidHom.ext fun χ => ?_
      obtain ⟨χ, rfl⟩ : ∃ x, Multiplicative.ofAdd x = χ := ⟨Multiplicative.toAdd χ, rfl⟩
      rw [torusPtChar_cocharEval I (γ α) (hγ α), hγα]
      simp [AddMonoidHom.coe_toMultiplicativeLeft, θα, s]
    rw [hpt]
    exact cocharEval_mem_derivedPoints_of_coroot I hred hT α.2 (hγ α) (hγα α) s

end Torus

section Decomposition

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- The `k`-points of the radical form a normal subgroup (they are central). -/
theorem normal_radicalPoints (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) :
    (radicalPoints k A).Normal :=
  ⟨fun n hn g => by rw [radicalPoints_central hred g hn, mul_inv_cancel_right]; exact hn⟩

/-- **Borel, Prop. 14.2 (on `k`-points).** For a connected reductive group `G`,
`G(k) = R(G)(k) ⊔ [G(k), G(k)]`.

Conjugate `g` into a Borel subgroup `B = T U` (`exists_conj_mem_borel`); `U(k)` consists of
products of root elements, which are commutators (`rootPt_mem_derivedPoints`), and
`T(k) ⊆ R(G)(k) [G(k), G(k)]` (`exists_radical_mul_derived_of_torus`). -/
theorem radicalPoints_sup_derivedPoints (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) :
    radicalPoints k A ⊔ derivedPoints k A = ⊤ := by
  have := normal_radicalPoints hred
  refine eq_top_iff.mpr fun g _ => ?_
  obtain ⟨I, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have := hT.isHopfIdeal
  have := hT.isDomain
  obtain ⟨y, hy⟩ := exists_isRegularCochar I hT.isTorus
  obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  have hreg : IsRegularCochar I hT.isTorus (cocharLatticeOf I c hc) := hcy ▸ hy
  obtain ⟨h, hh⟩ := exists_conj_mem_borel _
    (isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar I hred hT c hc hreg) g
  obtain ⟨l, v, hl, hv, hlv⟩ := exists_levi_mul_unipotent c hh
  rw [dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hreg] at hl
  have hlN : l ∈ radicalPoints k A ⊔ derivedPoints k A := by
    obtain ⟨z, hz, d, hd, rfl⟩ := exists_radical_mul_derived_of_torus I hred hT l hl
    exact mul_mem (Subgroup.mem_sup_left hz) (Subgroup.mem_sup_right hd)
  have hvN : v ∈ radicalPoints k A ⊔ derivedPoints k A := by
    obtain ⟨N, αs, hαs, hinj, hall⟩ := exists_posRootFamily I hT c hc
    obtain ⟨a, ha, -⟩ := existsUnique_prodPt_eq I hred hT c hc αs hαs hinj hall v hv
    rw [← ha]
    refine Subgroup.mem_sup_right (list_prod_mem fun x hx => ?_)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact rootPt_mem_derivedPoints I hred hT _ _
  have hN : h⁻¹ * g * h ∈ radicalPoints k A ⊔ derivedPoints k A := hlv ▸ mul_mem hlN hvN
  have := (Subgroup.sup_normal (radicalPoints k A) (derivedPoints k A)).conj_mem _ hN h
  simpa [mul_assoc] using this

/-- **Borel, Prop. 14.2.** Every `g ∈ G(k)` is `z d` with `z ∈ R(G)(k) = Z(G)°(k)` and
`d ∈ [G(k), G(k)]`. -/
theorem exists_radical_mul_derived (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (g : WithConv (A →ₐ[k] k)) :
    ∃ z ∈ radicalPoints k A, ∃ d ∈ derivedPoints k A, z * d = g := by
  have hg : g ∈ ((radicalPoints k A ⊔ derivedPoints k A : Subgroup _) : Set _) := by
    rw [radicalPoints_sup_derivedPoints hred]; exact Subgroup.mem_top g
  rw [Subgroup.mul_normal] at hg
  exact Set.mem_mul.mp hg

end Decomposition

section Radical

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- The `k`-points of the radical commute. -/
theorem commute_of_mem_radicalPoints (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {z w : WithConv (A →ₐ[k] k)} (hz : z ∈ radicalPoints k A) : Commute w z :=
  radicalPoints_central hred w hz

/-- **The `k`-points of the radical are divisible.** `R(G)` is a torus, and characters with values
in `kˣ` have `n`-th roots (`kˣ` is divisible and `X(R(G))` is torsion-free); so every
`z ∈ R(G)(k)` has an `n`-th root in `R(G)(k)` for every `n ≠ 0`, in particular a `p`-th root. -/
theorem exists_pow_eq_of_mem_radicalPoints (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {z : WithConv (A →ₐ[k] k)} (hz : z ∈ radicalPoints k A) {n : ℕ} (hn : n ≠ 0) :
    ∃ w ∈ radicalPoints k A, w ^ n = z := by
  have hRt := isTorus_radical_of_isReductive (k := k) (A := A) hred
  have hzk : ∀ a ∈ radicalIdeal k A, z.ofConv a = 0 := (killsIdeal_radicalIdeal_iff z).mpr hz
  have : Module.Free ℤ (CharLattice k (radicalIdeal k A)) := free_charLattice _ hRt
  let mulN : CharLattice k (radicalIdeal k A) →+ CharLattice k (radicalIdeal k A) :=
    { toFun := fun x => (n : ℤ) • x
      map_zero' := zsmul_zero _
      map_add' := fun x y => zsmul_add x y _ }
  have hinj : Function.Injective mulN := fun x y hxy => by
    have h0 : (n : ℤ) • (x - y) = 0 := by
      rw [zsmul_sub]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (((smul_eq_zero (R := ℤ)).mp h0).resolve_left (Int.natCast_ne_zero.mpr hn))
  set ξ : CharLattice k (radicalIdeal k A) →+ Additive kˣ :=
    AddMonoidHom.toMultiplicativeLeft.symm (torusPtChar _ z hzk).toHomUnits with hξ
  obtain ⟨η, hη⟩ := exists_extend_units (k := k) mulN hinj ξ
  refine ⟨torusPtOf _ hRt η, ?_, ?_⟩
  · rw [← killsIdeal_radicalIdeal_iff]
    intro a ha
    change (AddMonoidAlgebra.lift k k _ _) (torusChar _ hRt a) = 0
    rw [torusChar_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
  · have hpow : ∀ m : ℕ, torusPtOf _ hRt η ^ m = torusPtOf _ hRt (m • η) := fun m => by
      induction m with
      | zero =>
        have e : (0 : ℕ) • η = 0 := by ext; simp
        rw [pow_zero, e, torusPtOf_zero]
      | succ m ih =>
        have e : (m + 1) • η = m • η + η := by ext; simp [succ_nsmul]
        rw [pow_succ, ih, e, torusPtOf_add]
    have hnη : n • η = ξ := by
      refine AddMonoidHom.ext fun χ => ?_
      have := congrArg (fun f => f χ) hη
      simp only [AddMonoidHom.comp_apply] at this
      rw [AddMonoidHom.nsmul_apply, ← this]
      change n • η χ = η ((n : ℤ) • χ)
      rw [map_zsmul, natCast_zsmul]
    rw [hpow, hnη, hξ, torusPtOf_torusPtChar]

end Radical

section Perfect

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- The `k`-points of `[G, G] = Spec (A ⧸ derivedIdeal k A)`, embedded in `G(k)`, are exactly
`[G(k), G(k)]`. -/
private lemma range_kPointsPullHom_derived :
    (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) (derivedIdeal k A))).range =
      derivedPoints k A := by
  ext g
  constructor
  · rintro ⟨g', rfl⟩
    rw [← killsIdeal_derivedIdeal_iff]
    intro a ha
    change g'.ofConv (Ideal.Quotient.mk (derivedIdeal k A) a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · intro hg
    rw [← killsIdeal_derivedIdeal_iff] at hg
    exact ⟨WithConv.toConv (Ideal.Quotient.liftₐ (derivedIdeal k A) g.ofConv hg), rfl⟩

/-- **Borel, Cor. 14.2: `[G(k), G(k)]` is perfect.** For a connected reductive group `G`,
`⁅D, D⁆ = D` where `D = [G(k), G(k)]`.

`[G, G]` is connected reductive with trivial radical (`isReductive_derivedSubgroup`,
`radicalIdeal_derivedSubgroup_eq_ker_counit`), so by `radicalPoints_sup_derivedPoints` its group of
`k`-points is its own commutator subgroup; push this forward to `G(k)`. -/
theorem commutator_derivedPoints_eq (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) :
    ⁅derivedPoints k A, derivedPoints k A⁆ = derivedPoints k A := by
  have : Algebra.FiniteType k (A ⧸ derivedIdeal k A) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hR : radicalPoints k (A ⧸ derivedIdeal k A) = ⊥ := by
    refine eq_bot_iff.mpr fun z hz => ?_
    rw [← killsIdeal_radicalIdeal_iff, radicalIdeal_derivedSubgroup_eq_ker_counit hred] at hz
    exact Subgroup.mem_bot.mpr (eq_one_of_killsIdeal_ker_counit hz)
  have htop := radicalPoints_sup_derivedPoints (isReductive_derivedSubgroup (k := k) (A := A) hred)
  rw [hR, bot_sup_eq] at htop
  set π := kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) (derivedIdeal k A))
  rw [← range_kPointsPullHom_derived, MonoidHom.range_eq_map, ← Subgroup.map_commutator]
  exact congrArg (Subgroup.map π) htop

end Perfect

section Package

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- **Structure of a connected reductive group on `k`-points** (Borel, *Linear Algebraic Groups*,
Prop. 14.2 and Cor. 14.2; Springer, *Linear Algebraic Groups*, 8.1.5–8.1.6). With
`Z = R(G)(k) = Z(G)°(k)` and `D = [G(k), G(k)]`: `Z` is commutative and divisible,
`Z ⊔ D = G(k)`, and `⁅D, D⁆ = D`. -/
theorem reductive_points_structure (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) :
    (∀ z ∈ radicalPoints k A, ∀ w ∈ radicalPoints k A, Commute z w) ∧
      (∀ z ∈ radicalPoints k A, ∀ n : ℕ, n ≠ 0 → ∃ w ∈ radicalPoints k A, w ^ n = z) ∧
      radicalPoints k A ⊔ derivedPoints k A = ⊤ ∧
      ⁅derivedPoints k A, derivedPoints k A⁆ = derivedPoints k A :=
  ⟨fun _ _ _ hw => commute_of_mem_radicalPoints hred hw,
    fun _ hz _ hn => exists_pow_eq_of_mem_radicalPoints hred hz hn,
    radicalPoints_sup_derivedPoints hred, commutator_derivedPoints_eq hred⟩

end Package

end GroupScheme

end AlgebraicGeometry
