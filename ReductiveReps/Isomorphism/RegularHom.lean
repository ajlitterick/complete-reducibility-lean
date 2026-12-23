/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Isomorphism.HighestCoefficient
import AlgGroups.Structure.Isogeny.PointHom

/-!
# Homomorphisms of groups of points which are regular on the torus and on the root subgroups

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)`, and `G' = Spec A'` connected reductive with maximal torus `T'`.

* `exists_regular_of_translates`: a function `F` on `G(k)` is regular if there is `s ≠ 0` in `A` such that `x ↦ s(x) F(x g)` is regular for every
  `g ∈ G(k)`.
* `exists_eq_on_unipotent`, `exists_eq_on_torus`: regularity on `U_{±c}` and on `T`.
* `exists_bialgHom_of_rootPt`: a homomorphism `θ : G(k) → G'(k)` of abstract groups which on `T(k)` is given by a homomorphism of character lattices, and
  which maps every root element `x_β(a)` to `x_{β'}(c a)`, with a root `β'` and a constant `c` depending on `β`, is a homomorphism of algebraic groups.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- A function on `G(k)` is regular if, up to one common denominator, all its right translates are. -/
theorem exists_regular_of_translates {F : WithConv (A →ₐ[k] k) → k} {s : A} (hs : s ≠ 0)
    (h : ∀ g : WithConv (A →ₐ[k] k), ∃ B : A, ∀ x : WithConv (A →ₐ[k] k), x.ofConv B = x.ofConv s * F (x * g)) :
    ∃ a : A, ∀ x : WithConv (A →ₐ[k] k), x.ofConv a = F x := by
  have hR : ∀ (g x : WithConv (A →ₐ[k] k)) a, x.ofConv (rightTransAlgHom g a) = (x * g).ofConv a := fun g x a => by rw [← comp_rightTransAlgHom]; rfl
  let J : Ideal A :=
    { carrier := {d | ∃ r : A, ∀ y : WithConv (A →ₐ[k] k), y.ofConv r = y.ofConv d * F y}
      zero_mem' := ⟨0, fun y => by simp⟩
      add_mem' := by
        rintro d d' ⟨r, hr⟩ ⟨r', hr'⟩
        exact ⟨r + r', fun y => by rw [map_add, map_add, hr, hr']; ring⟩
      smul_mem' := by
        rintro e d ⟨r, hr⟩
        exact ⟨e * r, fun y => by rw [smul_eq_mul, map_mul, map_mul, hr]; ring⟩ }
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : WithConv (A →ₐ[k] k), x₀.ofConv s ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hs (eq_zero_of_forall_ofConv (k := k) hne)
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hne
    obtain ⟨χ, hχ⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) m
    let y : WithConv (A →ₐ[k] k) := WithConv.toConv χ
    obtain ⟨B, hB⟩ := h (x₀⁻¹ * y)
    have h1 : rightTransAlgHom (x₀⁻¹ * y)⁻¹ s ∈ J := by
      refine ⟨rightTransAlgHom (x₀⁻¹ * y)⁻¹ B, fun z => ?_⟩
      rw [hR, hR, hB, inv_mul_cancel_right]
    have h2 : y.ofConv (rightTransAlgHom (x₀⁻¹ * y)⁻¹ s) = 0 := by
      have h3 := hJm h1
      rw [← hχ] at h3
      exact h3
    rw [hR, show y * (x₀⁻¹ * y)⁻¹ = x₀ by group] at h2
    exact hx₀ h2
  obtain ⟨r, hr⟩ : (1 : A) ∈ J := by rw [hJ]; trivial
  exact ⟨r, fun x => by rw [hr, map_one, one_mul]⟩

variable {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A'] {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
  {hred' : IsReductive k (Spec[k] A')} {hT' : IsMaxTorusIdeal k A' I'}

set_option linter.unusedSectionVars false in
omit [IsDomain (A ⧸ I)] [IsDomain (A' ⧸ I')] in
variable (hred hT hred' hT') in
include hred hT hred' hT' in
/-- Regularity on `U_c`, from regularity on the root subgroups. -/
theorem exists_eq_on_unipotent (θ : WithConv (A →ₐ[k] k) →* WithConv (A' →ₐ[k] k))
    (hU : ∀ β (hβ : β ∈ rootSet I hT.isTorus), ∃ β', ∃ hβ' : β' ∈ rootSet I' hT'.isTorus, ∃ d : k, ∀ a,
      θ (rootPt I hred hT hβ a) = rootPt I' hred' hT' hβ' (d * a))
    {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (f : A') :
    ∃ e : A, ∀ u, KillsIdeal k A (dynamicUnipotentIdeal k A c) u → (θ u).ofConv f = u.ofConv e := by
  obtain ⟨N, αs, hαs, hinj, hall⟩ := exists_posRootFamily I hT c hc
  choose βs hβs d hd using fun i => hU _ (hαs i).1
  let Q : MvPolynomial (Fin N) k := MvPolynomial.aeval (fun i => MvPolynomial.C (d i) * MvPolynomial.X i) ((prodPt I' hred' hT' βs hβs).ofConv f)
  obtain ⟨e', he'⟩ := prodComorph_surjective I hred hT c hc αs hαs hinj Q
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e'
  refine ⟨e, fun u hu => ?_⟩
  obtain ⟨a, ha, -⟩ := existsUnique_prodPt_eq I hred hT c hc αs hαs hinj hall u hu
  have h1 : u.ofConv e = MvPolynomial.aeval a Q := by
    rw [← he', prodComorph_mk, ← ha, list_prod_rootPt_eq_convPost, convPost_ofConv_apply]
  have h2 : θ u = (List.ofFn fun i => rootPt I' hred' hT' (hβs i) (d i * a i)).prod := by
    rw [← ha, map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i => hd i (a i)))
  rw [h1, h2, list_prod_rootPt_eq_convPost I' hred' hT' βs hβs fun i => d i * a i, convPost_ofConv_apply]
  have h3 : (MvPolynomial.aeval a).comp (MvPolynomial.aeval fun i => MvPolynomial.C (d i) * MvPolynomial.X i) =
      (MvPolynomial.aeval fun i => d i * a i : MvPolynomial (Fin N) k →ₐ[k] k) := MvPolynomial.algHom_ext fun i => by simp
  exact (AlgHom.congr_fun h3 _).symm

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] [Algebra.FiniteType k A'] [IsDomain A'] [IsDomain (A' ⧸ I')] in
/-- Regularity on the torus, from a homomorphism of the character lattices. -/
theorem exists_eq_on_torus (hT₀ : IsTorus k (Spec[k] (A' ⧸ I'))) (θ : WithConv (A →ₐ[k] k) → WithConv (A' →ₐ[k] k))
    (φ : CharLattice k I' → CharLattice k I) (hθ : ∀ t (ht : ∀ a ∈ I, t.ofConv a = 0), ∃ ht' : ∀ a ∈ I', (θ t).ofConv a = 0,
      ∀ χ, torusPtChar I' (θ t) ht' (Multiplicative.ofAdd χ) = torusPtChar I t ht (Multiplicative.ofAdd (φ χ))) (f : A') :
    ∃ e : A, ∀ t : WithConv (A →ₐ[k] k), (∀ a ∈ I, t.ofConv a = 0) → (θ t).ofConv f = t.ofConv e := by
  classical
  choose a ha using fun χ : CharLattice k I => Ideal.Quotient.mk_surjective (I := I) (Additive.toMul χ).val
  let z := torusChar I' hT₀ f
  refine ⟨∑ χ ∈ z.coeff.support, z.coeff χ • a (φ χ), fun t ht => ?_⟩
  obtain ⟨ht', h1⟩ := hθ t ht
  conv_lhs => rw [← diagPoint_torusPtChar I' hT₀ (θ t) ht']
  change AddMonoidAlgebra.lift k k (CharLattice k I') (torusPtChar I' (θ t) ht') z = _
  rw [AddMonoidAlgebra.lift_apply, map_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  change z.coeff χ • torusPtChar I' (θ t) ht' (Multiplicative.ofAdd χ) = _
  rw [h1, map_smul, torusPtChar_ofAdd, ← ha]; rfl

omit [IsDomain (A' ⧸ I')] in
variable (hred hT hred' hT') in
include hred hT hred' hT' in
/-- **Homomorphisms of groups of points which are algebraic on the torus and on the root subgroups are algebraic.** -/
theorem exists_bialgHom_of_rootPt (θ : WithConv (A →ₐ[k] k) →* WithConv (A' →ₐ[k] k)) (φ : CharLattice k I' → CharLattice k I)
    (hθ : ∀ t (ht : ∀ a ∈ I, t.ofConv a = 0), ∃ ht' : ∀ a ∈ I', (θ t).ofConv a = 0,
      ∀ χ, torusPtChar I' (θ t) ht' (Multiplicative.ofAdd χ) = torusPtChar I t ht (Multiplicative.ofAdd (φ χ)))
    (hU : ∀ β (hβ : β ∈ rootSet I hT.isTorus), ∃ β', ∃ hβ' : β' ∈ rootSet I' hT'.isTorus, ∃ d : k, ∀ a,
      θ (rootPt I hred hT hβ a) = rootPt I' hred' hT' hβ' (d * a)) :
    ∃ F : A' →ₐc[k] A, ∀ (g : WithConv (A →ₐ[k] k)) f, g.ofConv (F f) = (θ g).ofConv f := by
  classical
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨b, -⟩ := RootDatum.exists_base_dominant (reductiveRootDatum I hred hT) 0
  obtain ⟨y, hy⟩ := exists_posOn b
  obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  have hmul : ∀ (x y : WithConv (A' →ₐ[k] k)) (f : A'), (x * y).ofConv f = ∑ i ∈ (Coalgebra.Repr.arbitrary k f).index,
      x.ofConv ((Coalgebra.Repr.arbitrary k f).left i) * y.ofConv ((Coalgebra.Repr.arbitrary k f).right i) := fun x y f =>
    Coalgebra.Repr.convMul_apply (Coalgebra.Repr.arbitrary k f) (WithConv.toConv x.ofConv.toLinearMap) (WithConv.toConv y.ofConv.toLinearMap)
  -- the functions are rational on the big cell
  have hcell : ∀ f : A', CellRat c fun u p => (θ (u * p)).ofConv f := fun f => by
    have hP : ∀ f : A', CellRat c fun _ p => (θ p).ofConv f := fun f => by
      choose e he using fun f => exists_eq_on_torus hT'.isTorus θ φ hθ f
      choose e' he' using fun f => exists_eq_on_unipotent hred hT hred' hT' θ hU hc f
      choose E hE using exists_eq_limit_inv_mul (A := A) c
      have h1 : CellRat c fun _ p => ∑ i ∈ (Coalgebra.Repr.arbitrary k f).index,
          p.ofConv (dynCoeff k c 0 (e ((Coalgebra.Repr.arbitrary k f).left i))) * p.ofConv (E (e' ((Coalgebra.Repr.arbitrary k f).right i))) :=
        CellRat.sum _ fun i _ => (cellRat_right _).mul (cellRat_right _)
      obtain ⟨s, B, hs, hB⟩ := h1
      refine ⟨s, B, hs, fun u p hu hp => ?_⟩
      rw [hB u p hu hp]
      congr 1
      obtain ⟨l, hl1, hl2, hl3⟩ := BMR.exists_limit c hp
      rw [dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hy.isRegularCochar] at hl2
      dsimp only
      rw [show p = l * (l⁻¹ * p) by group, map_mul, hmul, ← show p = l * (l⁻¹ * p) by group]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he _ l hl2, he' _ _ hl3, hE _ p l hl1, hl1]
    choose e he using fun f => exists_eq_on_unipotent hred hT hred' hT' θ hU (CocharFactorsThrough.neg I hc) f
    have h1 : CellRat c fun u p => ∑ i ∈ (Coalgebra.Repr.arbitrary k f).index, u.ofConv (e ((Coalgebra.Repr.arbitrary k f).left i)) *
        (θ p).ofConv ((Coalgebra.Repr.arbitrary k f).right i) :=
      CellRat.sum _ fun i _ => (cellRat_left _).mul (hP _)
    obtain ⟨s, B, hs, hB⟩ := h1
    refine ⟨s, B, hs, fun u p hu hp => ?_⟩
    rw [hB u p hu hp]
    congr 1
    dsimp only
    rw [map_mul, hmul]
    exact Finset.sum_congr rfl fun i _ => by rw [he _ u hu]
  obtain ⟨s₁, hs₁, hs₁'⟩ := exists_cell_function hc hy
  have hreg : ∀ f : A', ∃ a : A, ∀ x : WithConv (A →ₐ[k] k), x.ofConv a = (θ x).ofConv f := fun f => by
    set R := Coalgebra.Repr.arbitrary k f with hR
    choose s B hs hB using fun i => hcell (R.left i)
    refine exists_regular_of_translates (s := s₁ * ∏ i ∈ R.index, s i) (mul_ne_zero hs₁ (Finset.prod_ne_zero_iff.2 fun i _ => hs i)) fun g => ?_
    refine ⟨s₁ * ∑ i ∈ R.index, (θ g).ofConv (R.right i) • ((∏ j ∈ R.index.erase i, s j) * B i), fun x => ?_⟩
    rw [map_mul, map_mul, mul_assoc]
    by_cases hx : x.ofConv s₁ = 0
    · rw [hx, zero_mul, zero_mul]
    obtain ⟨u, p, hu, hp, rfl⟩ := hs₁' x hx
    congr 1
    rw [map_mul θ, hmul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, map_mul, hB i u p hu hp, ← Finset.mul_prod_erase _ _ hi, map_mul, smul_eq_mul]
    ring
  choose F hF using hreg
  have hext : ∀ a a' : A, (∀ x : WithConv (A →ₐ[k] k), x.ofConv a = x.ofConv a') → a = a' := fun a a' h =>
    sub_eq_zero.1 (eq_zero_of_forall_ofConv (k := k) fun x => by rw [map_sub, h, sub_self])
  let F₀ : A' →ₐ[k] A :=
    { toFun := F
      map_one' := hext _ _ fun x => by rw [hF, map_one, map_one]
      map_mul' := fun f f' => hext _ _ fun x => by rw [hF, map_mul, map_mul, hF, hF]
      map_zero' := hext _ _ fun x => by rw [hF, map_zero, map_zero]
      map_add' := fun f f' => hext _ _ fun x => by rw [hF, map_add, map_add, hF, hF]
      commutes' := fun r => hext _ _ fun x => by rw [hF, AlgHom.commutes, AlgHom.commutes] }
  have hF₀ : ∀ x : WithConv (A →ₐ[k] k), WithConv.toConv (x.ofConv.comp F₀) = θ x := fun x => WithConv.ofConv_injective (AlgHom.ext fun f => hF f x)
  obtain ⟨F', hF'⟩ := exists_bialgHom_of_points F₀ fun x y => by rw [hF₀, hF₀, hF₀, map_mul]
  exact ⟨F', fun g f => by rw [hF']; exact hF f g⟩

end GroupScheme
end AlgebraicGeometry
