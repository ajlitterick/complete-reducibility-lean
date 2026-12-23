/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Pochhammer
import AlgGroups.Structure.Tori.SolvableConjugacy

/-!
# Vanishing of `H¹` of a cyclic group with values in a nilpotent group of `n`-divisible type

## Part 1: group theory

Let `U` be a nilpotent group on which `x ↦ x ^ n` is bijective, `σ` an automorphism of `U` with
`σ ^ n = 1`, and `u₀ ∈ U` a 1-cocycle for the cyclic group `⟨σ⟩`, i.e.
`u₀ * σ u₀ * ⋯ * σ ^ (n - 1) u₀ = 1`. Then `u₀` is a coboundary: `u₀ = v⁻¹ * σ v`.

* `AlgebraicGeometry.GroupScheme.NilpotentH1.exists_eq_inv_mul_of_nilpotent` (N1).
* `AlgebraicGeometry.GroupScheme.NilpotentH1.exists_fixedPoint_of_simplyTransitive` (N1'):
  the corresponding fixed point statement for a simply transitive `U`-set `X`.

## Part 2: points of unipotent algebraic groups

For `k` algebraically closed and `Spec A` a unipotent reduced affine algebraic group, the group
`(A →ₐ[k] k)` of `k`-points is nilpotent and `x ↦ x ^ n` is bijective on it whenever `(n : k) ≠ 0`
(`isNilpotent_and_pow_bijective_kPoints`, and the version for `A ⧸ I`, `I` a Hopf ideal). The
proof embeds the points into the unitriangular matrices (Kolchin) using a generating comodule; in
characteristic `p` the group has exponent a power of `p`, and in characteristic `0` roots are
given by the binomial series `(1 + X)^(1/n)`, which stays in the group by a Zariski density
argument for polynomial identities on integer powers.
-/

universe u

namespace AlgebraicGeometry.GroupScheme.NilpotentH1

section GroupTheory

/-- The twisted norm `u * σ u * ⋯ * σ ^ (k - 1) u`, defined by `N 0 = 1`,
`N (k + 1) = u * σ (N k)`. -/
def twistedNorm {U : Type*} [Group U] (σ : U →* U) (u : U) : ℕ → U
  | 0 => 1
  | k + 1 => u * σ (twistedNorm σ u k)

variable {U : Type*} [Group U]

lemma twistedNorm_map {V : Type*} [Group V] (φ : U →* V) (σ : U →* U) (τ : V →* V)
    (h : ∀ x, φ (σ x) = τ (φ x)) (u : U) (k : ℕ) :
    φ (twistedNorm σ u k) = twistedNorm τ (φ u) k := by
  induction k with
  | zero => simp [twistedNorm]
  | succ k ih => simp [twistedNorm, ih, h]

/-- Twisting a cocycle by a coboundary twists its norm. -/
lemma twistedNorm_twist (σ : U →* U) (u v : U) (k : ℕ) :
    twistedNorm σ (v * u * (σ v)⁻¹) k = v * twistedNorm σ u k * (σ^[k] v)⁻¹ := by
  induction k with
  | zero => simp [twistedNorm]
  | succ k ih =>
    rw [twistedNorm, ih, twistedNorm, Function.iterate_succ_apply']
    simp only [map_mul, map_inv]
    group

/-- In a commutative group the twisted norm is the product of the translates. -/
lemma twistedNorm_eq_prod {E : Type*} [CommGroup E] (σ : E →* E) (z : E) (k : ℕ) :
    twistedNorm σ z k = ∏ i ∈ Finset.range k, σ^[i] z := by
  induction k with
  | zero => simp [twistedNorm]
  | succ k ih =>
    rw [twistedNorm, ih, Finset.prod_range_succ', map_prod, mul_comm]
    simp [Function.iterate_succ_apply']

/-- Hilbert 90 for a commutative group on which the `n`-th power map is bijective. -/
lemma central_case {E : Type*} [CommGroup E] (n : ℕ)
    (hbij : Function.Bijective fun x : E => x ^ n) (σ : E →* E) (hσ : ∀ x, σ^[n] x = x)
    (z : E) (hz : twistedNorm σ z n = 1) : ∃ x : E, z = x⁻¹ * σ x := by
  set b : ℕ → E := fun i => σ^[i] z with hb
  set a : E := ∏ i ∈ Finset.range n, b i ^ i with ha
  have hbn : b n = z := hσ z
  have hb0 : b 0 = z := rfl
  have hprod : ∏ i ∈ Finset.range n, b i = 1 := by
    rw [← hz, twistedNorm_eq_prod]
  have hσa : σ a = ∏ i ∈ Finset.range n, b (i + 1) ^ i := by
    rw [ha, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    simp [hb, Function.iterate_succ_apply']
  have h1 : (∏ i ∈ Finset.range n, b (i + 1) ^ i) * ∏ i ∈ Finset.range n, b (i + 1) =
      ∏ i ∈ Finset.range (n + 1), b i ^ i := by
    rw [← Finset.prod_mul_distrib, Finset.prod_range_succ' (fun i => b i ^ i)]
    simp [pow_succ]
  have h2 : (∏ i ∈ Finset.range n, b (i + 1)) * b 0 = ∏ i ∈ Finset.range (n + 1), b i :=
    (Finset.prod_range_succ' b n).symm
  rw [Finset.prod_range_succ, hprod, hbn, hb0, one_mul] at h2
  have h2' : ∏ i ∈ Finset.range n, b (i + 1) = 1 := mul_right_cancel (h2.trans (one_mul z).symm)
  rw [Finset.prod_range_succ, hbn, h2', mul_one] at h1
  rw [h1, ← ha] at hσa
  obtain ⟨x, hx⟩ := hbij.2 a
  refine ⟨x, hbij.1 ?_⟩
  have : (x⁻¹ * σ x) ^ n = a⁻¹ * σ a := by
    simp only at hx
    rw [mul_pow, inv_pow, hx, ← map_pow, hx]
  simp only
  rw [this, hσa, inv_mul_cancel_left]

lemma mem_centre_of_pow_mem_centre {n : ℕ} (hinj : Function.Injective fun x : U => x ^ n)
    {y : U} (hy : y ^ n ∈ Subgroup.center U) : y ∈ Subgroup.center U := by
  rw [Subgroup.mem_center_iff] at hy ⊢
  intro g
  have h1 : (g * y * g⁻¹) ^ n = y ^ n := by
    rw [conj_pow]
    calc g * y ^ n * g⁻¹ = y ^ n * g * g⁻¹ := by rw [hy g]
      _ = y ^ n := by group
  have h2 : g * y * g⁻¹ = y := hinj h1
  exact mul_inv_eq_iff_eq_mul.mp h2

lemma pow_bijective_centre {n : ℕ} (hbij : Function.Bijective fun x : U => x ^ n) :
    Function.Bijective fun z : Subgroup.center U => z ^ n := by
  constructor
  · intro a b hab
    exact Subtype.ext (hbij.1 (congrArg Subtype.val hab))
  · intro z
    obtain ⟨y, hy⟩ := hbij.2 (z : U)
    have hyc : y ∈ Subgroup.center U :=
      mem_centre_of_pow_mem_centre hbij.1 (by simp only at hy; rw [hy]; exact z.2)
    exact ⟨⟨y, hyc⟩, Subtype.ext hy⟩

lemma pow_bijective_quotient {n : ℕ} (hbij : Function.Bijective fun x : U => x ^ n) :
    Function.Bijective fun q : U ⧸ Subgroup.center U => q ^ n := by
  constructor
  · intro p q hpq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [← QuotientGroup.mk_pow] at hpq
    rw [QuotientGroup.eq] at hpq
    obtain ⟨w, hw⟩ := (pow_bijective_centre hbij).2 ⟨_, hpq⟩
    have hwc : (w : U) ∈ Subgroup.center U := w.2
    have hcomm : Commute x (w : U) := Subgroup.mem_center_iff.mp hwc x
    have hw' : (w : U) ^ n = (x ^ n)⁻¹ * y ^ n := congrArg Subtype.val hw
    have : (x * w) ^ n = y ^ n := by
      rw [hcomm.mul_pow, hw']; group
    have hxy : x * w = y := hbij.1 this
    rw [QuotientGroup.eq]
    rw [← hxy]
    simp
  · intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, hy⟩ := hbij.2 x
    exact ⟨(y : U ⧸ Subgroup.center U), by simp only at hy ⊢; rw [← QuotientGroup.mk_pow, hy]⟩

lemma exists_preimage_iterate {n : ℕ} (hn : 0 < n) (σ : U →* U) (hσ : ∀ x, σ^[n] x = x)
    (y : U) : ∃ y', σ y' = y := by
  refine ⟨σ^[n - 1] y, ?_⟩
  rw [← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  exact hσ y

lemma map_centre_mem {n : ℕ} (hn : 0 < n) (σ : U →* U) (hσ : ∀ x, σ^[n] x = x)
    {z : U} (hz : z ∈ Subgroup.center U) : σ z ∈ Subgroup.center U := by
  rw [Subgroup.mem_center_iff] at hz ⊢
  intro g
  obtain ⟨g', rfl⟩ := exists_preimage_iterate hn σ hσ g
  rw [← map_mul, ← map_mul, hz g']

/-- Core form of (N1) for an endomorphism `σ` with `σ^[n] = id`. -/
theorem exists_eq_inv_mul_of_twistedNorm_eq_one {n : ℕ} (hn : 0 < n) (G : Type u) [Group G] [Group.IsNilpotent G] :
    Function.Bijective (fun x : G => x ^ n) → ∀ σ : G →* G, (∀ x, σ^[n] x = x) →
      ∀ u : G, twistedNorm σ u n = 1 → ∃ v : G, u = v⁻¹ * σ v := by
  refine Group.nilpotent_center_quotient_ind
    (P := fun G _ _ => Function.Bijective (fun x : G => x ^ n) → ∀ σ : G →* G,
      (∀ x, σ^[n] x = x) → ∀ u : G, twistedNorm σ u n = 1 → ∃ v : G, u = v⁻¹ * σ v) G ?_ ?_
  · intro G _ _ _ σ _ u _
    exact ⟨1, Subsingleton.elim _ _⟩
  · intro G _ _ ih hbij σ hσ u hu
    set Z := Subgroup.center G with hZ
    have hσZ : ∀ z ∈ Z, σ z ∈ Z := fun z hz => map_centre_mem hn σ hσ hz
    -- the induced endomorphism of the quotient
    let σQ : G ⧸ Z →* G ⧸ Z := QuotientGroup.map Z Z σ (fun z hz => hσZ z hz)
    have hσQ_mk : ∀ x : G, σQ (x : G ⧸ Z) = ((σ x : G) : G ⧸ Z) := fun x => rfl
    have hσQ_iter : ∀ (k : ℕ) (x : G), σQ^[k] (x : G ⧸ Z) = ((σ^[k] x : G) : G ⧸ Z) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ihk => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hσQ_mk, ihk]
    have hσQ : ∀ q : G ⧸ Z, σQ^[n] q = q := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [hσQ_iter, hσ]
    have hnrmQ : twistedNorm σQ (u : G ⧸ Z) n = 1 := by
      have := twistedNorm_map (QuotientGroup.mk' Z) σ σQ (fun x => rfl) u n
      rw [hu] at this
      simpa using this.symm
    obtain ⟨q, hq⟩ := ih (pow_bijective_quotient hbij) σQ hσQ _ hnrmQ
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective q
    have hq' : ((v⁻¹ * σ v : G) : G ⧸ Z) = (u : G ⧸ Z) := by
      rw [hq]; rfl
    rw [QuotientGroup.eq] at hq'
    set z : G := (v⁻¹ * σ v)⁻¹ * u with hzdef
    have hzc : z ∈ Z := hq'
    have huz : u = v⁻¹ * σ v * z := by rw [hzdef]; group
    have hzcomm : σ v * z = z * σ v := Subgroup.mem_center_iff.mp hzc _
    have hz_eq : z = v * u * (σ v)⁻¹ := by
      have h1 : v * u * (σ v)⁻¹ = σ v * z * (σ v)⁻¹ := by rw [huz]; group
      rw [h1, hzcomm]; group
    have hnrmz : twistedNorm σ z n = 1 := by
      rw [hz_eq, twistedNorm_twist, hu, hσ]; group
    -- the central case
    let _ : CommGroup Z :=
      { (inferInstance : Group Z) with
        mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a) }
    let σZ : Z →* Z := (σ.comp Z.subtype).codRestrict Z (fun z => hσZ z z.2)
    have hσZ_iter : ∀ (k : ℕ) (x : Z), ((σZ^[k] x : Z) : G) = σ^[k] (x : G) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ihk => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ihk]; rfl
    have hσZn : ∀ x : Z, σZ^[n] x = x := fun x => Subtype.ext (by rw [hσZ_iter, hσ])
    have hnrmZ : twistedNorm σZ (⟨z, hzc⟩ : Z) n = 1 := by
      apply Subtype.val_injective
      have := twistedNorm_map Z.subtype σZ σ (fun x => rfl) ⟨z, hzc⟩ n
      simpa [hnrmz] using this
    obtain ⟨x, hx⟩ := central_case n (pow_bijective_centre hbij) σZ hσZn (⟨z, hzc⟩ : Z) hnrmZ
    have hx' : z = (x : G)⁻¹ * σ x := congrArg Subtype.val hx
    refine ⟨x * v, ?_⟩
    calc u = v⁻¹ * (σ v * z) := by rw [huz, mul_assoc]
      _ = v⁻¹ * (z * σ v) := by rw [hzcomm]
      _ = (x * v)⁻¹ * σ (x * v) := by rw [hx', map_mul]; group

lemma iterate_toMonoidHom {V : Type*} [Group V] (σ : MulAut V) (k : ℕ) (x : V) :
    (σ.toMonoidHom)^[k] x = (σ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ]
    rfl

lemma twistedNorm_toMonoidHom {V : Type*} [Group V] (σ : MulAut V) (u : V) (k : ℕ) :
    twistedNorm σ.toMonoidHom u k = ((List.range k).map fun i => (σ ^ i) u).prod := by
  induction k with
  | zero => simp [twistedNorm]
  | succ k ih =>
    have h : ∀ l : List ℕ, σ ((l.map fun i => (σ ^ i) u).prod) =
        (l.map fun i => (σ ^ (i + 1)) u).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a l ihl =>
        rw [List.map_cons, List.prod_cons, map_mul, ihl]
        simp [pow_succ']
    rw [twistedNorm, ih, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
    change u * σ _ = _
    rw [h]
    simp [Function.comp_def]

/-- **(N1)** Let `U` be a nilpotent group such that `x ↦ x ^ n` is bijective (`n ≥ 1`), `σ` an
automorphism of `U` with `σ ^ n = 1`, and `u₀ ∈ U` with
`u₀ * σ u₀ * σ² u₀ * ⋯ * σ ^ (n - 1) u₀ = 1`. Then `u₀ = v⁻¹ * σ v` for some `v ∈ U`. -/
theorem exists_eq_inv_mul_of_nilpotent {U : Type u} [Group U] [Group.IsNilpotent U] {n : ℕ}
    (hn : 0 < n) (hpow : Function.Bijective fun x : U => x ^ n) (σ : MulAut U) (hσ : σ ^ n = 1)
    (u₀ : U) (hu : ((List.range n).map fun i => (σ ^ i) u₀).prod = 1) :
    ∃ v : U, u₀ = v⁻¹ * σ v := by
  refine exists_eq_inv_mul_of_twistedNorm_eq_one hn U hpow σ.toMonoidHom (fun x => ?_) u₀ (by rw [twistedNorm_toMonoidHom, hu])
  rw [iterate_toMonoidHom, hσ]
  rfl

/-- **(N1')** Let `U` be a nilpotent group such that `x ↦ x ^ n` is bijective (`n ≥ 1`), acting
simply transitively (transitively, with trivial stabilisers) on a nonempty set `X`. If `σU` is an
automorphism of `U` and `σX : X → X` satisfies `σX (u • x) = σU u • σX x` and `σX ^ n = id`, then
`σX` has a fixed point. -/
theorem exists_fixedPoint_of_simplyTransitive {U : Type u} {X : Type*} [Group U]
    [Group.IsNilpotent U] [MulAction U X] [Nonempty X] {n : ℕ} (hn : 0 < n)
    (hpow : Function.Bijective fun x : U => x ^ n)
    (htrans : ∀ x y : X, ∃ u : U, u • x = y) (hfree : ∀ (u : U) (x : X), u • x = x → u = 1)
    (σU : MulAut U) (σX : X → X) (hσ : ∀ (u : U) (x : X), σX (u • x) = σU u • σX x)
    (hσn : σX^[n] = id) : ∃ x : X, σX x = x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨u₀, hu₀⟩ := htrans x₀ (σX x₀)
  let σ := σU.toMonoidHom
  have hiter : ∀ (k : ℕ) (u : U) (x : X), σX^[k] (u • x) = (σ^[k] u) • σX^[k] x := by
    intro k
    induction k with
    | zero => intro u x; rfl
    | succ k ih =>
      intro u x
      simp only [Function.iterate_succ_apply', ih, hσ]
      rfl
  have hσiter : ∀ x : U, σ^[n] x = x := by
    intro u
    have h1 : (σ^[n] u) • x₀ = u • x₀ := by
      have := hiter n u x₀
      rw [hσn] at this
      exact this.symm
    have h2 : (u⁻¹ * σ^[n] u) • x₀ = x₀ := by
      rw [mul_smul, h1, ← mul_smul, inv_mul_cancel, one_smul]
    have := hfree _ _ h2
    exact (inv_mul_eq_one.mp this).symm
  have hk : ∀ k : ℕ, σX^[k] x₀ = (twistedNorm σ u₀⁻¹ k)⁻¹ • x₀ := by
    intro k
    induction k with
    | zero => simp [twistedNorm]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hσ, ← hu₀, ← mul_smul, twistedNorm]
      simp only [mul_inv_rev, inv_inv, map_inv]
      rfl
  have hnrm : twistedNorm σ u₀⁻¹ n = 1 := by
    have h1 : (twistedNorm σ u₀⁻¹ n)⁻¹ • x₀ = x₀ := by
      rw [← hk, hσn]; rfl
    simpa using hfree _ _ h1
  obtain ⟨v, hv⟩ := exists_eq_inv_mul_of_twistedNorm_eq_one hn U hpow σ hσiter u₀⁻¹ hnrm
  refine ⟨v • x₀, ?_⟩
  have hv' : σ v * u₀ = v := by
    have : u₀ = (σ v)⁻¹ * v := by
      have h := congrArg (·⁻¹) hv
      simpa using h
    rw [this]; group
  rw [hσ, ← hu₀, ← mul_smul]
  show (σ v * u₀) • x₀ = v • x₀
  rw [hv']

end GroupTheory


section Presentation

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct
open AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A faithful unitriangular matrix presentation of the `k`-points of a unipotent affine algebraic
group `Spec A`: a homomorphism `θ : G(k) → M_m(k)` into the unitriangular matrices, injective,
whose entries `θ g i j = g (c i j)` are values of functions `c i j ∈ A` generating `A`. -/
theorem exists_unitriangular_presentation [Algebra.FiniteType k A] [_root_.IsReduced A]
    (hU : IsUnipotent k (Spec[k] A)) :
    ∃ (m : ℕ) (θ : WithConv (A →ₐ[k] k) →* Matrix (Fin m) (Fin m) k) (c : Fin m → Fin m → A),
      Function.Injective θ ∧ (∀ g i j, θ g i j = g.ofConv (c i j)) ∧
      Algebra.adjoin k (Set.range fun p : Fin m × Fin m => c p.1 p.2) = ⊤ ∧
      (∀ g i, θ g i i = 1) ∧ (∀ g i j, j < i → θ g i j = 0) := by
  classical
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨W, hWfin, hSW⟩ := (regularComodule k A).exists_fg_subcomodule_containing S
  have _ : Module.Finite k W.toSubmodule := hWfin
  let Sset : Set (W.toSubmodule ≃ₗ[k] W.toSubmodule) := Set.range W.toComodule.toAutHom
  have hS_mul : ∀ g ∈ Sset, ∀ h ∈ Sset, g * h ∈ Sset := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    exact ⟨g * h, map_mul _ _ _⟩
  have hS_unip : ∀ g ∈ Sset, IsUnipotentElem g := by
    rintro _ ⟨g, rfl⟩
    have hg : IsUnipotentPoint g := isUnipotent_iff_forall_isUnipotentPoint.mp hU g
    have := (jordan_comodule W.toComodule g).2.1
    rwa [← hg] at this
  obtain ⟨b, hb⟩ := kolchin_upperUnitriangular_basis Sset hS_mul hS_unip
  let m := Module.finrank k W.toSubmodule
  let θ : WithConv (A →ₐ[k] k) →* Matrix (Fin m) (Fin m) k :=
    { toFun := fun g => LinearMap.toMatrix b b (W.toComodule.toAutHom g).toLinearMap
      map_one' := by simp
      map_mul' := fun g h => by
        rw [map_mul, ← LinearMap.toMatrix_mul]
        rfl }
  have hmat : ∀ (g : WithConv (A →ₐ[k] k)) (i j : Fin m),
      θ g i j = g.ofConv (W.toComodule.matrixCoeff b i j) := by
    intro g i j
    change LinearMap.toMatrix b b (W.toComodule.toAutHom g).toLinearMap i j = _
    rw [LinearMap.toMatrix_apply]
    change b.repr ((TensorProduct.rid k W.toSubmodule)
        (g.ofConv.toLinearMap.lTensor W.toSubmodule (W.toComodule.coact (b j)))) i = _
    rw [W.toComodule.coact_basis b j, map_sum, map_sum, map_sum, _root_.sum_apply]
    simp [TensorProduct.rid_tmul, b.repr_self, Finsupp.single_apply]
  have hinj : Function.Injective W.toComodule.toAutHom := by
    rw [injective_iff_map_eq_one]
    intro g hg
    exact eq_one_of_toAutHom_eq_one_on_generating hS W hSW hg
  refine ⟨m, θ, fun i j => W.toComodule.matrixCoeff b i j, ?_, hmat, ?_, ?_, ?_⟩
  · intro g h hgh
    apply hinj
    have h1 := (LinearMap.toMatrix b b).injective hgh
    exact LinearEquiv.ext fun x => LinearMap.congr_fun h1 x
  · apply top_unique
    rw [← hS, Algebra.adjoin_le_iff]
    have hWmem : ∀ w : W.toSubmodule, w.1 ∈ Algebra.adjoin k
        (Set.range fun p : Fin m × Fin m => W.toComodule.matrixCoeff b p.1 p.2) := by
      intro w
      have hbj : ∀ j : Fin m, (b j).1 ∈ Algebra.adjoin k
          (Set.range fun p : Fin m × Fin m => W.toComodule.matrixCoeff b p.1 p.2) := by
        intro j
        have hco := W.toComodule_coact (b j)
        rw [W.toComodule.coact_basis b j, map_sum] at hco
        have hlc := congrArg (TensorProduct.lid k A).toLinearMap
          (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := A)) (b j).1)
        simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap,
          TensorProduct.lid_tmul, one_smul] at hlc
        have hco' : Coalgebra.comul (R := k) (b j).1 =
            ∑ i : Fin m, (b i).1 ⊗ₜ[k] W.toComodule.matrixCoeff b i j := by
          simpa [regularComodule] using hco.symm
        rw [hco', map_sum, map_sum] at hlc
        rw [← hlc]
        refine Subalgebra.sum_mem _ fun i _ => ?_
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
        refine Subalgebra.smul_mem _ ?_ _
        exact Algebra.subset_adjoin ⟨(i, j), rfl⟩
      have hw1 : w.1 = ∑ j : Fin m, b.repr w j • (b j).1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (b.sum_repr w).symm
      rw [hw1]
      exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (hbj j) _
    intro s hs
    exact hWmem ⟨s, hSW _ hs⟩
  · intro g i
    exact (hb _ ⟨g, rfl⟩).1 i
  · intro g i j hij
    exact (hb _ ⟨g, rfl⟩).2 i j hij

end Presentation


section IsBanded

open scoped commutatorElement

variable {k : Type*} [Field k] {m : ℕ}

/-- `IsBanded c M` : the matrix `M` vanishes on and below the `(c-1)`-st superdiagonal, i.e.
`M i j = 0` whenever `j < i + c`. -/
def IsBanded (c : ℕ) (M : Matrix (Fin m) (Fin m) k) : Prop :=
  ∀ i j : Fin m, (j : ℕ) < i + c → M i j = 0

lemma IsBanded.zero (c : ℕ) : IsBanded c (0 : Matrix (Fin m) (Fin m) k) := fun _ _ _ => rfl

lemma IsBanded.add {c : ℕ} {M N : Matrix (Fin m) (Fin m) k} (hM : IsBanded c M) (hN : IsBanded c N) :
    IsBanded c (M + N) := fun i j h => by simp [hM i j h, hN i j h]

lemma IsBanded.neg {c : ℕ} {M : Matrix (Fin m) (Fin m) k} (hM : IsBanded c M) : IsBanded c (-M) :=
  fun i j h => by simp [hM i j h]

lemma IsBanded.sub {c : ℕ} {M N : Matrix (Fin m) (Fin m) k} (hM : IsBanded c M) (hN : IsBanded c N) :
    IsBanded c (M - N) := fun i j h => by simp [hM i j h, hN i j h]

lemma IsBanded.mono {c d : ℕ} (hcd : c ≤ d) {M : Matrix (Fin m) (Fin m) k} (hM : IsBanded d M) :
    IsBanded c M := fun i j h => hM i j (by omega)

lemma IsBanded.mul {c d : ℕ} {M N : Matrix (Fin m) (Fin m) k} (hM : IsBanded c M) (hN : IsBanded d N) :
    IsBanded (c + d) (M * N) := by
  intro i j h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : (l : ℕ) < i + c
  · rw [hM i l hl, zero_mul]
  · rw [hN l j (by omega), mul_zero]

lemma IsBanded.one : IsBanded 0 (1 : Matrix (Fin m) (Fin m) k) := by
  intro i j h
  rw [Matrix.one_apply_ne]
  intro hij
  rw [hij] at h
  omega

lemma IsBanded.pow_self {X : Matrix (Fin m) (Fin m) k} (hX : IsBanded 1 X) (r : ℕ) : IsBanded r (X ^ r) := by
  induction r with
  | zero => simpa using IsBanded.one
  | succ r ih => rw [pow_succ]; exact ih.mul hX

lemma IsBanded.pow_eq_zero {X : Matrix (Fin m) (Fin m) k} (hX : IsBanded 1 X) : X ^ m = 0 := by
  ext i j
  exact hX.pow_self m i j (by omega)

variable {G : Type*} [Group G] (θ : G →* Matrix (Fin m) (Fin m) k)

/-- A group admitting a faithful representation by unitriangular matrices is nilpotent. -/
theorem isNilpotent_of_unitriangular (hinj : Function.Injective θ)
    (hB1 : ∀ g, IsBanded 1 (θ g - 1)) (hB0 : ∀ g, IsBanded 0 (θ g)) : Group.IsNilpotent G := by
  let H : ℕ → Subgroup G := fun c =>
    { carrier := {g | IsBanded c (θ g - 1)}
      one_mem' := by simpa using IsBanded.zero c
      mul_mem' := by
        intro g h hg hh
        have : θ (g * h) - 1 = (θ g - 1) * (θ h - 1) + (θ g - 1) + (θ h - 1) := by
          rw [map_mul]; noncomm_ring
        show IsBanded c (θ (g * h) - 1)
        rw [this]
        exact (((IsBanded.mono (Nat.le_add_right c c) (hg.mul hh))).add hg).add hh
      inv_mem' := by
        intro g hg
        have e : θ g * θ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        have h1 : θ g⁻¹ - 1 = -((θ g - 1) * θ g⁻¹) := by
          rw [sub_mul, e, one_mul, neg_sub]
        show IsBanded c (θ g⁻¹ - 1)
        rw [h1]
        exact (IsBanded.mono (Nat.le_add_right c 0) (hg.mul (hB0 g⁻¹))).neg }
  have hle : ∀ c, (⊤ : Subgroup G).lowerCentralSeries c ≤ H c := by
    intro c
    induction c with
    | zero =>
      intro g _
      show IsBanded 0 (θ g - 1)
      exact IsBanded.mono (Nat.zero_le 1) (hB1 g)
    | succ c ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro x hx y _
      have hxc : IsBanded c (θ x - 1) := ih hx
      have hy1 := hB1 y
      have e1 : θ x * θ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have e2 : θ y * θ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have key : θ ⁅x, y⁆ - 1 =
          ((θ x - 1) * (θ y - 1) - (θ y - 1) * (θ x - 1)) * (θ x⁻¹ * θ y⁻¹) := by
        have : θ ⁅x, y⁆ = θ x * θ y * θ x⁻¹ * θ y⁻¹ := by
          rw [commutatorElement_def]; simp only [map_mul]
        rw [this]
        have h3 : ((θ x - 1) * (θ y - 1) - (θ y - 1) * (θ x - 1)) * (θ x⁻¹ * θ y⁻¹)
            = θ x * θ y * θ x⁻¹ * θ y⁻¹ - θ y * (θ x * θ x⁻¹) * θ y⁻¹ := by
          noncomm_ring
        rw [h3, e1, mul_one, e2]
      show IsBanded (c + 1) (θ ⁅x, y⁆ - 1)
      rw [key]
      have hb1 : IsBanded (c + 1) ((θ x - 1) * (θ y - 1)) := hxc.mul hy1
      have hb2 : IsBanded (c + 1) ((θ y - 1) * (θ x - 1)) := by
        have := hy1.mul hxc
        rwa [Nat.add_comm] at this
      have := (hb1.sub hb2).mul ((hB0 x⁻¹).mul (hB0 y⁻¹))
      simpa using this
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨m, ?_⟩
  rw [eq_bot_iff]
  intro g hg
  have := hle m hg
  have h0 : θ g - 1 = 0 := by
    ext i j
    exact this i j (by omega)
  rw [Subgroup.mem_bot]
  apply hinj
  rw [map_one]
  exact sub_eq_zero.mp h0

end IsBanded


section Poly

open Polynomial

variable {k : Type*} [Field k]

/-- A function `k → k` given by a polynomial. -/
def IsPolyFun (f : k → k) : Prop := ∃ p : k[X], ∀ s, f s = p.eval s

namespace IsPolyFun

lemma const (c : k) : IsPolyFun fun _ : k => c := ⟨Polynomial.C c, fun s => by simp⟩

lemma id : IsPolyFun fun s : k => s := ⟨Polynomial.X, fun s => by simp⟩

lemma add {f g : k → k} (hf : IsPolyFun f) (hg : IsPolyFun g) : IsPolyFun fun s => f s + g s := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun s => by simp [hp, hq]⟩

lemma mul {f g : k → k} (hf : IsPolyFun f) (hg : IsPolyFun g) : IsPolyFun fun s => f s * g s := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun s => by simp [hp, hq]⟩

lemma sum {ι : Type*} (t : Finset ι) {f : ι → k → k} (h : ∀ i ∈ t, IsPolyFun (f i)) :
    IsPolyFun fun s => ∑ i ∈ t, f i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const (0 : k)
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma comp_mul_left {f : k → k} (c : k) (hf : IsPolyFun f) : IsPolyFun fun s => f (c * s) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p.comp (Polynomial.C c * Polynomial.X), fun s => by simp [hp]⟩

lemma eq_of_nat [CharZero k] {f g : k → k} (hf : IsPolyFun f) (hg : IsPolyFun g)
    (h : ∀ t : ℕ, f t = g t) (s : k) : f s = g s := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  have hpq : p = q := by
    refine Polynomial.eq_of_infinite_eval_eq p q ?_
    refine Set.infinite_of_injective_forall_mem (f := (Nat.cast : ℕ → k)) Nat.cast_injective
      (fun t => ?_)
    simp only [Set.mem_ofPred_eq]
    rw [← hp, ← hq, h]
  rw [hp, hq, hpq]

end IsPolyFun

variable {m : ℕ}

/-- A matrix-valued function of `s : k` with polynomial entries. -/
def PolyMat (F : k → Matrix (Fin m) (Fin m) k) : Prop := ∀ i j, IsPolyFun fun s => F s i j

namespace PolyMat

lemma const (M : Matrix (Fin m) (Fin m) k) : PolyMat fun _ => M := fun i j => IsPolyFun.const _

lemma mul {F G : k → Matrix (Fin m) (Fin m) k} (hF : PolyMat F) (hG : PolyMat G) :
    PolyMat fun s => F s * G s := by
  intro i j
  simp only [Matrix.mul_apply]
  exact IsPolyFun.sum _ fun l _ => (hF i l).mul (hG l j)

lemma pow {F : k → Matrix (Fin m) (Fin m) k} (hF : PolyMat F) (r : ℕ) :
    PolyMat fun s => F s ^ r := by
  induction r with
  | zero => simpa using const (1 : Matrix (Fin m) (Fin m) k)
  | succ r ih => simpa only [pow_succ] using ih.mul hF

lemma comp_mul_left {F : k → Matrix (Fin m) (Fin m) k} (c : k) (hF : PolyMat F) :
    PolyMat fun s => F (c * s) := fun i j => (hF i j).comp_mul_left c

lemma eq_of_nat [CharZero k] {F G : k → Matrix (Fin m) (Fin m) k} (hF : PolyMat F)
    (hG : PolyMat G) (h : ∀ t : ℕ, F t = G t) (s : k) : F s = G s :=
  Matrix.ext fun i j => IsPolyFun.eq_of_nat (hF i j) (hG i j) (fun t => by rw [h t]) s

end PolyMat

/-- The binomial coefficient `s.choose l` as a function of `s ∈ k` (characteristic zero). -/
noncomputable def binomFun (l : ℕ) (s : k) : k := ((l.factorial : k)⁻¹) * (descPochhammer k l).eval s

lemma isPolyFun_binomFun (l : ℕ) : IsPolyFun (binomFun (k := k) l) :=
  ⟨Polynomial.C ((l.factorial : k)⁻¹) * descPochhammer k l, fun s => by simp [binomFun]⟩

lemma binomFun_nat [CharZero k] (l t : ℕ) : binomFun l (t : k) = (t.choose l : k) := by
  rw [binomFun, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  have : (l.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp

/-- The matrix `(1 + X)^s = ∑_{l < m} binom(s, l) X^l` for nilpotent `X` with `X ^ m = 0`. -/
noncomputable def Phi (X : Matrix (Fin m) (Fin m) k) (s : k) : Matrix (Fin m) (Fin m) k :=
  ∑ l ∈ Finset.range m, binomFun l s • X ^ l

lemma polyMat_Phi (X : Matrix (Fin m) (Fin m) k) : PolyMat (Phi X) := by
  intro i j
  simp only [Phi, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact IsPolyFun.sum _ fun l _ => (isPolyFun_binomFun l).mul (IsPolyFun.const _)

lemma Phi_nat [CharZero k] {X : Matrix (Fin m) (Fin m) k} (hX : X ^ m = 0) (t : ℕ) :
    Phi X (t : k) = (1 + X) ^ t := by
  have hz : ∀ l, m ≤ l → X ^ l = 0 := fun l hl => pow_eq_zero_of_le hl hX
  have hbin : (1 + X) ^ t = ∑ l ∈ Finset.range (t + 1), (t.choose l : k) • X ^ l := by
    rw [add_comm, (Commute.one_right X).add_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [one_pow, mul_one, ← nsmul_eq_mul', Nat.cast_smul_eq_nsmul]
  rw [hbin, Phi]
  simp only [binomFun_nat]
  have h1 : ∑ l ∈ Finset.range m, (t.choose l : k) • X ^ l =
      ∑ l ∈ Finset.range (t + 1 + m), (t.choose l : k) • X ^ l := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_
    intro l _ hl
    rw [hz l (by simpa using hl), smul_zero]
  have h2 : ∑ l ∈ Finset.range (t + 1), (t.choose l : k) • X ^ l =
      ∑ l ∈ Finset.range (t + 1 + m), (t.choose l : k) • X ^ l := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_
    intro l _ hl
    rw [Nat.choose_eq_zero_of_lt (by simpa using hl), Nat.cast_zero, zero_smul]
  rw [h1, h2]

end Poly


section PowerMaps

open scoped commutatorElement

variable {k : Type*} [Field k] {m : ℕ}

lemma isPolyFun_aeval {F : k → Matrix (Fin m) (Fin m) k} (hF : PolyMat F)
    (p : MvPolynomial (Fin m × Fin m) k) :
    IsPolyFun fun s => MvPolynomial.aeval (fun q : Fin m × Fin m => F s q.1 q.2) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using IsPolyFun.const a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p q hp => simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (hF q.1 q.2)

lemma Phi_pow [CharZero k] {X : Matrix (Fin m) (Fin m) k} (hX : X ^ m = 0) (n : ℕ) (s : k) :
    Phi X s ^ n = Phi X (n * s) := by
  refine PolyMat.eq_of_nat ((polyMat_Phi X).pow n) ((polyMat_Phi X).comp_mul_left (n : k)) ?_ s
  intro t
  rw [Phi_nat hX, ← Nat.cast_mul, Phi_nat hX, ← pow_mul, mul_comm]

lemma Phi_root [CharZero k] {X Y : Matrix (Fin m) (Fin m) k} (hX : X ^ m = 0) (hY : Y ^ m = 0)
    (n : ℕ) (h : 1 + Y = (1 + X) ^ n) (s : k) : Phi Y s = Phi X (n * s) := by
  refine PolyMat.eq_of_nat (polyMat_Phi Y) ((polyMat_Phi X).comp_mul_left (n : k)) ?_ s
  intro t
  rw [Phi_nat hY, ← Nat.cast_mul, Phi_nat hX, h, ← pow_mul, mul_comm]

lemma Phi_one [CharZero k] {X : Matrix (Fin m) (Fin m) k} (hX : X ^ m = 0) :
    Phi X 1 = 1 + X := by
  simpa using Phi_nat hX 1

variable {G : Type*} [Group G] (θ : G →* Matrix (Fin m) (Fin m) k)

/-- In characteristic zero, the `n`-th power map is injective on a group of unitriangular
matrices. -/
lemma pow_injective_of_charZero [CharZero k] (hinj : Function.Injective θ)
    (hB1 : ∀ g, IsBanded 1 (θ g - 1)) {n : ℕ} (hn : (n : k) ≠ 0) :
    Function.Injective fun x : G => x ^ n := by
  intro x y hxy
  simp only at hxy
  apply hinj
  have key : ∀ z : G, θ z = Phi (θ (z ^ n) - 1) (n : k)⁻¹ := by
    intro z
    have hX : (θ z - 1) ^ m = 0 := (hB1 z).pow_eq_zero
    have hY : (θ (z ^ n) - 1) ^ m = 0 := (hB1 (z ^ n)).pow_eq_zero
    rw [Phi_root hX hY n (by rw [add_sub_cancel, add_sub_cancel, map_pow]),
      mul_inv_cancel₀ hn, Phi_one hX, add_sub_cancel]
  rw [key x, key y, hxy]

/-- In characteristic `p`, the `n`-th power map is bijective on a group of unitriangular matrices
whenever `p ∤ n`. -/
lemma pow_bijective_of_charP (p : ℕ) [hp : Fact p.Prime] [CharP k p] (hinj : Function.Injective θ)
    (hB1 : ∀ g, IsBanded 1 (θ g - 1)) {n : ℕ} (hn : ¬ p ∣ n) :
    Function.Bijective fun x : G => x ^ n := by
  have hlt : m + 1 < p ^ (m + 1) := Nat.lt_pow_self hp.out.one_lt
  have hexp : ∀ x : G, x ^ (p ^ (m + 1)) = 1 := by
    intro x
    apply hinj
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      exact Subsingleton.elim _ _
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hX : (θ x - 1) ^ m = 0 := (hB1 x).pow_eq_zero
      have h1 : θ (x ^ p ^ (m + 1)) = (1 + (θ x - 1)) ^ p ^ (m + 1) := by
        rw [map_pow, add_sub_cancel]
      rw [h1, add_pow_char_pow_of_commute p (m + 1) (Commute.one_left _), one_pow,
        pow_eq_zero_of_le (by omega) hX, add_zero, map_one]
  have hcop : Nat.Coprime n (p ^ (m + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hn).symm
  obtain ⟨n', -, hn'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
  have hpow : ∀ x : G, x ^ (n * n') = x := by
    intro x
    calc x ^ (n * n') = x ^ (p ^ (m + 1) * (n * n' / p ^ (m + 1)) + n * n' % p ^ (m + 1)) := by
          rw [Nat.div_add_mod]
      _ = x := by rw [hn', pow_add, pow_mul, hexp x, one_pow, one_mul, pow_one]
  refine Function.bijective_iff_has_inverse.mpr ⟨fun x => x ^ n', fun x => ?_, fun x => ?_⟩
  · simp only
    rw [← pow_mul, hpow]
  · simp only
    rw [← pow_mul, mul_comm, hpow]

end PowerMaps


section Roots

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct
open AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- In characteristic zero, every `k`-point of a unipotent group has an `n`-th root, `n ≠ 0` in
`k`: the matrix `(1 + X)^(1/n) = ∑ binom(1/n, l) X^l` is a point of `G`, because `G` is cut out of
the matrix space by polynomial equations which hold on the Zariski dense set of integer powers. -/
theorem exists_pow_eq_of_charZero [CharZero k] {m : ℕ}
    (θ : WithConv (A →ₐ[k] k) →* Matrix (Fin m) (Fin m) k) (c : Fin m → Fin m → A)
    (hinj : Function.Injective θ) (hθc : ∀ g i j, θ g i j = g.ofConv (c i j))
    (hgen : Algebra.adjoin k (Set.range fun p : Fin m × Fin m => c p.1 p.2) = ⊤)
    (hB1 : ∀ g, IsBanded 1 (θ g - 1)) {n : ℕ} (hn : (n : k) ≠ 0) (g : WithConv (A →ₐ[k] k)) :
    ∃ h : WithConv (A →ₐ[k] k), h ^ n = g := by
  set X : Matrix (Fin m) (Fin m) k := θ g - 1 with hXdef
  have hX : X ^ m = 0 := (hB1 g).pow_eq_zero
  have hg1 : 1 + X = θ g := by rw [hXdef, add_sub_cancel]
  let M : Matrix (Fin m) (Fin m) k := Phi X (n : k)⁻¹
  let π : MvPolynomial (Fin m × Fin m) k →ₐ[k] A := MvPolynomial.aeval fun p => c p.1 p.2
  have hπ : Function.Surjective π := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    exact hgen
  let ev : MvPolynomial (Fin m × Fin m) k →ₐ[k] k := MvPolynomial.aeval fun p => M p.1 p.2
  have hkill : ∀ p, π p = 0 → ev p = 0 := by
    intro p hp
    have hzero : ∀ s : k, MvPolynomial.aeval (fun q : Fin m × Fin m => Phi X s q.1 q.2) p = 0 := by
      refine fun s => IsPolyFun.eq_of_nat (isPolyFun_aeval (polyMat_Phi X) p)
        (IsPolyFun.const 0) (fun t => ?_) s
      have h1 : Phi X (t : k) = θ (g ^ t) := by rw [Phi_nat hX, hg1, map_pow]
      rw [h1]
      have h2 : (fun q : Fin m × Fin m => θ (g ^ t) q.1 q.2) =
          fun q => (g ^ t).ofConv (c q.1 q.2) := funext fun q => hθc _ _ _
      rw [h2, ← MvPolynomial.comp_aeval_apply]
      change (g ^ t).ofConv (π p) = 0
      rw [hp, map_zero]
    exact hzero _
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  let h₀ : A →ₐ[k] k :=
    (Ideal.Quotient.liftₐ (RingHom.ker (π : MvPolynomial (Fin m × Fin m) k →+* A)) ev (fun p hp => hkill p hp)).comp e.symm.toAlgHom
  have hh₀ : ∀ p, h₀ (π p) = ev p := by
    intro p
    have : e.symm (π p) = Ideal.Quotient.mk _ p := e.symm_apply_eq.mpr rfl
    show (Ideal.Quotient.liftₐ (RingHom.ker (π : MvPolynomial (Fin m × Fin m) k →+* A)) ev (fun p hp => hkill p hp)) (e.symm (π p)) = ev p
    rw [this]
    rfl
  refine ⟨WithConv.toConv h₀, hinj ?_⟩
  have hθh : θ (WithConv.toConv h₀) = M := by
    ext i j
    rw [hθc]
    change h₀ (c i j) = _
    have := hh₀ (MvPolynomial.X (i, j))
    simpa [π, ev] using this
  rw [map_pow, hθh]
  change Phi X ((n : k)⁻¹) ^ n = θ g
  rw [Phi_pow hX, mul_inv_cancel₀ hn, Phi_one hX, hg1]


/-- **(N2)** Let `k` be algebraically closed and `G = Spec A` a reduced affine algebraic group over
`k` which is unipotent. Then the group `G(k) = (A →ₐ[k] k)` (with convolution product) is nilpotent,
and for every `n` with `(n : k) ≠ 0` the map `x ↦ x ^ n` on `G(k)` is bijective. -/
theorem isNilpotent_and_pow_bijective_kPoints [Algebra.FiniteType k A] [_root_.IsReduced A]
    (hU : IsUnipotent k (Spec[k] A)) {n : ℕ} (hn : (n : k) ≠ 0) :
    Group.IsNilpotent (WithConv (A →ₐ[k] k)) ∧
      Function.Bijective fun x : WithConv (A →ₐ[k] k) => x ^ n := by
  obtain ⟨m, θ, c, hinj, hθc, hgen, h1, h2⟩ := exists_unitriangular_presentation (k := k) (A := A) hU
  have hB1 : ∀ g, IsBanded 1 (θ g - 1) := by
    intro g i j hij
    rw [Matrix.sub_apply]
    rcases lt_trichotomy j i with h | h | h
    · rw [h2 g i j h, Matrix.one_apply_ne h.ne']
      simp
    · rw [h, h1 g i, Matrix.one_apply_eq, sub_self]
    · exfalso; omega
  have hB0 : ∀ g, IsBanded 0 (θ g) := fun g i j hij => h2 g i j (by simpa using hij)
  refine ⟨isNilpotent_of_unitriangular θ hinj hB1 hB0, ?_⟩
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpr | rfl
  · have : Fact p.Prime := ⟨hpr⟩
    refine pow_bijective_of_charP θ p hinj hB1 ?_
    intro hdvd
    exact hn ((CharP.cast_eq_zero_iff k p n).mpr hdvd)
  · have : CharZero k := CharP.charP_to_charZero k
    refine ⟨pow_injective_of_charZero θ hinj hB1 hn, fun g => ?_⟩
    obtain ⟨h, hh⟩ := exists_pow_eq_of_charZero θ c hinj hθc hgen hB1 hn g
    exact ⟨h, hh⟩

/-- **(N2)**, nilpotency: the `k`-points of a unipotent reduced affine algebraic group form a
nilpotent group. -/
theorem isNilpotent_kPoints [Algebra.FiniteType k A] [_root_.IsReduced A]
    (hU : IsUnipotent k (Spec[k] A)) :
    Group.IsNilpotent (WithConv (A →ₐ[k] k)) := by
  exact (isNilpotent_and_pow_bijective_kPoints hU (n := 1) (by simp)).1

/-- **(N2)**, power maps: `x ↦ x ^ n` is bijective on the `k`-points of a unipotent reduced affine
algebraic group when `(n : k) ≠ 0`. -/
theorem pow_bijective_kPoints [Algebra.FiniteType k A] [_root_.IsReduced A]
    (hU : IsUnipotent k (Spec[k] A)) {n : ℕ} (hn : (n : k) ≠ 0) :
    Function.Bijective fun x : WithConv (A →ₐ[k] k) => x ^ n :=
  (isNilpotent_and_pow_bijective_kPoints hU hn).2

/-- **(N2)** for a closed subgroup scheme `Spec (A ⧸ I)` given by a Hopf ideal `I`. -/
theorem isNilpotent_and_pow_bijective_kPoints_quotient [Algebra.FiniteType k A]
    (I : Ideal A) [I.IsHopfIdeal k] [_root_.IsReduced (A ⧸ I)]
    (hU : IsUnipotent k (Spec[k] (A ⧸ I))) {n : ℕ} (hn : (n : k) ≠ 0) :
    Group.IsNilpotent (WithConv ((A ⧸ I) →ₐ[k] k)) ∧
      Function.Bijective fun x : WithConv ((A ⧸ I) →ₐ[k] k) => x ^ n := by
  have _ : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  exact isNilpotent_and_pow_bijective_kPoints hU hn

end Roots

end AlgebraicGeometry.GroupScheme.NilpotentH1
