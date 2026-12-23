/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Foundations.Lie.Bracket
import AlgGroups.Foundations.Lie.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The differential of the adjoint representation

For a commutative Hopf algebra `A` over a field `k` (an affine group scheme `G = Spec A`) and a
commutative `k`-algebra `R`, an `R`-point `g ∈ G(R) = WithConv (A →ₐ[k] R)` acts on tangent
vectors with values in `R` by conjugation in the convolution algebra `WithConv (A →ₗ[k] R)`:
`AdR g E = g ⋆ E ⋆ g⁻¹`. Concretely `AdR g E = g ∘ adCoeff E`, where
`adCoeff E = id ⋆ (η ∘ E) ⋆ S : A →ₗ[k] A` (`a ↦ Σ a₁ S(a₃) E(a₂)`) packages the matrix
coefficients of the adjoint representation.

For `R = k` this is `Ad` (`AdR_eq_Ad`). For the dual-numbers point `1 + εD` attached to a point
derivation `D` (`PointDerivation.toDualAlgHom`) we get `AdR (1 + εD) E = E + ε ⁅D, E⁆`
(`AdR_toDualAlgHom`): the differential of `Ad` is `ad`, with the bracket `⁅D, E⁆ = D ⋆ E - E ⋆ D`
of `Foundations/Lie/Bracket.lean`.

As an application: over an algebraically closed field, for `A` of finite type and reduced, an
`Ad(G(k))`-invariant bilinear form on `Lie G` is `ad`-invariant. The function
`g ↦ b (Ad g E) (Ad g F) - b E F` is given by an element of `A` (since `Lie G` is
finite-dimensional, `X = Σ X(aᵢ) Eᵢ` for a basis `Eᵢ` and suitable `aᵢ ∈ A`), which vanishes
at all `k`-points, hence is zero (Nullstellensatz); evaluating it at `1 + εD` gives the claim.

## Main definitions and results

* `adCoeff`, `AdR`: the adjoint action of `G(R)` on `R`-valued tangent vectors;
  `toConv_AdR`: `AdR g E = g ⋆ E ⋆ g⁻¹` in `WithConv (A →ₗ[k] R)`.
* `AdR_eq_Ad`: for `R = k`, `AdR g E = Ad g E`.
* `AdR_toDualAlgHom`: `AdR (1 + εD) E a = E a + ε ⁅D, E⁆ a` (`d(Ad) = ad`).
* `exists_sum_apply_smul`: for `A` of finite type, `X = Σᵢ X(aᵢ) • Eᵢ` for all `X ∈ Lie G`.
* `lie_invariant_of_Ad_invariant`: if `b` is an `Ad(G(k))`-invariant bilinear form on `Lie G`
  (`k = k̄`, `A` of finite type and reduced), then `b ⁅D, E⁆ F + b E ⁅D, F⁆ = 0`;
  `lie_left_eq_lie_right_of_Ad_invariant`: `b ⁅x, y⁆ z = b x ⁅y, z⁆`.
-/

universe u v

namespace AlgebraicGeometry

namespace GroupScheme

open WithConv TensorProduct Coalgebra HopfAlgebra

namespace PointDerivation

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

section AdR

/-- The matrix coefficients of the adjoint action on `E`: `adCoeff E = id ⋆ (η ∘ E) ⋆ S`,
i.e. `a ↦ Σ a₁ S(a₃) E(a₂)`. -/
noncomputable def adCoeff (E : PointDerivation k A) : A →ₗ[k] A :=
  (toConv (LinearMap.id : A →ₗ[k] A) * toConv (Algebra.linearMap k A ∘ₗ E.toLinearMap) *
    toConv (antipode k (A := A))).ofConv

variable {R : Type v} [CommRing R] [Algebra k R]

/-- The adjoint action of an `R`-point `g ∈ G(R)` on the tangent vector `E`, with values in `R`:
`AdR g E = g ∘ adCoeff E = g ⋆ E ⋆ g⁻¹` (`toConv_AdR`). -/
noncomputable def AdR (g : WithConv (A →ₐ[k] R)) (E : PointDerivation k A) : A →ₗ[k] R :=
  g.ofConv.toLinearMap ∘ₗ adCoeff E

lemma AdR_apply (g : WithConv (A →ₐ[k] R)) (E : PointDerivation k A) (a : A) :
    AdR g E a = g.ofConv (adCoeff E a) := rfl

/-- `AdR g E` is conjugation by `g` in the convolution algebra `WithConv (A →ₗ[k] R)`; the
inverse of `g` is `g ∘ S`. -/
lemma toConv_AdR (g : WithConv (A →ₐ[k] R)) (E : PointDerivation k A) :
    toConv (AdR g E) = toConv g.ofConv.toLinearMap *
      toConv (Algebra.linearMap k R ∘ₗ E.toLinearMap) *
      toConv (g.ofConv.toLinearMap ∘ₗ antipode k (A := A)) := by
  apply WithConv.ext
  have hmid : g.ofConv.toLinearMap ∘ₗ Algebra.linearMap k A ∘ₗ E.toLinearMap =
      Algebra.linearMap k R ∘ₗ E.toLinearMap := by
    ext a; simp
  rw [AdR, adCoeff, LinearMap.algHom_comp_convMul_distrib, ofConv_toConv,
    LinearMap.algHom_comp_convMul_distrib]
  simp only [LinearMap.comp_id, hmid]

/-- `g ⋆ (g ∘ S) = 1` in `WithConv (A →ₗ[k] R)`. -/
lemma toConv_mul_toConv_comp_antipode (g : WithConv (A →ₐ[k] R)) :
    toConv g.ofConv.toLinearMap * toConv (g.ofConv.toLinearMap ∘ₗ antipode k (A := A)) = 1 := by
  apply WithConv.ext
  have h := LinearMap.algHom_comp_convMul_distrib g.ofConv
    (toConv (LinearMap.id : A →ₗ[k] A)) (toConv (antipode k (A := A)))
  simp only [LinearMap.comp_id] at h
  rw [← h, LinearMap.id_mul_antipode, LinearMap.algHom_comp_convOne]

/-- For `R = k`, `AdR` is the adjoint representation `Ad`. -/
theorem AdR_eq_Ad (g : WithConv (A →ₐ[k] k)) (E : PointDerivation k A) :
    AdR g E = (Ad g E).toLinearMap := by
  have h := toConvDual_Ad g E
  have h' := toConv_AdR g E
  have hE : Algebra.linearMap k k ∘ₗ E.toLinearMap = E.toLinearMap := by
    ext a; simp
  rw [hE] at h'
  exact congrArg ofConv (h'.trans h.symm)

lemma AdR_eq_Ad_apply (g : WithConv (A →ₐ[k] k)) (E : PointDerivation k A) (a : A) :
    AdR g E a = Ad g E a := by
  rw [AdR_eq_Ad]; rfl

end AdR

section Diff

local notation "kε" => DualNumber k

private noncomputable abbrev incl : WithConv (A →ₗ[k] k) →ₐ[k] WithConv (A →ₗ[k] kε) :=
  AlgHom.convPostcomp (Algebra.ofId k kε)

private lemma incl_apply (X : WithConv (A →ₗ[k] k)) (a : A) :
    (incl X).ofConv a = TrivSqZeroExt.inl (X.ofConv a) := by
  simp [incl, TrivSqZeroExt.algebraMap_eq_inl]

private lemma eps_mul_eps : (TrivSqZeroExt.inr 1 : kε) * TrivSqZeroExt.inr 1 = 0 :=
  TrivSqZeroExt.inr_mul_inr _ _ _

private lemma toDualAlgHom_eq (D : PointDerivation k A) :
    toConv D.toDualAlgHom.toLinearMap =
      1 + (TrivSqZeroExt.inr 1 : kε) • incl (toConvDual D) := by
  apply WithConv.ext
  ext a
  simp only [WithConv.ofConv_add, WithConv.ofConv_smul, LinearMap.add_apply,
    LinearMap.smul_apply, AlgHom.toLinearMap_apply, incl_apply,
    LinearMap.convOne_def, LinearMap.comp_apply, Algebra.linearMap_apply,
    TrivSqZeroExt.algebraMap_eq_inl, toConvDual_ofConv_apply]
  all_goals simp [smul_eq_mul, TrivSqZeroExt.algebraMap_eq_inl]

/-- In a ring `M` that is an algebra over `S`, if `ε ∈ S` has `ε² = 0`, `u = 1 + εP` and
`u v = 1`, then `u Q v = Q + ε (P Q - Q P)`. -/
private lemma conj_one_add_smul {S M : Type*} [CommRing S] [Ring M] [Algebra S M] (ε : S)
    (hε : ε * ε = 0) (P Q u v : M) (hu : u = 1 + ε • P) (huv : u * v = 1) :
    u * Q * v = Q + ε • (P * Q - Q * P) := by
  have hxx : ∀ Y : M, ε • P * Y * (ε • P) = 0 := fun Y => by
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hε, zero_smul]
  have hv : v = 1 - ε • P := by
    have h1 : (1 - ε • P) * u = 1 := by
      have := hxx 1
      rw [mul_one] at this
      rw [hu, sub_mul, one_mul, mul_add, mul_one, this]; abel
    calc v = (1 - ε • P) * u * v := by rw [h1, one_mul]
      _ = 1 - ε • P := by rw [mul_assoc, huv, mul_one]
  rw [hv, hu]
  simp only [add_mul, mul_sub, one_mul, mul_one, hxx]
  rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  abel

/-- **`d(Ad) = ad`.** For the dual-numbers point `1 + εD ∈ G(k[ε])` attached to a point
derivation `D`, `AdR (1 + εD) E = E + ε ⁅D, E⁆`. -/
theorem AdR_toDualAlgHom (D E : PointDerivation k A) (a : A) :
    AdR (toConv D.toDualAlgHom) E a =
      TrivSqZeroExt.inl (E a) + TrivSqZeroExt.inr (⁅D, E⁆ a) := by
  set ε : kε := TrivSqZeroExt.inr 1
  have hE : toConv (Algebra.linearMap k kε ∘ₗ E.toLinearMap) = incl (toConvDual E) := rfl
  have key : toConv (AdR (toConv D.toDualAlgHom) E) =
      incl (toConvDual E) + ε • incl (toConvDual ⁅D, E⁆) := by
    rw [toConv_AdR, ofConv_toConv, hE, toConvDual_lie, map_sub, map_mul, map_mul]
    exact conj_one_add_smul ε eps_mul_eps _ _ _ _ (toDualAlgHom_eq D)
      (toConv_mul_toConv_comp_antipode (toConv D.toDualAlgHom))
  have := congrArg (fun f => f.ofConv a) key
  simp only [WithConv.ofConv_add, WithConv.ofConv_smul, LinearMap.add_apply,
    LinearMap.smul_apply, incl_apply, toConvDual_ofConv_apply] at this
  rw [this]
  congr 1
  ext <;> simp [ε]

end Diff

section Invariant

/-- For `A` of finite type, `Lie G` has a basis `Eᵢ` together with elements `aᵢ ∈ A` such that
`X = Σᵢ X(aᵢ) • Eᵢ` for every point derivation `X`. -/
theorem exists_sum_apply_smul [Algebra.FiniteType k A] :
    ∃ (n : ℕ) (E : Fin n → PointDerivation k A) (a : Fin n → A),
      ∀ X : PointDerivation k A, X = ∑ i, X (a i) • E i := by
  let L := PointDerivation k A
  let ev : A →ₗ[k] Module.Dual k L := LinearMap.mk₂ k (fun a (X : L) => X a)
    (fun a a' X => map_add X a a') (fun c a X => map_smul X c a)
    (fun a X Y => add_apply X Y a) (fun c a X => smul_apply c X a)
  have hsurj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]
    by_contra h
    obtain ⟨f, hf0, hf⟩ := (LinearMap.range ev).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 h)
    obtain ⟨X, rfl⟩ := (Module.evalEquiv k L).surjective f
    apply hf0
    have hX : X = 0 := ext fun a => by
      have := hf ⟨a, rfl⟩
      simpa [ev] using this
    simp [hX]
  let B := Module.finBasis k L
  choose a ha using fun i => hsurj (B.coord i)
  refine ⟨_, B, a, fun X => ?_⟩
  conv_lhs => rw [← B.sum_repr X]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have := LinearMap.congr_fun (ha i) X
  simpa [ev] using this.symm

variable [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- **Invariance transfer.** Let `k` be algebraically closed and `A` of finite type and reduced.
If the bilinear form `b` on `Lie G` is invariant under `Ad g` for all `g ∈ G(k)`, then it is
`ad`-invariant: `b ⁅D, E⁆ F + b E ⁅D, F⁆ = 0`. -/
theorem lie_invariant_of_Ad_invariant
    (b : PointDerivation k A →ₗ[k] PointDerivation k A →ₗ[k] k)
    (hb : ∀ (g : WithConv (A →ₐ[k] k)) (E F : PointDerivation k A),
      b (Ad g E) (Ad g F) = b E F)
    (D E F : PointDerivation k A) :
    b ⁅D, E⁆ F + b E ⁅D, F⁆ = 0 := by
  obtain ⟨n, B, a, hexp⟩ := exists_sum_apply_smul (k := k) (A := A)
  have hbil : ∀ X Y : PointDerivation k A,
      b X Y = ∑ i, ∑ j, b (B i) (B j) * (X (a i) * Y (a j)) := by
    intro X Y
    conv_lhs => rw [hexp X, hexp Y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  let f : A := ∑ i, ∑ j, b (B i) (B j) • (adCoeff E (a i) * adCoeff F (a j)) -
    algebraMap k A (b E F)
  have hf : f = 0 := by
    by_contra hne
    obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) hne
    apply hφ
    have h1 : ∀ x, φ (adCoeff E x) = Ad (toConv φ) E x := fun x =>
      AdR_eq_Ad_apply (toConv φ) E x
    have h2 : ∀ x, φ (adCoeff F x) = Ad (toConv φ) F x := fun x =>
      AdR_eq_Ad_apply (toConv φ) F x
    simp only [f, map_sub, map_sum, map_smul, map_mul, AlgHom.commutes, h1, h2, smul_eq_mul,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [← hbil, hb, sub_self]
  have h := congrArg (fun x => TrivSqZeroExt.snd (D.toDualAlgHom x)) hf
  have h1 : ∀ x, D.toDualAlgHom (adCoeff E x) =
      TrivSqZeroExt.inl (E x) + TrivSqZeroExt.inr (⁅D, E⁆ x) := fun x =>
    AdR_toDualAlgHom D E x
  have h2 : ∀ x, D.toDualAlgHom (adCoeff F x) =
      TrivSqZeroExt.inl (F x) + TrivSqZeroExt.inr (⁅D, F⁆ x) := fun x =>
    AdR_toDualAlgHom D F x
  simp only [f, map_sub, map_sum, map_smul, map_mul, AlgHom.commutes, h1, h2, map_zero,
    TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_zero,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    add_zero, zero_add, sub_zero] at h
  rw [hbil, hbil, ← Finset.sum_add_distrib, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The associativity form of `ad`-invariance: `b ⁅x, y⁆ z = b x ⁅y, z⁆` for an
`Ad(G(k))`-invariant bilinear form `b` on `Lie G`. -/
theorem lie_left_eq_lie_right_of_Ad_invariant
    (b : PointDerivation k A →ₗ[k] PointDerivation k A →ₗ[k] k)
    (hb : ∀ (g : WithConv (A →ₐ[k] k)) (E F : PointDerivation k A),
      b (Ad g E) (Ad g F) = b E F)
    (x y z : PointDerivation k A) :
    b ⁅x, y⁆ z = b x ⁅y, z⁆ := by
  have h := lie_invariant_of_Ad_invariant b hb y x z
  rw [← lie_skew, map_neg, LinearMap.neg_apply]
  linear_combination -h

end Invariant

end PointDerivation

end GroupScheme

end AlgebraicGeometry
