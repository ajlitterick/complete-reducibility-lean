import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.SO

/-! # A symmetry outside the connected orthogonal group for Example 3.10(2)

On a split four-space the two minors used below cannot both be nonzero on the
image of the coordinate null plane. At the identity the first minor is nonzero.
The other minor therefore vanishes on SO, but is one on a single pair swap.
-/

open AlgebraicGeometry ClassicalForms

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Symmetry

open ClassicalGroups

local notation "I" => Fin 2 ⊕ Fin 2
local notation "a₀" => (Sum.inl 0 : I)
local notation "a₁" => (Sum.inl 1 : I)
local notation "b₀" => (Sum.inr 0 : I)

variable (k : Type u) [Field k]

abbrev Space := I → k

lemma nd : (qD (Fin 2) k).polarBilin.Nondegenerate := by
  have hl (x : Space k) (h : ∀ y, (qD (Fin 2) k).polarBilin x y = 0) : x = 0 := by
    funext i
    simpa [QuadraticMap.polarBilin_apply_apply, Orth.polar_qD_single] using
      h (Pi.single i.swap 1)
  refine ⟨hl, fun x h => hl x fun y => ?_⟩
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  exact h y

noncomputable def form : ClassicalForm k (Space k) :=
  ClassicalForm.quadratic (qD (Fin 2) k) (fun x _ => (nd k).1 x)

/-- Interchange the basis vectors of the first hyperbolic pair. -/
noncomputable def swapPair : Space k ≃ₗ[k] Space k :=
  LinearEquiv.funCongrLeft k k (Equiv.swap a₀ b₀)

private lemma swapPair_apply (x : Space k) (i : I) :
    swapPair k x i = x (Equiv.swap a₀ b₀ i) := rfl

lemma swapPair_isometry : swapPair k ∈ isometries (form k) := by
  have h (x : Space k) : qD (Fin 2) k (swapPair k x) = qD (Fin 2) k x := by
    simp [qD_apply, Fin.sum_univ_two, swapPair_apply, Equiv.swap_apply_def, mul_comm]
  refine ⟨?_, h⟩
  intro x y
  change (qD (Fin 2) k).polarBilin (swapPair k x) (swapPair k y) = _
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, h, h, h]
  rfl

private noncomputable def u : Space k := Pi.single a₀ 1
private noncomputable def v : Space k := Pi.single a₁ 1

private noncomputable def minor (g : Space k →ₗ[k] Space k) (i : I) : k :=
  g (v k) a₁ * g (u k) i - g (u k) a₁ * g (v k) i

/-- The null plane spanned by the first two columns has a vector whose
second coordinate is zero. Its first and third coordinates are the minors. -/
private lemma minor_product (g : Space k →ₗ[k] Space k) (hg : Preserves (form k) g) :
    minor k g a₀ * minor k g b₀ = 0 := by
  have h (x y : k) : qD (Fin 2) k (x • g (u k) - y • g (v k)) = 0 := by
    rw [← g.map_smul, ← g.map_smul, ← g.map_sub]
    change (form k).Q _ = 0
    rw [hg.2]
    change qD (Fin 2) k _ = 0
    simp [qD_apply, u, v, Pi.single_apply]
  have hz := h (g (v k) a₁) (g (u k) a₁)
  have he : g (v k) a₁ * g (u k) a₁ - g (u k) a₁ * g (v k) a₁ = 0 := by
    rw [mul_comm, sub_self]
  simpa [qD_apply, Fin.sum_univ_two, he, minor] using hz


variable [IsAlgClosed k] {d : ℕ} (e : Space k ≃ₗ[k] (Fin d → k))

local notation "R" => classicalRing (form k) e
local notation "σ" => natural (form k) e

private lemma regular_minor (i : I) : ∃ p : R,
    ∀ g : WithConv (R →ₐ[k] k), minor k (σ g) i = g.ofConv p := by
  obtain ⟨x,hx⟩ := natural_rational (form k) e (LinearMap.proj a₁) (v k)
  obtain ⟨y,hy⟩ := natural_rational (form k) e (LinearMap.proj i) (u k)
  obtain ⟨z,hz⟩ := natural_rational (form k) e (LinearMap.proj a₁) (u k)
  obtain ⟨t,ht⟩ := natural_rational (form k) e (LinearMap.proj i) (v k)
  refine ⟨x * y - z * t, fun g => ?_⟩
  rw [map_sub, map_mul, map_mul, ← hx, ← hy, ← hz, ← ht]
  rfl

/-- The identity component misses the single pair swap. We use the integral
coordinate ring of SO, with no determinant criterion in characteristic two. -/
lemma swapPair_not_classical : swapPair k ∉ classical (form k) e := by
  obtain ⟨p,hp⟩ := regular_minor k e a₀
  obtain ⟨q,hq⟩ := regular_minor k e b₀
  have hpq : p * q = 0 := by
    apply eq_zero_of_forall_ofConv (k := k)
    intro g
    rw [map_mul, ← hp, ← hq]
    exact minor_product k _ (natural_preserves (form k) e g)
  have hp' : p ≠ 0 := by
    intro h
    have hm := hp 1
    rw [h, map_zero, map_one] at hm
    simp [minor, u, v] at hm
  have hq' := (mul_eq_zero.mp hpq).resolve_left hp'
  intro h
  obtain ⟨g,hg⟩ := (natural_range (form k) e).ge h
  have he : σ g = (swapPair k).toLinearMap := congrArg LinearEquiv.toLinearMap hg
  have hm := hq g
  rw [he, hq', map_zero] at hm
  simp [minor, swapPair_apply, Equiv.swap_apply_def, u, v] at hm

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Symmetry
