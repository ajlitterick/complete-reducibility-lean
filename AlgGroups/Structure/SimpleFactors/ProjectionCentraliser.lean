/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.Projection
import AlgGroups.Structure.CentreQuotient.Basic

/-!
# Projections to a simple factor preserve centralising a torus

Let `G = Spec A` be connected reductive with maximal torus `T`, `C` a component of `Φ(G, T)`,
`H_C` the simple factor and `M_C` its complement (`Factors.lean`), so `G(k) = H_C(k) M_C(k)`,
`H_C`, `M_C` are normal and commute, and `H_C ∩ M_C` is finite.

If `K ≤ G(k)` centralises a torus `S ≤ G` then so do `p_C(φ⁻¹K) = H_C ∩ K M_C`
(`projectionImage`) and, for closed `K`, `π_C(K)` (`connectedProjection`).

Proof: for `h ∈ H_C ∩ K M_C`, the map `s ↦ [s, h]` sends `S(k)` into the finite central subgroup
`H_C ∩ M_C` and is multiplicative, and `S(k)` is divisible, so it is trivial.

## Main results

* `commute_of_mem_inf_sup_of_divisible`: the group-theoretic core.
* `commute_of_mem_projectionImage`, `projectionImage_le_killSubgroup_centraliserIdeal`,
  `killSubgroup_connectedProjection_le_killSubgroup_centraliserIdeal`.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace GroupScheme

section GroupLemma

variable {G : Type*} [Group G]

/-- Let `H, M ⊴ G` commute elementwise with `G = HM` and `H ∩ M` finite. Let `Q` be a set of
elements centralising `K ≤ G` in which every element has `n`-th roots for all `n > 0`. Then every
`h ∈ H ∩ KM` commutes with every element of `Q`. -/
theorem commute_of_mem_inf_sup_of_divisible {H M K : Subgroup G} [hHn : H.Normal] [hMn : M.Normal]
    (hHM : ∀ x ∈ H, ∀ y ∈ M, Commute x y) (hgen : ∀ g : G, ∃ a ∈ H, ∃ b ∈ M, a * b = g)
    (hF : ((H ⊓ M : Subgroup G) : Set G).Finite) {Q : G → Prop}
    (hQK : ∀ s, Q s → ∀ x ∈ K, Commute x s)
    (hdiv : ∀ s, Q s → ∀ n : ℕ, 0 < n → ∃ r, Q r ∧ r ^ n = s)
    {h : G} (hh : h ∈ H ⊓ (K ⊔ M)) {s : G} (hs : Q s) : Commute h s := by
  have hh2 : h ∈ ((K ⊔ M : Subgroup G) : Set G) := (Subgroup.mem_inf.mp hh).2
  rw [Subgroup.mul_normal] at hh2
  obtain ⟨κ, hκ, m, hm, hκm⟩ := Set.mem_mul.mp hh2
  let f : G → G := fun s => s * h * s⁻¹ * h⁻¹
  -- `f s ∈ H ∩ M` for `s` centralising `K`
  have hfF : ∀ s, Q s → f s ∈ H ⊓ M := by
    intro s hs
    have hhH : h ∈ H := (Subgroup.mem_inf.mp hh).1
    refine Subgroup.mem_inf.mpr ⟨mul_mem (hHn.conj_mem h hhH s) (inv_mem hhH), ?_⟩
    have hc : Commute κ s := hQK s hs κ hκ
    have e : f s = κ * ((s * m * s⁻¹) * m⁻¹) * κ⁻¹ := by
      simp only [f, ← hκm]
      calc s * (κ * m) * s⁻¹ * (κ * m)⁻¹ = (s * κ) * m * s⁻¹ * m⁻¹ * κ⁻¹ := by group
        _ = (κ * s) * m * s⁻¹ * m⁻¹ * κ⁻¹ := by rw [hc.eq]
        _ = _ := by group
    rw [e]
    exact hMn.conj_mem _ (mul_mem (hMn.conj_mem m hm s) (inv_mem hm)) κ
  -- elements of `H ∩ M` are central
  have hcent : ∀ z ∈ H ⊓ M, ∀ g : G, Commute z g := by
    intro z hz g
    obtain ⟨a, ha, b, hb, rfl⟩ := hgen g
    have hz' := Subgroup.mem_inf.mp hz
    exact ((hHM a ha z hz'.2).symm).mul_right (hHM z hz'.1 b hb)
  -- `f` is multiplicative on `Q`-powers
  have hpow : ∀ r, Q r → ∀ n : ℕ, f (r ^ n) = f r ^ n := by
    intro r hr n
    induction n with
    | zero => simp [f]
    | succ n ih =>
      have e : f (r ^ (n + 1)) = r * f (r ^ n) * r⁻¹ * (r * h * r⁻¹ * h⁻¹) := by
        simp only [f, pow_succ']; group
      have hz : f r ∈ H ⊓ M := hfF r hr
      rw [e, ih]
      have hc := hcent (f r ^ n) (pow_mem hz n) r
      rw [← hc.eq, mul_inv_cancel_right, pow_succ]
  have : Finite (H ⊓ M : Subgroup G) := hF.to_subtype
  set N := Nat.card (H ⊓ M : Subgroup G)
  obtain ⟨r, hr, rfl⟩ := hdiv s hs N Nat.card_pos
  have h1 : f (r ^ N) = 1 := by
    rw [hpow r hr N]
    have := pow_card_eq_one' (G := (H ⊓ M : Subgroup G)) (x := ⟨f r, hfF r hr⟩)
    exact congrArg Subtype.val this
  have h2 : r ^ N * h * (r ^ N)⁻¹ * h⁻¹ = 1 := h1
  refine (?_ : r ^ N * h = h * r ^ N).symm
  calc r ^ N * h = (r ^ N * h * (r ^ N)⁻¹ * h⁻¹) * h * r ^ N := by group
    _ = h * r ^ N := by rw [h2, one_mul]

end GroupLemma

section Projection

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- If `K ≤ G(k)` centralises the torus `S = Spec (A ⧸ I_S)`, so does `p_C(φ⁻¹K)`. -/
theorem commute_of_mem_projectionImage (C : GroupRootComponent I hred hT)
    {I_S : Ideal A} [I_S.IsHopfIdeal k] (hS : IsTorus k (Spec[k] (A ⧸ I_S)))
    {K : Subgroup (WithConv (A →ₐ[k] k))}
    (hK : ∀ s, KillsIdeal k A I_S s → ∀ x ∈ K, Commute x s)
    {h : WithConv (A →ₐ[k] k)} (hh : h ∈ projectionImage I hred hT C K)
    {s : WithConv (A →ₐ[k] k)} (hs : KillsIdeal k A I_S s) : Commute h s := by
  have := simpleFactorPoints_normal I hred hT C
  have := complementPoints_normal I hred hT C
  rw [projectionImage_eq] at hh
  exact commute_of_mem_inf_sup_of_divisible
    (fun x hx y hy => commute_of_mem_simpleFactorPoints_of_mem_complementPoints I hred hT hx hy)
    (exists_simpleFactor_mul_complement I hred hT C)
    (finite_simpleFactor_inf_complement I hred hT C) hK
    (fun s hs n hn => CentreQuotient.exists_pow_eq_of_killsIdeal_torus I_S hS n hn s hs) hh hs

/-- If `K ≤ G(k)` centralises the torus `S`, then `p_C(φ⁻¹K) ≤ C_G(S)(k)`. -/
theorem projectionImage_le_killSubgroup_centraliserIdeal (C : GroupRootComponent I hred hT)
    {I_S : Ideal A} [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]
    (hS : IsTorus k (Spec[k] (A ⧸ I_S)))
    {K : Subgroup (WithConv (A →ₐ[k] k))}
    (hK : ∀ s, KillsIdeal k A I_S s → ∀ x ∈ K, Commute x s) :
    projectionImage I hred hT C K ≤ killSubgroup (k := k) (centraliserIdeal k A I_S) := by
  intro h hh
  rw [mem_killSubgroup_iff, killsIdeal_centraliserIdeal_kPoints_iff]
  intro s hs
  rw [(commute_of_mem_projectionImage I hred hT C hS hK hh hs).eq, mul_inv_cancel_right]

/-- If the closed subgroup `K ≤ G(k)` centralises the torus `S`, then `π_C(K)(k) ≤ C_G(S)(k)`. -/
theorem killSubgroup_connectedProjection_le_killSubgroup_centraliserIdeal
    (C : GroupRootComponent I hred hT)
    {I_S : Ideal A} [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]
    (hS : IsTorus k (Spec[k] (A ⧸ I_S)))
    {K : Subgroup (WithConv (A →ₐ[k] k))} (hKcl : IsZariskiClosedPoints K)
    (hK : ∀ s, KillsIdeal k A I_S s → ∀ x ∈ K, Commute x s) :
    killSubgroup (k := k) (connectedProjection I hred hT C K) ≤
      killSubgroup (k := k) (centraliserIdeal k A I_S) :=
  (killSubgroup_connectedProjection_le_projectionImage I hred hT C hKcl).trans
    (projectionImage_le_killSubgroup_centraliserIdeal I hred hT C hS hK)

end Projection

end GroupScheme
end AlgebraicGeometry
