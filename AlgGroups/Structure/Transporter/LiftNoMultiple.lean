/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Transporter.LiftTorus

/-!
# Lifting fixed vectors of a weight without large multiples

`mem_lieCentraliserRed_of_no_multiple`: if no multiple `n • χ` (`n ≥ p`) of the weight `χ ≠ 0` is a weight of
the torus `S` on `Lie G`, then `Lie(G)^J ∩ Lie(G)_χ(S) ≤ Lie(C_G(J)_red)` for `J ≤ C_G(S)`. This is the lifting
lemma `mem_lieCentraliserRed_of_subtorus_weight_gap` in `L_G(γ₁)`, where the cocharacter `γ₁` of `S` vanishes on
exactly those weights of `S` on `Lie G` that are rationally proportional to `χ`. `G` need not be connected.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme

open PointDerivation
open scoped MonObj

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

omit [Algebra.FiniteType k A] in
/-- A nonzero character of a torus `S` is positive on some cocharacter of `S`. -/
private lemma exists_cochar_pos_of_ne_zero {I_S : Ideal A} [I_S.IsHopfIdeal k]
    (hS : IsTorus k (Spec[k] (A ⧸ I_S))) {χ : CharLattice k I_S} (hχ : χ ≠ 0) :
    ∃ (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I_S c),
      0 < cocharLatticeOf I_S c hc χ := by
  obtain ⟨y, hy⟩ := exists_cocharLattice_forall_ne_zero I_S hS {χ} (by simpa using hχ)
  have hy0 : y χ ≠ 0 := hy χ (Finset.mem_singleton_self χ)
  rcases lt_or_gt_of_ne hy0 with h | h
  · obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I_S hS (-y)
    exact ⟨c, hc, by rw [hcy, AddMonoidHom.neg_apply]; omega⟩
  · obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I_S hS y
    exact ⟨c, hc, by rw [hcy]; exact h⟩

/-- **Lifting lemma for a weight without large multiples.** Let `G = Spec A` be reductive, possibly
disconnected, over a field of characteristic `p > 0`, `S` a torus of `G`, `J ≤ C_G(S)` and `χ ≠ 0` a character
of `S`. If no `n • χ` with `n ≥ p` is a weight of `S` on `Lie G`, then every `J`-fixed vector of weight `χ` lies
in `Lie(C_G(J)_red)`. -/
theorem mem_lieCentraliserRed_of_no_multiple [_root_.IsReduced A] (p : ℕ) [CharP k p] (hp : 0 < p)
    (hred : IsReductive k (Spec[k] A))
    {I_S : Ideal A} [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]
    (hS : IsTorus k (Spec[k] (A ⧸ I_S)))
    (J : Subgroup (WithConv (A →ₐ[k] k))) (hJ : ∀ x ∈ J, KillsIdeal k A (centraliserIdeal k A I_S) x)
    {χ : CharLattice k I_S} (hχ : χ ≠ 0) (hgap : ∀ n : ℕ, p ≤ n → pdWeightSpace I_S hS (n • χ) = ⊥)
    {v : PointDerivation k A} (hv : v ∈ lieFixed J ⊓ pdWeightSpace I_S hS χ) :
    v ∈ lieCentraliserRed J := by
  have : Module.Free ℤ (CharLattice k I_S) := free_charLattice I_S hS
  have hSJ : ∀ s, KillsIdeal k A I_S s → ∀ x ∈ J, Commute x s := fun s hs x hx =>
    mul_inv_eq_iff_eq_mul.mp ((killsIdeal_centraliserIdeal_kPoints_iff k A I_S x).mp (hJ x hx) s hs)
  obtain ⟨c, hc, hcχ⟩ := exists_cochar_pos_of_ne_zero hS hχ
  obtain ⟨γ₁, hγ₁, hγχ, hγ, -⟩ := exists_cochar_forall_rootSet_eq_zero_iff I_S hS χ
  refine mem_lieCentraliserRed_of_subtorus_weight_gap p hp hred hS le_rfl hS γ₁ c hγ₁ hc J
    (le_leviSubgroup_of_cocharFactorsThrough hSJ hc) (le_leviSubgroup_of_cocharFactorsThrough hSJ hγ₁)
    (cocharLatticeOf I_S c hc χ).toNat (by omega) hγχ (by omega) ?_ hv
  intro ψ h1 j hj hcψ
  by_contra hne
  rw [Nat.cast_mul, Int.toNat_of_nonneg hcχ.le] at hcψ
  have hj0 : (0 : ℤ) < j := by omega
  have hψ0 : ψ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hcψ
    exact (mul_pos hj0 hcχ).ne hcψ
  obtain ⟨m, n, hm, hmn⟩ := (hγ ψ ⟨hψ0, hne⟩).mp h1
  have e := congrArg (cocharLatticeOf I_S c hc) hmn
  rw [map_zsmul, map_zsmul, hcψ, smul_eq_mul, smul_eq_mul, ← mul_assoc] at e
  have hn : n = m * j := (mul_right_cancel₀ hcχ.ne' e).symm
  rw [hn, mul_smul, natCast_zsmul] at hmn
  have hψ : ψ = j • χ := smul_right_injective _ hm hmn
  exact hne (by rw [hψ]; exact hgap j hj)

end GroupScheme
end AlgebraicGeometry
