import ReductiveReps.LowHeight.HeightProperties
import ReductiveReps.SmallModules.LargeWeights

/-! # Strings through an extremal weight of a small restricted representation

For the proof of BHMR Theorem 1.3 used in Journal Corollary 4.5.
If a coroot pairing of the highest weight reached p, the dimension
would be at least 2p. Thus every descending string through a Weyl
translate of the highest weight contains all its intermediate weights. -/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
  {p : ℕ} [Fact p.Prime] [CharP k p]
local notation "X" => CharLattice k I
local notation "Φ" => rootSet I hT.isTorus
local notation "D" => weylRootDatum I hr hT
local notation:max "H" μ:max => serreHeight I hr hT b μ
local notation:max "M" μ:max => maxHeight I hr hT μ

theorem extremal_string (hρ : IsRational ρ) {μ : X} (h : IsHighest b ρ μ)
    (hres : Restricted b p μ) (hd : Module.finrank k W ≤ p)
    (w : WeylGroup k I) (i : Φ) (hi : 0 < (D).coroot i.1 (w • μ))
    (n : ℕ) (hn : n ≤ (D).coroot i.1 (w • μ)) :
    wt I ρ (w • μ - n • i.val) ≠ ⊥ := by
  have := finite_weylGroup I hT.isTorus
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  let j : Φ := ⟨w⁻¹ • i.1,(D).smul_mem w⁻¹ i.2⟩
  have he : (D).coroot j.1 μ = (D).coroot i.1 (w • μ) := by
    change (D).coroot (w⁻¹ • i.1) μ = _
    rw [(D).coroot_smul_eq w⁻¹ i.2,inv_inv]
  rw [← he] at hi hn
  have hj : b.IsPos j := by
    by_contra hn'
    have hm := coroot_nonneg_of_dominant h.dominant ((isPos_or_neg j).resolve_left hn')
    change 0 ≤ (D).coroot (-j.1) μ at hm
    rw [coroot_neg_apply j.2] at hm
    omega
  have hf : (D).coroot j.1 μ < p := by
    by_contra! hl
    have he' := h.two_mul_le_finrank_of_ge p hρ hres j.2 hl
    have := (Fact.out : p.Prime).pos
    omega
  have hw := h.wt_sub_smul_ne_bot p hρ hj (Int.toNat_of_nonneg hi.le).symm
    (by omega) (i := n) (by omega)
  have hs := wt_smul_ne_bot w hw
  simpa [j,smul_sub,smul_comm w n] using hs

theorem positive_simple {μ : X} (h : -M μ < H μ) :
    ∃ i ∈ b.support, 0 < (D).coroot i.val μ := by
  by_contra! hn
  have hd : Dominant b (-μ) := fun i hi => by rw [map_neg]; exact neg_nonneg.mpr (hn i hi)
  have he := height_eq hd
  rw [maxHeight_neg,show H (-μ) = -(H μ) by simp [serreHeight,Finset.sum_neg_distrib]] at he
  omega

end AlgebraicGeometry.GroupScheme.LowHeight
