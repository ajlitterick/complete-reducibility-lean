/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.ComoduleTensor
import ReductiveReps.SL2.FrobeniusModule

/-!
# Semisimple tensor products for `SL₂` and its Frobenius kernels

Let `k` be a field of characteristic `p > 2`, let `K` be `SL₂` or one of its Frobenius kernels, and let `E`, `C` be `K`-modules with `C ≠ 0`.
**If `E ⊗ C` is semisimple then `E` is semisimple.**

* `SL2.isCompletelyReducible_of_tprod_frob`: for a Frobenius kernel, and modules of any dimension;
* `SL2.isCompletelyReducible_of_tprod`: for `SL₂`, and finite-dimensional modules.

There is no condition on the dimension of `C`, in contrast to Serre's theorem (`ReductiveReps.TensorFactor`). For `p = 2` the statement is false.
The second result follows from the first, since the submodules for `SL₂` are the submodules for the Frobenius kernel of height `s` if `s` is large
(`SL2.exists_frob_subcomodule`).
-/

open TensorProduct SL2Family

universe u v

namespace AlgebraicGeometry

namespace GroupScheme

namespace SL2

open Comodule SL2Frob

section frob
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {s : ℕ}

omit [CharP k p] in
theorem c0_mul {n : ℕ} (hn : n < p ^ s) (x y : T0 k p s) :
    c0 k p s n (x * y) = ∑ z ∈ Finset.antidiagonal n, c0 k p s z.1 x * c0 k p s z.2 y := by
  have h : c0 k p s n (x * y) = ∑ z ∈ Finset.range (p ^ s) ×ˢ Finset.range (p ^ s),
      if n = z.1 + z.2 then c0 k p s z.1 x * c0 k p s z.2 y else 0 := by
    conv_lhs => rw [eq_sum_cf (monic0 k p s) (ne0 k p s) x, eq_sum_cf (monic0 k p s) (ne0 k p s) y, deg0, Finset.sum_mul_sum, map_sum]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, map_smul, ← pow_add, c0_pow hn, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rfl
  rw [h]
  symm
  refine (Finset.sum_congr rfl fun z hz => ?_).trans (Finset.sum_subset (fun z hz => ?_) fun z _ hz => ?_)
  · rw [Finset.mem_antidiagonal] at hz; rw [ite_eq_left hz.symm]
  · rw [Finset.mem_antidiagonal] at hz
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
  · rw [Finset.mem_antidiagonal] at hz; exact ite_eq_right fun h => hz h.symm

omit [CharP k p] in
theorem xf_mul {n : ℕ} (hn : n < p ^ s) (x y : FrobHopf k p s) :
    xf k p s n (x * y) = ∑ z ∈ Finset.antidiagonal n, xf k p s z.1 x * xf k p s z.2 y := by
  change c0 k p s n ((xp k _ (root0 k p s)).ofConv (x * y)) = _
  rw [map_mul, c0_mul hn]; rfl

omit [CharP k p] in
theorem yf_mul {n : ℕ} (hn : n < p ^ s) (x y : FrobHopf k p s) :
    yf k p s n (x * y) = ∑ z ∈ Finset.antidiagonal n, yf k p s z.1 x * yf k p s z.2 y := by
  change c0 k p s n ((yp k _ (root0 k p s)).ofConv (x * y)) = _
  rw [map_mul, c0_mul hn]; rfl

variable {V W : Type v} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem fam_tprod (ρ : Comodule k (FrobHopf k p s) V) (σ : Comodule k (FrobHopf k p s) W) {n : ℕ} (hn : n < p ^ s) (v : V) (w : W) :
    (tens (fam ρ) (fam σ)).X n (v ⊗ₜ w) = (fam (ρ.tprod σ)).X n (v ⊗ₜ w) ∧
      (tens (fam ρ) (fam σ)).Y n (v ⊗ₜ w) = (fam (ρ.tprod σ)).Y n (v ⊗ₜ w) := by
  have h1 := ac_tprod ρ σ (Finset.antidiagonal n) (xf k p s n) (fun z => xf k p s z.1) (fun z => xf k p s z.2) (xf_mul hn) v w
  have h2 := ac_tprod ρ σ (Finset.antidiagonal n) (yf k p s n) (fun z => yf k p s z.1) (fun z => yf k p s z.2) (yf_mul hn) v w
  rw [tens_X, tens_Y]
  exact ⟨h1.symm, h2.symm⟩

/-- **Theorem for a Frobenius kernel of `SL₂`.** If `p` is odd, `E ⊗ C` is semisimple and `C ≠ 0`, then `E` is semisimple. -/
theorem isCompletelyReducible_of_tprod_frob (hp2 : p ≠ 2) [Nontrivial W] (ρ : Comodule k (FrobHopf k p s) V) (σ : Comodule k (FrobHopf k p s) W)
    (h : (ρ.tprod σ).IsCompletelyReducible) : ρ.IsCompletelyReducible := by
  rw [isCompletelyReducible_iff] at h ⊢
  exact ss_of_ss_tens Fact.out hp2 s V W (fam ρ) (fam σ) (good ρ) (good σ)
    (h.pull LinearMap.id (hom_of_tmul fun n hn v w => fam_tprod ρ σ hn v w) fun _ _ h => h)

end frob

section SL
variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The restriction of functions from `SL₂` to the Frobenius kernel of height `s`. -/
noncomputable def toFrob (s : ℕ) : SLHopf k (Fin 2) →ₐc[k] FrobHopf k p s := Bialgebra.Quotient.mkBialgHom (R := k) (frobIdeal k (p ^ s))

omit [CharP k p] in
variable (k) in
theorem frobIdeal_antitone : Antitone fun s => frobIdeal k (p ^ s) := by
  refine antitone_nat_of_succ_le fun s => ?_
  rw [frobIdeal, Ideal.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have hd : (if i = j then 1 else 0 : SLHopf k (Fin 2)) ^ p = if i = j then 1 else 0 := by
    split_ifs
    · exact one_pow _
    · exact zero_pow (Fact.out : p.Prime).ne_zero
  dsimp only
  rw [SetLike.mem_coe, ← hd, pow_succ, pow_mul]
  exact Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ p) (coord_pow_sub_mem k (p ^ s) i j)

variable {V W : Type v} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- If `s` is large then a subspace of `V` which is a submodule for the Frobenius kernel of height `s` is a submodule for `SL₂`. -/
theorem exists_frob_subcomodule [Module.Finite k V] (ρ : Comodule k (SLHopf k (Fin 2)) V) : ∃ s₀, ∀ s, s₀ ≤ s → ∀ U : Submodule k V,
    (∀ u ∈ U, (ρ.push (toFrob (k := k) p s)).coact u ∈ LinearMap.range (U.subtype.rTensor (FrobHopf k p s))) →
    ∀ u ∈ U, ρ.coact u ∈ LinearMap.range (U.subtype.rTensor (SLHopf k (Fin 2))) := by
  obtain ⟨M, hM, hc⟩ := ρ.exists_coeff_space
  let N : ℕ →o (Submodule k M)ᵒᵈ := ⟨fun s => OrderDual.toDual (((frobIdeal k (p ^ s)).restrictScalars k).comap M.subtype),
    fun a b hab x hx => frobIdeal_antitone k p hab hx⟩
  obtain ⟨s₀, hs⟩ := IsArtinian.monotone_stabilizes N
  refine ⟨s₀, fun s hs' U hU u hu => coact_mem_of_coeffL ρ fun φ hφ => ?_⟩
  have h1 := coeffL_eq_zero _ (hU u hu) hφ
  rw [coeffL_push] at h1
  have h2 : (⟨ρ.coeffL φ u, hc φ u⟩ : M) ∈ OrderDual.ofDual (N s) :=
    (Ideal.Quotient.eq_zero_iff_mem (I := frobIdeal k (p ^ s))).1 h1
  have h3 : ρ.coeffL φ u ∈ ⨅ t, frobIdeal k (p ^ t) := by
    rw [Ideal.mem_iInf]
    intro t
    rcases le_total s₀ t with ht | ht
    · rw [← hs s hs', hs t ht] at h2; exact h2
    · exact frobIdeal_antitone k p (ht.trans hs') h2
  rwa [iInf_frobIdeal] at h3

/-- If `s` is large then complete reducibility for `SL₂` and for the Frobenius kernel of height `s` are the same. -/
theorem exists_isCompletelyReducible_push_iff [Module.Finite k V] (ρ : Comodule k (SLHopf k (Fin 2)) V) :
    ∃ s₀, ∀ s, s₀ ≤ s → ((ρ.push (toFrob (k := k) p s)).IsCompletelyReducible ↔ ρ.IsCompletelyReducible) := by
  obtain ⟨s₀, h₀⟩ := exists_frob_subcomodule p ρ
  refine ⟨s₀, fun s hs => ⟨fun h U => ?_, fun h U => ?_⟩⟩
  · obtain ⟨W, hW⟩ := h ⟨U.toSubmodule, fun u hu => push_coact_mem _ _ (U.coact_mem u hu)⟩
    exact ⟨⟨W.toSubmodule, h₀ s hs _ W.coact_mem⟩, hW⟩
  · obtain ⟨W, hW⟩ := h ⟨U.toSubmodule, h₀ s hs _ U.coact_mem⟩
    exact ⟨⟨W.toSubmodule, fun u hu => push_coact_mem _ _ (W.coact_mem u hu)⟩, hW⟩

/-- **Theorem for `SL₂`.** If `p` is odd, `E ⊗ C` is semisimple and `C ≠ 0`, then `E` is semisimple. -/
theorem isCompletelyReducible_of_tprod (hp2 : p ≠ 2) [Module.Finite k V] [Module.Finite k W] [Nontrivial W]
    (ρ : Comodule k (SLHopf k (Fin 2)) V) (σ : Comodule k (SLHopf k (Fin 2)) W) (h : (ρ.tprod σ).IsCompletelyReducible) :
    ρ.IsCompletelyReducible := by
  obtain ⟨a, ha⟩ := exists_isCompletelyReducible_push_iff p ρ
  obtain ⟨b, hb⟩ := exists_isCompletelyReducible_push_iff p (ρ.tprod σ)
  rw [← ha _ (le_max_left a b)]
  rw [← hb _ (le_max_right a b), push_tprod] at h
  exact isCompletelyReducible_of_tprod_frob hp2 _ _ h

end SL

end SL2

end GroupScheme

end AlgebraicGeometry
