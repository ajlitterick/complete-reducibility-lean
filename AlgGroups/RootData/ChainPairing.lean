/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.LinearAlgebra.RootSystem.Chain
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-!
# Pairing in the `A₂` configuration

In a reduced root pairing over `ℤ`, if `α, ρ, α + ρ` are roots, `ρ - α` and `ρ + 2α` are not roots,
then `⟨ρ, α^∨⟩ = -1`.  (The `α`-string through `ρ` is `ρ, ρ + α`.)
-/

open Set RootPairing

namespace RootPairing

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]

/-- In the `α`-string through `ρ` of length two (`ρ`, `ρ + α`), `⟨ρ, α^∨⟩ = -1`. -/
theorem pairing_eq_neg_one_of_string (P : RootPairing ι ℤ X Y) [P.IsReduced] {i j : ι}
    (hadd : P.root i + P.root j ∈ range P.root)
    (hsub : P.root j - P.root i ∉ range P.root)
    (hadd2 : P.root j + (2 : ℕ) • P.root i ∉ range P.root) :
    P.pairing j i = -1 := by
  have hli : LinearIndependent ℤ ![P.root i, P.root j] :=
    P.linearIndependent_of_add_mem_range_root' hadd
  have hbot : P.chainBotCoeff i j = 0 :=
    (P.chainBotCoeff_eq_zero_iff).2 (Or.inr hsub)
  have h1 : 1 ≤ P.chainTopCoeff i j := by
    rw [← P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli (n := 1)]
    simpa [add_comm] using hadd
  have h2 : P.chainTopCoeff i j < 2 := by
    by_contra h
    exact hadd2 ((P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli (n := 2)).2 (not_lt.1 h))
  have := P.chainBotCoeff_sub_chainTopCoeff hli
  have h3 : P.pairingIn ℤ j i = -1 := by
    rw [← this]; omega
  have h4 := P.algebraMap_pairingIn ℤ j i
  rw [h3] at h4
  simpa using h4.symm

end RootPairing
