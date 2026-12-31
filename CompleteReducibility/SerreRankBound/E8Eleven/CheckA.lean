/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Eleven.Check

/-!
# The finite computation for `E₈` in characteristic `11`: one simple root
-/

set_option Elab.async false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

/-- The test in `full'`. -/
def tst (S : List Bool) (k : List ℕ) (f : List ℕ → List ℕ → Bool) (ts : List ℕ) (m : ℕ) : Bool :=
  Nat.beq (prog m) 0 || (!Nat.beq (dotN (cols (rowsOf S k)) ts % (rowsOf S k).length) 0 || f ts ((rowsOf S k).map fun l => dotN l ts))

theorem full'_split {S : List Bool} {k : List ℕ} {f : List ℕ → List ℕ → Bool} {n : ℕ} (h : nk S = n + 1) (h0 : run n (stp 0 (st0 (rowsOf S k))) (fun ts m => tst S k f (0 :: ts) m) = true)
    (h1 : run n (stp 1 (st0 (rowsOf S k))) (fun ts m => tst S k f (1 :: ts) m) = true) (h2 : run n (stp 2 (st0 (rowsOf S k))) (fun ts m => tst S k f (2 :: ts) m) = true) : full' S k f = true := by
  rw [full', h, run, Bool.and_eq_true, Bool.and_eq_true]; exact ⟨h0, h1, h2⟩

/-- The first entry. -/
def E₀ : Ent1 := tab1[0]'(by decide)

/-- The second entry. -/
def E₁ : Ent1 := tab1[1]'(by decide)

-- Give the kernel one branch of the second coefficient at a time.
theorem check1_00 : run 6 (stp 0 (st0 (rowsOf E₀.S [E₀.k]))) (fun ts m => tst E₀.S [E₀.k] (leaf1 E₀) (0 :: ts) m) = true := by
  rw [run, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem check1_01 : run 6 (stp 1 (st0 (rowsOf E₀.S [E₀.k]))) (fun ts m => tst E₀.S [E₀.k] (leaf1 E₀) (1 :: ts) m) = true := by
  rw [run, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem check1_02 : run 6 (stp 2 (st0 (rowsOf E₀.S [E₀.k]))) (fun ts m => tst E₀.S [E₀.k] (leaf1 E₀) (2 :: ts) m) = true := by
  rw [run, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem check1_10 : run 6 (stp 0 (st0 (rowsOf E₁.S [E₁.k]))) (fun ts m => tst E₁.S [E₁.k] (leaf1 E₁) (0 :: ts) m) = true := by
  rw [run, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem check1_11 : run 6 (stp 1 (st0 (rowsOf E₁.S [E₁.k]))) (fun ts m => tst E₁.S [E₁.k] (leaf1 E₁) (1 :: ts) m) = true := by
  rw [run, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem check1_12 : run 6 (stp 2 (st0 (rowsOf E₁.S [E₁.k]))) (fun ts m => tst E₁.S [E₁.k] (leaf1 E₁) (2 :: ts) m) = true := by
  rw [run, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The first list is complete. -/
theorem check1 : tab1.all (fun E => full' E.S [E.k] (leaf1 E)) = true := by
  rw [show tab1 = [E₀, E₁] from rfl, List.all_cons, List.all_cons, List.all_nil, full'_split (n := 6) (by decide) check1_00 check1_01 check1_02, full'_split (n := 6) (by decide) check1_10 check1_11 check1_12]
  rfl

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
