/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Eleven.Check

/-!
# The finite computation for `E₈` in characteristic `11`: two simple roots
-/

set_option Elab.async false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

theorem check2_0 : ((tab2.drop 0).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by decide +kernel

theorem check2_1 : ((tab2.drop 2).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by decide +kernel

theorem check2_2 : ((tab2.drop 4).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by decide +kernel

theorem check2_3 : ((tab2.drop 6).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by decide +kernel

theorem check2_4 : ((tab2.drop 8).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by decide +kernel

-- For the larger checks, separate the entries and the three choices of first coefficient.
theorem check2_5 : ((tab2.drop 10).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by
  rw [show ((tab2.drop 10).take 2) = [tab2[10]'(by decide), tab2[11]'(by decide)] from rfl,
    List.all_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  constructor
  · rw [full, show nk (tab2[10]'(by decide)).S = 6 from rfl, run, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [full, show nk (tab2[11]'(by decide)).S = 6 from rfl, run, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem check2_6 : ((tab2.drop 12).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by
  rw [show ((tab2.drop 12).take 2) = [tab2[12]'(by decide), tab2[13]'(by decide)] from rfl,
    List.all_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  constructor
  · rw [full, show nk (tab2[12]'(by decide)).S = 6 from rfl, run, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    rw [run, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [full, show nk (tab2[13]'(by decide)).S = 6 from rfl, run, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem check2_7 : ((tab2.drop 14).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by decide +kernel

theorem check2_8 : ((tab2.drop 16).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by decide +kernel

theorem check2_9 : ((tab2.drop 18).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by decide +kernel

theorem check2_10 : ((tab2.drop 20).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by decide +kernel

theorem check2_11 : ((tab2.drop 22).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by decide +kernel

theorem check2_12 : ((tab2.drop 24).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by decide +kernel

theorem check2_13 : ((tab2.drop 26).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by decide +kernel

theorem check2_14 : ((tab2.drop 28).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by decide +kernel

theorem check2_15 : ((tab2.drop 30).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by
  rw [show ((tab2.drop 30).take 2) = [tab2[30]'(by decide), tab2[31]'(by decide)] from rfl,
    List.all_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  constructor
  · rw [full, show nk (tab2[30]'(by decide)).S = 6 from rfl, run, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [full, show nk (tab2[31]'(by decide)).S = 6 from rfl, run, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem check2_16a : ((tab2.drop 32).take 1).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by
  rw [show ((tab2.drop 32).take 1) = [tab2[32]'(by decide)] from rfl,
    List.all_cons, List.all_nil, Bool.and_true]
  rw [full, show nk (tab2[32]'(by decide)).S = 6 from rfl, run, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [run, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem check2_16b : ((tab2.drop 33).take 1).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by
  rw [show ((tab2.drop 33).take 1) = [tab2[33]'(by decide)] from rfl,
    List.all_cons, List.all_nil, Bool.and_true]
  rw [full, show nk (tab2[33]'(by decide)).S = 6 from rfl, run, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem check2_16 : ((tab2.drop 32).take 2).all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := all_split 1 check2_16a check2_16b

/-- The second list is complete. -/
theorem check2 : tab2.all (fun E => full E.S [E.k₀, E.k₁] (leaf2 E)) = true := by
  refine all_split (l := tab2.drop 0) 2 check2_0 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 2) 2 check2_1 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 4) 2 check2_2 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 6) 2 check2_3 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 8) 2 check2_4 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 10) 2 check2_5 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 12) 2 check2_6 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 14) 2 check2_7 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 16) 2 check2_8 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 18) 2 check2_9 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 20) 2 check2_10 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 22) 2 check2_11 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 24) 2 check2_12 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 26) 2 check2_13 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 28) 2 check2_14 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 30) 2 check2_15 ?_
  rw [List.drop_drop]
  exact all_split (l := tab2.drop 32) 2 check2_16 (by decide +kernel)

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
