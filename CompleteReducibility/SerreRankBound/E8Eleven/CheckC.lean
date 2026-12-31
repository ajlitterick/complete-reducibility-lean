/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.E8Eleven.Check

/-!
# The finite computation for `E₈` in characteristic `11`: the certificates
-/

set_option Elab.async false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

theorem cert_check2_0 : ((tab2.drop 0).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

theorem cert_check2_1 : ((tab2.drop 2).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

theorem cert_check2_2 : ((tab2.drop 4).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

theorem cert_check2_3 : ((tab2.drop 6).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

theorem cert_check2_4 : ((tab2.drop 8).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

theorem cert_check2_5a : ((tab2.drop 10).take 2).all (fun E => E.L₁.all (okC E.c₁) && (E.L₀.take 55).all (okC E.c₀)) = true := by decide +kernel

theorem cert_check2_5b : ((tab2.drop 10).take 2).all (fun E => ((E.L₀.drop 55).take 55).all (okC E.c₀)) = true := by decide +kernel

theorem cert_check2_5c : ((tab2.drop 10).take 2).all (fun E => (E.L₀.drop 110).all (okC E.c₀)) = true := by decide +kernel

theorem cert_check2_5 : ((tab2.drop 10).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := List.all_eq_true.2 fun E hE => by
  have h := Bool.and_eq_true_iff.1 (List.all_eq_true.1 cert_check2_5a E hE)
  have h' := all_split 55 h.2 (all_split 55 (List.all_eq_true.1 cert_check2_5b E hE) (by rw [List.drop_drop]; exact List.all_eq_true.1 cert_check2_5c E hE))
  exact Bool.and_eq_true_iff.2 ⟨h', h.1⟩

theorem cert_check2_6 : ((tab2.drop 12).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

theorem cert_check2_7 : ((tab2.drop 14).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

theorem cert_check2_8 : ((tab2.drop 16).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

theorem cert_check2_9 : ((tab2.drop 18).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

theorem cert_check2_10 : ((tab2.drop 20).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

theorem cert_check2_11 : ((tab2.drop 22).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

theorem cert_check2_12 : ((tab2.drop 24).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

theorem cert_check2_13 : ((tab2.drop 26).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

theorem cert_check2_14 : ((tab2.drop 28).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

theorem cert_check2_15 : ((tab2.drop 30).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by decide +kernel

-- The first entry of the last pair has 235 certificates. Check at most 40 at once.
theorem cert_check2_16a : ((tab2.drop 32).take 2).all (fun E => E.L₀.all (okC E.c₀) && (E.L₁.take 80).all (okC E.c₁)) = true := by
  rw [show ((tab2.drop 32).take 2) = [tab2[32]'(by decide), tab2[33]'(by decide)] from rfl,
    List.all_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, by decide +kernel⟩
  rw [Bool.and_eq_true]
  exact ⟨by decide +kernel, all_split 40 (by decide +kernel) (by decide +kernel)⟩

theorem cert_check2_16b : ((tab2.drop 32).take 2).all (fun E => ((E.L₁.drop 80).take 80).all (okC E.c₁)) = true := by
  rw [show ((tab2.drop 32).take 2) = [tab2[32]'(by decide), tab2[33]'(by decide)] from rfl,
    List.all_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, by decide +kernel⟩
  exact all_split 40 (by decide +kernel) (by decide +kernel)

theorem cert_check2_16c : ((tab2.drop 32).take 2).all (fun E => (E.L₁.drop 160).all (okC E.c₁)) = true := by
  rw [show ((tab2.drop 32).take 2) = [tab2[32]'(by decide), tab2[33]'(by decide)] from rfl,
    List.all_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, by decide +kernel⟩
  exact all_split 40 (by decide +kernel) (by decide +kernel)

theorem cert_check2_16 : ((tab2.drop 32).take 2).all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := List.all_eq_true.2 fun E hE => by
  have h := Bool.and_eq_true_iff.1 (List.all_eq_true.1 cert_check2_16a E hE)
  have h' := all_split 80 h.2 (all_split 80 (List.all_eq_true.1 cert_check2_16b E hE) (by rw [List.drop_drop]; exact List.all_eq_true.1 cert_check2_16c E hE))
  exact Bool.and_eq_true_iff.2 ⟨h.1, h'⟩

/-- The certificates of the second list are correct. -/
theorem cert_check2 : tab2.all (fun E => E.L₀.all (okC E.c₀) && E.L₁.all (okC E.c₁)) = true := by
  refine all_split (l := tab2.drop 0) 2 cert_check2_0 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 2) 2 cert_check2_1 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 4) 2 cert_check2_2 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 6) 2 cert_check2_3 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 8) 2 cert_check2_4 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 10) 2 cert_check2_5 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 12) 2 cert_check2_6 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 14) 2 cert_check2_7 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 16) 2 cert_check2_8 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 18) 2 cert_check2_9 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 20) 2 cert_check2_10 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 22) 2 cert_check2_11 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 24) 2 cert_check2_12 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 26) 2 cert_check2_13 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 28) 2 cert_check2_14 ?_
  rw [List.drop_drop]
  refine all_split (l := tab2.drop 30) 2 cert_check2_15 ?_
  rw [List.drop_drop]
  exact all_split (l := tab2.drop 32) 2 cert_check2_16 (by decide +kernel)

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
