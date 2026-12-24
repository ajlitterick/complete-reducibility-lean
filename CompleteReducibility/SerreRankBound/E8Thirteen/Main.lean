/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Bracket.E8
import CompleteReducibility.SerreRankBound.E8Thirteen.Cases1
import CompleteReducibility.SerreRankBound.E8Thirteen.Cases2
import CompleteReducibility.SerreRankBound.E8Thirteen.Cases3
import CompleteReducibility.SerreRankBound.E8Thirteen.Cases4
import CompleteReducibility.SerreRankBound.E8Thirteen.Cases5
import CompleteReducibility.SerreRankBound.E8Thirteen.Cases6
import CompleteReducibility.SerreRankBound.E8Thirteen.Cases7
import CompleteReducibility.SerreRankBound.E8Thirteen.Cases8
import CompleteReducibility.SerreRankBound.E8Thirteen.Cases9
import CompleteReducibility.SerreRankBound.E8Thirteen.Tables

/-!
# Serre's theorem for subgroups of type `A₁`: type `E₈` in characteristic `13`

* `gcr_E8_thirteen`: the image of every homomorphism from `SL₂` to a simply connected group of type `E₈` in characteristic `13` is completely reducible.
* `serreA1_E8_thirteen`: the same as a `SerreBound.SerreA1`.

If the image is not completely reducible, then there is a chain of `11` steps of value `2 q` and one step of value `26 q` on a level (`exists_situation`). The tables contain all possible chains, with what they
say about the values of the simple roots. Together with the sum zero on the first level this determines the values up to at most one parameter. In the remaining cases the composition factors of a level, or of a
part of a level, contradict the relation `E F - F E = a` on the weights `a q` (`Lis`, `Chain`).
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

set_option maxRecDepth 1000000
set_option linter.style.longLine false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open IntVector SerreBound

attribute [local instance] fact_thirteen

theorem forall_cons {α : Type*} {Q : α → Prop} {b : α} {l : List α} (h : Q b) (h' : ∀ a ∈ l, Q a) : ∀ a ∈ b :: l, Q a := List.forall_mem_cons.2 ⟨h, h'⟩

theorem length_posE8 : ∀ l ∈ posE8, l.length = 8 := length_of_mem_posE8

theorem pow_mod13 (i : ℕ) : ((13 ^ i : ℕ) : ℤ) % 12 = 1 := by
  have h : 13 ^ i % 12 = 1 := by rw [Nat.pow_mod]; simp
  omega

/-- A table excludes a level and a value of the coefficient at `α_g`. -/
theorem excl13 {j g : Fin 8} {m m₂ M : ℕ} {R : List (List ℕ)} {tb : ℕ → Layer} {fin : List (List ℕ × ℕ)} (hR : ∀ l ∈ posE8, l.getD j 0 = m → l.getD g 0 = m₂ → l ∈ R ∧ l.sum ≤ M)
    (hRP : ∀ l ∈ R, l ∈ posE8) (h0 : ∀ l ∈ R, l.sum + 11 ≤ M → enc (List.replicate 8 3, []) ∈ look (tb 0) l l) (hs : ∀ s < 11, chkS R (13 - 2 - 1 - s) M (tb s) (tb (s + 1)) = true)
    (hfin : chkF (tb 11) fin = true) (hB : ∀ a ∈ fin, Bad13 j g a.1 a.2) {i : ℕ} {x : Fin 8 → ℤ} {c : ℕ → List ℕ} {l₂ : List ℕ} (S : Sys 13 i 8 (signed posE8) j x)
    (T : Lis 13 i 8 (signed posE8) j x) (h : Chain 13 i 8 posE8 j x c l₂) (hg : 2 * ((13 ^ i : ℕ) : ℤ) < x g) (hg₂ : (c 11).getD g 0 < l₂.getD g 0) (h1 : (c 0).getD j 0 = m)
    (h2 : (c 0).getD g 0 = m₂) : False := by
  have hc : ∀ s ≤ 11, c s ∈ R ∧ (c s).sum ≤ M := fun s hs => hR _ (h.mem s hs) ((h.lev s hs).trans h1) ((h.fix hg s hs).trans h2)
  obtain ⟨e, he, hE⟩ := h.exists_state (by norm_num) length_posE8 hRP h0 (by decide +kernel) hs hfin (fun s hs => (hc s hs).1) (hc 11 le_rfl).2
  exact hB _ he i x c l₂ _ rfl (by positivity) (pow_mod13 i) S T h hg hg₂ rfl hE

/-- The table excludes the levels without a condition at `α_g`. -/
theorem excl13' {j : Fin 8} {m M : ℕ} {R : List (List ℕ)} {tb : ℕ → Layer} {fin : List (List ℕ × ℕ)} (hR : ∀ l ∈ posE8, l.getD j 0 = m → l ∈ R)
    (hRP : ∀ l ∈ R, l ∈ posE8) (h0 : ∀ l ∈ R, l.sum + 11 ≤ M → enc (List.replicate 8 3, []) ∈ look (tb 0) l l) (hs : ∀ s < 11, chkS R (13 - 2 - 1 - s) M (tb s) (tb (s + 1)) = true)
    (hfin : chkF (tb 11) fin = true) (hB : ∀ a ∈ fin, Bad13' j a.1 a.2) {i : ℕ} {x : Fin 8 → ℤ} {c : ℕ → List ℕ} {l₂ : List ℕ} (S : Sys 13 i 8 (signed posE8) j x)
    (T : Lis 13 i 8 (signed posE8) j x) (h : Chain 13 i 8 posE8 j x c l₂) (hg : ∀ s, s ≠ j → x s ≤ 2 * ((13 ^ i : ℕ) : ℤ)) (hM : (c 11).sum ≤ M) (h1 : (c 0).getD j 0 = m) : False := by
  obtain ⟨e, he, hE⟩ := h.exists_state (by norm_num) length_posE8 hRP h0 (by decide +kernel) hs hfin (fun s hs => hR _ (h.mem s hs) ((h.lev s hs).trans h1)) hM
  exact hB _ he i x c l₂ _ rfl (by positivity) (pow_mod13 i) S T h hg rfl hE

theorem final13_0 : ∀ a ∈ fin13_0, Bad13 0 1 a.1 a.2 :=
  forall_cons bad13_0_0 <| forall_cons bad13_0_1 <| forall_cons bad13_0_2 <| forall_cons bad13_0_3 <| forall_cons bad13_0_4 <| fun _ h => absurd h List.not_mem_nil

theorem final13_1 : ∀ a ∈ fin13_1, Bad13 0 2 a.1 a.2 :=
  forall_cons bad13_1_0 <| forall_cons bad13_1_1 <| forall_cons bad13_1_2 <| forall_cons bad13_1_3 <| forall_cons bad13_1_4 <| fun _ h => absurd h List.not_mem_nil

theorem final13_2 : ∀ a ∈ fin13_2, Bad13 0 6 a.1 a.2 :=
  forall_cons bad13_2_0 <| fun _ h => absurd h List.not_mem_nil

theorem final13_3 : ∀ a ∈ fin13_3, Bad13 0 7 a.1 a.2 :=
  forall_cons bad13_3_0 <| forall_cons bad13_3_1 <| forall_cons bad13_3_2 <| forall_cons bad13_3_3 <| forall_cons bad13_3_4 <| forall_cons bad13_3_5 <|
  forall_cons bad13_3_6 <| forall_cons bad13_3_7 <| forall_cons bad13_3_8 <| forall_cons bad13_3_9 <| forall_cons bad13_3_10 <| forall_cons bad13_3_11 <|
  forall_cons bad13_3_12 <| forall_cons bad13_3_13 <| forall_cons bad13_3_14 <| forall_cons bad13_3_15 <| forall_cons bad13_3_16 <| forall_cons bad13_3_17 <|
  forall_cons bad13_3_18 <| forall_cons bad13_3_19 <| forall_cons bad13_3_20 <| forall_cons bad13_3_21 <| forall_cons bad13_3_22 <| forall_cons bad13_3_23 <|
  forall_cons bad13_3_24 <| forall_cons bad13_3_25 <| forall_cons bad13_3_26 <| forall_cons bad13_3_27 <| forall_cons bad13_3_28 <| forall_cons bad13_3_29 <|
  forall_cons bad13_3_30 <| forall_cons bad13_3_31 <| forall_cons bad13_3_32 <| forall_cons bad13_3_33 <| forall_cons bad13_3_34 <| forall_cons bad13_3_35 <|
  forall_cons bad13_3_36 <| forall_cons bad13_3_37 <| forall_cons bad13_3_38 <| forall_cons bad13_3_39 <| forall_cons bad13_3_40 <| forall_cons bad13_3_41 <|
  forall_cons bad13_3_42 <| forall_cons bad13_3_43 <| forall_cons bad13_3_44 <| forall_cons bad13_3_45 <| forall_cons bad13_3_46 <| forall_cons bad13_3_47 <|
  forall_cons bad13_3_48 <| forall_cons bad13_3_49 <| forall_cons bad13_3_50 <| forall_cons bad13_3_51 <| forall_cons bad13_3_52 <| forall_cons bad13_3_53 <|
  forall_cons bad13_3_54 <| fun _ h => absurd h List.not_mem_nil

theorem final13_4 : ∀ a ∈ fin13_4, Bad13 1 7 a.1 a.2 :=
  forall_cons bad13_4_0 <| forall_cons bad13_4_1 <| forall_cons bad13_4_2 <| forall_cons bad13_4_3 <| forall_cons bad13_4_4 <| fun _ h => absurd h List.not_mem_nil

theorem final13_5 : ∀ a ∈ fin13_5, Bad13 5 7 a.1 a.2 :=
  forall_cons bad13_5_0 <| fun _ h => absurd h List.not_mem_nil

theorem final13_6 : ∀ a ∈ fin13_6, Bad13 6 0 a.1 a.2 :=
  forall_cons bad13_6_0 <| fun _ h => absurd h List.not_mem_nil

theorem final13_7 : ∀ a ∈ fin13_7, Bad13 6 5 a.1 a.2 :=
  forall_cons bad13_7_0 <| fun _ h => absurd h List.not_mem_nil

theorem final13_8 : ∀ a ∈ fin13_8, Bad13 6 7 a.1 a.2 :=
  forall_cons bad13_8_0 <| forall_cons bad13_8_1 <| forall_cons bad13_8_2 <| forall_cons bad13_8_3 <| forall_cons bad13_8_4 <| forall_cons bad13_8_5 <|
  forall_cons bad13_8_6 <| forall_cons bad13_8_7 <| forall_cons bad13_8_8 <| forall_cons bad13_8_9 <| forall_cons bad13_8_10 <| forall_cons bad13_8_11 <|
  forall_cons bad13_8_12 <| forall_cons bad13_8_13 <| forall_cons bad13_8_14 <| forall_cons bad13_8_15 <| forall_cons bad13_8_16 <| forall_cons bad13_8_17 <|
  forall_cons bad13_8_18 <| forall_cons bad13_8_19 <| forall_cons bad13_8_20 <| forall_cons bad13_8_21 <| forall_cons bad13_8_22 <| forall_cons bad13_8_23 <|
  forall_cons bad13_8_24 <| forall_cons bad13_8_25 <| forall_cons bad13_8_26 <| forall_cons bad13_8_27 <| forall_cons bad13_8_28 <| forall_cons bad13_8_29 <|
  forall_cons bad13_8_30 <| forall_cons bad13_8_31 <| forall_cons bad13_8_32 <| forall_cons bad13_8_33 <| forall_cons bad13_8_34 <| forall_cons bad13_8_35 <|
  forall_cons bad13_8_36 <| forall_cons bad13_8_37 <| forall_cons bad13_8_38 <| forall_cons bad13_8_39 <| forall_cons bad13_8_40 <| forall_cons bad13_8_41 <|
  forall_cons bad13_8_42 <| forall_cons bad13_8_43 <| forall_cons bad13_8_44 <| forall_cons bad13_8_45 <| forall_cons bad13_8_46 <| forall_cons bad13_8_47 <|
  forall_cons bad13_8_48 <| forall_cons bad13_8_49 <| forall_cons bad13_8_50 <| forall_cons bad13_8_51 <| forall_cons bad13_8_52 <| forall_cons bad13_8_53 <|
  forall_cons bad13_8_54 <| forall_cons bad13_8_55 <| forall_cons bad13_8_56 <| forall_cons bad13_8_57 <| forall_cons bad13_8_58 <| forall_cons bad13_8_59 <|
  forall_cons bad13_8_60 <| forall_cons bad13_8_61 <| forall_cons bad13_8_62 <| forall_cons bad13_8_63 <| forall_cons bad13_8_64 <| forall_cons bad13_8_65 <|
  forall_cons bad13_8_66 <| forall_cons bad13_8_67 <| forall_cons bad13_8_68 <| forall_cons bad13_8_69 <| forall_cons bad13_8_70 <| forall_cons bad13_8_71 <|
  forall_cons bad13_8_72 <| fun _ h => absurd h List.not_mem_nil

theorem final13_9 : ∀ a ∈ fin13_9, Bad13 7 0 a.1 a.2 :=
  forall_cons bad13_9_0 <| forall_cons bad13_9_1 <| forall_cons bad13_9_2 <| forall_cons bad13_9_3 <| forall_cons bad13_9_4 <| forall_cons bad13_9_5 <|
  forall_cons bad13_9_6 <| forall_cons bad13_9_7 <| forall_cons bad13_9_8 <| forall_cons bad13_9_9 <| forall_cons bad13_9_10 <| forall_cons bad13_9_11 <|
  forall_cons bad13_9_12 <| forall_cons bad13_9_13 <| forall_cons bad13_9_14 <| forall_cons bad13_9_15 <| forall_cons bad13_9_16 <| forall_cons bad13_9_17 <|
  forall_cons bad13_9_18 <| forall_cons bad13_9_19 <| forall_cons bad13_9_20 <| forall_cons bad13_9_21 <| forall_cons bad13_9_22 <| forall_cons bad13_9_23 <|
  forall_cons bad13_9_24 <| forall_cons bad13_9_25 <| forall_cons bad13_9_26 <| forall_cons bad13_9_27 <| forall_cons bad13_9_28 <| forall_cons bad13_9_29 <|
  forall_cons bad13_9_30 <| forall_cons bad13_9_31 <| forall_cons bad13_9_32 <| forall_cons bad13_9_33 <| forall_cons bad13_9_34 <| forall_cons bad13_9_35 <|
  forall_cons bad13_9_36 <| forall_cons bad13_9_37 <| forall_cons bad13_9_38 <| forall_cons bad13_9_39 <| forall_cons bad13_9_40 <| forall_cons bad13_9_41 <|
  forall_cons bad13_9_42 <| forall_cons bad13_9_43 <| forall_cons bad13_9_44 <| forall_cons bad13_9_45 <| forall_cons bad13_9_46 <| forall_cons bad13_9_47 <|
  forall_cons bad13_9_48 <| forall_cons bad13_9_49 <| forall_cons bad13_9_50 <| forall_cons bad13_9_51 <| forall_cons bad13_9_52 <| forall_cons bad13_9_53 <|
  forall_cons bad13_9_54 <| fun _ h => absurd h List.not_mem_nil

theorem final13_10 : ∀ a ∈ fin13_10, Bad13 7 6 a.1 a.2 :=
  forall_cons bad13_10_0 <| forall_cons bad13_10_1 <| forall_cons bad13_10_2 <| forall_cons bad13_10_3 <| forall_cons bad13_10_4 <| forall_cons bad13_10_5 <|
  forall_cons bad13_10_6 <| forall_cons bad13_10_7 <| forall_cons bad13_10_8 <| forall_cons bad13_10_9 <| forall_cons bad13_10_10 <| forall_cons bad13_10_11 <|
  forall_cons bad13_10_12 <| forall_cons bad13_10_13 <| forall_cons bad13_10_14 <| forall_cons bad13_10_15 <| forall_cons bad13_10_16 <| forall_cons bad13_10_17 <|
  forall_cons bad13_10_18 <| forall_cons bad13_10_19 <| forall_cons bad13_10_20 <| forall_cons bad13_10_21 <| forall_cons bad13_10_22 <| forall_cons bad13_10_23 <|
  forall_cons bad13_10_24 <| forall_cons bad13_10_25 <| forall_cons bad13_10_26 <| forall_cons bad13_10_27 <| forall_cons bad13_10_28 <| forall_cons bad13_10_29 <|
  forall_cons bad13_10_30 <| forall_cons bad13_10_31 <| forall_cons bad13_10_32 <| forall_cons bad13_10_33 <| forall_cons bad13_10_34 <| forall_cons bad13_10_35 <|
  forall_cons bad13_10_36 <| forall_cons bad13_10_37 <| forall_cons bad13_10_38 <| forall_cons bad13_10_39 <| forall_cons bad13_10_40 <| forall_cons bad13_10_41 <|
  forall_cons bad13_10_42 <| forall_cons bad13_10_43 <| forall_cons bad13_10_44 <| forall_cons bad13_10_45 <| forall_cons bad13_10_46 <| forall_cons bad13_10_47 <|
  forall_cons bad13_10_48 <| forall_cons bad13_10_49 <| forall_cons bad13_10_50 <| forall_cons bad13_10_51 <| forall_cons bad13_10_52 <| forall_cons bad13_10_53 <|
  forall_cons bad13_10_54 <| forall_cons bad13_10_55 <| forall_cons bad13_10_56 <| forall_cons bad13_10_57 <| forall_cons bad13_10_58 <| forall_cons bad13_10_59 <|
  forall_cons bad13_10_60 <| forall_cons bad13_10_61 <| forall_cons bad13_10_62 <| forall_cons bad13_10_63 <| forall_cons bad13_10_64 <| forall_cons bad13_10_65 <|
  forall_cons bad13_10_66 <| forall_cons bad13_10_67 <| forall_cons bad13_10_68 <| forall_cons bad13_10_69 <| forall_cons bad13_10_70 <| forall_cons bad13_10_71 <|
  forall_cons bad13_10_72 <| fun _ h => absurd h List.not_mem_nil

theorem final13_11 : ∀ a ∈ fin13_11, Bad13 7 6 a.1 a.2 :=
  forall_cons bad13_11_0 <| forall_cons bad13_11_1 <| forall_cons bad13_11_2 <| forall_cons bad13_11_3 <| forall_cons bad13_11_4 <| forall_cons bad13_11_5 <|
  forall_cons bad13_11_6 <| forall_cons bad13_11_7 <| forall_cons bad13_11_8 <| forall_cons bad13_11_9 <| forall_cons bad13_11_10 <| forall_cons bad13_11_11 <|
  forall_cons bad13_11_12 <| forall_cons bad13_11_13 <| forall_cons bad13_11_14 <| forall_cons bad13_11_15 <| forall_cons bad13_11_16 <| forall_cons bad13_11_17 <|
  forall_cons bad13_11_18 <| forall_cons bad13_11_19 <| forall_cons bad13_11_20 <| forall_cons bad13_11_21 <| forall_cons bad13_11_22 <| forall_cons bad13_11_23 <|
  forall_cons bad13_11_24 <| forall_cons bad13_11_25 <| forall_cons bad13_11_26 <| forall_cons bad13_11_27 <| forall_cons bad13_11_28 <| forall_cons bad13_11_29 <|
  forall_cons bad13_11_30 <| forall_cons bad13_11_31 <| forall_cons bad13_11_32 <| forall_cons bad13_11_33 <| forall_cons bad13_11_34 <| forall_cons bad13_11_35 <|
  forall_cons bad13_11_36 <| forall_cons bad13_11_37 <| forall_cons bad13_11_38 <| forall_cons bad13_11_39 <| forall_cons bad13_11_40 <| forall_cons bad13_11_41 <|
  forall_cons bad13_11_42 <| forall_cons bad13_11_43 <| forall_cons bad13_11_44 <| forall_cons bad13_11_45 <| forall_cons bad13_11_46 <| forall_cons bad13_11_47 <|
  forall_cons bad13_11_48 <| forall_cons bad13_11_49 <| forall_cons bad13_11_50 <| forall_cons bad13_11_51 <| forall_cons bad13_11_52 <| forall_cons bad13_11_53 <|
  forall_cons bad13_11_54 <| forall_cons bad13_11_55 <| forall_cons bad13_11_56 <| forall_cons bad13_11_57 <| forall_cons bad13_11_58 <| forall_cons bad13_11_59 <|
  forall_cons bad13_11_60 <| forall_cons bad13_11_61 <| forall_cons bad13_11_62 <| forall_cons bad13_11_63 <| forall_cons bad13_11_64 <| forall_cons bad13_11_65 <|
  forall_cons bad13_11_66 <| forall_cons bad13_11_67 <| forall_cons bad13_11_68 <| forall_cons bad13_11_69 <| forall_cons bad13_11_70 <| forall_cons bad13_11_71 <|
  forall_cons bad13_11_72 <| fun _ h => absurd h List.not_mem_nil

theorem final13_12 : ∀ a ∈ fin13_12, Bad13' 7 a.1 a.2 :=
  forall_cons bad13_12_0 <| forall_cons bad13_12_1 <| forall_cons bad13_12_2 <| forall_cons bad13_12_3 <| forall_cons bad13_12_4 <| forall_cons bad13_12_5 <|
  forall_cons bad13_12_6 <| forall_cons bad13_12_7 <| forall_cons bad13_12_8 <| forall_cons bad13_12_9 <| forall_cons bad13_12_10 <| forall_cons bad13_12_11 <|
  forall_cons bad13_12_12 <| forall_cons bad13_12_13 <| forall_cons bad13_12_14 <| forall_cons bad13_12_15 <| forall_cons bad13_12_16 <| forall_cons bad13_12_17 <|
  forall_cons bad13_12_18 <| forall_cons bad13_12_19 <| forall_cons bad13_12_20 <| forall_cons bad13_12_21 <| forall_cons bad13_12_22 <| forall_cons bad13_12_23 <|
  forall_cons bad13_12_24 <| forall_cons bad13_12_25 <| forall_cons bad13_12_26 <| forall_cons bad13_12_27 <| forall_cons bad13_12_28 <| forall_cons bad13_12_29 <|
  forall_cons bad13_12_30 <| forall_cons bad13_12_31 <| forall_cons bad13_12_32 <| forall_cons bad13_12_33 <| forall_cons bad13_12_34 <| forall_cons bad13_12_35 <|
  forall_cons bad13_12_36 <| forall_cons bad13_12_37 <| forall_cons bad13_12_38 <| forall_cons bad13_12_39 <| forall_cons bad13_12_40 <| forall_cons bad13_12_41 <|
  forall_cons bad13_12_42 <| forall_cons bad13_12_43 <| forall_cons bad13_12_44 <| forall_cons bad13_12_45 <| forall_cons bad13_12_46 <| forall_cons bad13_12_47 <|
  forall_cons bad13_12_48 <| forall_cons bad13_12_49 <| forall_cons bad13_12_50 <| forall_cons bad13_12_51 <| forall_cons bad13_12_52 <| forall_cons bad13_12_53 <|
  forall_cons bad13_12_54 <| forall_cons bad13_12_55 <| forall_cons bad13_12_56 <| forall_cons bad13_12_57 <| forall_cons bad13_12_58 <| forall_cons bad13_12_59 <|
  forall_cons bad13_12_60 <| forall_cons bad13_12_61 <| forall_cons bad13_12_62 <| forall_cons bad13_12_63 <| forall_cons bad13_12_64 <| forall_cons bad13_12_65 <|
  forall_cons bad13_12_66 <| forall_cons bad13_12_67 <| forall_cons bad13_12_68 <| forall_cons bad13_12_69 <| forall_cons bad13_12_70 <| forall_cons bad13_12_71 <|
  forall_cons bad13_12_72 <| forall_cons bad13_12_73 <| forall_cons bad13_12_74 <| forall_cons bad13_12_75 <| forall_cons bad13_12_76 <| forall_cons bad13_12_77 <|
  forall_cons bad13_12_78 <| forall_cons bad13_12_79 <| forall_cons bad13_12_80 <| fun _ h => absurd h List.not_mem_nil

/-- The levels and the values of the coefficient at `α_g`. -/
def fibres13 : List (Fin 8 × Fin 8 × ℕ × ℕ) := [(0, 1, 1, 1), (0, 2, 1, 2), (0, 6, 1, 1), (0, 7, 1, 0), (1, 7, 1, 0), (5, 7, 1, 0), (6, 0, 1, 1), (6, 5, 1, 1), (6, 7, 1, 0), (7, 0, 1, 1), (7, 6, 1, 1), (7, 6, 1, 2)]

theorem mem_fibres13 : ∀ l ∈ posE8, ∀ l' ∈ posE8, l.sum + 11 ≤ l'.sum → ∀ j g : Fin 8, g ≠ j → 0 < l.getD j 0 → l'.getD j 0 = l.getD j 0 → l'.getD g 0 = l.getD g 0 →
    (∃ l₂ ∈ posE8, l₂.getD j 0 = l.getD j 0 ∧ l'.getD g 0 < l₂.getD g 0) → (j, g, l.getD j 0, l.getD g 0) ∈ fibres13 := by
  have h : (posE8.all fun l => posE8.all fun l' => !Nat.ble (l.sum + 11) l'.sum || Nat.ble (eqs l l') 1 || decide (∀ j : Fin 8, 0 < l.getD j 0 → l'.getD j 0 = l.getD j 0 →
      ∀ g : Fin 8, l'.getD g 0 = l.getD g 0 → g ≠ j → (j, g, l.getD j 0, l.getD g 0) ∈ fibres13 ∨ ∀ l₂ ∈ posE8, l₂.getD j 0 = l.getD j 0 → l₂.getD g 0 ≤ l'.getD g 0)) = true := by
    decide +kernel
  intro l hl l' hl' hs j g hjg h0 hj hg ⟨l₂, h₂, h3, h4⟩
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h l hl) l' hl'
  have h2 := two_le_eqs (length_posE8 l hl) (length_posE8 l' hl') hjg hg.symm hj.symm
  rw [show Nat.ble (l.sum + 11) l'.sum = true from Nat.ble_eq ▸ hs, show Nat.ble (eqs l l') 1 = false from by rw [← Bool.not_eq_true, Nat.ble_eq]; omega, Bool.not_true, Bool.false_or,
    Bool.false_or, decide_eq_true_eq] at h1
  exact (h1 j h0 hj g hg hjg).resolve_right fun h5 => absurd (h5 l₂ h₂ h3) (not_le.2 h4)

/-- A level with a difference of heights of at least `24`. -/
theorem heights13 : ∀ l ∈ posE8, ∀ l₂ ∈ posE8, l.sum + 24 ≤ l₂.sum → ∀ j : Fin 8, 0 < l.getD j 0 → l₂.getD j 0 = l.getD j 0 →
    j = 7 ∧ l.getD j 0 = 1 ∧ (∀ s, s ≠ j → l.getD s 0 ≠ l₂.getD s 0) ∧ l₂.sum ≤ 28 := by decide +kernel

/-- **There is no chain.** -/
theorem no_chain13 {i : ℕ} {x : Fin 8 → ℤ} {j : Fin 8} {c : ℕ → List ℕ} {l₂ : List ℕ} (S : Sys 13 i 8 (signed posE8) j x) (T : Lis 13 i 8 (signed posE8) j x) (h : Chain 13 i 8 posE8 j x c l₂) :
    False := by
  have hq : (0 : ℤ) < (13 ^ i : ℕ) := by positivity
  have hL : ∀ s ≤ 11, (c s).length = 8 := fun s hs => length_posE8 _ (h.mem s hs)
  have h1 : StpN 8 j x (11 * (13 ^ i : ℕ)) (c 0) (c 11) := ⟨h.lev 11 le_rfl, h.mono 11 le_rfl, by rw [h.value 11 le_rfl, h.value 0 (Nat.zero_le _)]; push_cast; ring⟩
  have h2 : (c 0).sum + 11 ≤ (c 11).sum := h1.height h.nonneg hq (by push_cast; ring) (hL 0 (Nat.zero_le _)) (hL 11 le_rfl) fun s hs => by
    by_contra h3
    exact hs (h.fix (not_le.1 h3) 11 le_rfl).symm
  rcases h.split with ⟨g, hgj, hg, hg₂⟩ | h3
  · have h4 := mem_fibres13 _ (h.mem 0 (Nat.zero_le _)) _ (h.mem 11 le_rfl) h2 j g hgj h.pos (h.lev 11 le_rfl) (h.fix hg 11 le_rfl) ⟨l₂, h.mem₂, h.last.1.trans (h.lev 11 le_rfl), hg₂⟩
    simp only [fibres13, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h4
    rcases h4 with ⟨rfl, rfl, h5, h6⟩ | ⟨rfl, rfl, h5, h6⟩ | ⟨rfl, rfl, h5, h6⟩ | ⟨rfl, rfl, h5, h6⟩ | ⟨rfl, rfl, h5, h6⟩ | ⟨rfl, rfl, h5, h6⟩ | ⟨rfl, rfl, h5, h6⟩ | ⟨rfl, rfl, h5, h6⟩ | ⟨rfl, rfl, h5, h6⟩ | ⟨rfl, rfl, h5, h6⟩ | ⟨rfl, rfl, h5, h6⟩ | ⟨rfl, rfl, h5, h6⟩
    · exact excl13 (R := roots13_0) (tb := tab13_0) (by decide +kernel) (by decide +kernel) (by decide +kernel) closed13_0 (by decide +kernel) final13_0 S T h hg hg₂ h5 h6
    · exact excl13 (R := roots13_1) (tb := tab13_1) (by decide +kernel) (by decide +kernel) (by decide +kernel) closed13_1 (by decide +kernel) final13_1 S T h hg hg₂ h5 h6
    · exact excl13 (R := roots13_2) (tb := tab13_2) (by decide +kernel) (by decide +kernel) (by decide +kernel) closed13_2 (by decide +kernel) final13_2 S T h hg hg₂ h5 h6
    · exact excl13 (R := roots13_3) (tb := tab13_3) (by decide +kernel) (by decide +kernel) (by decide +kernel) closed13_3 (by decide +kernel) final13_3 S T h hg hg₂ h5 h6
    · exact excl13 (R := roots13_4) (tb := tab13_4) (by decide +kernel) (by decide +kernel) (by decide +kernel) closed13_4 (by decide +kernel) final13_4 S T h hg hg₂ h5 h6
    · exact excl13 (R := roots13_5) (tb := tab13_5) (by decide +kernel) (by decide +kernel) (by decide +kernel) closed13_5 (by decide +kernel) final13_5 S T h hg hg₂ h5 h6
    · exact excl13 (R := roots13_6) (tb := tab13_6) (by decide +kernel) (by decide +kernel) (by decide +kernel) closed13_6 (by decide +kernel) final13_6 S T h hg hg₂ h5 h6
    · exact excl13 (R := roots13_7) (tb := tab13_7) (by decide +kernel) (by decide +kernel) (by decide +kernel) closed13_7 (by decide +kernel) final13_7 S T h hg hg₂ h5 h6
    · exact excl13 (R := roots13_8) (tb := tab13_8) (by decide +kernel) (by decide +kernel) (by decide +kernel) closed13_8 (by decide +kernel) final13_8 S T h hg hg₂ h5 h6
    · exact excl13 (R := roots13_9) (tb := tab13_9) (by decide +kernel) (by decide +kernel) (by decide +kernel) closed13_9 (by decide +kernel) final13_9 S T h hg hg₂ h5 h6
    · exact excl13 (R := roots13_10) (tb := tab13_10) (by decide +kernel) (by decide +kernel) (by decide +kernel) closed13_10 (by decide +kernel) final13_10 S T h hg hg₂ h5 h6
    · exact excl13 (R := roots13_11) (tb := tab13_11) (by decide +kernel) (by decide +kernel) (by decide +kernel) closed13_11 (by decide +kernel) final13_11 S T h hg hg₂ h5 h6
  · have h4 : (c 11).sum + 13 ≤ l₂.sum := h.last.height h.nonneg hq (by push_cast; ring) (hL 11 le_rfl) (length_posE8 _ h.mem₂) fun s hs => h3 s fun h5 => by
      have h6 := h.mono 11 le_rfl s
      have h7 : (c 11).getD s 0 ≤ l₂.getD s 0 := h.last.2.1 s
      have h8 : (c 11).getD s 0 = l₂.getD s 0 := le_antisymm h7 (h5 ▸ h6)
      exact hs h8
    obtain ⟨rfl, h5, h6, h7⟩ := heights13 _ (h.mem 0 (Nat.zero_le _)) _ h.mem₂ (by omega) j h.pos (h.last.1.trans (h.lev 11 le_rfl))
    exact excl13' (R := roots13_12) (tb := tab13_12) (M := 15) (by decide +kernel) (by decide +kernel) (by decide +kernel) closed13_12 (by decide +kernel) final13_12 S T h
      (fun s hs => h3 s (h6 s hs)) (by omega) h5

/-- The Levi subgroup has only one simple root outside: three fixed coefficients are not possible. -/
theorem fixed_two_E8 : ∀ l ∈ posE8, ∀ l' ∈ posE8, l.sum + 24 ≤ l'.sum → (∀ s : Fin 8, l.getD s 0 ≤ l'.getD s 0) → ∀ j s : Fin 8, s ≠ j → l.getD j 0 = l'.getD j 0 → l.getD s 0 ≠ l'.getD s 0 := by
  have h : (posE8.all fun l => posE8.all fun l' => !Nat.ble (l.sum + 24) l'.sum || Nat.ble (eqs l l') 1 || !decide (∀ s : Fin 8, l.getD s 0 ≤ l'.getD s 0)) = true := by decide +kernel
  intro l hl l' hl' hs hle j s hsj hj hs'
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h l hl) l' hl'
  have h2 := two_le_eqs (length_posE8 l hl) (length_posE8 l' hl') hsj hs' hj
  simp only [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.ble_eq, decide_eq_true_eq] at h1
  rcases h1 with (h1 | h1) | h1
  · exact h1 hs
  · omega
  · exact h1 hle

theorem fixed_three_E8 : ∀ l ∈ posE8, ∀ l' ∈ posE8, l.sum + 11 ≤ l'.sum → (∀ s : Fin 8, l.getD s 0 ≤ l'.getD s 0) → ∀ j s : Fin 8, s ≠ j → l.getD j 0 = l'.getD j 0 → l.getD s 0 = l'.getD s 0 →
    ∀ g : Fin 8, g ≠ j → g ≠ s → l.getD g 0 ≠ l'.getD g 0 := by
  have h : (posE8.all fun l => posE8.all fun l' => !Nat.ble (l.sum + 11) l'.sum || Nat.ble (eqs l l') 2 || !decide (∀ s : Fin 8, l.getD s 0 ≤ l'.getD s 0)) = true := by decide +kernel
  intro l hl l' hl' hs hle j s hsj hj hs' g hgj hgs hg
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h l hl) l' hl'
  have h2 := (Finset.two_lt_card.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs'⟩, g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩,
    hsj.symm, hgj.symm, hgs.symm⟩).trans_le (card_le_eqs (length_posE8 l hl) (length_posE8 l' hl'))
  simp only [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.ble_eq, decide_eq_true_eq] at h1
  rcases h1 with (h1 | h1) | h1
  · exact h1 hs
  · omega
  · exact h1 hle

/-- **Type `E₈`, characteristic `13`**: the image of every homomorphism from `SL₂` to a simply connected group of type `E₈` is completely reducible. -/
theorem gcr_E8_thirteen {k : Type u} [Field k] [IsAlgClosed k] [CharP k 13] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [IsDomain A] (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) (hsc : IsSimplyConnected I hred hT)
    (hty : IsOfDynkinType I hred hT .E8) (φ : A →ₐc[k] SLHopf k (Fin 2)) : GCR (kPointsPullHom (k := k) φ).range := by
  by_contra hn
  obtain ⟨i, x, j, c, l₂, S, T, h⟩ := exists_situation (p := 13) (t := .E8) cartE8 validE8 rootList_E8' rootGen_E8 heights_E8' full_E8 (by decide +kernel) fixed_two_E8 fixed_three_E8 hsc.isSemisimpleGroup hty
    (by decide) φ hn
  exact no_chain13 S T h

/-- The same as a statement about all simply connected groups of this type. -/
theorem serreA1_E8_thirteen (k : Type u) [Field k] [IsAlgClosed k] [CharP k 13] : SerreBound.SerreA1 k .E8 :=
  fun _ _ _ _ _ hred I _ _ hT hsc hty φ => gcr_E8_thirteen hred I hT hsc hty φ

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
