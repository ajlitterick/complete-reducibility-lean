import Papers.OnRelativeCompleteReducibility.GL.Flags.Basic
import AlgGroups.LinearAlgebra.CoordinatePrefix

/-! # The strict adjacent drops of a diagonal cocharacter recover its flag -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics Submodule

variable {k : Type u} [Field k] {n : ℕ}
  {w : Fin (n+1) → ℤ} {m : ℤ} {W : Submodule k (Fin (n+1) → k)}

lemma levelGE_eq_prefix (hw : Antitone w) (i : Fin n)
    (hi : m ≤ w i.castSucc) (hj : w i.succ < m) :
    levelGE k w m = coordinatePrefix k (n+1) (i.val+1) := by
  ext x
  rw [mem_levelGE, mem_coordinatePrefix]
  refine ⟨fun hx j h => hx j ((hw (show i.succ ≤ j from h)).trans_lt hj), ?_⟩
  intro hx j h
  exact hx j (show i.castSucc < j from lt_of_not_ge fun hle => h.not_ge (hi.trans (hw hle)))

theorem steps_iff_strict_drop (hw : Antitone w) :
    W ∈ steps (dynamicParabolic k _ (cocharOfWeights k w)) ↔
      ∃ i : Fin n, w i.succ < w i.castSucc ∧ W = coordinatePrefix k (n+1) (i.val+1) := by
  rw [steps_weights]
  constructor
  · rintro ⟨hb,ht,m,rfl⟩
    let s := Finset.univ.filter (fun i => m ≤ w i)
    have hs (i) : i ∈ s ↔ m ≤ w i := by simp [s]
    have hn : s.Nonempty := by
      by_contra he
      apply hb
      refine bot_unique (fun x hx => funext fun i => ?_)
      exact mem_levelGE.mp hx _ (lt_of_not_ge fun hi => he ⟨i,(hs i).mpr hi⟩)
    let j := s.max' hn
    have hj : m ≤ w j := (hs j).mp (Finset.max'_mem s hn)
    have hl : j.val < n := by
      by_contra! he
      exact ht (top_unique fun _ _ => mem_levelGE.mpr fun i hi =>
        (hi.not_ge (hj.trans (hw (show i ≤ j by omega)))).elim)
    let i : Fin n := ⟨j.val,hl⟩
    have hd : w i.succ < m := lt_of_not_ge fun he => by
      have hh : i.succ ≤ j := Finset.le_max' _ _ ((hs _).mpr he)
      exact (Fin.not_le.mpr i.castSucc_lt_succ) hh
    exact ⟨i,hd.trans_le hj,levelGE_eq_prefix hw i hj hd⟩
  · rintro ⟨i,hi,rfl⟩
    have he := levelGE_eq_prefix (k := k) hw i le_rfl hi
    refine ⟨?_,?_,w i.castSucc,he.symm⟩
    · intro hb
      have hh := finrank_coordinatePrefix k (show i.val+1 ≤ n+1 by omega)
      rw [hb, finrank_bot] at hh
      omega
    · intro ht
      have hh := finrank_coordinatePrefix k (show i.val+1 ≤ n+1 by omega)
      rw [ht, finrank_top, Module.finrank_pi, Fintype.card_fin] at hh
      omega

end AlgebraicGeometry.GroupScheme.«GL»
