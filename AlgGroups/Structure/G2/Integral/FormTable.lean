import AlgGroups.Structure.G2.Integral.ColumnTest
import Mathlib.Data.Fintype.Sum

/-! # Sixty-three integral coefficient equations for the split form group -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R] {S : Subgroup (Transform R)}
  {x y : V R} {g : Transform R}

abbrev Equation := Fin 7 ⊕ {p : Fin 7 × Fin 7 // p.1 < p.2} ⊕
  {p : Fin 7 × Fin 7 × Fin 7 // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

theorem equation_count : Fintype.card Equation = 63 := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
  decide +kernel

def entry (v : Fin 7 → V R) : Equation → R
  | .inl i => q (v i)
  | .inr (.inl p) => B (v p.val.1) (v p.val.2)
  | .inr (.inr p) => f (v p.val.1) (v p.val.2.1) (v p.val.2.2)

def defect (v : Fin 7 → V R) (a : Equation) : R := entry v a - entry (unitAxis R) a

lemma map_entry {T : Type*} [CommRing T] (φ : R →+* T) (v : Fin 7 → V R) (a : Equation) :
    φ (entry v a) = entry (fun i j => φ (v i j)) a := by
  rcases a with i | (p | p) <;> simp [entry,q,B,f,volume,map_ofNat]

lemma map_unitAxis {T : Type*} [CommRing T] (φ : R →+* T) :
    (fun i j => φ (unitAxis R i j)) = unitAxis T := by
  funext i j
  simp [unitAxis,Pi.single_apply]

lemma map_defect {T : Type*} [CommRing T] (φ : R →+* T) (v : Fin 7 → V R) (a : Equation) :
    φ (defect v a) = defect (fun i j => φ (v i j)) a := by
  rw [defect,map_sub,map_entry,map_entry,map_unitAxis]
  rfl

lemma defect_iff (g : Transform R) :
    (∀ a, defect (fun i => g (unitAxis R i)) a = 0) ↔ Preserves g := by
  simp only [defect,sub_eq_zero]
  constructor
  · intro h
    exact (preserves_iff_columnTest g).mpr
      ⟨fun i => h (.inl i),fun i j hij => h (.inr (.inl ⟨(i,j),hij⟩)),
        fun i j l hij hjl => h (.inr (.inr ⟨(i,j,l),hij,hjl⟩))⟩
  · rintro h (i | (p | p))
    · exact h.quad _
    · exact h.pair _ _
    · exact h.tri _ _ _

theorem Preserves.change_ring {T : Type*} [CommRing T] {w : Transform T}
    (hg : Preserves g) (φ : R →+* T)
    (hw : ∀ i j, φ (g (unitAxis R i) j) = w (unitAxis T i) j) :
    Preserves w := by
  apply (defect_iff w).mp
  intro a
  have he := congrArg φ ((defect_iff g).mpr hg a)
  rw [map_defect,map_zero] at he
  simpa only [hw] using he

end SplitG2
