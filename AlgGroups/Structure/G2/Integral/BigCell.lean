import AlgGroups.Structure.G2.Integral.Opening
import AlgGroups.Structure.G2.Integral.BlockChart

/-! # The integral big cell of the split group

The two leading principal minors suffice. The affine parameters are
read from two quadric charts and the last SL₂ block.
-/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R]

def minorTwo (g : Transform R) : R :=
  g (unitAxis R 0) 0 * g (unitAxis R 1) 1 - g (unitAxis R 1) 0 * g (unitAxis R 0) 1

def BigCell (g : Transform R) : Prop :=
  Preserves g ∧ IsUnit (g (unitAxis R 0) 0) ∧ IsUnit (minorTwo g)

lemma minorTwo_opening (a : Rˣ) (p : Five R) (g : FirstFibre (unitAxis R 0)) :
    minorTwo (pivotWord (a,p,g)) = (a : R) * g.val (unitAxis R 1) 1 := by
  change minorTwo (opening a p * g.val) = _
  simp only [minorTwo,mul_apply_eq_comp,g.property.2,opening_zero,opening_one]
  simp [unitAxis]
  ring

lemma chartWord_row_one (p : Five R) (x : V R) (h3 : x 3 = 0) (h4 : x 4 = 0)
    (h5 : x 5 = 0) (h6 : x 6 = 0) : chartWord p x 1 = x 1 := by
  simp [chartWord,mul_apply_eq_comp,longSecond_apply,longFirst_apply,shortA_apply,
    shortB_apply,shortC_apply,h3,h4,h5,h6]

lemma assembleFibre_one (p : Five R) (u : pairStabilizer R) :
    (assembleFibre (p,u)).val (unitAxis R 1) 1 = (pairMatrix u).val 0 0 := by
  obtain ⟨-,h3,h4,h5,h6⟩ := FixesEnds.first_block u.property (.inl rfl)
  change chartWord p (u.val (unitAxis R 1)) 1 = u.val (unitAxis R 1) 1
  exact chartWord_row_one p _ h3 h4 h5 h6

abbrev CellData (R : Type*) [CommRing R] := Rˣ × Five R × Five R × BlockData R

def cellWord (z : CellData R) : Transform R :=
  pivotWord (z.1,z.2.1,assembleFibre (z.2.2.1,cellBlock z.2.2.2))

lemma cellWord_entry (z : CellData R) : cellWord z (unitAxis R 0) 0 = z.1 :=
  pivotWord_entry _

lemma cellWord_minorTwo (z : CellData R) :
    minorTwo (cellWord z) = (z.1 : R) * z.2.2.2.1 := by
  rw [cellWord,minorTwo_opening,assembleFibre_one,cellBlock,pairMatrix_block]
  rfl

lemma cellWord_injective : Function.Injective (cellWord (R := R)) := by
  rintro ⟨a,p,q,s⟩ ⟨b,m,n,t⟩ he
  obtain ⟨ha,hh⟩ := Prod.mk.inj (pivotWord_injective he)
  obtain ⟨hp,h⟩ := Prod.mk.inj hh
  obtain ⟨hq,hs⟩ := Prod.mk.inj (assembleFibre_bijective.injective h)
  change a = b at ha
  change p = m at hp
  change q = n at hq
  change cellBlock s = cellBlock t at hs
  rw [ha,hp,hq,cellBlock_injective hs]

lemma cellWord_preserves (z : CellData R) : Preserves (cellWord z) :=
  ((pivotWord_range (cellWord z)).mp
    ⟨(z.1,z.2.1,assembleFibre (z.2.2.1,cellBlock z.2.2.2)),rfl⟩).1

theorem cellWord_range (g : Transform R) :
    g ∈ Set.range cellWord ↔ BigCell g := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [BigCell,cellWord_entry,cellWord_minorTwo]
    exact ⟨cellWord_preserves z,z.1.isUnit,z.1.isUnit.mul z.2.2.2.1.isUnit⟩
  · rintro ⟨hp,ha,hb⟩
    obtain ⟨⟨a,p,g⟩,rfl⟩ := (pivotWord_range _).mpr ⟨hp,ha⟩
    obtain ⟨⟨q,u⟩,rfl⟩ := assembleFibre_bijective.surjective g
    rw [minorTwo_opening,assembleFibre_one] at hb
    obtain ⟨s,hs⟩ := (blockChart_range _).mpr (isUnit_of_mul_isUnit_right hb)
    have hu : cellBlock s = u := by rw [cellBlock,hs,pairBlock_matrix]
    subst u
    exact ⟨(a,p,q,s),rfl⟩

def baseCell (R : Type*) [CommRing R] : CellData R := (1,0,0,1,0,0)

lemma cellWord_base : cellWord (baseCell R) = 1 := by
  have h : chartWord (0 : Five R) = 1 := by
    apply LinearEquiv.ext
    intro x
    ext i
    fin_cases i <;> simp [chartWord,mul_apply_eq_comp,longSecond_apply,longFirst_apply,
      shortA_apply,shortB_apply,shortC_apply]
  change reverseOp (chartWord (0 : Five R)) * diagonalOp 1 1 *
    (chartWord 0 * (cellBlock (1,0,0)).val) = 1
  rw [h,diagonalOp_one,cellBlock_one,reverseOp_one,one_mul,one_mul]

end SplitG2
