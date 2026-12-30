import AlgGroups.Structure.G2.Integral.PairIsomorphism

/-! # The leading-entry chart for SL₂ over arbitrary commutative rings -/

open Matrix

namespace SplitG2

variable {R : Type*} [CommRing R]

abbrev BlockData (R : Type*) [CommRing R] := Rˣ × R × R

def blockChart (s : BlockData R) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![↑s.1,s.2.1;s.2.2,↑(s.1⁻¹) * (1 + s.2.1 * s.2.2)],by
    rw [Matrix.det_fin_two_of]
    simp⟩

lemma blockChart_injective : Function.Injective (blockChart (R := R)) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  have h0 : (a : R) = d := congrArg (fun M => M.val 0 0) h
  have h1 : b = e := congrArg (fun M => M.val 0 1) h
  have h2 : c = f := congrArg (fun M => M.val 1 0) h
  rw [Units.ext h0,h1,h2]

theorem blockChart_range (M : SpecialLinearGroup (Fin 2) R) :
    M ∈ Set.range blockChart ↔ IsUnit (M.val 0 0) := by
  constructor
  · rintro ⟨s,rfl⟩
    exact s.1.isUnit
  · rintro ⟨a,ha⟩
    have h := M.property
    rw [det_fin_two,← ha,sub_eq_iff_eq_add] at h
    refine ⟨(a,M.val 0 1,M.val 1 0),Subtype.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact ha
    · rfl
    · rfl
    · change ↑(a⁻¹) * (1 + M.val 0 1 * M.val 1 0) = M.val 1 1
      rw [← h,← mul_assoc,Units.inv_mul,one_mul]

def cellBlock (s : BlockData R) := pairBlock R (blockChart s)

lemma cellBlock_injective : Function.Injective (cellBlock (R := R)) :=
  (pairBlockIso R).injective.comp blockChart_injective

lemma cellBlock_one : (cellBlock (1,(0 : R),0)).val = 1 := by
  have he : blockChart (1,(0 : R),0) = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockChart]
  rw [cellBlock,he,map_one]
  rfl

end SplitG2
