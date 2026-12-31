import ReductiveReps.LowHeight.ExceptionalInduction
import ReductiveReps.SmallModules.TypeE
import ReductiveReps.SmallModules.TypeF4

/-! # Numerical data for low-height translation in the exceptional types E and F -/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
local notation "Φ" => rootSet I hT.isTorus

open IntVector

variable {p N : ℕ} [hp : Fact p.Prime] [CharP k p]

set_option maxRecDepth 100000

private theorem dataE6 : datE6.LowData (vec 6 [16,22,30,42,30,16]) 0 [1,0,0,0,0,0] orbitE6 := by
  constructor <;> decide +kernel

theorem noLinks_E6 (hsc : IsSimplyConnected I hr hT) (ht : IsOfDynkinType I hr hT .E6)
    (ih : Smaller k p N) (hN : Nat.card Φ ≤ N) :
    ∃ b : (reductiveRootDatum I hr hT).Base, NoLinks b p := by
  obtain ⟨b, a, ha⟩ := exists_isLabelled_E6 ht
  refine ⟨b,noLinks_EF hsc ha validE6 dataE6 isOrbitE6 ih hN fun hp6 => ?_⟩
  exact not_dvd_of_five_le (a := 2) (b := 2) hp.out (by omega)

private theorem dataE7 : datE7.LowData (vec 7 [34,49,66,96,75,52,27]) 6 [0,0,0,0,0,0,1] orbitE7 := by
  constructor <;> decide +kernel

theorem noLinks_E7 (hsc : IsSimplyConnected I hr hT) (ht : IsOfDynkinType I hr hT .E7)
    (ih : Smaller k p N) (hN : Nat.card Φ ≤ N) :
    ∃ b : (reductiveRootDatum I hr hT).Base, NoLinks b p := by
  obtain ⟨b, a, ha⟩ := exists_isLabelled_E7 ht
  refine ⟨b,noLinks_EF hsc ha validE7 dataE7 isOrbitE7 ih hN fun hp6 => ?_⟩
  exact not_dvd_of_five_le (a := 4) (b := 1) hp.out (by omega)

private theorem dataE8 : datE8.LowData (vec 8 [92,136,182,270,220,168,114,58]) 7 [0,0,0,0,0,0,0,1] orbitE8 := by
  constructor <;> decide +kernel

theorem noLinks_E8 (hsc : IsSimplyConnected I hr hT) (ht : IsOfDynkinType I hr hT .E8)
    (ih : Smaller k p N) (hN : Nat.card Φ ≤ N) :
    ∃ b : (reductiveRootDatum I hr hT).Base, NoLinks b p := by
  obtain ⟨b, a, ha⟩ := exists_isLabelled_E8 ht
  refine ⟨b,noLinks_EF hsc ha validE8 dataE8 isOrbitE8 ih hN fun hp6 => ?_⟩
  intro hdvd
  have := eq_five_of_dvd (a := 3) (b := 1) hp.out (by omega) hdvd
  omega

private theorem dataF4 : datF4.LowData (vec 4 [22,42,30,16]) 3 [0,0,0,1] orbitF4 := by
  constructor <;> decide +kernel

theorem noLinks_F4 (hsc : IsSimplyConnected I hr hT) (ht : IsOfDynkinType I hr hT .F4)
    (ih : Smaller k p N) (hN : Nat.card Φ ≤ N) :
    ∃ b : (reductiveRootDatum I hr hT).Base, NoLinks b p := by
  obtain ⟨b, a, ha⟩ := exists_isLabelled_F4 ht
  refine ⟨b,noLinks_EF hsc ha validF4 dataF4 isOrbitF4 ih hN fun hp6 => ?_⟩
  exact not_dvd_of_five_le (a := 3) (b := 1) hp.out (by omega)

end AlgebraicGeometry.GroupScheme.LowHeight
