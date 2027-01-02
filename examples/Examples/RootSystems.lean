import AlgGroups.RootSystems

/-! # Reading the prime tables without importing group schemes -/

open AlgebraicGeometry.GroupScheme

namespace Examples

/-- Deduce a torsion-prime exclusion from a good-characteristic test. -/
theorem noTorsionAboveFive (t : SimpleDynkinType) {p : ℕ} (hp : 5 < p) :
    ¬ t.IsTorsionPrime p :=
  fun ht => t.isGoodChar_of_gt_five hp (t.isTorsionPrime_imp_isBadPrime p ht)

/-- For exceptional types goodness also implies very goodness. -/
theorem veryGoodExceptional (t : SimpleDynkinType) (ht : t.isExceptional)
    {p : ℕ} (hp : 5 < p) : t.IsVeryGoodChar p :=
  (SimpleDynkinType.isVeryGoodChar_iff_isGoodChar_of_exceptional ht p).mpr
    (t.isGoodChar_of_gt_five hp)

end Examples
