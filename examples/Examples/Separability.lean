import CompleteReducibility.Separability

/-! # Separability in an ambient group and in a reductive pair -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme

namespace Examples

universe u

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (H : Subgroup (GPoints k A))

/-- The zero ideal cuts out the full group. The library also packages
this argument as `separable_charZero H`. -/
theorem separableInCharZero [CharZero k] : IsSeparablePts H :=
  (isSeparableFor_bot_iff H).mp (isSeparableFor_of_charZero ⊥ H)

/-- For a reductive pair retain the normalisation requirement on the
identity component of the subgroup defined by K. -/
theorem separableInPair [IsAlgClosed k] [Algebra.FiniteType k A]
    (K : Ideal A) [K.IsHopfIdeal k] (hK : IsReductive k (Spec[k] (A ⧸ K)))
    (hn : H ≤ normaliserPoints k
      (Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))))
    (hp : IsReductivePairFor K H) (hs : IsSeparablePts H) : IsSeparableFor K H :=
  isSeparableFor_of_reductivePair K H hK hn hp hs

end Examples
