import ReductiveReps.Separability.OtherTypes
import ReductiveReps.Separability.TraceProjection
import ReductiveReps.Separability.TypeA

/-! # Separability for simply connected simple groups

The trace modules in very good characteristic give the simply
connected simple case of Bate–Martin–Röhrle–Tange, Theorem 1.2. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

theorem separable_simplyConnected (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hsc : IsSimplyConnected I hred hT) {t : SimpleDynkinType} (hc : t.IsCanonical)
    (ht : IsOfDynkinType I hred hT t) (hvg : t.IsVeryGoodChar p)
    (X : Subgroup (WithConv (A →ₐ[k] k))) : IsSeparablePts X := by
  apply separable_of_trace
  have hn {q : ℕ} (hq : q.Prime) (he : p ≠ q) : (q : k) ≠ 0 := fun h =>
    he ((Nat.prime_dvd_prime_iff_eq hp.1 hq).mp ((CharP.cast_eq_zero_iff k p q).mp h))
  have h2 (h : p ≠ 2) : (2 : k) ≠ 0 := by exact_mod_cast hn Nat.prime_two h
  have h3 (h : p ≠ 3) : (3 : k) ≠ 0 := by exact_mod_cast hn (show Nat.Prime 3 by decide) h
  cases t with
  | A r =>
    exact trace_A p ((show p = 0 ∨ ¬ p ∣ r+1 from hvg).resolve_left hp.1.ne_zero) hsc ht
  | B r =>
    rcases (show 2 ≤ r from hc).eq_or_lt with rfl | hr
    · exact trace_B2 hsc ht p hvg
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ r from hr)
    exact trace_BCD (e := 1) (.inr (.inl rfl)) hsc ht (h2 hvg)
  | C r =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ r from hc)
    exact trace_BCD (e := 2) (.inr (.inr rfl)) hsc ht (h2 hvg)
  | D r =>
    change 4 ≤ r at hc
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ r by omega)
    exact trace_BCD (e := 0) (.inl ⟨rfl,by omega⟩) hsc ht (h2 hvg)
  | G2 => exact trace_G2 hsc ht p hvg
  | F4 => exact trace_F4 hsc ht (h2 fun h => hvg (.inl h)) (h3 fun h => hvg (.inr h))
  | E6 => exact trace_E6 hsc ht (h2 fun h => hvg (.inl h)) (h3 fun h => hvg (.inr h))
  | E7 => exact trace_E7 hsc ht (h2 fun h => hvg (.inl h)) (h3 fun h => hvg (.inr h))
  | E8 =>
    have h5 : p ≠ 5 := fun h => hvg (.inr (.inr h))
    exact trace_E8 hsc ht (h2 fun h => hvg (.inl h)) (h3 fun h => hvg (.inr (.inl h)))
      (by exact_mod_cast hn (show Nat.Prime 5 by decide) h5)

end AlgebraicGeometry.GroupScheme
