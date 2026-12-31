import ReductiveReps.Separability.TraceModule
import ReductiveReps.SmallModules.TypeB2
import ReductiveReps.SmallModules.TypeBCD
import ReductiveReps.SmallModules.TypeE
import ReductiveReps.SmallModules.TypeF4
import ReductiveReps.SmallModules.TypeG2

/-! # Natural and exceptional modules with nondegenerate trace form

Extract the trace modules established by the small-module calculations.
In the exceptional types the two numerical factors in the Gram
calculation involve only the bad primes. -/

open CategoryTheory AlgebraicGeometry WithConv IntVector
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

theorem trace_BCD {n : ℕ} {e : ℤ} (he : e = 0 ∧ 1 ≤ n ∨ e = 1 ∨ e = 2)
    (hsc : IsSimplyConnected I hred hT)
    (ht : IsOfDynkinType I hred hT (typeBCD e (n + 3))) (h2 : (2 : k) ≠ 0) :
    HasTraceModule k A := by
  obtain ⟨_,b,Y,hb,hf,hrk⟩ := exists_isCoordBCD_of_isSimplyConnected he hsc ht
  obtain ⟨m,σ,ε,hσ⟩ := hb.exists_isNatural (he.imp_left And.left) hf hrk
  exact ⟨m,σ,hσ.rational,hσ.nondegenerate hb h2⟩

theorem trace_B2 (hsc : IsSimplyConnected I hred hT)
    (ht : IsOfDynkinType I hred hT (.B 2)) (p : ℕ) [Fact p.Prime] [CharP k p] (hp : p ≠ 2) :
    HasTraceModule k A := by
  obtain ⟨b,α,hb,hf⟩ := exists_c2Base hsc ht
  obtain ⟨m,σ,_,hσ,_,_,_,_,hnd,_⟩ := c2_natural hb hf p hp
  exact ⟨m,σ,hσ,hnd⟩

theorem trace_G2 (hsc : IsSimplyConnected I hred hT)
    (ht : IsOfDynkinType I hred hT .G2) (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hvg : SimpleDynkinType.G2.IsVeryGoodChar p) : HasTraceModule k A := by
  obtain ⟨b,i,j,h⟩ := ht.exists_isG2
  have h5 : 5 ≤ p := (eq_three_or_five_le hp.1 (fun e => hvg (.inl e))).resolve_left
    (fun e => hvg (.inr e))
  obtain ⟨m,σ,hσ,_,_,hnd,_⟩ := g2_natural h hsc.isSemisimpleGroup p h5
  exact ⟨m,σ,hσ,hnd⟩

omit [IsAlgClosed k] in
private theorem trace_12 (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) : (12 : k) ≠ 0 := by
  rw [show (12 : k) = 2 * (2 * 3) by norm_num]
  exact mul_ne_zero h2 (mul_ne_zero h2 h3)

omit [IsAlgClosed k] in
private theorem trace_24 (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) : (24 : k) ≠ 0 := by
  rw [show (24 : k) = 2 * 12 by norm_num]
  exact mul_ne_zero h2 (trace_12 h2 h3)

theorem trace_F4 (hsc : IsSimplyConnected I hred hT) (ht : IsOfDynkinType I hred hT .F4)
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) : HasTraceModule k A := by
  obtain ⟨b,a,hb⟩ := exists_isLabelled_F4 ht
  obtain ⟨m,σ,hσ,hnd,_⟩ := hb.exists_form validF4 hsc.isSemisimpleGroup
    (.of_isSimplyConnected hsc) isOrbitF4
    (by norm_num; exact trace_24 h2 h3)
    (by rw [show datF4.d = 1 from rfl]; norm_num; exact trace_12 h2 h3)
  exact ⟨m,σ,hσ,hnd⟩

theorem trace_E6 (hsc : IsSimplyConnected I hred hT) (ht : IsOfDynkinType I hred hT .E6)
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) : HasTraceModule k A := by
  obtain ⟨b,a,hb⟩ := exists_isLabelled_E6 ht
  have h18 : (18 : k) ≠ 0 := by
    rw [show (18 : k) = 2 * (3 * 3) by norm_num]
    exact mul_ne_zero h2 (mul_ne_zero h3 h3)
  obtain ⟨m,σ,hσ,hnd,_⟩ := hb.exists_form validE6 hsc.isSemisimpleGroup
    (.of_isSimplyConnected hsc) isOrbitE6
    (by norm_num; exact trace_12 h2 h3)
    (by rw [show datE6.d = 3 from rfl]; norm_num; exact h18)
  exact ⟨m,σ,hσ,hnd⟩

theorem trace_E7 (hsc : IsSimplyConnected I hred hT) (ht : IsOfDynkinType I hred hT .E7)
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) : HasTraceModule k A := by
  obtain ⟨b,a,hb⟩ := exists_isLabelled_E7 ht
  obtain ⟨m,σ,hσ,hnd,_⟩ := hb.exists_form validE7 hsc.isSemisimpleGroup
    (.of_isSimplyConnected hsc) isOrbitE7
    (by norm_num; exact trace_24 h2 h3)
    (by rw [show datE7.d = 2 from rfl]; norm_num; exact trace_24 h2 h3)
  exact ⟨m,σ,hσ,hnd⟩

theorem trace_E8 (hsc : IsSimplyConnected I hred hT) (ht : IsOfDynkinType I hred hT .E8)
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (h5 : (5 : k) ≠ 0) : HasTraceModule k A := by
  obtain ⟨b,a,hb⟩ := exists_isLabelled_E8 ht
  have h60 : (60 : k) ≠ 0 := by
    rw [show (60 : k) = 12 * 5 by norm_num]
    exact mul_ne_zero (trace_12 h2 h3) h5
  have h120 : (120 : k) ≠ 0 := by
    rw [show (120 : k) = 2 * 60 by norm_num]
    exact mul_ne_zero h2 h60
  obtain ⟨m,σ,hσ,hnd,_⟩ := hb.exists_form validE8 hsc.isSemisimpleGroup
    (.of_isSimplyConnected hsc) isOrbitE8
    (by norm_num; exact h120)
    (by rw [show datE8.d = 1 from rfl]; norm_num; exact h60)
  exact ⟨m,σ,hσ,hnd⟩

end AlgebraicGeometry.GroupScheme
