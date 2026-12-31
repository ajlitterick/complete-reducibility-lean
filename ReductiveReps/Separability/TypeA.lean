import ReductiveReps.Separability.TraceGram
import ReductiveReps.SmallModules.TypeA

/-! # The natural trace form in type A

The diagonal value on a simple coroot can vanish in characteristic
two. Instead, use a fundamental weight to see that the differential
of the coroot is nonzero, then pair it with the whole toral Lie algebra. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
local notation:max "L" => PointDerivation k A
local notation:max "H" => pointDerivationKill (k := k) I

/-- In type A, the natural module works whenever p does not divide r+1,
including characteristic two. -/
theorem trace_A (p : ℕ) [CharP k p] {r : ℕ} (hp : ¬ p ∣ r+1)
    (hsc : IsSimplyConnected I hred hT) (ht : IsOfDynkinType I hred hT (.A r)) :
    HasTraceModule k A := by
  classical
  obtain ⟨b,a,hb⟩ := exists_isChainA ht
  have hf : HasFundamental b := .of_isSimplyConnected hsc
  obtain ⟨ω,hω⟩ := hf fun i => if ∃ t : Fin r, a t = i.1 ∧ t.val = 0 then 1 else 0
  obtain ⟨d,σ,ε,hσ⟩ := hb.exists_isNatural p hp (hb.finrank_charLattice hsc) (ω := ω) fun t => by
    rw [hω ⟨a t,(hb.mem_support _).2 ⟨t,rfl⟩⟩]
    refine if_congr ⟨?_,fun h => ⟨t,rfl,h⟩⟩ rfl rfl
    rintro ⟨t',h1,h2⟩
    rwa [← hb.injective h1]
  obtain ⟨m,y,hm,hd⟩ := hσ.gram
  exact ⟨d,σ,hσ.rational,trace_nondegenerate b hf hσ.rational y hm
    (by simp only [hσ.wtGram_eq]; exact hd)⟩

end AlgebraicGeometry.GroupScheme
