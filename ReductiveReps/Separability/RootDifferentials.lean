import AlgGroups.RootData.DatumPrimes
import AlgGroups.Structure.Isogeny.Root
import ReductiveReps.HighestWeight.LieAction

/-! # Differentials of roots in very good characteristic

For a semisimple simple group, vanishing on the differentials of the
roots implies vanishing on every character. The determinant bound for
the torsion of the root quotient makes the argument work in positive
characteristic. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]

private theorem addHom_zero {Ix X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite Ix]
    [DecidableEq Ix] {P : RootDatum Ix X Y} (b : P.Base) (p : ℕ) [CharP k p]
    (hnd : ¬ p ∣ b.cartanMatrix.det.natAbs)
    (ht : TorusIndependenceSemisimple.RootSpanTorsion P)
    (d : X →+ k) (hd : ∀ i, d (P.root i) = 0) (x : X) : d x = 0 := by
  have hker : P.rootSpan ℤ ≤ LinearMap.ker d.toIntLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hd i
  let T := AddCommGroup.torsion (X ⧸ P.rootSpan ℤ)
  obtain ⟨hfin,hdvd⟩ := card_torsion_rootQuot_dvd_det b
  have hn : (Nat.card T : k) ≠ 0 :=
    fun he => hnd (((CharP.cast_eq_zero_iff k p _).mp he).trans hdvd)
  have hx : Submodule.Quotient.mk x ∈ T := by
    obtain ⟨a, ha, hax⟩ := ht x
    refine isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨a,ha,?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hax
  have hmx : Nat.card T • x ∈ P.rootSpan ℤ := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨_, hx⟩ : T)))
  have hz : d (Nat.card T • x) = 0 := hker hmx
  rw [map_nsmul,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn

variable {A : Type u} [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

theorem eq_zero_of_droots (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (hss : IsSemisimpleGroup I hred hT) {t : SimpleDynkinType} (hc : t.IsCanonical)
    (ht : IsOfDynkinType I hred hT t) (hvg : t.IsVeryGoodChar p)
    {D : PointDerivation k A} (hD : D ∈ pointDerivationKill (k := k) I)
    (hd : ∀ α ∈ rootSet I hT.isTorus, dchar I α D = 0) : D = 0 := by
  classical
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  have : Fintype (rootSet I hT.isTorus) := Fintype.ofFinite _
  have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  obtain ⟨b,e,he⟩ := ht
  have hnd : ¬ p ∣ b.cartanMatrix.det.natAbs := by
    have h := (SimpleDynkinType.isVeryGoodChar_iff_isGoodChar_and_not_dvd_det hc
      (.inr hp.1)).mp hvg
    rw [← he,Matrix.det_submatrix_equiv_self] at h
    exact h.2.resolve_left hp.1.ne_zero
  have hss' : TorusIndependenceSemisimple.IsSemisimple (reductiveRootDatum I hred hT) := hss
  exact eq_zero_of_dchar hT.isTorus hD (addHom_zero b p hnd
    (TorusIndependenceSemisimple.rootSpanTorsion_of_semisimple _ hss')
    (dcharHom hD) fun i => hd i.1 i.2)

end AlgebraicGeometry.GroupScheme
