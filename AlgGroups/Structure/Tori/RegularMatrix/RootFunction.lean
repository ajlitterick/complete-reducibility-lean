import AlgGroups.RootData.Bases
import AlgGroups.Structure.RootDatum.RootDatumBridge

/-! # A nonvanishing additive function on roots

A root can be divisible in the character lattice. Work in the root
lattice where each root is part of an integral basis, then extend the
function to the character lattice by choosing representatives of cosets.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.StableTorus

section Lattice

variable {M N κ : Type*} [AddCommGroup M] [AddCommGroup N] [Finite κ]
  (P : RootDatum κ M N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

omit [Finite κ] [P.IsCrystallographic] [P.IsReduced] in
private theorem on_cosets (h : P.rootSpan ℤ →ₗ[ℤ] ℤ) :
    ∃ f : M → ℤ, ∀ (i : κ) x, f (x + P.root i) = f x + h (P.rootSpanMem ℤ i) := by
  let S := (P.rootSpan ℤ).toAddSubgroup
  let q := QuotientAddGroup.mk' S
  let r : M → P.rootSpan ℤ := fun x => ⟨-(q x).out + x,(QuotientAddGroup.eq (s := S) (a := (q x).out) (b := x)).mp (Quotient.out_eq _)⟩
  refine ⟨fun x => h (r x),fun i x => ?_⟩
  have he : q (P.root i) = 0 :=
    (QuotientAddGroup.eq_zero_iff (N := S) _).mpr (P.rootSpanMem ℤ i).property
  rw [← map_add]
  apply congrArg h
  apply Subtype.ext
  change -(q (x + P.root i)).out + (x + P.root i) =
    (-(q x).out + x) + P.root i
  rw [map_add,he,add_zero,add_assoc]

include b in
private theorem detect_root (i : κ) :
    ∃ (f : M → ℤ) (c : κ → ℤ), (∀ j x, f (x + P.root j) = f x + c j) ∧ c i = 1 := by
  let p := fun i => ∃ (f : M → ℤ) (c : κ → ℤ),
    (∀ j x, f (x + P.root j) = f x + c j) ∧ c i = 1
  have step (i j : κ) (h : p i) : p (P.reflectionPerm j i) := by
    obtain ⟨f,c,hf,hc⟩ := h
    exact ⟨f ∘ P.reflection j,c ∘ P.reflectionPerm j,
      fun l x => by simp only [Function.comp_apply,map_add,← P.root_reflectionPerm,hf],
      by rw [Function.comp_apply,P.reflectionPerm_self,hc]⟩
  apply RootPairing.Base.induction_reflect (b := b) i (p := p)
    (fun l h => step l l h) _ (fun l j h _ => step l j h)
  intro j hj
  let y : b.support := ⟨j,hj⟩
  let h := b.toWeightBasisInt.coord y
  obtain ⟨f,hf⟩ := on_cosets P h
  refine ⟨f,fun l => h (P.rootSpanMem ℤ l),hf,?_⟩
  have he : P.rootSpanMem ℤ j = b.toWeightBasisInt y :=
    Subtype.ext (b.coe_toWeightBasisInt_apply y).symm
  dsimp only
  rw [he]
  simp [h,Module.Basis.coord_apply]

include b in
private theorem avoid_roots (k : Type u) [Field k] [Infinite k] (S : Finset κ) :
    ∃ (f : M → k) (c : κ → k), (∀ j x, f (x + P.root j) = f x + c j) ∧ ∀ i ∈ S, c i ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,fun _ _ => by simp,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨f,c,hf,hc⟩ := ih
    obtain ⟨g,d,hg,hd⟩ := detect_root P b i
    obtain ⟨a,ha⟩ := (Set.finite_range (fun j : κ => -c j / (d j : k))).exists_notMem
    refine ⟨fun x => f x + a * g x,fun j => c j + a * d j,fun j x => ?_,fun j hj h => ?_⟩
    · dsimp only
      rw [hf,hg,Int.cast_add]
      ring
    · have he : a * d j = -c j := eq_neg_of_add_eq_zero_right h
      by_cases hz : (d j : k) = 0
      · rw [hz,mul_zero] at he
        rcases Finset.mem_insert.mp hj with rfl | h'
        · simp [hd] at hz
        · exact hc j h' (neg_eq_zero.mp he.symm)
      · exact ha ⟨j,((eq_div_iff hz).mpr he).symm⟩

end Lattice

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A]
  (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hr : IsReductive k (Spec[k] A)) (ht : IsMaxTorusIdeal k A I)

include hr in
theorem regular_function :
    ∃ (f : CharLattice k I → k) (c : rootSet I ht.isTorus → k),
      (∀ α x, f (x + α.val) = f x + c α) ∧ ∀ α, c α ≠ 0 := by
  classical
  have := moduleFinite_charLattice I ht.isTorus
  have := finite_rootSet_subtype I ht
  let P := reductiveRootDatum I hr ht
  have : P.IsReduced := isReduced_reductiveRootDatum I hr ht
  have : P.IsCrystallographic := isCrystallographic_reductiveRootDatum I hr ht
  obtain ⟨b⟩ := nonempty_base_of_rootDatum P
  have := Fintype.ofFinite (rootSet I ht.isTorus)
  obtain ⟨f,c,h,hc⟩ := avoid_roots P b k Finset.univ
  exact ⟨f,c,h,fun α => hc α (Finset.mem_univ _)⟩

end AlgebraicGeometry.GroupScheme.StableTorus
