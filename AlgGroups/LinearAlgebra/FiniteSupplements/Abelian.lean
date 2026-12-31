import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SchurZassenhaus

/-! # Finite lifts in abelian extensions used in Brion’s theorem

Abelian lifting step for Brion 1.1 in GLR Lemma 3.1.
-/
open Subgroup MulAction MulOpposite Subgroup.leftTransversals
open scoped IsMulCommutative

namespace AlgebraicGeometry.GroupScheme
variable {G : Type*} [Group G]

def MeetsCosets (H S : Subgroup G) : Prop := ∀ g : G, ∃ s ∈ S, g⁻¹ * s ∈ H

private theorem finite_reps (H : Subgroup G) [H.FiniteIndex] [IsMulCommutative H]
    (L : Subgroup G) (hl : MeetsCosets H L)
    (ht : ∀ x ∈ L, x ∈ H → IsOfFinOrder x) :
    ∃ S : Subgroup G, Finite S ∧ MeetsCosets H S := by
  classical
  have hs : ∀ q : G ⧸ H, ∃ x ∈ L, (x : G ⧸ H) = q := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x,hx,h⟩ := hl g
    exact ⟨x,hx,(QuotientGroup.eq.mpr h).symm⟩
  choose r hr he using hs
  let S := Subgroup.closure (Set.range r)
  have hsl : S ≤ L := (Subgroup.closure_le _).mpr (Set.range_subset_iff.mpr hr)
  let T := H.subgroupOf S
  have : Finite (Set.range r) := Set.finite_range r
  have : Group.FG S := inferInstanceAs (IsMulFG (Subgroup.closure (Set.range r)))
  have : T.FiniteIndex := inferInstanceAs (H.subgroupOf S).FiniteIndex
  have : IsMulFG T := Subgroup.fg_of_index_ne_zero T
  have : IsMulCommutative T := ⟨⟨fun a b => Subtype.ext (Subtype.ext
    (congrArg (fun z : H => z.val) (mul_comm (⟨a.val.val,a.property⟩ : H) ⟨b.val.val,b.property⟩)))⟩⟩
  have hfin : Finite T := by
    apply CommGroup.finite_of_fg_isMulTorsion
    intro x
    obtain ⟨n,hn,hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht x.val.val (hsl x.val.property) x.property)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext (Subtype.ext hx)⟩
  exact ⟨S,(finite_iff_finite_and_finiteIndex T).mpr ⟨hfin,inferInstance⟩,fun g =>
    ⟨r g,Subgroup.subset_closure (Set.mem_range_self _),QuotientGroup.eq.mp (he g).symm⟩⟩

/-- For the divisible case the transversal stabiliser meets each coset.
Its intersection with the kernel is killed by the index. -/
theorem lift_abelian (H : Subgroup G) [H.Normal] [H.FiniteIndex] [IsMulCommutative H]
    (h : IsMulTorsion H ∨ Function.Surjective fun x : H => x ^ H.index) :
    ∃ S : Subgroup G, Finite S ∧ MeetsCosets H S := by
  rcases h with ht | hd
  · refine finite_reps H ⊤ (fun g => ⟨g,trivial,by simp⟩) ?_
    intro x _ hx
    obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht ⟨x,hx⟩)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,congrArg Subtype.val he⟩
  have trans : ∀ α β : H.QuotientDiff, ∃ h : H, (h : G) • α = β := by
    intro α β
    refine Quotient.inductionOn α (fun a => Quotient.inductionOn β fun b => ?_)
    obtain ⟨x,hx⟩ := hd (diff (MonoidHom.id H) b a)
    dsimp only at hx
    refine ⟨x,Quotient.sound' ?_⟩
    change diff (MonoidHom.id H) (op ((x⁻¹ : H) : G) • a) b = 1
    rw [← diff_inv,smul_diff',inv_pow,hx,mul_inv_cancel,inv_one]
  let α : H.QuotientDiff := default
  apply finite_reps H (stabilizer G α)
  · intro g
    obtain ⟨x,hx⟩ := trans α (g⁻¹ • α)
    exact ⟨g * x,mem_stabilizer_iff.mpr (by rw [mul_smul,hx,smul_inv_smul]),
      by rw [inv_mul_cancel_left]; exact x.property⟩
  · intro x hx hxH
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨H.index,index_pos,?_⟩
    let y : H := ⟨x,hxH⟩
    suffices ∀ a : H.QuotientDiff, (y : G) • a = a → y ^ H.index = 1 from
      congrArg Subtype.val (this α (mem_stabilizer_iff.mp hx))
    intro a
    refine Quotient.inductionOn a fun b hb => ?_
    have e : diff (MonoidHom.id H) (op ((y⁻¹ : H) : G) • b) b = 1 := Quotient.exact' hb
    rwa [← diff_inv,smul_diff',diff_self,one_mul,inv_pow,inv_inv] at e

end AlgebraicGeometry.GroupScheme
