import AlgGroups.LinearAlgebra.Splittings.ChainUnitriangular
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-! # A common nilpotence bound for all strictly lowering endomorphisms -/

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}

/-- Number of flag steps still missing a vector. -/
noncomputable def missing (F : Set (Submodule R V)) (x : V) : ℕ :=
  {U ∈ F | x ∉ U}.ncard

lemma SameGraded.drop (h : SameGraded F f g) (hf : F.Finite) (hc : IsChain (· ≤ ·) F)
    {x : V} (hne : f x - g x ≠ 0) : missing F (f x - g x) < missing F x := by
  obtain ⟨U,hu,hn,hm⟩ := h x (fun he => hne (by simp [he]))
  rcases hu with rfl|hu
  · exact (hne hm).elim
  apply Set.ncard_lt_ncard _ (hf.sep _)
  constructor
  · rintro W ⟨hw,hnot⟩
    exact ⟨hw,fun hx => (hc.total hu hw).elim (fun h => hnot (h hm)) (fun h => hn (h hx))⟩
  exact fun hi => (hi (show U ∈ {U ∈ F | x ∉ U} from ⟨hu,hn⟩)).2 hm

/-- Each surviving factor uses up at least one step. -/
theorem length_le_of_prod_ne_zero (hf : F.Finite) (hc : IsChain (· ≤ ·) F)
    (l : List (Module.End R V)) (hl : ∀ a ∈ l, SameGraded F a 0)
    (x : V) (hx : l.prod x ≠ 0) :
    l.length + missing F (l.prod x) ≤ missing F x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons,mul_apply_eq_comp] at hx ⊢
    have hi := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      (fun he => hx (by rw [he,map_zero]))
    have ha := (hl a (List.mem_cons_self ..)).drop hf hc (x := l.prod x)
      (by simpa using hx)
    rw [LinearMap.zero_apply,sub_zero] at ha
    rw [List.length_cons]
    omega

theorem prod_eq_zero_of_length (hf : F.Finite) (hc : IsChain (· ≤ ·) F)
    (l : List (Module.End R V)) (hl : ∀ a ∈ l, SameGraded F a 0)
    (hn : F.ncard < l.length) : l.prod = 0 := by
  apply LinearMap.ext
  intro x
  by_contra he
  have h := length_le_of_prod_ne_zero hf hc l hl x he
  have hu : missing F x ≤ F.ncard := Set.ncard_le_ncard (Set.sep_subset _ _) hf
  omega

theorem SameGraded.pow_sub (h : SameGraded F f g) (hf : F.Finite) (hc : IsChain (· ≤ ·) F) :
    ((f - g : Module.End R V) ^ (F.ncard + 1)) = 0 := by
  rw [← List.prod_replicate]
  apply prod_eq_zero_of_length hf hc _ _ (by simp)
  intro a ha
  obtain rfl := (List.mem_replicate.mp ha).2
  simpa only [SameGraded,LinearMap.sub_apply,LinearMap.zero_apply,sub_zero] using h

theorem UnitriangularOn.bijective (h : UnitriangularOn F f) (hf : F.Finite)
    (hc : IsChain (· ≤ ·) F) : Function.Bijective f := by
  have hi : SameGraded F f (1 : Module.End R V) := h
  have hn : IsNilpotent (f - 1 : Module.End R V) := ⟨_,hi.pow_sub hf hc⟩
  have hu := hn.isUnit_add_one
  rw [sub_add_cancel] at hu
  exact (Module.End.isUnit_iff f).mp hu

end Submodule
