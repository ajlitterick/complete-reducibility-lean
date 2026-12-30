import AlgGroups.LinearAlgebra.Flags.ChainExtension
import Mathlib.LinearAlgebra.Projection

/-! # Maps inducing the identity on each step quotient of a filtration -/

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}

/-- Stepwise containment suffices, even for singular endomorphisms. -/
def PreservesChain (F : Set (Submodule R V)) (a : V →ₗ[R] V) : Prop :=
  ∀ U ∈ F, ∀ x ∈ U, a x ∈ U

/-- For filtration-preserving maps, equality on the step quotients. -/
def SameGraded (F : Set (Submodule R V)) (a b : V →ₗ[R] V) : Prop :=
  ∀ x, x ≠ 0 → ∃ U ∈ insert ⊥ F, x ∉ U ∧ a x - b x ∈ U

variable {a b c : V →ₗ[R] V}

lemma SameGraded.refl (F : Set (Submodule R V)) (a : V →ₗ[R] V) : SameGraded F a a :=
  fun x hx => ⟨⊥,.inl rfl,hx,by simp⟩

lemma SameGraded.symm (ha : SameGraded F a b) : SameGraded F b a := by
  intro x hx
  obtain ⟨U,hu,hn,hm⟩ := ha x hx
  exact ⟨U,hu,hn,by simpa using U.neg_mem hm⟩

lemma SameGraded.trans (ha : SameGraded F a b) (hb : SameGraded F b c)
    (hc : IsChain (· ≤ ·) F) : SameGraded F a c := by
  intro x hx
  obtain ⟨U,hu,hn,hm⟩ := ha x hx
  obtain ⟨W,hw,hn',hm'⟩ := hb x hx
  rcases (hc.insert (a := ⊥) fun _ _ _ => .inl bot_le).total hu hw with h|h
  · exact ⟨W,hw,hn',by simpa using W.add_mem (h hm) hm'⟩
  exact ⟨U,hu,hn,by simpa using U.add_mem hm (h hm')⟩

lemma SameGraded.comp_left (h : SameGraded F a b) (hf : PreservesChain F f) :
    SameGraded F (f.comp a) (f.comp b) := by
  intro x hx
  obtain ⟨U,hu,hn,hm⟩ := h x hx
  refine ⟨U,hu,hn,?_⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← map_sub]
  rcases hu with rfl|hu
  · rw [show a x - b x = 0 from hm,map_zero]
    exact zero_mem _
  exact hf U hu _ hm

lemma SameGraded.comp_right (h : SameGraded F a b) (hf : PreservesChain F f) :
    SameGraded F (a.comp f) (b.comp f) := by
  intro x hx
  by_cases he : f x = 0
  · exact ⟨⊥,.inl rfl,hx,by simp [he]⟩
  obtain ⟨U,hu,hn,hm⟩ := h (f x) he
  refine ⟨U,hu,?_,hm⟩
  rcases hu with rfl|hu
  · exact hx
  exact mt (hf U hu x) hn

/-- A nonzero vector is changed by a vector in a strictly earlier
step of the filtration. Neither finite rank nor freeness is required. -/
def UnitriangularOn (F : Set (Submodule R V)) (f : V →ₗ[R] V) : Prop :=
  ∀ x, x ≠ 0 → ∃ U ∈ insert ⊥ F, x ∉ U ∧ f x - x ∈ U

lemma UnitriangularOn.id (F : Set (Submodule R V)) :
    UnitriangularOn F (LinearMap.id : V →ₗ[R] V) := by
  intro x hx
  exact ⟨⊥,.inl rfl,hx,by simp⟩

lemma UnitriangularOn.mono (hf : UnitriangularOn F f) (hd : F ⊆ D) :
    UnitriangularOn D f := by
  intro x hx
  obtain ⟨U,hu,hn,hm⟩ := hf x hx
  exact ⟨U,Set.insert_subset_insert hd hu,hn,hm⟩

lemma UnitriangularOn.injective (hf : UnitriangularOn F f) : Function.Injective f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra he
  obtain ⟨U,_,hn,hm⟩ := hf x he
  rw [hx,zero_sub] at hm
  exact hn (U.neg_mem_iff.mp hm)

lemma UnitriangularOn.mem_iff (hf : UnitriangularOn F f)
    (hc : IsChain (· ≤ ·) F) (hu : U ∈ F) (x : V) : f x ∈ U ↔ x ∈ U := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨W,hw,hn,hm⟩ := hf x hx
  rcases (show W ≤ U ∨ U ≤ W from hw.elim (fun h => .inl (h ▸ bot_le))
    fun h => hc.total h hu) with h|h
  · exact ⟨fun h' => by simpa using U.sub_mem h' (h hm),
      fun h' => by simpa using U.add_mem (h hm) h'⟩
  exact ⟨fun h' => (hn (by simpa using W.sub_mem (h h') hm)).elim,
    fun h' => (hn (h h')).elim⟩

lemma UnitriangularOn.difference (hf : UnitriangularOn F f)
    (hg : UnitriangularOn F g) (hc : IsChain (· ≤ ·) F) {x : V} (hx : x ≠ 0) :
    ∃ U ∈ insert ⊥ F, x ∉ U ∧ f x - g x ∈ U := by
  have hl : SameGraded F f LinearMap.id := hf
  have hr : SameGraded F g LinearMap.id := hg
  exact (hl.trans hr.symm hc) x hx

lemma UnitriangularOn.comp (hg : UnitriangularOn F g)
    (hf : UnitriangularOn F f) (hc : IsChain (· ≤ ·) F) :
    UnitriangularOn F (g.comp f) := by
  have hl : SameGraded F f LinearMap.id := hf
  have hr : SameGraded F g LinearMap.id := hg
  have ht : PreservesChain F f := fun _ hu x => (hf.mem_iff hc hu x).mpr
  exact (hr.comp_right ht).trans hl hc

end Submodule
