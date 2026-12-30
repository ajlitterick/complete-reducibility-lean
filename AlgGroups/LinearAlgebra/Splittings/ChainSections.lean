import AlgGroups.LinearAlgebra.Splittings.ChainGraded
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The pointwise test and the actual step quotients -/

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}

/-- Adjacent cuts after including the two endpoints. -/
structure FlagInterval (F : Set (Submodule R V)) (U W : Submodule R V) : Prop where
  lower : U ∈ insert ⊥ F
  upper : W ∈ insert ⊤ F
  lt : U < W
  maximal : ∀ Y ∈ F, Y < W → Y ≤ U

theorem exists_flagInterval (h : F.Finite) (hc : IsChain (· ≤ ·) F)
    {x : V} (hx : x ≠ 0) : ∃ U W, FlagInterval F U W ∧ x ∈ W ∧ x ∉ U := by
  obtain ⟨W,⟨hw,hm⟩,hmin⟩ := ((h.insert ⊤).sep fun W => x ∈ W).exists_minimal
    ⟨⊤,.inl rfl,mem_top⟩
  obtain ⟨U,⟨hu,hn⟩,hmax⟩ := ((h.insert ⊥).sep fun U => x ∉ U).exists_maximal
    ⟨⊥,.inl rfl,hx⟩
  have hle : U ≤ W := by
    rcases hu with rfl|hu
    · exact bot_le
    rcases hw with rfl|hw
    · exact le_top
    exact (hc.total hu hw).resolve_right fun h => hn (h hm)
  refine ⟨U,W,⟨hu,hw,lt_of_le_of_ne hle (fun e => hn (e.ge hm)),?_⟩,hm,hn⟩
  intro Y hy hyw
  have hny : x ∉ Y := fun h => hyw.not_ge (hmin ⟨.inr hy,h⟩ hyw.le)
  exact ((hc.insert (a := ⊥) fun _ _ _ => .inl bot_le).total (.inr hy) hu).elim id
    (hmax ⟨.inr hy,hny⟩)

lemma SameGraded.sub_mem (h : SameGraded F f g) (hc : IsChain (· ≤ ·) F)
    (hi : FlagInterval F U W) {x : V} (hx : x ∈ W) : f x - g x ∈ U := by
  by_cases hx' : x = 0
  · simp [hx']
  obtain ⟨Y,hy,hn,hm⟩ := h x hx'
  rcases hy with rfl|hy
  · exact (bot_le : (⊥ : Submodule R V) ≤ U) hm
  have hl := ((hc.insert (a := ⊤) fun _ _ _ => .inr le_top).total (.inr hy) hi.upper)
  exact hi.maximal Y hy (lt_of_le_not_ge (hl.resolve_right fun he => hn (he hx))
    fun he => hn (he hx)) hm

lemma PreservesChain.lower (hf : PreservesChain F f) (hu : U ∈ insert ⊥ F) :
    ∀ x ∈ U, f x ∈ U := by
  rcases hu with rfl|hu
  · intro x hx
    rw [show x = 0 from hx,map_zero]
    exact zero_mem _
  exact hf _ hu

lemma PreservesChain.upper (hf : PreservesChain F f) (hu : U ∈ insert ⊤ F) :
    ∀ x ∈ U, f x ∈ U := by
  rcases hu with rfl|hu
  · exact fun _ _ => mem_top
  exact hf _ hu

/-- The induced endomorphism of W/U. -/
def FlagInterval.onQuotient (hi : FlagInterval F U W) (hf : PreservesChain F f) :
    Module.End R (W ⧸ U.comap W.subtype) :=
  (U.comap W.subtype).mapQ _ (f.restrict (p := W) (q := W) (hf.upper hi.upper))
    (fun x hx => hf.lower hi.lower x.val hx)

lemma FlagInterval.onQuotient_mk (hi : FlagInterval F U W)
    (hf : PreservesChain F f) (x : W) :
    hi.onQuotient hf (Quotient.mk x) = Quotient.mk (⟨f x,hf.upper hi.upper x x.property⟩ : W) :=
  rfl

theorem FlagInterval.onQuotient_eq_iff (hi : FlagInterval F U W)
    (hf : PreservesChain F f) (hg : PreservesChain F g) :
    hi.onQuotient hf = hi.onQuotient hg ↔ ∀ x ∈ W, f x - g x ∈ U := by
  constructor
  · intro h x hx
    have he := DFunLike.congr_fun h (Quotient.mk (⟨x,hx⟩ : W))
    rw [onQuotient_mk,onQuotient_mk,Quotient.eq] at he
    exact he
  intro h
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (U.comap W.subtype).mkQ_surjective x
  rw [mkQ_apply,onQuotient_mk,onQuotient_mk,Quotient.eq]
  exact h _ y.property

theorem sameGraded_iff_onQuotient (h : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hf : PreservesChain F f) (hg : PreservesChain F g) :
    SameGraded F f g ↔ ∀ U W (hi : FlagInterval F U W), hi.onQuotient hf = hi.onQuotient hg := by
  refine ⟨fun e _ _ hi => (hi.onQuotient_eq_iff hf hg).mpr fun _ hx => e.sub_mem hc hi hx,?_⟩
  intro he x hx
  obtain ⟨U,W,hi,hm,hn⟩ := exists_flagInterval h hc hx
  exact ⟨U,hi.lower,hn,(hi.onQuotient_eq_iff hf hg).mp (he U W hi) x hm⟩

end Submodule
