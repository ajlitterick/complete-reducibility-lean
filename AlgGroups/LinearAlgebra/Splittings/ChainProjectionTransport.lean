import AlgGroups.LinearAlgebra.Splittings.ChainSections
import AlgGroups.LinearAlgebra.Splittings.ChainSplittingEquiv

/-! # Changing a splitting inside any subring containing both sets of projections -/

namespace Submodule

open Module

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E : Set (Submodule R V)} {U W Y Z : Submodule R V}
    {B : Subring (End R V)} {f g : End R V}

/-- All the complementary projections for the indicated pair of families
belong to B. This is meaningful over any ring of scalars. -/
def ProjectionsIn (B : Subring (End R V)) (F D : Set (Submodule R V)) : Prop :=
  ∀ U ∈ F, ∀ W ∈ D, ∀ h : IsCompl U W, U.projection W h ∈ B

theorem exists_preceding_step (hf : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hw : W ∈ insert ⊤ F) (hn : W ≠ ⊥) : ∃ U, FlagInterval F U W := by
  obtain ⟨U,⟨hu,hl⟩,hm⟩ := ((hf.insert ⊥).sep fun U => U < W).exists_maximal
    ⟨⊥,.inl rfl,bot_lt_iff_ne_bot.mpr hn⟩
  refine ⟨U,hu,hw,hl,?_⟩
  intro X hx he
  exact ((hc.insert (a := ⊥) fun _ _ _ => .inl bot_le).total (.inr hx) hu).elim id
    (hm ⟨.inr hx,he⟩)

theorem ChangesSplitting.projection (h : ChangesSplitting F D E f) (hc : IsChain (· ≤ ·) F)
    (hu : U ∈ F) (hy : Y ∈ D) (hz : Z ∈ E) (ha : IsCompl U Y) (hb : IsCompl U Z) :
    f * U.projection Y ha = U.projection Z hb * f := by
  apply LinearMap.ext
  intro x
  have hm := (projection_apply_eq_zero_iff hb).mpr
    (h.sends U hu Y hy Z hz ha hb _ (sub_projection_mem ha x))
  rw [map_sub,map_sub,projection_apply_of_mem_left hb
    ((h.unitriangular.mem_iff hc hu _).mpr (projection_apply_mem ha x)),sub_eq_zero] at hm
  exact hm.symm

/-- On a map landing in W one can peel off the last graded piece,
using only the projections at the preceding cut. -/
lemma ChangesSplitting.restrict_formula (h : ChangesSplitting F D E f)
    (hc : IsChain (· ≤ ·) F) (hi : FlagInterval F U W)
    (hu : U ∈ F) (hy : Y ∈ D) (hz : Z ∈ E) (ha : IsCompl U Y) (hb : IsCompl U Z)
    (hg : ∀ x, g x ∈ W) :
    f * g = (f * (U.projection Y ha * g) - U.projection Z hb * g) + g := by
  rw [← mul_assoc,h.projection hc hu hy hz ha hb,mul_assoc,← mul_sub]
  suffices U.projection Z hb * (f * g - g) = f * g - g by rw [this,sub_add_cancel]
  apply LinearMap.ext
  intro x
  have he : SameGraded F f LinearMap.id := h.unitriangular
  exact projection_apply_of_mem_left hb (he.sub_mem hc hi (hg x))

/-- Universally, the canonical transport belongs to the ring generated
by both lists of projections. No division or dimension bound is used. -/
theorem ChangesSplitting.mem_of_projections (h : ChangesSplitting F D E f)
    (hf : F.Finite) (hc : IsChain (· ≤ ·) F) (hd : SplitsChain F D) (he : SplitsChain F E)
    (hp : ProjectionsIn B F D) (hq : ProjectionsIn B F E) : f ∈ B := by
  by_contra hn
  let P (W : Submodule R V) := ∃ g ∈ B, (∀ x, g x ∈ W) ∧ f * g ∉ B
  have htop : P ⊤ := ⟨1,B.one_mem,fun _ => mem_top,by rwa [mul_one]⟩
  obtain ⟨W,⟨hw,g,hg,hr,hn'⟩,hm⟩ :=
    ((hf.insert ⊤).sep P).exists_minimal ⟨⊤,.inl rfl,htop⟩
  have hw' : W ≠ ⊥ := by
    rintro rfl
    have hzero : g = 0 := LinearMap.ext fun x => hr x
    exact hn' (by rw [hzero,mul_zero]; exact B.zero_mem)
  obtain ⟨U,hi⟩ := exists_preceding_step hf hc hw hw'
  rcases hi.lower with rfl|hu
  · have heq : f * g = g := by
      apply LinearMap.ext
      intro x
      have he' : SameGraded F f LinearMap.id := h.unitriangular
      exact sub_eq_zero.mp (show f (g x) - g x = 0 from he'.sub_mem hc hi (hr x))
    exact hn' (heq.symm ▸ hg)
  obtain ⟨Y,hy,ha⟩ := hd.complement _ hu
  obtain ⟨Z,hz,hb⟩ := he.complement _ hu
  have hl : f * (U.projection Y ha * g) ∈ B := by
    by_contra hbad
    exact hi.lt.not_ge (hm ⟨.inr hu,_,B.mul_mem (hp U hu Y hy ha) hg,
      fun x => projection_apply_mem ha (g x),hbad⟩ hi.lt.le)
  apply hn'
  rw [h.restrict_formula hc hi hu hy hz ha hb hr]
  exact B.add_mem (B.sub_mem hl (B.mul_mem (hq U hu Z hz hb) hg)) hg

theorem changeSplitting_mem (hf : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hd : SplitsChain F D) (he : SplitsChain F E)
    (hp : ProjectionsIn B F D) (hq : ProjectionsIn B F E) :
    (changeSplitting hf hc hd he).toLinearMap ∈ B :=
  (changeSplitting_spec hf hc hd he).mem_of_projections hf hc hd he hp hq

end Submodule
