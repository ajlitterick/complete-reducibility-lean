import AlgGroups.LinearAlgebra.Splittings.ChainCoordinates
import AlgGroups.LinearAlgebra.Flags.AdaptedFlag
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Linear coordinates and the number of invariant splittings -/

namespace Submodule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}
    {S : Set (Module.End R V)}

/-- The equations for n are linear. Composition corresponds to
multiplication of 1+n and need not be addition of coordinates. -/
def loweringSpace (hc : IsChain (· ≤ ·) F) (S : Set (Module.End R V)) :
    Submodule R (Module.End R V) where
  carrier := loweringMaps F S
  zero_mem' := ⟨.refl _ _,fun _ _ => by simp⟩
  add_mem' := by
    intro f g hf hg
    constructor
    · intro x hx
      obtain ⟨U,hu,hn,hm⟩ := hf.1 x hx
      obtain ⟨W,hw,hn',hm'⟩ := hg.1 x hx
      rw [LinearMap.zero_apply,sub_zero] at hm hm' ⊢
      rcases (hc.insert (a := ⊥) fun _ _ _ => .inl bot_le).total hu hw with h|h
      · exact ⟨W,hw,hn',W.add_mem (h hm) hm'⟩
      exact ⟨U,hu,hn,U.add_mem hm (h hm')⟩
    intro a ha
    rw [LinearMap.add_comp,LinearMap.comp_add,hf.2 a ha,hg.2 a ha]
  smul_mem' := by
    intro r f hf
    constructor
    · intro x hx
      obtain ⟨U,hu,hn,hm⟩ := hf.1 x hx
      rw [LinearMap.zero_apply,sub_zero] at hm ⊢
      exact ⟨U,hu,hn,U.smul_mem r hm⟩
    intro a ha
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul]
    exact congrArg (r • ·) (DFunLike.congr_fun (hf.2 a ha) x)

theorem invariantSplittings_eq_singleton_iff
    (h : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hs : ∀ a ∈ S, PreservesChain F a) (hd : D ∈ invariantSplittings F S) :
    invariantSplittings F S = {D} ↔ loweringSpace hc S = ⊥ := by
  have hu := invariantSplittings_subsingleton_iff h hc hs hd
  constructor
  · intro he
    exact bot_unique fun n hn => show n = 0 from hu.mp (he.symm ▸ Set.subsingleton_singleton) n hn
  intro he
  have ht := hu.mpr (fun _ hn => he.le hn)
  exact Set.ext fun _ => ⟨fun hy => ht hy hd,fun hy => (Set.mem_singleton_iff.mp hy).symm ▸ hd⟩

section Field

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M] [Module.Finite k M]
    {T : Set (Module.End k M)} {C A : Set (Submodule k M)}

/-- For a finite field of order q the number of invariant splittings
is either zero or a power of q with exponent the dimension of the
space of strictly lowering maps in the commutant. -/
theorem card_invariantSplittings (hc : IsChain (· ≤ ·) C)
    (ht : ∀ a ∈ T, PreservesChain C a) (ha : A ∈ invariantSplittings C T) :
    Nat.card (invariantSplittings C T) =
      Nat.card k ^ Module.finrank k (loweringSpace hc T) := by
  rw [← Nat.card_congr (splittingCoordinates (chain_finite hc) hc ht ha)]
  exact Module.natCard_eq_pow_finrank (V := loweringSpace hc T) (K := k)

end Field

end Submodule
