import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Maps

/-! # Finite detection of simultaneous equations -/

universe u v w

namespace AffineDynamics

/-- Over a Noetherian coefficient ring, finitely many of the original
equations suffice, uniformly for all evaluations, even into rings with
nilpotents. The empty index type is allowed. -/
theorem finite_tests {R : Type u} [CommRing R] [IsNoetherianRing R]
    {ι : Type v} (f : ι → R) :
    ∃ S : Finset ι, ∀ {T : Type w} [CommRing T] (g : R →+* T),
      (∀ i ∈ S, g (f i) = 0) ↔ ∀ i, g (f i) = 0 := by
  classical
  obtain ⟨s,hs,he⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (Set.range f)).mp
      (IsNoetherian.noetherian _)
  choose i hi using fun a : s => hs a.property
  refine ⟨Finset.univ.image i,fun {T} _ g => ⟨fun h => ?_,fun h a _ => h a⟩⟩
  have hle : Submodule.span R (Set.range f) ≤ RingHom.ker g := by
    rw [he,Submodule.span_le]
    intro a ha
    rw [SetLike.mem_coe,RingHom.mem_ker,← show f (i ⟨a,ha⟩) = a from hi _]
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact fun a => hle (Submodule.subset_span (Set.mem_range_self a))

end AffineDynamics
