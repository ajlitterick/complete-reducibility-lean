/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Subgroups.SubgroupClass

/-!
# Closed connected subgroups and surjective bialgebra maps

For a surjective bialgebra map `f : A → B` (so `Spec B` is a closed subgroup of `Spec A`) the
pull-back of `k`-points `kPointsPullHom f` carries closed connected subgroups of `B(k)` to closed
connected subgroups of `A(k)`: `SubgroupClass` proves this for the quotient maps `A → A ⧸ I`.

* `vanishingIdeal_map_pullHom`: the vanishing ideal of `pull X` is the preimage of that of `X`.
* `isConnectedClosedPoints_map_pullHom_of_surjective`: closed connected is preserved.
* `kPointsPullHom_comp'`: `pull` of a composite.
-/

open CategoryTheory AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A B : Type u} [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B]

omit [IsAlgClosed k] in
/-- The vanishing ideal in `A` of `pull X` is the preimage of that of `X`, for any bialgebra
map `f : A → B`. -/
lemma vanishingIdeal_map_pullHom (f : A →ₐc[k] B) (X : Subgroup (WithConv (B →ₐ[k] k))) :
    vanishingIdeal k A (X.map (kPointsPullHom f)) =
      (vanishingIdeal k B X).comap (f.toAlgHom : A →+* B) := by
  ext a
  simp only [mem_vanishingIdeal_iff, Ideal.mem_comap, Subgroup.mem_map]
  constructor
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

omit [IsAlgClosed k] in
/-- **Closed connected subgroups pull back along surjective bialgebra maps.** -/
lemma isConnectedClosedPoints_map_pullHom_of_surjective (f : A →ₐc[k] B)
    (hf : Function.Surjective f) (X : Subgroup (WithConv (B →ₐ[k] k)))
    (hX : IsConnectedClosedPoints X) :
    IsConnectedClosedPoints (X.map (kPointsPullHom f)) := by
  obtain ⟨hcl, hp⟩ := hX
  have hv := vanishingIdeal_map_pullHom f X
  refine ⟨fun y hy => ?_, by rw [hv]; exact Ideal.IsPrime.comap _⟩
  rw [hv] at hy
  have hker : ∀ a ∈ RingHom.ker (f.toAlgHom : A →+* B), y.ofConv a = 0 := fun a ha => by
    have : a ∈ (vanishingIdeal k B X).comap (f.toAlgHom : A →+* B) := by
      rw [Ideal.mem_comap]
      have h0 : (f.toAlgHom : A →+* B) a = 0 := ha
      rw [h0]; exact zero_mem _
    exact hy a this
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := f.toAlgHom) hf
  let yb : B →ₐ[k] k :=
    (Ideal.Quotient.liftₐ (RingHom.ker (f.toAlgHom : A →+* B)) y.ofConv hker).comp
      e.symm.toAlgHom
  have hyb : ∀ a, yb (f a) = y.ofConv a := fun a => by
    have : e.symm (f a) = Ideal.Quotient.mk _ a := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change Ideal.Quotient.liftₐ _ y.ofConv hker (e.symm (f a)) = _
    rw [this]; rfl
  have hmem : WithConv.toConv yb ∈ X := by
    apply hcl
    intro b hb
    obtain ⟨a, rfl⟩ := hf b
    change yb (f a) = 0
    rw [hyb]
    exact hy a (by rw [Ideal.mem_comap]; exact hb)
  refine ⟨_, hmem, ?_⟩
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  exact hyb a

omit [IsAlgClosed k] in
/-- `pull` of a composite. -/
lemma kPointsPullHom_comp' {C : Type u} [CommRing C] [HopfAlgebra k C] (f : A →ₐc[k] B)
    (g : B →ₐc[k] C) :
    kPointsPullHom (k := k) (g.comp f) = (kPointsPullHom f).comp (kPointsPullHom g) := rfl

omit [IsAlgClosed k] in
/-- For a Zariski closed subgroup `X`, `killSubgroup (vanishingIdeal X) = X`. -/
lemma killSubgroup_vanishingIdeal_eq {C : Type u} [CommRing C] [HopfAlgebra k C]
    {X : Subgroup (WithConv (C →ₐ[k] k))} (hcl : IsZariskiClosedPoints X) :
    killSubgroup (k := k) (vanishingIdeal k C X) = X := by
  ext y
  rw [mem_killSubgroup_iff]
  exact ⟨fun hy => hcl y hy, fun hy a ha => ha y hy⟩

/-- `killSubgroup J` is closed and connected when `C ⧸ J` is a domain. -/
lemma isConnectedClosedPoints_killSubgroup_of_isDomain {C : Type u} [CommRing C] [HopfAlgebra k C]
    [Algebra.FiniteType k C] (J : Ideal C) [J.IsHopfIdeal k] [IsDomain (C ⧸ J)] :
    IsConnectedClosedPoints (killSubgroup (k := k) J) := by
  have hv : vanishingIdeal k C (killSubgroup (k := k) J) = J := vanishingIdeal_killSubgroup J
  refine ⟨fun y hy => ?_, by rw [hv]; exact Ideal.Quotient.isDomain_iff_prime J |>.mp inferInstance⟩
  rw [hv] at hy
  exact (mem_killSubgroup_iff J y).mpr hy

end GroupScheme
end AlgebraicGeometry
