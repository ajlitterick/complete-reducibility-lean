/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Hereditary
import AlgGroups.Structure.Subgroups.SubgroupClassSurjective

/-!
# Witnesses that a subgroup is not `G`-descending hereditary

Let `f : A → C` be a surjective bialgebra map, so `K = Spec C` is a closed subgroup of `G = Spec A`.
A *non-descending witness* for `f` is a closed connected subgroup `X ≤ K(k)` which is `G`-completely
reducible but not `K`-completely reducible (with `K` reductive). Such a witness refutes
`IsGDescendingHereditaryHom k f`, and it transports along a `G`-hereditary subgroup `H` of `G`
containing `K`.

* `NonDescendingWitness k f`,
* `not_isGDescendingHereditaryHom_of_witness`,
* `NonDescendingWitness.comp_of_isGHereditaryHom`: if `H = Spec B` is `G`-hereditary
  (`f : A → B`) and `g : B → C` has a witness, then `g ∘ f` has a witness.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- The image in `G(k)`, `G = Spec A`, of a subgroup `X ≤ C(k)` of a closed subgroup `K = Spec C`
(`f : A → C`), as an argument to `IsGCompletelyReducible`. -/
noncomputable abbrev imagePoints {A C : Type u} [CommRing A] [HopfAlgebra k A] [CommRing C]
    [HopfAlgebra k C] (f : A →ₐc[k] C) (X : Subgroup (WithConv (C →ₐ[k] k))) :=
  (X.map (kPointsPullHom f)).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom

/-- A **non-descending witness** for a surjective bialgebra map `f : A → C`: `K = Spec C` is
reductive, and some closed connected subgroup `X ≤ K(k)` is `G`-completely reducible (as a subgroup
of `G = Spec A` via `kPointsPullHom f`) but not `K`-completely reducible. -/
def NonDescendingWitness {A C : Type u} [CommRing A] [HopfAlgebra k A] [CommRing C]
    [HopfAlgebra k C] (f : A →ₐc[k] C) : Prop :=
  Function.Surjective f ∧ IsReductive k (Spec[k] C) ∧
    ∃ X : Subgroup (WithConv (C →ₐ[k] k)), IsConnectedClosedPoints X ∧
      IsGCompletelyReducible k A
        ((X.map (kPointsPullHom f)).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ∧
      ¬ IsGCompletelyReducible k C (X.map (Spec.mapMulEquiv (R := k) (S := C) (T := k)).toMonoidHom)

variable {k}

omit [IsAlgClosed k] in
/-- A non-descending witness refutes `G`-descending heredity. -/
theorem not_isGDescendingHereditaryHom_of_witness {A C : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing C] [HopfAlgebra k C] {f : A →ₐc[k] C} (h : NonDescendingWitness k f) :
    ¬ IsGDescendingHereditaryHom k f := by
  obtain ⟨-, -, X, hX, hG, hC⟩ := h
  intro hd
  exact hC (hd.2.2 X hX hG)

/-- **Witnesses transport along `G`-hereditary subgroups.** If `H = Spec B` is a `G`-hereditary
closed subgroup of `G = Spec A` (`f : A → B`) and the closed subgroup `K = Spec C` of `H`
(`g : B → C`) has a non-descending witness, then so does `K ≤ G` (`g ∘ f`). -/
theorem NonDescendingWitness.comp_of_isGHereditaryHom
    {k : Type u} [Field k] [IsAlgClosed k] {A B C : Type u} [CommRing A]
    [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]
    {f : A →ₐc[k] B} {g : B →ₐc[k] C} (hf : IsGHereditaryHom k f)
    (hg : NonDescendingWitness k g) : NonDescendingWitness k (g.comp f) := by
  obtain ⟨hgs, hred, X, hX, hB, hC⟩ := hg
  refine ⟨fun c => ?_, hred, X, hX, ?_, hC⟩
  · obtain ⟨b, rfl⟩ := hgs c
    obtain ⟨a, rfl⟩ := hf.1 b
    exact ⟨a, rfl⟩
  · have hX' := isConnectedClosedPoints_map_pullHom_of_surjective g hgs X hX
    have := (hf.2.2 _ hX').1 hB
    rw [kPointsPullHom_comp, ← Subgroup.map_map]
    exact this


omit [IsAlgClosed k] in
/-- The subgroup `⊤ ≤ (C ⧸ J)(k)` pushed to `C(k)` is `killSubgroup J`. -/
lemma map_top_pull_mk_eq_killSubgroup {C : Type u} [CommRing C] [HopfAlgebra k C] (J : Ideal C)
    [J.IsHopfIdeal k] :
    (⊤ : Subgroup (WithConv ((C ⧸ J) →ₐ[k] k))).map
        (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)) =
      killSubgroup (k := k) J := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, mem_killSubgroup_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact killsIdeal_kPointsPullHom_mk J x
  · intro hy
    exact exists_kPointsPullHom_mk_eq J hy

omit [IsAlgClosed k] in
/-- Pushing `⊤` of the quotient `C ⧸ J` along `(mk J) ∘ g` is pushing `killSubgroup J` along `g`. -/
lemma imagePoints_comp_mk_top {A C : Type u} [CommRing A] [HopfAlgebra k A] [CommRing C]
    [HopfAlgebra k C] (g : A →ₐc[k] C) (J : Ideal C) [J.IsHopfIdeal k] :
    imagePoints k ((Bialgebra.Quotient.mkBialgHom (R := k) J).comp g) ⊤ =
      imagePoints k g (killSubgroup (k := k) J) := by
  unfold imagePoints
  rw [kPointsPullHom_comp, ← Subgroup.map_map, map_top_pull_mk_eq_killSubgroup]

end GroupScheme
end AlgebraicGeometry
