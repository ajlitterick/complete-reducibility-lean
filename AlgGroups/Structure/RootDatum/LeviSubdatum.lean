/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.RootData.LeviCover
import AlgGroups.Structure.SimpleFactors.Components
import AlgGroups.RootData.WeylDatum

/-!
# The root datum of a Levi subsystem

`P` a root datum on `X` and `c : X → ℤ`.

* `leviSubdatum P c`: the root datum on `X` with the roots `α` of `P` such that `c α = 0`.
* `isWDatum_leviSubdatum`: if a group `W` acts on `P`, then the subgroup `annStabiliser W c` of the elements which preserve `c` acts on `leviSubdatum P c`.
* `LeviCover.leviSubdatum`: a cover of a component of the Levi subsystem is a cover of a component of `leviSubdatum P c`.
* `exists_covector_of_line`: for vectors `v_i` and `χ` in a lattice there is a covector which vanishes on `χ`, and on a vector `v_i` only if `v_i` is a rational
  multiple of `χ`.
-/

open RootPairing

namespace AlgebraicGeometry
namespace GroupScheme

variable {ι X : Type*} [AddCommGroup X]

/-- The root datum with the roots of `P` killed by `c`. -/
def leviSubdatum (P : RootDatum ι X (X →+ ℤ)) (c : X →+ ℤ) : RootDatum {i // c (P.root i) = 0} X (X →+ ℤ) where
  toLinearMap := P.toLinearMap
  root := (Function.Embedding.subtype _).trans P.root
  coroot := (Function.Embedding.subtype _).trans P.coroot
  root_coroot_two i := P.root_coroot_two i
  reflectionPerm i := (P.reflectionPerm i).subtypeEquiv fun j => by
    rw [← P.reflectionPerm_root, map_sub, map_zsmul, i.2, smul_zero, sub_zero]
  reflectionPerm_root i j := P.reflectionPerm_root i j
  reflectionPerm_coroot i j := P.reflectionPerm_coroot i j

variable {P : RootDatum ι X (X →+ ℤ)} {c : X →+ ℤ}

lemma leviSubdatum_root (i : {i // c (P.root i) = 0}) : (leviSubdatum P c).root i = P.root i := rfl

lemma leviSubdatum_coroot (i : {i // c (P.root i) = 0}) : (leviSubdatum P c).coroot i = P.coroot i := rfl

lemma leviSubdatum_pairing (i j : {i // c (P.root i) = 0}) : (leviSubdatum P c).pairing i j = P.pairing i j := rfl

instance isReduced_leviSubdatum [P.IsReduced] : (leviSubdatum P c).IsReduced where
  eq_or_eq_neg i j h := by
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) i.1 j.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h

section Action

variable (W : Type*) [Group W] [DistribMulAction W X]

/-- The elements of `W` which preserve `c`. -/
def annStabiliser (c : X →+ ℤ) : Subgroup W where
  carrier := {w | ∀ x, c (w • x) = c x}
  one_mem' x := by rw [one_smul]
  mul_mem' {u v} hu hv x := by rw [mul_smul, hu, hv]
  inv_mem' {u} hu x := by rw [← hu (u⁻¹ • x), smul_inv_smul]

variable {W}

theorem isWDatum_leviSubdatum (hP : IsWDatum W P) (c : X →+ ℤ) : IsWDatum (annStabiliser W c) (leviSubdatum P c) where
  std i j := hP.std i j
  perm w i := by
    obtain ⟨j, hj, h⟩ := hP.perm w.1 i.1
    exact ⟨⟨j, by rw [hj, w.2, i.2]⟩, hj, h⟩
  refl i := by
    obtain ⟨w, hw⟩ := hP.refl i.1
    exact ⟨⟨w, fun x => by rw [hw, map_sub, map_zsmul, i.2, smul_zero, sub_zero]⟩, hw⟩

theorem isInvForm_annStabiliser {B : LinearMap.BilinForm ℚ (X →+ ℚ)} (hB : IsInvForm W B) (c : X →+ ℤ) : IsInvForm (annStabiliser W c) B where
  symm := hB.symm
  pos := hB.pos
  inv w u v := hB.inv w.1 u v

theorem fixedFactors_annStabiliser {XS : Type*} [AddCommGroup XS] {res : X →+ XS} (hF : FixedFactors W res) (z : XS →+ ℤ) :
    FixedFactors (annStabiliser W (z.comp res)) res := fun y hy =>
  hF y fun w hw x => hy ⟨w, fun x => congrArg z (hw x)⟩ hw x

end Action

section Cover

/-- The components of the Levi subsystem and of its root datum. -/
theorem mem_leviRootComponent_leviSubdatum_iff {i j : {i // c (P.root i) = 0}} :
    j ∈ leviRootComponent (leviSubdatum P c) 0 i ↔ j.1 ∈ leviRootComponent P c i.1 := by
  constructor
  · intro h
    change Relation.EqvGen _ i j at h
    change Relation.EqvGen _ i.1 j.1
    induction h with
    | rel a b hab => exact .rel _ _ ⟨a.2, b.2, hab.2.2⟩
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b d _ _ h1 h2 => exact .trans _ _ _ h1 h2
  · intro h
    have key : ∀ a b, Relation.EqvGen (leviRootRel P c) a b → (∀ (ha : c (P.root a) = 0) (hb : c (P.root b) = 0),
        Relation.EqvGen (leviRootRel (leviSubdatum P c) 0) ⟨a, ha⟩ ⟨b, hb⟩) ∧ (c (P.root a) = 0 ↔ c (P.root b) = 0) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact ⟨fun _ _ => .rel _ _ ⟨rfl, rfl, hab.2.2⟩, fun _ => hab.2.1, fun _ => hab.1⟩
      | refl a => exact ⟨fun _ _ => .refl _, Iff.rfl⟩
      | symm a b _ ih => exact ⟨fun ha hb => .symm _ _ (ih.1 hb ha), ih.2.symm⟩
      | trans a b d _ _ h1 h2 => exact ⟨fun ha hd => .trans _ _ _ (h1.1 ha (h1.2.1 ha)) (h2.1 _ hd), h1.2.trans h2.2⟩
    exact (key _ _ h).1 i.2 j.2

/-- A cover of a component of the Levi subsystem, as a cover of a component of `leviSubdatum P c`. -/
theorem LeviCover.leviSubdatum {ι' X' : Type*} [AddCommGroup X'] {P' : RootDatum ι' X' (X' →+ ℤ)} {i₀ : ι} {r : X →+ X'} (H : LeviCover P P' c i₀ r) :
    LeviCover (leviSubdatum P c) P' 0 ⟨i₀, H.apply_root_eq_zero⟩ r where
  pair_eq := H.pair_eq
  pair_eq' := H.pair_eq'
  apply_root_eq_zero := rfl
  maps_root i hi := H.maps_root i.1 (mem_leviRootComponent_leviSubdatum_iff.1 hi)
  surjective i' := by
    obtain ⟨i, hi, h⟩ := H.surjective i'
    exact ⟨⟨i, H.apply_root_eq_zero_of_mem_leviRootComponent hi⟩, mem_leviRootComponent_leviSubdatum_iff.2 hi, h⟩
  coroot_comp_res i hi i' hi' := H.coroot_comp_res i.1 (mem_leviRootComponent_leviSubdatum_iff.1 hi) i' hi'
  coroots_span := H.coroots_span

end Cover

/-- **Separating a line.** Among finitely many vectors `v_i`, only rational multiples of `χ` are killed by a suitable covector which kills `χ`. -/
theorem exists_covector_of_line {κ Y : Type*} [Finite κ] [AddCommGroup Y] [Module.Finite ℤ Y] (v : κ → Y) (χ : Y) :
    ∃ z : Y →+ ℤ, z χ = 0 ∧ ∀ i, z (v i) = 0 → ∃ n m : ℤ, n ≠ 0 ∧ n • v i = m • χ := by
  let Q := Y ⧸ Submodule.span ℤ {χ}
  let Qf := Q ⧸ Submodule.torsion ℤ Q
  let π : Y →ₗ[ℤ] Qf := (Submodule.mkQ (Submodule.torsion ℤ Q)).comp (Submodule.mkQ (Submodule.span ℤ {χ}))
  have hfree : Module.Free ℤ Qf := Module.free_of_finite_type_torsion_free'
  obtain ⟨f, hf⟩ := exists_regular_covector_of_free (fun i : {i // π (v i) ≠ 0} => π (v i)) fun i => i.2
  refine ⟨f.comp π.toAddMonoidHom, ?_, fun i hi => ?_⟩
  · have h : π χ = 0 := by
      have : Submodule.mkQ (Submodule.span ℤ {χ}) χ = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self χ)
      simp only [π, LinearMap.comp_apply, this, map_zero]
    change f (π χ) = 0
    rw [h, map_zero]
  · have h : π (v i) = 0 := by
      by_contra h
      exact hf ⟨i, h⟩ hi
    have h1 : Submodule.mkQ (Submodule.span ℤ {χ}) (v i) ∈ Submodule.torsion ℤ Q := (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).1 h1
    have h2 : (n : ℤ) • v i ∈ Submodule.span ℤ {χ} := (Submodule.Quotient.mk_eq_zero _).1 hn
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 h2
    exact ⟨n, m, nonZeroDivisors.coe_ne_zero n, hm.symm⟩

end GroupScheme
end AlgebraicGeometry
