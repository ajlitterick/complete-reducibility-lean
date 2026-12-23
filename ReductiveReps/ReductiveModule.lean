/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.MatrixGroup.Reductive
import AlgGroups.Structure.Radical.ReductiveDecomposition
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import ReductiveReps.ScalarExtension

/-!
# Semisimple modules of reductive groups

Let `G = Spec A` be an affine algebraic group over an algebraically closed field `k`.

* `Comodule.rep`: the representation of `G(k)` on a comodule.
* `Comodule.rep_eq_one_of_mem_unipotentRadicalPoints`: the unipotent radical acts trivially on a semisimple module.
* `Comodule.isSemisimpleRepresentation_of_derivedPoints`: for `G` connected reductive, a module is semisimple if it is
  semisimple for the derived subgroup.
* `eq_one_of_radicalIdeal_eq_ker_counit`: a connected semisimple group has no nontrivial characters.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {V : Type*} [AddCommGroup V] [Module k V]

/-- The representation of the group of `k`-points on a comodule. -/
noncomputable def Comodule.rep (ρ : Comodule k A V) : Representation k (WithConv (A →ₐ[k] k)) V :=
  (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := k) (M := V)).comp ρ.toAutHom

lemma Comodule.rep_apply (ρ : Comodule k A V) (g : WithConv (A →ₐ[k] k)) (v : V) :
    ρ.rep g v = ρ.toAutHom g v := rfl

variable [IsAlgClosed k]

/-- **The unipotent radical acts trivially on a semisimple module.** -/
theorem Comodule.rep_eq_one_of_mem_unipotentRadicalPoints [Algebra.FiniteType k A] [_root_.IsReduced A]
    [FiniteDimensional k V] (ρ : Comodule k A V) (hss : ρ.rep.IsSemisimpleRepresentation)
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ unipotentRadicalPoints k A) : ρ.rep g = 1 := by
  obtain ⟨hNnorm, hNunip⟩ := unipotentRadicalPoints_normal_and_unipotent (k := k) (B := A)
  set N := unipotentRadicalPoints k A
  -- the fixed space of `N`
  let V0 : Submodule k V :=
    { carrier := {v | ∀ g ∈ N, ρ.rep g v = v}
      add_mem' := fun {a b} ha hb g hg => by rw [map_add, ha g hg, hb g hg]
      zero_mem' := fun g _ => map_zero _
      smul_mem' := fun c v hv g hg => by rw [map_smul, hv g hg] }
  have hV0 : ∀ g, ∀ w ∈ V0, ρ.rep g w ∈ V0 := by
    intro h v hv g hg
    have h1 := hv _ (hNnorm.conj_mem g hg h⁻¹)
    have h2 : g * h = h * (h⁻¹ * g * h⁻¹⁻¹) := by group
    rw [← mul_apply_eq_comp, ← map_mul, h2, map_mul, mul_apply_eq_comp, h1]
  obtain ⟨π, a, b, c⟩ := hss.exists_projection V0 hV0
  let C := LinearMap.ker π
  have hC : ∀ g, ∀ w ∈ C, ρ.rep g w ∈ C := fun g w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    rw [c, hw, map_zero]
  have hCbot : C = ⊥ := by
    by_contra hne
    have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hne
    let rC : WithConv (A →ₐ[k] k) → (C ≃ₗ[k] C) := fun g =>
      LinearEquiv.ofLinearMap ((ρ.rep g).restrict (hC g)) ((ρ.rep g⁻¹).restrict (hC g⁻¹))
        (by
          ext w
          change ρ.rep g (ρ.rep g⁻¹ w) = w
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
        (by
          ext w
          change ρ.rep g⁻¹ (ρ.rep g w) = w
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
    have hval : ∀ g (c : C), ((rC g c : C) : V) = ρ.rep g (c : V) := fun g c => rfl
    obtain ⟨v, hv0, hvfix⟩ := kolchin_exists_common_fixed_vec (Set.range fun g : N => rC g)
      (by
        rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
        refine ⟨g * h, ?_⟩
        ext c
        change ((rC (g * h : N) c : C) : V) = ((rC g (rC h c) : C) : V)
        simp only [hval, Subgroup.coe_mul, map_mul]
        rfl)
      (by
        rintro _ ⟨g, rfl⟩
        have hu : IsUnipotentElem (ρ.toAutHom (g : WithConv (A →ₐ[k] k))) := by
          have h1 := (jordan_comodule ρ (g : WithConv (A →ₐ[k] k))).2.1
          rwa [← (show (g : WithConv (A →ₐ[k] k)) = _ from hNunip g g.2)] at h1
        obtain ⟨m, hm⟩ := hu
        refine ⟨m, ?_⟩
        have key : ∀ j : ℕ, ∀ c : C, ((((rC g).toLinearMap - 1) ^ j) c : V) =
            (((ρ.toAutHom (g : WithConv (A →ₐ[k] k))).toLinearMap - 1) ^ j) (c : V) := by
          intro j
          induction j with
          | zero => intro c; rfl
          | succ j ih =>
            intro c
            rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih c]
            rfl
        apply LinearMap.ext
        intro c
        apply Subtype.ext
        rw [key m c, hm]
        rfl)
    have hvV0 : (v : V) ∈ V0 := fun g hg => congrArg Subtype.val (hvfix (rC g) ⟨⟨g, hg⟩, rfl⟩)
    refine hv0 (Subtype.ext ?_)
    rw [← b _ hvV0]
    exact v.2
  ext v
  have h0 : v - π v ∈ C := by
    rw [LinearMap.mem_ker, map_sub, b _ (a v), sub_self]
  rw [hCbot, Submodule.mem_bot, sub_eq_zero] at h0
  have hv : v ∈ V0 := h0 ▸ a v
  exact hv g hg

variable [Algebra.FiniteType k A] [IsDomain A]

/-- **Semisimplicity is detected by the derived subgroup.** For `G` connected reductive, a module which is semisimple
for `[G, G]` is semisimple for `G`: the radical is a central torus, and `G` acts on each of its weight spaces as
`[G, G]` does, up to scalars. -/
theorem Comodule.isSemisimpleRepresentation_of_derivedPoints
    (hred : IsReductive k (Spec[k] A)) [FiniteDimensional k V] (ρ : Comodule k A V)
    (h : (ρ.rep.restrict (derivedPoints k A)).IsSemisimpleRepresentation) : ρ.rep.IsSemisimpleRepresentation := by
  let f : radicalPoints k A → Module.End k V := fun z => ρ.rep z
  have hss : ∀ z, (f z).IsSemisimple := by
    intro z
    have hz : IsSemisimplePoint (z : WithConv (A →ₐ[k] k)) :=
      isSemisimplePoint_of_killsIdeal_isTorus _ (isTorus_radical_of_isReductive hred)
        ((killsIdeal_radicalIdeal_iff _).2 z.2)
    have h1 := (jordan_comodule ρ (z : WithConv (A →ₐ[k] k))).1
    rwa [← (show (z : WithConv (A →ₐ[k] k)) = _ from hz)] at h1
  have hgen : ∀ z μ, (f z).maxGenEigenspace μ = (f z).eigenspace μ := fun z μ =>
    (hss z).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  have hcomm : ∀ z (g : WithConv (A →ₐ[k] k)), f z * ρ.rep g = ρ.rep g * f z := fun z g => by
    change ρ.rep z * ρ.rep g = ρ.rep g * ρ.rep z
    rw [← map_mul, ← map_mul, radicalPoints_central hred g z.2]
  have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
    (fun i j _ => hcomm i j) fun z => Module.End.iSup_maxGenEigenspace_eq_top (f z)
  simp only [hgen] at htop
  refine Representation.isSemisimpleRepresentation_of_scalars h _ ?_ htop ?_
  · intro χ g v hv
    simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hv ⊢
    intro z
    rw [← mul_apply_eq_comp, hcomm, mul_apply_eq_comp, hv z, map_smul]
  · intro χ g
    obtain ⟨z, hz, d, hd, rfl⟩ := exists_radical_mul_derived hred g
    refine ⟨χ ⟨z, hz⟩, d, hd, fun v hv => ?_⟩
    simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hv
    have hz' := hv ⟨z, hz⟩
    change ρ.rep z v = _ at hz'
    rw [← radicalPoints_central hred d hz, map_mul, mul_apply_eq_comp, hz', map_smul]

/-- **A connected semisimple group has no nontrivial characters**, even as an abstract group. -/
theorem eq_one_of_radicalIdeal_eq_ker_counit (hred : IsReductive k (Spec[k] A))
    (hrad : radicalIdeal k A = RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom) {C : Type*} [CommGroup C]
    (χ : WithConv (A →ₐ[k] k) →* C) : χ = 1 := by
  have hR : radicalPoints k A = ⊥ := by
    refine eq_bot_iff.mpr fun z hz => ?_
    rw [← killsIdeal_radicalIdeal_iff, hrad] at hz
    exact Subgroup.mem_bot.mpr (eq_one_of_killsIdeal_ker_counit hz)
  have htop := radicalPoints_sup_derivedPoints hred
  rw [hR, bot_sup_eq] at htop
  ext g
  have hg : g ∈ derivedPoints k A := htop ▸ Subgroup.mem_top g
  exact Group.Abelianization.commutator_le_ker χ hg

end GroupScheme
end AlgebraicGeometry
