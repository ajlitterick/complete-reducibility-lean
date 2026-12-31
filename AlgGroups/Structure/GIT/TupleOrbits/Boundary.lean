/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted to relative conjugation from the public complete-reducibility-lean library.
-/
import AlgGroups.Structure.Kempf.DisconnectedOrbitBoundary

/-! # A rational representation for the boundary of a relative orbit

The ambient coordinates still belong to G. The translating group
and the span of translates used in the dual representation belong
to the group acting through φ. The construction uses the connected
boundary function of DisconnectedKempf.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u w

namespace AlgebraicGeometry.GroupScheme

open DisconnectedKempf

namespace RelativeOrbit

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] {I : Type w}
  {v w x : I → WithConv (A →ₐ[k] k)}

variable {S : Subgroup (WithConv (A →ₐ[k] k))}

lemma move_closure {g : WithConv (A →ₐ[k] k)} (hg : g ∈ S)
    (hx : InClosure S v x) : InClosure S v (conjTuples I g x) := by
  intro f hf h
  apply hx _ (tupleFun_conj_mem hf g)
  intro y hy
  have he := h (g*y) (S.mul_mem hg hy)
  rwa [map_mul] at he

lemma move_boundary {g : WithConv (A →ₐ[k] k)} (hg : g ∈ S)
    (hne : ∀ y ∈ S, x ≠ conjTuples I y v) :
    ∀ y ∈ S, conjTuples I g x ≠ conjTuples I y v := by
  intro y hy he
  apply hne _ (S.mul_mem (S.inv_mem hg) hy)
  rw [map_mul,Equiv.Perm.mul_apply,← he,← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one]
  rfl

/-- This step requires neither reductivity nor finiteness of the
ambient group algebra. Only the acting algebra has to be an affine
domain. -/
theorem boundary_rep [IsAlgClosed k] [Algebra.FiniteType k B] [IsDomain B]
    (φ : A →ₐc[k] B) (v : I → WithConv (A →ₐ[k] k)) :
    ∃ (V : Type (max u w)) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
      (ρ : Representation k (WithConv (B →ₐ[k] k)) V)
      (ev : (I → WithConv (A →ₐ[k] k)) → V),
      IsRational ρ ∧ (∀ g x, ρ g (ev x) = ev (conjTuples I (kPointsPullHom φ g) x)) ∧
      (∀ Λ : Module.Dual k V, (fun x => Λ (ev x)) ∈ tupleFun k A I) ∧ ev v ≠ 0 ∧
      ∀ x, InClosure (kPointsPullHom (k := k) φ).range v x →
        (∀ g ∈ (kPointsPullHom (k := k) φ).range, x ≠ conjTuples I g v) → ev x = 0 := by
  let pull := kPointsPullHom (k := k) φ
  let act := (conjTuples I).comp pull
  obtain ⟨f,hf,hv,hb⟩ := exists_tupleFun_boundary_hom φ v
  let F := Submodule.span k (Set.range fun g => fun z => f (act g z))
  have : FiniteDimensional k (Submodule.span k
      (Set.range fun g : WithConv (A →ₐ[k] k) => fun z => f (conjTuples I g z))) :=
    finiteDimensional_span_conj hf
  have : FiniteDimensional k F := Submodule.finiteDimensional_of_le
    (show F ≤ Submodule.span k
      (Set.range fun g : WithConv (A →ₐ[k] k) => fun z => f (conjTuples I g z)) from
      Submodule.span_mono (by rintro _ ⟨g,rfl⟩; exact ⟨pull g,rfl⟩))
  have hF : F ≤ (tupleFun k A I).toSubmodule := Submodule.span_le.mpr (by
    rintro _ ⟨g,rfl⟩
    exact tupleFun_conj_mem hf (pull g))
  have hs : ∀ g, ∀ p ∈ F, (fun z => p (act g z)) ∈ F := by
    intro g p hp
    induction hp using Submodule.span_induction with
    | mem p h =>
      obtain ⟨a,rfl⟩ := h
      refine Submodule.subset_span ⟨a*g,?_⟩
      funext z
      change f (act (a*g) z) = f (act a (act g z))
      rw [map_mul]
      rfl
    | zero => exact F.zero_mem
    | add _ _ _ _ h₁ h₂ => exact F.add_mem h₁ h₂
    | smul c _ _ h => exact F.smul_mem c h
  obtain ⟨ρ,ev,hr,he,hev,hdual⟩ := exists_rationalRep_dual act F hs (by
    intro p hp z
    obtain ⟨a,ha⟩ := exists_regular_orbitMap (hF hp) z
    exact ⟨φ a,fun g => ha (pull g)⟩)
  have hmem : f ∈ F := Submodule.subset_span ⟨1,by
    funext z
    change f (act 1 z) = f z
    rw [map_one]
    rfl⟩
  refine ⟨Module.Dual k F,inferInstance,inferInstance,inferInstance,ρ,ev,hr,he,?_,?_,?_⟩
  · intro Λ
    obtain ⟨p,hp⟩ := hdual Λ
    simp only [hp,hev]
    exact hF p.2
  · intro hz
    apply hv
    exact (hev v ⟨f,hmem⟩).symm.trans (by rw [hz]; rfl)
  intro x hx hn
  ext p
  rw [hev]
  have vanishes : ∀ q ∈ F, q x = 0 := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨g,rfl⟩ := hq
      have hg : pull g ∈ pull.range := ⟨g,rfl⟩
      exact hb _ (move_closure hg hx) (move_boundary hg hn)
    | zero => rfl
    | add _ _ _ _ h₁ h₂ => rw [Pi.add_apply,h₁,h₂,add_zero]
    | smul _ _ _ h => rw [Pi.smul_apply,h,smul_zero]
  exact vanishes p.1 p.2

end RelativeOrbit

end AlgebraicGeometry.GroupScheme
