/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Disconnected.ComponentIndex
import AlgGroups.Structure.Kempf.OrbitBoundary

/-! # Orbit boundaries for simultaneous conjugation in disconnected groups

The boundary representation applies to conjugation through a group
morphism and to the full group. The identity component has finite index.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u v

namespace AlgebraicGeometry
namespace GroupScheme
namespace DisconnectedKempf
variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

section Boundary
variable {Q : Type v}

/-- `x` lies in the closure of the orbit of `v` under the subgroup `Γ ≤ G(k)`, for simultaneous conjugation. -/
def InClosure (Γ : Subgroup (WithConv (A →ₐ[k] k))) (v x : Q → WithConv (A →ₐ[k] k)) : Prop :=
  ∀ f ∈ tupleFun k A Q, (∀ g ∈ Γ, f (conjTuples Q g v) = 0) → f x = 0

variable {Γ : Subgroup (WithConv (A →ₐ[k] k))}

lemma InClosure.trans {v x y : Q → WithConv (A →ₐ[k] k)} (h : InClosure Γ v x) (h' : InClosure Γ x y) : InClosure Γ v y := fun f hf h0 =>
  h' f hf fun g hg => h _ (tupleFun_conj_mem hf g) fun g' hg' => by
    have := h0 (g * g') (mul_mem hg hg')
    rwa [map_mul] at this

lemma inClosure_of_mem {g : WithConv (A →ₐ[k] k)} (hg : g ∈ Γ) (v : Q → WithConv (A →ₐ[k] k)) : InClosure Γ v (conjTuples Q g v) := fun _ _ h => h g hg

lemma InClosure.conj [Γ.Normal] {v x : Q → WithConv (A →ₐ[k] k)} (h : InClosure Γ v x) (g : WithConv (A →ₐ[k] k)) :
    InClosure Γ (conjTuples Q g v) (conjTuples Q g x) := fun f hf h0 =>
  h _ (tupleFun_conj_mem hf g) fun γ hγ => by
    have := h0 (g * γ * g⁻¹) ((inferInstance : Γ.Normal).conj_mem γ hγ g)
    rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul] at this

/-- If `Γ` is normal of finite index and `v` lies in the closure of the `Γ`-orbit of `g v`, then `g v` lies in the closure of the `Γ`-orbit of `v`. -/
lemma InClosure.symm_of_conj [Γ.Normal] (hΓ : Γ.index ≠ 0) {v : Q → WithConv (A →ₐ[k] k)} {g : WithConv (A →ₐ[k] k)} (h : InClosure Γ (conjTuples Q g v) v) :
    InClosure Γ v (conjTuples Q g v) := by
  have h1 : ∀ n : ℕ, InClosure Γ (conjTuples Q (g ^ (n + 1)) v) (conjTuples Q g v) := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one]; have := inClosure_of_mem (Γ := Γ) (one_mem Γ) (conjTuples Q g v); rwa [map_one] at this
    | succ n ih =>
      refine InClosure.trans ?_ ih
      have := h.conj (g ^ (n + 1))
      rwa [← Equiv.Perm.mul_apply, ← map_mul, ← pow_succ] at this
  have h2 := h1 (Γ.index - 1)
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hΓ)] at h2
  exact (inClosure_of_mem (Subgroup.pow_index_mem Γ g) v).trans h2

variable [IsAlgClosed k] [Algebra.FiniteType k A]

omit [Algebra.FiniteType k A] in
/-- **Orbits of connected groups are open in their closure**, for the action of `E(k)`, `E` a domain, through a homomorphism `Spec E → Spec A`. -/
theorem exists_tupleFun_boundary_hom {E : Type u} [CommRing E] [HopfAlgebra k E] [Algebra.FiniteType k E] [IsDomain E] (φ : A →ₐc[k] E)
    (v : Q → WithConv (A →ₐ[k] k)) :
    ∃ f ∈ tupleFun k A Q, f v ≠ 0 ∧ ∀ x, InClosure (kPointsPullHom (k := k) φ).range v x →
      (∀ g ∈ (kPointsPullHom (k := k) φ).range, x ≠ conjTuples Q g v) → f x = 0 := by
  classical
  set π := kPointsPullHom (k := k) φ
  have hπ : ∀ (g : WithConv (E →ₐ[k] k)) (a : A), (π g).ofConv a = g.ofConv (φ a) := fun g a => rfl
  let B : Subalgebra k E :=
    { carrier := {a | ∃ f ∈ tupleFun k A Q, ∀ g : WithConv (E →ₐ[k] k), f (conjTuples Q (π g) v) = g.ofConv a}
      mul_mem' := by
        rintro a b ⟨f, hf, h⟩ ⟨f', hf', h'⟩
        exact ⟨f * f', (tupleFun k A Q).mul_mem hf hf', fun g => by rw [map_mul, ← h, ← h']; rfl⟩
      add_mem' := by
        rintro a b ⟨f, hf, h⟩ ⟨f', hf', h'⟩
        exact ⟨f + f', (tupleFun k A Q).add_mem hf hf', fun g => by rw [map_add, ← h, ← h']; rfl⟩
      algebraMap_mem' := fun r => ⟨algebraMap k _ r, (tupleFun k A Q).algebraMap_mem r, fun g => by rw [AlgHom.commutes]; rfl⟩ }
  have : Algebra.FiniteType B E := Algebra.FiniteType.of_restrictScalars_finiteType k B E
  obtain ⟨b, hb0, hb⟩ := exists_ne_zero_forall_map_ne_top (B := B) (C := E) Subtype.val_injective
  obtain ⟨f, hf, hfb⟩ := b.2
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : WithConv (E →ₐ[k] k), g₀.ofConv b.1 ≠ 0 := by
    by_contra! h
    exact hb0 (Subtype.ext (eq_zero_of_forall_ofConv h))
  have key : ∀ x, InClosure π.range v x → (∀ g ∈ π.range, x ≠ conjTuples Q g v) → f x = 0 := by
    intro x hx hne
    by_contra hfx
    choose F hF hFa using fun a : B => a.2
    have hwd : ∀ f ∈ tupleFun k A Q, ∀ a : B, (∀ g : WithConv (E →ₐ[k] k), f (conjTuples Q (π g) v) = g.ofConv a.1) → f x = F a x := fun f hf a h => by
      have := hx (f - F a) ((tupleFun k A Q).sub_mem hf (hF a)) (by rintro _ ⟨g, rfl⟩; rw [Pi.sub_apply, h, hFa, sub_self])
      exact sub_eq_zero.1 this
    let ψ : B →ₐ[k] k := AlgHom.ofLinearMap
      { toFun := fun a => F a x
        map_add' := fun a a' => (hwd (F a + F a') ((tupleFun k A Q).add_mem (hF a) (hF a')) (a + a') fun g => by
          rw [Pi.add_apply, hFa, hFa]; exact (map_add _ _ _).symm).symm
        map_smul' := fun c a => (hwd (c • F a) ((tupleFun k A Q).smul_mem (hF a) c) (c • a) fun g => by
          rw [Pi.smul_apply, hFa]; exact (map_smul _ _ _).symm).symm }
      ((hwd 1 (one_mem _) 1 fun g => (map_one g.ofConv).symm).symm)
      (fun a a' => (hwd (F a * F a') ((tupleFun k A Q).mul_mem (hF a) (hF a')) (a * a') fun g => by
          rw [Pi.mul_apply, hFa, hFa]; exact (map_mul _ _ _).symm).symm)
    have hψ : ∀ a, ψ a = F a x := fun a => rfl
    have hbψ : b ∉ RingHom.ker ψ.toRingHom := fun h => hfx <| by
      rw [hwd f hf b hfb]; exact (RingHom.mem_ker.1 h : ψ b = 0)
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (hb (RingHom.ker ψ.toRingHom) (RingHom.ker_isPrime _) hbψ)
    let _ : Field (E ⧸ M) := Ideal.Quotient.field M
    have : Module.Finite k (E ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (E ⧸ M)
    have hbij : Function.Bijective (algebraMap k (E ⧸ M)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
    let e : k ≃ₐ[k] (E ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId k (E ⧸ M)) hbij
    let g : WithConv (E →ₐ[k] k) := toConv (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M))
    have hg : ∀ a : B, g.ofConv a.1 = ψ a := fun a => by
      have h1 : (a.1 - algebraMap k E (ψ a)) ∈ M := hle (Ideal.mem_map_of_mem _ (show a - algebraMap k B (ψ a) ∈ RingHom.ker ψ.toRingHom by
        rw [RingHom.mem_ker]
        change ψ _ = 0
        rw [map_sub, AlgHom.commutes]; exact sub_self _))
      have h2 : g.ofConv (a.1 - algebraMap k E (ψ a)) = 0 := by
        change e.symm (Ideal.Quotient.mk M _) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.2 h1, map_zero]
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h2
      exact h2
    refine hne (π g) ⟨g, rfl⟩ ?_
    funext i
    apply WithConv.ofConv_injective
    ext a
    obtain ⟨a', ha'⟩ := exists_regular_orbitMap (coord_mem_tupleFun i a) v
    have ha'' : ∀ g : WithConv (E →ₐ[k] k), (conjTuples Q (π g) v i).ofConv a = g.ofConv (φ a') := fun g => (ha' (π g)).trans (hπ g a')
    have h1 := hwd _ (coord_mem_tupleFun i a) ⟨φ a', _, coord_mem_tupleFun i a, ha''⟩ ha''
    rw [← hψ, ← hg] at h1
    exact h1.trans (ha'' g).symm
  refine ⟨fun x => f (conjTuples Q (π g₀) x), tupleFun_conj_mem hf _, (hfb g₀).trans_ne hg₀, fun x hx hne => key _ ?_ ?_⟩
  · exact hx.trans (inClosure_of_mem (MonoidHom.mem_range.2 ⟨g₀, rfl⟩) x)
  · rintro _ ⟨g, rfl⟩ h
    refine hne (π (g₀⁻¹ * g)) ⟨_, rfl⟩ ?_
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, ← h, ← Equiv.Perm.mul_apply, ← map_mul, map_inv, inv_mul_cancel, map_one]; rfl

/-- **Orbits are open in their closure**, for `G` not necessarily connected. -/
theorem exists_tupleFun_boundary_disc (v : Q → WithConv (A →ₐ[k] k)) :
    ∃ f ∈ tupleFun k A Q, f v ≠ 0 ∧ ∀ x, InOrbitClosure v x → (∀ g, x ≠ conjTuples Q g v) → f x = 0 := by
  classical
  let Γ := killSubgroup (k := k) (identityComponentIdeal k A)
  have hdom : IsDomain (A ⧸ identityComponentIdeal k A) := (Ideal.Quotient.isDomain_iff_prime _).2 (identityComponentIdeal_mem_minimalPrimes k A).1.1
  have hidx : Γ.index ≠ 0 := index_killSubgroup_identityComponentIdeal_ne_zero
  have hΓ : (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (identityComponentIdeal k A))).range = Γ := by
    ext x
    rw [mem_killSubgroup_iff]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ killsIdeal_kPointsPullHom_mk _ y, fun hx => exists_kPointsPullHom_mk_eq _ hx⟩
  obtain ⟨f, hf, hfv, hf0⟩ := exists_tupleFun_boundary_hom (Bialgebra.Quotient.mkBialgHom (R := k) (identityComponentIdeal k A)) v
  rw [hΓ] at hf0
  have : Γ.FiniteIndex := ⟨hidx⟩
  have : Fintype (WithConv (A →ₐ[k] k) ⧸ Γ) := Fintype.ofFinite _
  let r : WithConv (A →ₐ[k] k) ⧸ Γ → WithConv (A →ₐ[k] k) := Quotient.out
  have hr : ∀ g, ∃ i, ∃ γ ∈ Γ, g = γ * r i := fun g => by
    refine ⟨(g : WithConv (A →ₐ[k] k) ⧸ Γ), g * (r g)⁻¹, ?_, by group⟩
    have h1 : (r g)⁻¹ * g ∈ Γ := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have h2 := (inferInstance : Γ.Normal).conj_mem _ h1 (r g)
    rwa [mul_inv_cancel_left] at h2
  have he : ∀ i, ∃ e ∈ tupleFun k A Q, e v ≠ 0 ∧ (¬ InClosure Γ (conjTuples Q (r i) v) v → ∀ x, InClosure Γ (conjTuples Q (r i) v) x → e x = 0) := fun i => by
    by_cases h : InClosure Γ (conjTuples Q (r i) v) v
    · exact ⟨1, one_mem _, one_ne_zero, fun h' => absurd h h'⟩
    · have h' := h
      unfold InClosure at h
      push Not at h
      obtain ⟨e, he, h0, hv⟩ := h
      exact ⟨e, he, hv, fun _ x hx => hx e he h0⟩
  choose e heF hev he0 using he
  refine ⟨f * ∏ i, e i, (tupleFun k A Q).mul_mem hf ((tupleFun k A Q).prod_mem fun i _ => heF i), ?_, fun x hx hne => ?_⟩
  · rw [Pi.mul_apply, Finset.prod_apply]
    exact mul_ne_zero hfv (Finset.prod_ne_zero_iff.2 fun i _ => hev i)
  · obtain ⟨i, hi⟩ : ∃ i, InClosure Γ (conjTuples Q (r i) v) x := by
      by_contra! h
      unfold InClosure at h
      push Not at h
      choose d hdF hd0 hdx using h
      refine Finset.prod_ne_zero_iff.2 (fun i (_ : i ∈ Finset.univ) => hdx i) ?_
      rw [← Finset.prod_apply]
      refine hx _ ((tupleFun k A Q).prod_mem fun i _ => hdF i) fun g => ?_
      obtain ⟨i, γ, hγ, rfl⟩ := hr g
      rw [Finset.prod_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [map_mul]
      exact hd0 i γ hγ
    rw [Pi.mul_apply, Finset.prod_apply]
    by_cases h : InClosure Γ (conjTuples Q (r i) v) v
    · rw [hf0 x ((h.symm_of_conj hidx).trans hi) fun g _ => hne g, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (he0 i h x hi), mul_zero]

/-- A rational representation `ρ` with an equivariant map `ev` such that `ev v ≠ 0` and `ev` vanishes on the boundary of the orbit of `v`; `G` need not
be connected. -/
theorem exists_rationalRep_boundary_disc (v : Q → WithConv (A →ₐ[k] k)) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V) (ρ : Representation k (WithConv (A →ₐ[k] k)) V)
      (ev : (Q → WithConv (A →ₐ[k] k)) → V), IsRational ρ ∧ (∀ g x, ρ g (ev x) = ev (conjTuples Q g x)) ∧
      (∀ Λ : Module.Dual k V, (fun x => Λ (ev x)) ∈ tupleFun k A Q) ∧ ev v ≠ 0 ∧
      ∀ x, InOrbitClosure v x → (∀ g, x ≠ conjTuples Q g v) → ev x = 0 := by
  obtain ⟨f, hf, hfv, hf0⟩ := exists_tupleFun_boundary_disc v
  let F := Submodule.span k (Set.range fun g : WithConv (A →ₐ[k] k) => fun x => f (conjTuples Q g x))
  have : FiniteDimensional k F := finiteDimensional_span_conj hf
  have hF : F ≤ Subalgebra.toSubmodule (tupleFun k A Q) := Submodule.span_le.2 <| by
    rintro _ ⟨g, rfl⟩
    exact tupleFun_conj_mem hf g
  have hstab : ∀ g, ∀ f' ∈ F, (fun x => f' (conjTuples Q g x)) ∈ F := by
    intro g f' hf'
    induction hf' using Submodule.span_induction with
    | mem f' h =>
      obtain ⟨h, rfl⟩ := h
      refine Submodule.subset_span ⟨h * g, ?_⟩
      funext x
      change f (conjTuples Q (h * g) x) = f (conjTuples Q h (conjTuples Q g x))
      rw [map_mul]; rfl
    | zero => exact F.zero_mem
    | add f₁ f₂ _ _ h₁ h₂ => exact F.add_mem h₁ h₂
    | smul c f₁ _ h₁ => exact F.smul_mem c h₁
  obtain ⟨ρ, ev, h1, h2, h3, h4⟩ := exists_rationalRep_dual (conjTuples Q) F hstab fun f' hf' x => exists_regular_orbitMap (hF hf') x
  have hfF : f ∈ F := Submodule.subset_span ⟨1, by funext x; change f (conjTuples Q 1 x) = f x; rw [map_one]; rfl⟩
  refine ⟨Module.Dual k F, inferInstance, inferInstance, inferInstance, ρ, ev, h1, h2, fun Λ => ?_, fun h => hfv ?_, fun x hx hne => ?_⟩
  · obtain ⟨f', hf'⟩ := h4 Λ
    simp only [hf', h3]
    exact hF f'.2
  · exact (h3 v ⟨f, hfF⟩).symm.trans (by rw [h]; rfl)
  · ext f'
    rw [h3]
    change f'.1 x = 0
    have : ∀ f' ∈ F, f' x = 0 := by
      intro f' hf'
      induction hf' using Submodule.span_induction with
      | mem f' h =>
        obtain ⟨g₀, rfl⟩ := h
        refine hf0 _ (hx.conj g₀) fun g h => hne (g₀⁻¹ * g) ?_
        rw [map_mul, Equiv.Perm.mul_apply, ← h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      | zero => rfl
      | add f₁ f₂ _ _ h₁ h₂ => rw [Pi.add_apply, h₁, h₂, add_zero]
      | smul c f₁ _ h₁ => rw [Pi.smul_apply, h₁, smul_zero]
    exact this f'.1 f'.2

end Boundary

end DisconnectedKempf

end GroupScheme
end AlgebraicGeometry
