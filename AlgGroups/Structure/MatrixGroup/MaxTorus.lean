/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.MatrixGroup.WeightTorus
import AlgGroups.Structure.SimpleFactors.Generation

/-!
# A criterion for the diagonal torus of a matrix group to be maximal

Let `T₀ = wtTorusIdeal k w ⊆ GL_n` be the diagonal torus attached to a spanning weight map
`w : n → ℤ^r`, and `J` a Hopf ideal of `GLHopf k n` with `J ≤ T₀` (so `T₀ ≤ G = Spec (GLHopf ⧸ J)`).

* `GLHopf.glPoint g`: the `k`-point of `GL_n` given by a matrix `g ∈ GL_n(k)`.
* `wtTorusIdeal_le_of_isTorusIdeal`: if the points of `G` commuting with `T₀(k)` are diagonal, and
  every diagonal point of `G` is `t · f` with `t ∈ T₀(k)` and `f ^ m = 1` (a fixed `m > 0`), then a
  torus ideal `K` with `J ≤ K ≤ T₀` equals `T₀`. Proof: the restriction `X(K) → X(T₀)` of characters
  is injective (a character trivial on `T₀` has `χ^m = 1` on `K(k)`, so is torsion, hence `0`),
  hence `k[X(K)] → k[X(T₀)]` is injective.
* `isMaxTorusIdeal_map_wtTorusIdeal`: the image of `wtTorusIdeal` in `GLHopf k n ⧸ J` is a maximal
  torus ideal.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

section MaxTorusCriterion

variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}

omit [IsAlgClosed k] in
/-- The `k`-point of `GL_n` defined by a matrix `g ∈ GL_n(k)`. -/
noncomputable def GLHopf.glPoint (g : Matrix.GeneralLinearGroup n k) :
    WithConv (GLHopf k n →ₐ[k] k) :=
  (GLHopf.pointsEquiv k k n).symm g

omit [IsAlgClosed k] in
lemma GLHopf.glPoint_mul (g h : Matrix.GeneralLinearGroup n k) :
    GLHopf.glPoint (g * h) = GLHopf.glPoint g * GLHopf.glPoint h :=
  map_mul (GLHopf.pointsEquiv k k n).symm g h

omit [IsAlgClosed k] in
lemma GLHopf.glPoint_one : GLHopf.glPoint (1 : Matrix.GeneralLinearGroup n k) = 1 :=
  map_one (GLHopf.pointsEquiv k k n).symm

omit [IsAlgClosed k] in
lemma GLHopf.glPoint_inv (g : Matrix.GeneralLinearGroup n k) :
    GLHopf.glPoint g⁻¹ = (GLHopf.glPoint g)⁻¹ :=
  map_inv (GLHopf.pointsEquiv k k n).symm g

omit [IsAlgClosed k] in
lemma GLHopf.glPoint_pow (g : Matrix.GeneralLinearGroup n k) (m : ℕ) :
    GLHopf.glPoint (g ^ m) = (GLHopf.glPoint g) ^ m :=
  map_pow (GLHopf.pointsEquiv k k n).symm g m

omit [IsAlgClosed k] in
lemma GLHopf.pointsEquiv_glPoint (g : Matrix.GeneralLinearGroup n k) :
    GLHopf.pointsEquiv k k n (GLHopf.glPoint g) = g :=
  (GLHopf.pointsEquiv k k n).apply_symm_apply g

omit [IsAlgClosed k] in
lemma GLHopf.glPoint_injective :
    Function.Injective (GLHopf.glPoint (k := k) (n := n)) :=
  (GLHopf.pointsEquiv k k n).symm.injective

omit [IsAlgClosed k] in
lemma ofConv_pow_groupLike {B : Type u} [CommRing B] [HopfAlgebra k B]
    (t : WithConv (B →ₐ[k] k)) (x : GroupLike k B) (m : ℕ) :
    (t ^ m).ofConv x.val = t.ofConv x.val ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact one_ofConv_groupLike x
  | succ m ih => rw [pow_succ, pow_succ, mul_ofConv_groupLike, ih]

variable (k) in
/-- **Core of the maximal torus criterion.** -/
theorem wtTorusIdeal_le_of_isTorusIdeal {w : n → (Fin r → ℤ)}
    (hw : AddSubgroup.closure (Set.range w) = ⊤) (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k]
    (hcent : ∀ g : Matrix.GeneralLinearGroup n k,
      KillsIdeal k (GLHopf k n) J (GLHopf.glPoint g) →
      (∀ t : Matrix.GeneralLinearGroup n k,
        KillsIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) (GLHopf.glPoint t) → t * g = g * t) →
      ∀ i j, i ≠ j → (g : Matrix n n k) i j = 0)
    (hfin : ∃ m : ℕ, 0 < m ∧ ∀ g : Matrix.GeneralLinearGroup n k,
      KillsIdeal k (GLHopf k n) J (GLHopf.glPoint g) →
      (∀ i j, i ≠ j → (g : Matrix n n k) i j = 0) →
      ∃ t : Matrix.GeneralLinearGroup n k,
        KillsIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) (GLHopf.glPoint t) ∧ (t⁻¹ * g) ^ m = 1)
    (K : Ideal (GLHopf k n)) (hK : IsTorusIdeal k (GLHopf k n) K) (hJK : J ≤ K)
    (hKT : K ≤ wtTorusIdeal.{u} k w) : wtTorusIdeal.{u} k w ≤ K := by
  obtain ⟨m, hm, hfin⟩ := hfin
  have hKh : K.IsHopfIdeal k := hK.isHopfIdeal
  have hKd : IsDomain (GLHopf k n ⧸ K) := hK.isDomain
  have hT0 := isTorusIdeal_wtTorusIdeal.{u} k hw
  have hT0h : (wtTorusIdeal.{u} k w).IsHopfIdeal k := hT0.isHopfIdeal
  let π : (GLHopf k n ⧸ K) →ₐc[k] (GLHopf k n ⧸ wtTorusIdeal.{u} k w) :=
    quotLiftBialgHom K (Bialgebra.Quotient.mkBialgHom (R := k) (wtTorusIdeal.{u} k w))
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hKT ha))
  have hπ : ∀ a, π (Ideal.Quotient.mk K a) = Ideal.Quotient.mk (wtTorusIdeal.{u} k w) a :=
    fun a => rfl
  -- injectivity of π on group-like elements
  have hinj : ∀ ξ : GroupLike k (GLHopf k n ⧸ K), groupLikeMap π ξ = 1 → ξ = 1 := by
    intro ξ hξ
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ξ.val
    have h1 : Ideal.Quotient.mk (wtTorusIdeal.{u} k w) a = 1 := by
      have := congrArg GroupLike.val hξ
      rw [groupLikeMap_val, ← ha, hπ] at this
      exact this
    have ha1 : a - 1 ∈ wtTorusIdeal.{u} k w := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, map_one, sub_self]
    -- `a^m - 1 ∈ K`
    have hmem : a ^ m - 1 ∈ K := by
      refine mem_of_forall_killsIdeal (k := k) K ?_
      intro g hg
      have hgJ : KillsIdeal k (GLHopf k n) J g := fun x hx => hg x (hJK hx)
      set ĝ := GLHopf.pointsEquiv k k n g with hĝ
      have hgĝ : GLHopf.glPoint ĝ = g := by
        simp [GLHopf.glPoint, hĝ]
      have hgK : g ∈ killSubgroup (k := k) K := (mem_killSubgroup_iff K g).2 hg
      have hKillT : ∀ t : Matrix.GeneralLinearGroup n k,
          KillsIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) (GLHopf.glPoint t) →
          GLHopf.glPoint t ∈ killSubgroup (k := k) K := fun t ht =>
        (mem_killSubgroup_iff K _).2 (fun x hx => ht x (hKT hx))
      have hcomm : ∀ t : Matrix.GeneralLinearGroup n k,
          KillsIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) (GLHopf.glPoint t) →
          t * ĝ = ĝ * t := by
        intro t ht
        have h := mul_comm_of_mem_killSubgroup_torus K hK.isTorus (hKillT t ht) hgK
        apply GLHopf.glPoint_injective (k := k) (n := n)
        rw [GLHopf.glPoint_mul, GLHopf.glPoint_mul, hgĝ, h]
      have hdiag := hcent ĝ (by rw [hgĝ]; exact hgJ) hcomm
      obtain ⟨t, ht, htm⟩ := hfin ĝ (by rw [hgĝ]; exact hgJ) hdiag
      set f := t⁻¹ * ĝ with hf
      have hgtf : g = GLHopf.glPoint t * GLHopf.glPoint f := by
        rw [← GLHopf.glPoint_mul, hf, mul_inv_cancel_left, hgĝ]
      have hfK : GLHopf.glPoint f ∈ killSubgroup (k := k) K := by
        have : GLHopf.glPoint f = (GLHopf.glPoint t)⁻¹ * g := by
          rw [hf, GLHopf.glPoint_mul, GLHopf.glPoint_inv, hgĝ]
        rw [this]
        exact mul_mem (inv_mem (hKillT t ht)) hgK
      have htK := hKillT t ht
      -- the points of `B' = GLHopf ⧸ K`
      let tq := kPointLift K _ ((mem_killSubgroup_iff K _).1 htK)
      let fq := kPointLift K _ ((mem_killSubgroup_iff K _).1 hfK)
      let gq := kPointLift K g hg
      have hgq : gq = tq * fq := by
        apply kPointsPullHom_mk_injective K
        rw [map_mul, kPointsPullHom_kPointLift, kPointsPullHom_kPointLift,
          kPointsPullHom_kPointLift, ← hgtf]
      have hfq : fq ^ m = 1 := by
        apply kPointsPullHom_mk_injective K
        rw [map_pow, kPointsPullHom_kPointLift, map_one, ← GLHopf.glPoint_pow, htm,
          GLHopf.glPoint_one]
      have hvg : g.ofConv a = gq.ofConv ξ.val := by rw [← ha]; rfl
      have hvt : tq.ofConv ξ.val = 1 := by
        rw [← ha]
        change (GLHopf.glPoint t).ofConv a = 1
        have := ht (a - 1) ha1
        rwa [map_sub, map_one, sub_eq_zero] at this
      have hvf : fq.ofConv ξ.val ^ m = 1 := by
        rw [← ofConv_pow_groupLike, hfq]; exact one_ofConv_groupLike ξ
      rw [map_sub, map_pow, map_one, hvg, hgq, mul_ofConv_groupLike, hvt, one_mul, hvf, sub_self]
    have hxm : ξ ^ m = 1 := by
      apply GroupLike.val_injective
      change ξ.val ^ m = 1
      rw [← ha, ← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk K), ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
    have hfree := free_charLattice K hK.isTorus
    have h0 : (m : ℤ) • (Additive.ofMul ξ : CharLattice k K) = 0 := by
      rw [natCast_zsmul, ← ofMul_pow, hxm]; rfl
    have := (smul_eq_zero.1 h0).resolve_left (by exact_mod_cast hm.ne')
    exact Additive.ofMul.injective this
  -- the restriction map on characters, as a group hom
  let ρ : CharLattice k K →+ CharLattice k (wtTorusIdeal.{u} k w) :=
    MonoidHom.toAdditive (groupLikeMap π)
  have hρ : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Additive.toMul.injective (hinj _ (Additive.ofMul.injective hx))
  let eK := torusCharEquiv K hK.isTorus
  let e0 := torusCharEquiv (wtTorusIdeal.{u} k w) hT0.isTorus
  have hΦ : ∀ z : AddMonoidAlgebra k (CharLattice k K),
      e0 (π (eK.symm z)) = AddMonoidAlgebra.mapDomainBialgHom k ρ z := by
    intro z
    have : (e0.toBialgHom.comp (π.comp eK.symm.toBialgHom)) =
        AddMonoidAlgebra.mapDomainBialgHom k ρ := by
      apply AddMonoidAlgebra.bialgHom_ext
      intro x
      have hx : eK.symm (AddMonoidAlgebra.single x (1 : k)) =
          (Additive.toMul x : GroupLike k (GLHopf k n ⧸ K)).val := by
        have h := torusCharEquiv_groupLike K hK.isTorus (Additive.toMul x)
        simp only [ofMul_toMul] at h
        rw [← h]
        exact BialgEquiv.symm_apply_apply eK _
      change e0 (π (eK.symm (AddMonoidAlgebra.single x (1 : k)))) = _
      rw [hx]
      change e0 (groupLikeMap π (Additive.toMul x)).val = _
      rw [torusCharEquiv_groupLike, AddMonoidAlgebra.mapDomainBialgHom_single]
      rfl
      exact Subsingleton.elim _ _
    exact congrArg (fun F => F z) this
  have hinjΦ : Function.Injective (AddMonoidAlgebra.mapDomainBialgHom k ρ) := by
    intro x y hxy
    exact AddMonoidAlgebra.mapDomain_injective hρ hxy
  have hπinj : Function.Injective π := by
    intro x y hxy
    have h1 := hΦ (eK x)
    have h2 := hΦ (eK y)
    rw [BialgEquiv.symm_apply_apply] at h1 h2
    rw [hxy] at h1
    exact eK.injective (hinjΦ (h1.symm.trans h2))
  intro b hb
  have : π (Ideal.Quotient.mk K b) = 0 := by
    rw [hπ]; exact Ideal.Quotient.eq_zero_iff_mem.2 hb
  exact Ideal.Quotient.eq_zero_iff_mem.1 (hπinj (this.trans (map_zero π).symm))

/-- **Maximal torus criterion.** Let `w : n → ℤ^r` span `ℤ^r`, and `J ≤ wtTorusIdeal w` a Hopf
ideal of `GLHopf k n` (so `G = Spec (GLHopf ⧸ J)` contains the diagonal torus `T`). Suppose that
every point of `G` commuting with `T(k)` is diagonal, and that for some `m > 0` every diagonal point
`g` of `G` is `t · f` with `t ∈ T(k)` and `f ^ m = 1`. Then the image of `wtTorusIdeal w` in
`GLHopf k n ⧸ J` is a maximal torus ideal. -/
theorem isMaxTorusIdeal_map_wtTorusIdeal {w : n → (Fin r → ℤ)}
    (hw : AddSubgroup.closure (Set.range w) = ⊤) (J : Ideal (GLHopf k n)) [J.IsHopfIdeal k]
    (hJ : J ≤ wtTorusIdeal.{u} k w)
    (hcent : ∀ g : Matrix.GeneralLinearGroup n k,
      KillsIdeal k (GLHopf k n) J (GLHopf.glPoint g) →
      (∀ t : Matrix.GeneralLinearGroup n k,
        KillsIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) (GLHopf.glPoint t) → t * g = g * t) →
      ∀ i j, i ≠ j → (g : Matrix n n k) i j = 0)
    (hfin : ∃ m : ℕ, 0 < m ∧ ∀ g : Matrix.GeneralLinearGroup n k,
      KillsIdeal k (GLHopf k n) J (GLHopf.glPoint g) →
      (∀ i j, i ≠ j → (g : Matrix n n k) i j = 0) →
      ∃ t : Matrix.GeneralLinearGroup n k,
        KillsIdeal k (GLHopf k n) (wtTorusIdeal.{u} k w) (GLHopf.glPoint t) ∧ (t⁻¹ * g) ^ m = 1) :
    IsMaxTorusIdeal k (GLHopf k n ⧸ J) ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk J)) := by
  refine ⟨isTorusIdeal_map_wtTorusIdeal k hw J hJ, fun K hK hKle => ?_⟩
  have hK' := hK.comap_mk J
  have hJK : J ≤ K.comap (Ideal.Quotient.mk J) := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact K.zero_mem
  have hKT : K.comap (Ideal.Quotient.mk J) ≤ wtTorusIdeal.{u} k w := by
    intro a ha
    obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1
      (hKle ha)
    have : a - b ∈ J := Ideal.Quotient.eq.1 hba.symm
    have := (wtTorusIdeal.{u} k w).add_mem (hJ this) hb
    simpa using this
  have hle := wtTorusIdeal_le_of_isTorusIdeal k hw J hcent hfin _ hK' hJK hKT
  refine le_antisymm hKle fun z hz => ?_
  obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hz
  exact hle hb

end MaxTorusCriterion

end GroupScheme
end AlgebraicGeometry
