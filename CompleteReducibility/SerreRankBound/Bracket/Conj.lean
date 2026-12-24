/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Bracket.Ext
import CompleteReducibility.SerreRankBound.Char.Height
import CompleteReducibility.SerreRankBound.Support.LieConjugacy

/-!
# Homomorphisms from `SL₂` to a parabolic subgroup and the element `dω(1)`

Let `ω` be a cocharacter of a maximal torus of the connected reductive group `H` with `⟨α, ω⟩ ≤ 2` for all roots `α`, let `P = L Q` be the parabolic subgroup `P_ω`, let `t₀ = dω(1)`, and
suppose that the characteristic is odd. Let `φ : SL₂ → P` be a homomorphism, and let `ψ : SL₂ → L` be its composite with `P → L`.

* `exists_conj_t0_one`: the elements of `t₀ + Lie(Q)` are conjugate to `t₀` under `Q(k)`.
* `conj_eq_limit`: if `Ad(u) t₀` is fixed by `g ∈ P`, then `u⁻¹ g u` is the image of `g` in `L`.
* `exists_normal_form`: **if the image of `φ` is not completely reducible, but the image of `ψ` is, then after conjugation by an element of `Q` the homomorphisms `φ` and `ψ` agree on the
  diagonal torus, and for some `i` the coefficient of `t ^ ((p - 1) pⁱ)` in `Ad(φ(x(t))) t₀` is not zero.**
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct Classical

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1

open LeviProjection SerreBound LinearlyReductiveExtension LevelCohomology ParabolicLie
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
open SL2Hom (ptHom)
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
  {ω : Cocharacter k (Spec[k] A)} (hω : CocharFactorsThrough I ω)

theorem Ad_mul_apply (x y : WithConv (A →ₐ[k] k)) (v : PointDerivation k A) : Ad (x * y) v = Ad x (Ad y v) := LinearMap.congr_fun (map_mul (AdRep k A) x y) v

theorem Ad_one_apply (v : PointDerivation k A) : Ad (1 : WithConv (A →ₐ[k] k)) v = v := LinearMap.congr_fun (map_one (AdRep k A)) v

variable {hω} in
theorem Wge_two_le (hlev : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I ω hω α ≤ 2) : Wge hT hω 2 ≤ Geq hT hω 2 := iSup₂_le fun δ hδ x hx => by
  by_cases h0 : x = 0
  · rw [h0]; exact Submodule.zero_mem _
  have hδr : δ ∈ rootSet I hT.isTorus := ⟨by rintro rfl; rw [map_zero] at hδ; omega, (Submodule.ne_bot_iff _).2 ⟨x, hx, h0⟩⟩
  exact Submodule.mem_iSup_of_mem δ (Submodule.mem_iSup_of_mem (le_antisymm (hlev δ hδr) hδ) hx)

/-- **The elements of `t₀ + Lie(Q)` are conjugate to `t₀` under `Q(k)`.** -/
theorem exists_conj_t0_one (hlev : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I ω hω α ≤ 2) (h2 : (2 : k) ≠ 0) {d : PointDerivation k A} (hd : d ∈ Wge hT hω 1) :
    ∃ u ∈ QPts I hred hT (levQ hω) 1 k, Ad u (cocharDer k ω) = cocharDer k ω + d := by
  -- modulo the second level
  have key : ∀ x ∈ Wge hT hω 1, ∃ u ∈ QPts I hred hT (levQ hω) 1 k, Ad u (cocharDer k ω) - (cocharDer k ω + x) ∈ Wge hT hω 2 := by
    intro x hx
    have hsub : ∀ δ, (⨆ (_ : 1 ≤ cocharLatticeOf I ω hω δ), pdWeightSpace I hT.isTorus δ) ≤ Wge hT hω 1 := fun δ =>
      le_iSup (fun δ => ⨆ (_ : 1 ≤ cocharLatticeOf I ω hω δ), pdWeightSpace I hT.isTorus δ) δ
    have htriv : ∀ x ∈ Wge hT hω 2, ∃ u ∈ QPts I hred hT (levQ hω) 1 k, Ad u (cocharDer k ω) - (cocharDer k ω + x) ∈ Wge hT hω 2 := fun x hx =>
      ⟨1, one_mem _, by rw [Ad_one_apply, sub_add_cancel_left]; exact Submodule.neg_mem _ hx⟩
    unfold Wge at hx
    induction hx using Submodule.iSup_induction' with
    | zero => exact htriv 0 (Submodule.zero_mem _)
    | add x y hx hy ihx ihy =>
      obtain ⟨u, hu, hux⟩ := ihx
      obtain ⟨v, hv, hvy⟩ := ihy
      refine ⟨u * v, mul_mem hu hv, ?_⟩
      have h3 := Ad_Q_sub_mem hred hT hω le_rfl hu 1 y hy
      have h4 := Ad_Q_sub_mem hred hT hω le_rfl hu 2 _ hvy
      have e : Ad (u * v) (cocharDer k ω) - (cocharDer k ω + (x + y)) = (Ad u (cocharDer k ω) - (cocharDer k ω + x)) + (Ad u y - y) +
          ((Ad u (Ad v (cocharDer k ω) - (cocharDer k ω + y)) - (Ad v (cocharDer k ω) - (cocharDer k ω + y))) + (Ad v (cocharDer k ω) - (cocharDer k ω + y))) := by
        rw [Ad_mul_apply, map_sub, map_add]; abel
      rw [e]
      exact Submodule.add_mem _ (Submodule.add_mem _ hux (Wge_mono hT (by norm_num) h3)) (Submodule.add_mem _ (Wge_mono hT (by norm_num) h4) hvy)
    | mem δ x hx =>
      by_cases hδ : 1 ≤ cocharLatticeOf I ω hω δ
      · rw [iSup_pos hδ] at hx
        by_cases hδ2 : 2 ≤ cocharLatticeOf I ω hω δ
        · exact htriv x (mem_Wge hT hδ2 hx)
        have hδ1 : cocharLatticeOf I ω hω δ = 1 := by omega
        by_cases hx0 : x = 0
        · rw [hx0]; exact htriv 0 (Submodule.zero_mem _)
        have hδr : δ ∈ rootSet I hT.isTorus := ⟨by rintro rfl; rw [map_zero] at hδ; omega, (Submodule.ne_bot_iff _).2 ⟨x, hx, hx0⟩⟩
        rw [pdWeightSpace_eq_span_rootDer I hred hT hδr] at hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
        refine ⟨rootPt I hred hT hδr (-c), Subgroup.subset_closure ⟨δ, hδr, -c, ?_, rfl⟩, ?_⟩
        · change ((1 : ℕ) : ℚ) ≤ ((cocharLatticeOf I ω hω δ : ℤ) : ℚ); rw [hδ1]; norm_num
        · have h3 := Ad_rootPt_t0 (hω := hω) hred hT hδr (by omega) (-c)
          rw [hδ1, Int.cast_one, one_smul, neg_smul, ← sub_eq_add_neg, sub_sub] at h3
          exact h3
      · rw [iSup_neg hδ, Submodule.mem_bot] at hx
        rw [hx]; exact htriv 0 (Submodule.zero_mem _)
  obtain ⟨u, hu, h3⟩ := key d hd
  set r := Ad u (cocharDer k ω) - (cocharDer k ω + d) with hr
  obtain ⟨v, hv, h4⟩ := exists_conj_t0 hred hT hω hlev h2 (Wge_two_le hT hlev (Submodule.neg_mem _ h3))
  have h5 := Wge_three hT hlev (Wge_mono hT (by norm_num) (Ad_Q_sub_mem hred hT hω le_rfl hu 2 _ (Submodule.neg_mem _ h3)))
  have hv' : v ∈ QPts I hred hT (levQ hω) 1 k := by
    refine (Subgroup.closure_mono ?_) hv
    rintro x ⟨β, hβ, r, hle, hx⟩
    exact ⟨β, hβ, r, le_trans (by norm_num) hle, hx⟩
  refine ⟨u * v, mul_mem hu hv', ?_⟩
  rw [Ad_mul_apply, h4, map_add, sub_eq_zero.1 h5, hr]; abel

theorem mem_uni_of_mem_Q {u : WithConv (A →ₐ[k] k)} (hu : u ∈ QPts I hred hT (levQ hω) 1 k) : u ∈ uniSubgroup k k ω :=
  (killsIdeal_unipotent_iff k _).1 ((Dy_one_iff ω).1 ((QPts_Dy I hred hT ω hω (levQ hω) 1 one_pos (levQ_int hω) le_rfl hu).mono ω (by norm_num)))

include hred in
/-- **The elements of `P` which fix `Ad(u) t₀`.** -/
theorem conj_eq_limit (hlev : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I ω hω α ≤ 2) (h2 : (2 : k) ≠ 0) {u : WithConv (A →ₐ[k] k)} (hu : u ∈ uniSubgroup k k ω)
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ parSubgroup k k ω) (hfix : Ad g (Ad u (cocharDer k ω)) = Ad u (cocharDer k ω)) : u⁻¹ * g * u = limitMapPoints ω ⟨g, hg⟩ := by
  have huP := mem_parSubgroup_of_mem_uniSubgroup hu
  have h1 : u⁻¹ * g * u ∈ parSubgroup k k ω := mul_mem (mul_mem (inv_mem huP) hg) huP
  have h3 : u⁻¹ * g * u ∈ leviSubgroup k k ω := (killsIdeal_levi_iff k _).1 (levi_of_fixes hred hT hω hlev h2 ((killsIdeal_parabolic_iff k _).2 h1) (by
    rw [Ad_mul_apply, Ad_mul_apply, hfix, ← Ad_mul_apply, inv_mul_cancel, Ad_one_apply]))
  rw [← limitMapPoints_eq_self ω h3]
  have h4 : (⟨u⁻¹ * g * u, h1⟩ : parSubgroup k k ω) = ⟨u, huP⟩⁻¹ * ⟨g, hg⟩ * ⟨u, huP⟩ := rfl
  have h5 : limitMapPoints ω ⟨u⁻¹ * g * u, h1⟩ = limitMapPoints ω ⟨g, hg⟩ := by
    rw [h4, map_mul, map_mul, map_inv, limitMapPoints_uni ω hu, inv_one, one_mul, mul_one]
  exact h5

/-- The elements of `P` do not lower the levels. -/
theorem Ad_mem_Wge {g : WithConv (A →ₐ[k] k)} (hg : g ∈ parSubgroup k k ω) {n : ℤ} {x : PointDerivation k A} (hx : x ∈ Wge hT hω n) : Ad g x ∈ Wge hT hω n := by
  have h1 : Wge hT hω n ≤ (Wge hT hω n).comap (Ad g).toLinearMap := iSup₂_le fun δ hδ x hx => by
    change Ad g x ∈ Wge hT hω n
    rw [Wge, mem_iSup_pdWeightSpace_iff]
    intro α hα
    by_contra hne
    exact hα (hδ.trans (le_of_proj_ne_zero (hT := hT) hω hg hx hne))
  exact h1 hx

include hred in
/-- The elements of `P` fix `t₀` modulo `Lie(Q)`. -/
theorem Ad_t0_sub_mem {g : WithConv (A →ₐ[k] k)} (hg : g ∈ parSubgroup k k ω) : Ad g (cocharDer k ω) - cocharDer k ω ∈ Wge hT hω 1 := by
  obtain ⟨q, hq, l, hl, rfl⟩ := inLQ_one I hred hT ω hω (levQ hω) 1 one_pos (levQ_int hω) (fun β _ => ⟨_, rfl⟩) ((killsIdeal_parabolic_iff k _).2 hg)
  rw [Ad_mul_apply, levi_fixes hl]
  exact Ad_Q_sub_mem hred hT hω le_rfl hq 0 _ (mem_Wge hT (by rw [map_zero]) (t0_mem hT hω))

variable {p : ℕ} [Fact p.Prime] [CharP k p]

include hred in
/-- **A normal form.** -/
theorem exists_normal_form (h2 : Odd p) (hlev : ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I ω hω α ≤ 2) (φ ψ : A →ₐc[k] SLHopf k (Fin 2))
    (hφ : ∀ x, kPointsPullHom (k := k) φ x ∈ parSubgroup k k ω) (hψ : ∀ x, kPointsPullHom (k := k) ψ x = limitMapPoints ω ⟨kPointsPullHom (k := k) φ x, hφ x⟩)
    (hcr : GCR (kPointsPullHom (k := k) ψ).range) (hn : ¬ GCR (kPointsPullHom (k := k) φ).range) :
    ∃ (φ' : A →ₐc[k] SLHopf k (Fin 2)) (hφ' : ∀ x, kPointsPullHom (k := k) φ' x ∈ parSubgroup k k ω),
      (∀ x, kPointsPullHom (k := k) ψ x = limitMapPoints ω ⟨kPointsPullHom (k := k) φ' x, hφ' x⟩) ∧ (∀ t, ptHom φ' (tor t) = ptHom ψ (tor t)) ∧
      ∃ (i : ℕ) (f : Module.Dual k (PointDerivation k A)) (q : Polynomial k), (∀ t, f (Ad (ptHom φ' (upper t)) (cocharDer k ω)) = q.eval t) ∧ q.coeff ((p - 1) * p ^ i) ≠ 0 := by
  have h2k : (2 : k) ≠ 0 := by
    intro h0
    have h3 : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).1 (by exact_mod_cast h0)
    have h4 := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h3
    rw [h4] at h2; exact absurd h2 (by decide)
  have hrat : IsRational (adAct φ) := fun f v => by
    obtain ⟨F, hF⟩ := isRational_AdRep (k := k) (A := A) f v
    exact ⟨φ F, fun g => hF _⟩
  obtain ⟨D, hx, hy⟩ := exists_polyLE_mat hrat
  have hact : ∀ g v, mat (adAct φ) g v = Ad (ptHom φ g) v := fun _ _ => rfl
  have hconj : ∀ {v : PointDerivation k A}, v - cocharDer k ω ∈ Wge hT hω 1 → ∃ u ∈ uniSubgroup k k ω, Ad u (cocharDer k ω) = v := fun {v} hv => by
    obtain ⟨u, hu, h3⟩ := exists_conj_t0_one hred hT hω hlev h2k hv
    exact ⟨u, mem_uni_of_mem_Q hred hT hω hu, by rw [h3, add_sub_cancel]⟩
  rcases exists_fixed_or_top h2 hx hy (W := Wge hT hω 1) (fun g v hv => Ad_mem_Wge hT hω (hφ _) hv) (v₀ := cocharDer k ω) (fun g => Ad_t0_sub_mem hred hT hω (hφ _)) with
    ⟨v, hv, hfix⟩ | ⟨i, v, f, q, hv, hvt, hfq, hq⟩
  · exfalso
    obtain ⟨u, hu, rfl⟩ := hconj hv
    have h1 : conjSubgroup u⁻¹ (kPointsPullHom (k := k) φ).range = (kPointsPullHom (k := k) ψ).range := by
      have h3 : ∀ x, u⁻¹ * kPointsPullHom (k := k) φ x * u = kPointsPullHom (k := k) ψ x := fun x => by
        rw [hψ]
        refine conj_eq_limit hred hT hω hlev h2k hu (hφ x) ?_
        have := hfix (SLHopf.pointsEquiv k k (Fin 2) x)
        rwa [← apply_eq_mat] at this
      ext y
      rw [conjSubgroup, Subgroup.mem_map]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, by rw [← h3]; simp⟩
      · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, by rw [← h3]; simp⟩
    exact hn ((gcr_conj_iff _ u⁻¹).1 (h1 ▸ hcr))
  · obtain ⟨u, hu, rfl⟩ := hconj hv
    have huP := mem_parSubgroup_of_mem_uniSubgroup hu
    have hφ' : ∀ x, kPointsPullHom (k := k) (Conjugation.conjHom φ u⁻¹) x ∈ parSubgroup k k ω := fun x => by
      rw [Conjugation.conjHom_points]; exact mul_mem (mul_mem (inv_mem huP) (hφ x)) (inv_mem (inv_mem huP))
    refine ⟨Conjugation.conjHom φ u⁻¹, hφ', fun x => ?_, fun t => ?_, i, f ∘ₗ (Ad u).toLinearMap, q, fun t => ?_, hq⟩
    · have h3 : (⟨_, hφ' x⟩ : parSubgroup k k ω) = ⟨u, huP⟩⁻¹ * ⟨_, hφ x⟩ * ⟨u, huP⟩⁻¹⁻¹ := Subtype.ext (Conjugation.conjHom_points φ u⁻¹ x)
      rw [hψ, h3, map_mul, map_mul, inv_inv, map_inv, limitMapPoints_uni ω hu, inv_one, one_mul, mul_one]
    · change kPointsPullHom (k := k) _ _ = kPointsPullHom (k := k) _ _
      rw [hψ, Conjugation.conjHom_points, inv_inv]
      exact conj_eq_limit hred hT hω hlev h2k hu (hφ _) (hvt t)
    · rw [← hfq]
      change f (Ad u (Ad (kPointsPullHom (k := k) _ _) _)) = f (Ad (kPointsPullHom (k := k) φ _) (Ad u _))
      rw [Conjugation.conjHom_points, inv_inv, ← Ad_mul_apply, ← Ad_mul_apply, mul_assoc, mul_inv_cancel_left]

end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
