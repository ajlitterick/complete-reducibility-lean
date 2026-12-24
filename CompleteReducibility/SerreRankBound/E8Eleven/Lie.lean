/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.SerreRankBound.Bracket.Seventeen
import CompleteReducibility.SerreRankBound.Bracket.String
import CompleteReducibility.SerreRankBound.E8Eleven.Facts
import CompleteReducibility.SerreRankBound.E8Eleven.Support

/-!
# The Lie algebra of a group of type `E₈` as a module for `SL₂`, in characteristic `11`

* `exists_chain_proj`: the chain of roots which is given by a composition factor, for any relation which contains the pairs of roots with a nonzero component of `x(1)`.
* `vec`: the vector of the coefficients of a root.
* `exists_model`: the Lie algebra is a `Model`.
-/

open CategoryTheory AlgebraicGeometry WithConv SL2Poly SL2Restricted SL2Restricted.IsRestricted SL2Ext Module.End
open scoped TensorProduct Classical

universe u

set_option linter.unusedSectionVars false

namespace AlgebraicGeometry
namespace GroupScheme
namespace SerreRankBound
namespace SerreA1
namespace Eleven

open IntVector Dat IsLabelled LeviProjection SerreBound LinearlyReductiveExtension LevelCohomology LevelModule DiagonalCocharacter
open _root_.AlgebraicGeometry.GroupScheme.SerreRankBound.Graded
open SL2Hom (ptHom)

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

set_option maxHeartbeats 1000000 in
/-- **Chains of roots in a level.** -/
theorem exists_chain_proj {p : ℕ} [Fact p.Prime] [CharP k p] (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c)
    (hγI : CocharFactorsThrough I γ) {ψ : A →ₐc[k] SLHopf k (Fin 2)} (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s)
    (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) {n : ℤ} (hn : n ≠ 0) {i : ℕ} (hlink : HasLink p i (mat (adAct ψ)) (lev c n)) {s s' : ℕ} (hs : s + s' + 2 = p)
    {Q : ℕ → rootSet I hT.isTorus → rootSet I hT.isTorus → Prop}
    (hQ : ∀ (m : ℕ) (β β' : rootSet I hT.isTorus), cocharLatticeOf I c hc β'.1 = cocharLatticeOf I c hc β.1 → cocharLatticeOf I γ hγI β'.1 = cocharLatticeOf I γ hγI β.1 + 2 * m →
      (∃ v ∈ pdWeightSpace I hT.isTorus β.1, torusWeightProj I hT.isTorus β'.1 (Ad (ptHom ψ (upper 1)) v) ≠ 0) → Q m β β') :
    ∃ β₀ β₁ β₂ β₃ : rootSet I hT.isTorus, cocharLatticeOf I c hc β₀.1 = n ∧ cocharLatticeOf I γ hγI β₀.1 = -(2 * (p - 1 : ℕ) * (p : ℤ) ^ i) ∧
      Reach (Q (p ^ i)) s β₀ β₁ ∧ Q (p ^ (i + 1)) β₁ β₂ ∧ Reach (Q (p ^ i)) s' β₂ β₃ := by
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨σ, hσ, hrat⟩ := exists_levelRep (hred := hred) (hT := hT) (hc := hc) ψ hψ hn
  let w : Lev I hT c hc n → ℤ := fun β => cocharLatticeOf I γ hγI β.1.1
  have hsingle : ∀ β, levVec I hred hT c hc n (Pi.single β 1) = rootDer I hred hT β.1.2 := fun β => by
    change ∑ β', (Pi.single β 1 : Lev I hT c hc n → k) β' • rootDer I hred hT β'.1.2 = _
    rw [Finset.sum_eq_single β (fun β' _ hne => by rw [Pi.single_eq_of_ne hne, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
  have hdiag : Diag (mat σ) w := fun t z β => by
    rw [mat_apply]
    refine congrFun (levVec_injective (hred := hred) n (a₁ := σ (SLHopf.pt (tor t)) z) (a₂ := fun β => ((t ^ w β : kˣ) : k) * z β) ((hσ _ z).trans ?_)) β
    change Ad (ptHom ψ (tor t)) _ = ∑ β, _ • rootDer I hred hT β.1.2
    rw [hγ, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul, Ad_of_mem_pdWeightSpace I hT.isTorus _ (cocharEval_kills I γ hγI t) (rootDer_mem_pdWeightSpace I hred hT β.1.2), torusPtChar_cocharEval I γ hγI, smul_smul,
      Units.val_zpow_eq_zpow_val, mul_comm]
  -- transport of the composition factor
  have hrange : ∀ v ∈ lev c n, ∃ z, levVec I hred hT c hc n z = v := fun v hv => by
    have h1 : v ∈ dynWeightSpace c n := mem_dynWeightSpace_of_Ad c fun t => by rw [hv t, Units.val_zpow_eq_zpow_val]
    have h2 := proj_mem_span I hred hT c hc hn v
    rw [(mem_dynWeightSpace_iff _ _ _).1 h1] at h2
    refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.range (levVec I hred hT c hc n)) h2
    rintro _ ⟨β, rfl⟩
    exact ⟨Pi.single β 1, hsingle β⟩
  obtain ⟨e, he⟩ := LinearMap.exists_leftInverse_of_injective (levVec I hred hT c hc n) (LinearMap.ker_eq_bot.2 (levVec_injective n))
  have he' : ∀ z, e (levVec I hred hT c hc n z) = z := fun z => LinearMap.congr_fun he z
  have hlink' : HasLink p i (mat σ) ⊤ := hlink.map e (fun v hv h0 => by
      obtain ⟨z, rfl⟩ := hrange v hv
      rw [he'] at h0; rw [h0, map_zero]) (fun _ _ => trivial) fun g v hv => by
    obtain ⟨z, rfl⟩ := hrange v hv
    rw [he', mat_apply, mat_apply]
    exact (congrArg e (hσ (SLHopf.pt g) z)).symm.trans (he' _)
  obtain ⟨D', hx, hy'⟩ := exists_polyLE_mat hrat
  obtain ⟨β₀, β₁, β₂, β₃, h1, h2, h3, h4⟩ := exists_chain hdiag hx hy' hlink' hs
  have hstep : ∀ m β β', Arr (mat σ) w m β β' → Q m β.1 β'.1 := fun m β β' ⟨h5, h6⟩ => by
    refine hQ m _ _ (β'.2.trans β.2.symm) h5 ⟨rootDer I hred hT β.1.2, rootDer_mem_pdWeightSpace I hred hT β.1.2, ?_⟩
    have h7 : Ad (ptHom ψ (upper 1)) (rootDer I hred hT β.1.2) = levVec I hred hT c hc n (mat σ (upper 1) (Pi.single β 1)) := by
      rw [← hsingle β, mat_apply]
      exact (hσ (SLHopf.pt (upper 1)) _).symm
    rw [h7]
    change torusWeightProj I hT.isTorus β'.1.1 (∑ δ, _ • rootDer I hred hT δ.1.2) ≠ 0
    rw [map_sum, Finset.sum_eq_single β']
    · rw [map_smul, (mem_pdWeightSpace_iff I hT.isTorus _ _).1 (rootDer_mem_pdWeightSpace I hred hT β'.1.2)]
      exact smul_ne_zero h6 (rootDer_ne_zero I hred hT β'.1.2)
    · intro δ _ hne
      rw [map_smul, torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT.isTorus (fun h => hne (Subtype.ext (Subtype.ext h.symm))) (rootDer_mem_pdWeightSpace I hred hT δ.1.2), smul_zero]
    · simp
  exact ⟨β₀.1, β₁.1, β₂.1, β₃.1, β₀.2, h1, h2.map _ (hstep _) _, hstep _ _ _ h3, h4.map _ (hstep _) _⟩

/-- The entries of a matrix with respect to a basis of weight vectors. -/
theorem proj_ne_zero {ι : Type u} [Fintype ι] {χ : ι → CharLattice k I} {bs : Module.Basis ι k (PointDerivation k A)} {σ : Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)}
    {ψ : A →ₐc[k] SLHopf k (Fin 2)} (hb : ∀ x, bs x ∈ pdWeightSpace I hT.isTorus (χ x)) (hAd : ∀ g x, Ad (ptHom ψ g) (bs x) = ∑ z, σ g (Pi.single x 1) z • bs z) (g x y)
    (hne : σ g (Pi.single x 1) y ≠ 0) : torusWeightProj I hT.isTorus (χ y) (Ad (ptHom ψ g) (bs x)) ≠ 0 := fun h0 => by
  rw [hAd g x, map_sum] at h0
  have h7 : ∑ z, (if χ z = χ y then σ g (Pi.single x 1) z else 0) • bs z = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul]
    split_ifs with h8
    · rw [(mem_pdWeightSpace_iff I hT.isTorus _ _).1 (h8 ▸ hb z)]
    · rw [torusWeightProj_eq_zero_of_mem_pdWeightSpace I hT.isTorus (fun h => h8 h.symm) (hb z), smul_zero, zero_smul]
  have h8 := Fintype.linearIndependent_iff.1 bs.linearIndependent _ h7 y
  rw [ite_eq_left rfl] at h8
  exact hne h8

/-- A homomorphism to `L_θ` preserves the values of `θ`. -/
theorem value_eq_of_levi {θ : Cocharacter k (Spec[k] A)} (hθ : CocharFactorsThrough I θ) {ψ : A →ₐc[k] SLHopf k (Fin 2)} (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k θ)
    {g : Matrix.SpecialLinearGroup (Fin 2) k} {β δ : CharLattice k I} {x : PointDerivation k A} (hx : x ∈ pdWeightSpace I hT.isTorus β)
    (h : torusWeightProj I hT.isTorus δ (Ad (ptHom ψ g) x) ≠ 0) : cocharLatticeOf I θ hθ δ = cocharLatticeOf I θ hθ β := by
  refine weight_of_proj hT hθ (fun r => ?_) h
  have h1 : Ad (cocharEval (k := k) θ r) (Ad (ptHom ψ g) x) = Ad (ptHom ψ g) (Ad (cocharEval (k := k) θ r) x) := by
    rw [← Ad_mul_apply, ← Ad_mul_apply]
    exact congrArg (fun u => Ad u x) ((mem_leviSubgroup_iff_commute θ _).1 (hψ ⟨SLHopf.pt g, rfl⟩) r).eq
  exact h1.trans ((congrArg _ (wt_of_mem hT hθ hx r)).trans (map_smul _ _ _))

/-! ### Vectors of coefficients -/

variable {b : (reductiveRootDatum I hred hT).Base} {a : Fin 8 → rootSet I hT.isTorus}

/-- The vector of the coefficients. -/
noncomputable def vec (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) (a : Fin 8 → rootSet I hT.isTorus) (χ : CharLattice k I) : List ℤ := List.ofFn fun s => cw hred hT a datE8 s χ

theorem vec_getD (χ : CharLattice k I) (s : Fin 8) : (vec hred hT a χ).getD s 0 = cw hred hT a datE8 s χ := getD_ofFn _ s 0

theorem vec_zero : vec hred hT a 0 = zer 8 := by simp only [vec, map_zero, zer]

theorem vec_eq (β : rootSet I hT.isTorus) : vec hred hT a β.1 = List.ofFn (mc hred hT a datE8 β) := by
  rw [vec]; congr 1; funext s; exact (mc_E8 β s).symm

theorem vec_mem (h : IsLabelled b a datE8) (β : rootSet I hT.isTorus) : vec hred hT a β.1 ∈ Z8 := by
  have := full_E8.mem _ (mem_rootList h rootList_E8' β)
  rwa [coe_eq_ofFn, ← vec_eq] at this

theorem vec_sur (h : IsLabelled b a datE8) {z : List ℤ} (hz : z ∈ Z8) : ∃ β : rootSet I hT.isTorus, vec hred hT a β.1 = z := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (full_E8.sur z hz)
  obtain ⟨β, rfl⟩ := exists_root_of_genFrom h rootsE8 [] (by simp) rootGen_E8.gen l hl
  exact ⟨β, (vec_eq β).trans (coe_eq_ofFn β).symm⟩

theorem apply_vec (h : IsLabelled b a datE8) (y : CharLattice k I →+ ℤ) {χ : CharLattice k I} (hχ : χ ≠ 0 → χ ∈ rootSet I hT.isTorus) : val (fun s => y (a s).1) (vec hred hT a χ) = y χ := by
  by_cases h0 : χ = 0
  · rw [h0, vec_zero, map_zero, val_zer]
  · rw [vec_eq ⟨χ, hχ h0⟩]; exact val_mc h validE8 y ⟨χ, hχ h0⟩

theorem vec_inj (h : IsLabelled b a datE8) (hss : IsSemisimpleGroup I hred hT) {χ χ' : CharLattice k I} (hχ : χ ≠ 0 → χ ∈ rootSet I hT.isTorus) (hχ' : χ' ≠ 0 → χ' ∈ rootSet I hT.isTorus)
    (e : vec hred hT a χ = vec hred hT a χ') : χ = χ' := by
  refine h.lab_injective hss (funext fun s => ?_)
  have h1 := apply_vec (hred := hred) h ((Pi.evalAddMonoidHom (fun _ => ℤ) s).comp (lab hred hT a : CharLattice k I →+ Fin 8 → ℤ)) hχ
  have h2 := apply_vec (hred := hred) h ((Pi.evalAddMonoidHom (fun _ => ℤ) s).comp (lab hred hT a : CharLattice k I →+ Fin 8 → ℤ)) hχ'
  rw [e] at h1
  exact h1.symm.trans h2

theorem vec_mem' (h : IsLabelled b a datE8) {χ : CharLattice k I} (hχ : χ ≠ 0 → χ ∈ rootSet I hT.isTorus) : vec hred hT a χ ∈ Z8 ∨ vec hred hT a χ = zer 8 := by
  by_cases h0 : χ = 0
  · exact .inr (by rw [h0, vec_zero])
  · exact .inl (vec_mem h ⟨χ, hχ h0⟩)

/-- The code of a vector modulo `11`. -/
def code : List ℤ → ℕ
  | [] => 0
  | x :: l => (x % 11).toNat + 11 * code l

theorem code_congr : ∀ {l l' : List ℤ}, l.length = l'.length → (∀ s : ℕ, (11 : ℤ) ∣ l.getD s 0 - l'.getD s 0) → code l = code l'
  | [], [], _, _ => rfl
  | x :: l, y :: l', h, h' => by
    have h1 : x % 11 = y % 11 := ((Int.modEq_iff_dvd (n := 11)).2 (by simpa using h' 0)).symm
    rw [code, code, code_congr (by simpa using h) fun s => by simpa using h' (s + 1), h1]

theorem code_nodup : ((zer 8 :: Z8).map code).Nodup := by decide +kernel

/-- Two vectors which are congruent modulo `11` are equal. -/
theorem eq_of_cong : ∀ l ∈ zer 8 :: Z8, ∀ l' ∈ zer 8 :: Z8, (∀ s : Fin 8, (11 : ℤ) ∣ l.getD s 0 - l'.getD s 0) → l = l' := fun l hl l' hl' h => by
  have h8 : ∀ {l}, l ∈ zer 8 :: Z8 → l.length = 8 := fun h => by
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · exact length_Z8 _ h
  refine List.inj_on_of_nodup_map code_nodup hl hl' (code_congr ((h8 hl).trans (h8 hl').symm) fun s => ?_)
  by_cases hs : s < 8
  · exact h ⟨s, hs⟩
  · rw [List.getD_eq_default _ _ (by rw [h8 hl]; omega), List.getD_eq_default _ _ (by rw [h8 hl']; omega), sub_self]; exact dvd_zero _

/-! ### The support -/

section Eleven
variable [CharP k 11]

theorem support_ne (h : IsLabelled b a datE8) (hss : IsSemisimpleGroup I hred hT) (β δ : CharLattice k I) (hβ : β ≠ 0 → β ∈ rootSet I hT.isTorus) (hδ : δ ≠ 0 → δ ∈ rootSet I hT.isTorus)
    (hω : ∀ (ω : Cocharacter k (Spec[k] A)) (hω : CocharFactorsThrough I ω), ((cocharLatticeOf I ω hω δ : ℤ) : k) = ((cocharLatticeOf I ω hω β : ℤ) : k)) : δ = β := by
  refine vec_inj (hred := hred) (a := a) h hss hδ hβ (eq_of_cong _ ?_ _ ?_ fun s => ?_)
  · rcases vec_mem' (hred := hred) h hδ with h1 | h1 <;> simp [h1]
  · rcases vec_mem' (hred := hred) h hβ with h1 | h1 <;> simp [h1]
  · obtain ⟨θ, hθ, hθj⟩ := exists_cocharLatticeOf_eq I hT.isTorus (cw hred hT a datE8 s)
    have h1 := hω θ hθ
    rw [hθj, ← sub_eq_zero, ← Int.cast_sub] at h1
    rw [vec_getD, vec_getD]
    exact (CharP.intCast_eq_zero_iff k 11 _).1 h1

/-- The support of `x(1)`. -/
theorem support (h : IsLabelled b a datE8) (hss : IsSemisimpleGroup I hred hT) {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ)
    {ψ : A →ₐc[k] SLHopf k (Fin 2)} (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) {m : ℕ} {β δ : CharLattice k I}
    {x : PointDerivation k A} (hx : x ∈ pdWeightSpace I hT.isTorus β) (hx' : torusWeightProj I hT.isTorus δ (Ad (ptHom ψ (upper 1)) x) ≠ 0) (hm : cocharLatticeOf I γ hγI δ = cocharLatticeOf I γ hγI β + 2 * m) :
    δ - β ∈ AddSubmonoid.closure (Gen hT (cocharLatticeOf I c hc) (cocharLatticeOf I γ hγI) 11 m) := by
  have hrat : IsRational (adAct ψ) := fun f v => by
    obtain ⟨F, hF⟩ := isRational_AdRep (k := k) (A := A) f v
    exact ⟨ψ F, fun g => hF _⟩
  obtain ⟨N, hN, -⟩ := exists_polyLE_mat hrat
  obtain ⟨E, hE⟩ := exists_isOps hN
  exact ad_support hT hc hγI hE hγ hψ (fun β δ h1 h2 h3 => by rw [support_ne h hss β δ h1 h2 h3]) hx hx' hm

set_option maxHeartbeats 1000000 in
/-- **The Lie algebra as a model.** -/
theorem exists_model (h : IsLabelled b a datE8) (hss : IsSemisimpleGroup I hred hT) {c γ : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough I c) (hγI : CocharFactorsThrough I γ)
    {ψ : A →ₐc[k] SLHopf k (Fin 2)} (hγ : ∀ s, ptHom ψ (tor s) = cocharEval (k := k) γ s) (hψ : (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k c) (i : ℕ) {X : Fin 8 → ℤ}
    {U : List ℤ → Prop} {R : List ℤ → List ℤ → Prop} (hU : ∀ χ : CharLattice k I, (χ ≠ 0 → χ ∈ rootSet I hT.isTorus) → (U (vec hred hT a χ) ↔ ((11 ^ i : ℕ) : ℤ) ∣ cocharLatticeOf I γ hγI χ))
    (hX : ∀ l, U l → val (fun s => cocharLatticeOf I γ hγI (a s).1) l = val X l * (11 ^ i : ℕ))
    (hR : ∀ β δ : CharLattice k I, (β ≠ 0 → β ∈ rootSet I hT.isTorus) → (δ ≠ 0 → δ ∈ rootSet I hT.isTorus) → U (vec hred hT a β) → U (vec hred hT a δ) →
      cocharLatticeOf I c hc δ = cocharLatticeOf I c hc β → cocharLatticeOf I γ hγI δ = cocharLatticeOf I γ hγI β + 2 * (11 ^ i : ℕ) →
      δ - β ∈ AddSubmonoid.closure (Gen hT (cocharLatticeOf I c hc) (cocharLatticeOf I γ hγI) 11 (11 ^ i)) → R (vec hred hT a β) (vec hred hT a δ)) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (σ : Matrix.SpecialLinearGroup (Fin 2) k →* Module.End k (ι → k)) (w : ι → ℤ) (V : ι → List ℤ),
      Model σ w V (11 ^ i) X U R ∧ (∀ t, ((11 ^ i : ℕ) : ℤ) ∣ w t → U (V t)) ∧
      ∀ (θ : Cocharacter k (Spec[k] A)) (hθ : CocharFactorsThrough I θ), (kPointsPullHom (k := k) ψ).range ≤ leviSubgroup k k θ → ∀ g t t', σ g (Pi.single t 1) t' ≠ 0 →
        val (fun s => cocharLatticeOf I θ hθ (a s).1) (V t') = val (fun s => cocharLatticeOf I θ hθ (a s).1) (V t) := by
  obtain ⟨ι, hι, χ, bs, σ, E, hb, hAd, hd, hx, hy, h1, h2, h3, h4, -⟩ := exists_total_basis hred hT hc hγI hγ hψ
  have hproj := proj_ne_zero (hT := hT) hb hAd
  refine ⟨ι, hι, inferInstance, σ, _, fun t => vec hred hT a (χ t), ⟨hd, ⟨E, hx, hy⟩, fun t => vec_mem' h (h1 t), fun t t' ht e => ?_, fun l hl => ?_, fun t ht => ?_, fun t t' ht hw => ?_, fun t ht => ?_⟩,
    fun t ht => (hU _ (h1 t)).2 ht, fun θ hθ hθψ g t t' ht => ?_⟩
  · refine h2 t t' (fun h0 => ?_) (vec_inj h hss (h1 t) (h1 t') e)
    rw [h0, vec_zero] at ht; exact zer_not_mem ht
  · obtain ⟨β, rfl⟩ := vec_sur (hred := hred) h hl
    obtain ⟨t, ht⟩ := h3 β.1 β.2
    exact ⟨t, by rw [ht]⟩
  · rw [← hX _ ht, apply_vec h _ (h1 t)]
  · have h5 : U (vec hred hT a (χ t)) ↔ U (vec hred hT a (χ t')) := by
      rw [hU _ (h1 t), hU _ (h1 t'), hw]
      exact (Int.dvd_add_left (dvd_mul_left _ _)).symm
    exact ⟨h5, fun h6 => hR _ _ (h1 t) (h1 t') h6 (h5.1 h6) (h4 _ _ _ ht) hw (support h hss hc hγI hγ hψ (hb t) (hproj _ _ _ ht) hw)⟩
  · have h5 : χ t = 0 := vec_inj h hss (h1 t) (fun h0 => absurd rfl h0) (ht.trans vec_zero.symm)
    rw [h5, map_zero]
  · dsimp only
    rw [apply_vec h _ (h1 t), apply_vec h _ (h1 t')]
    exact value_eq_of_levi (hT := hT) hθ hθψ (hb t) (hproj _ _ _ ht)

end Eleven

end Eleven
end SerreA1
end SerreRankBound
end GroupScheme
end AlgebraicGeometry
