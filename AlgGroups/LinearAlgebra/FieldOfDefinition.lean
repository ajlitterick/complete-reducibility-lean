/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Unramified.Field

/-!
# Fields of definition of subspaces

Let `k / F` be an extension of fields and `W` a subspace of `k^ι`, `ι` finite.

* `exists_reduced_basis`: `W` has a spanning set in reduced form.
* `mem_range_of_forall_algEquiv`: if `k` is algebraically closed, an element of `k` which is separable over `F` and fixed by all automorphisms of `k / F` lies in `F`.
  The extension `k / F` need not be algebraic.
* `isSeparable_of_derivation`: a finitely generated extension `E / F` without `F`-derivations `E → k` is separable algebraic.
* `sum_derivation_mem`: if `∑ xₗ wₗ = 0` with `xₗ ∈ k` and `wₗ ∈ W` with coordinates in `E`, then `∑ xₗ D(wₗ) ∈ W` for a derivation `D : E → k`.
* `exists_separable_spanning`, `finite_conjugates`, `le_span_rational`: if `W` is stable under the derivations of its field of definition, then this field is
  finite separable over `F`; so `W` has finitely many conjugates, and if it is stable under the automorphisms of `k / F` it is defined over `F`.
-/

universe u

namespace FieldOfDefinition

open scoped TensorProduct

variable {F k : Type u} [Field F] [Field k] [Algebra F k]

/-- A separable element fixed by all automorphisms of `k / F` lies in `F`. -/
theorem mem_range_of_forall_algEquiv [IsAlgClosed k] {x : k} (hx : IsSeparable F x) (h : ∀ γ : k ≃ₐ[F] k, γ x = x) : x ∈ (algebraMap F k).range := by
  let K₀ := algebraicClosure F k
  have hxa : x ∈ K₀ := (mem_algebraicClosure_iff).2 hx.isIntegral.isAlgebraic
  obtain ⟨ι, B, hB⟩ := exists_isTranscendenceBasis' (R := F) (A := k)
  let K := IntermediateField.adjoin F (Set.range B)
  have hBK : Algebra.IsAlgebraic K k := hB.isAlgebraic_field
  have hxK : x ∈ (algebraMap K k).range := by
    by_contra h1
    have : Normal K k := { splits' := fun y => IsAlgClosed.splits _ }
    have hs : IsSeparable K x := hx.tower_top K
    obtain ⟨y, hy, hxy⟩ := (notMem_iff_exists_ne_and_isConjRoot hs (IsAlgClosed.splits _)).1 h1
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.1 hxy
    have h2 := h (σ.symm.restrictScalars F)
    exact hy (((σ.symm_apply_eq.2 hσ.symm).symm.trans h2).symm)
  obtain ⟨⟨y, hy⟩, rfl⟩ := hxK
  change y ∈ K₀ at hxa
  change y ∈ (algebraMap F k).range
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_range_iff F B y).1 hy
  have hBi : AlgebraicIndependent K₀ B := hB.1.algebraicClosure
  by_cases hq : MvPolynomial.aeval B q = 0
  · rw [hq, div_zero] at hpq
    exact ⟨0, by rw [map_zero, hpq]⟩
  have hq0 : q ≠ 0 := fun h0 => hq (by rw [h0, map_zero])
  have h3 : MvPolynomial.map (algebraMap F K₀) p = MvPolynomial.C ⟨y, hxa⟩ * MvPolynomial.map (algebraMap F K₀) q := by
    apply hBi
    rw [map_mul, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_C]
    change _ = y * _
    rw [hpq, div_mul_cancel₀ _ hq]
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hq0
  have h4 := congrArg (fun r => ((r.coeff d : K₀) : k)) h3
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] at h4
  have h5 : algebraMap F k (p.coeff d) = y * algebraMap F k (q.coeff d) := h4
  refine ⟨p.coeff d / q.coeff d, ?_⟩
  rw [map_div₀, h5, mul_div_cancel_right₀ _ (by simpa using hd)]

/-- A finitely generated extension without derivations is separable algebraic. -/
theorem isSeparable_of_derivation (E : IntermediateField F k) [Algebra.EssFiniteType F E] (h : ∀ D : Derivation F E k, D = 0) : Algebra.IsSeparable F E := by
  rw [← Algebra.FormallyUnramified.iff_isSeparable]
  refine ⟨subsingleton_of_forall_eq 0 fun ω => ?_⟩
  by_contra hω
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual E Ω[E⁄F], f ω ≠ 0 := by
    by_contra! h0
    exact hω ((Module.forall_dual_apply_eq_zero_iff E _).1 h0)
  let g : Ω[E⁄F] →ₗ[E] k := (Algebra.linearMap E k) ∘ₗ f
  have h1 : g = 0 := Derivation.liftKaehlerDifferential_unique _ _ ((h _).trans (h _).symm)
  have h2 : g ω = 0 := by rw [h1]; rfl
  exact hf ((algebraMap E k).injective (by rw [map_zero]; exact h2))

variable {ι : Type*} [Finite ι]

/-- Relations with coefficients in `k` between vectors over `E` may be differentiated modulo `W`. -/
theorem sum_derivation_mem {E : IntermediateField F k} (D : Derivation F E k) (W : Submodule k (ι → k)) {κ : Type*} (s : Finset κ) (x : κ → k) (w : κ → ι → E)
    (hw : ∀ l ∈ s, (fun i => (w l i : k)) ∈ W) (h : ∑ l ∈ s, x l • (fun i => (w l i : k)) = 0) : ∑ l ∈ s, x l • (fun i => D (w l i)) ∈ W := by
  classical
  have := Fintype.ofFinite ι
  let inc : (ι → E) →ₗ[E] (ι → k) := LinearMap.compLeft (Algebra.linearMap E k) ι
  let WE : Submodule E (ι → E) := (W.restrictScalars E).comap inc
  let Db : WE →ₗ[E] ((ι → k) ⧸ W) :=
    { toFun := fun v => W.mkQ fun i => D (v.1 i)
      map_add' := fun v v' => by rw [← map_add]; congr 1; funext i; exact map_add D _ _
      map_smul' := fun r v => by
        have h1 : (fun i => D ((r • v).1 i)) = r • (fun i => D (v.1 i)) + D r • fun i => (v.1 i : k) := by
          funext i
          change D (r * v.1 i) = r • D (v.1 i) + D r * (v.1 i : k)
          rw [D.leibniz, mul_comm (D r)]
          rfl
        have h2 : W.mkQ (D r • fun i => (v.1 i : k)) = 0 := (Submodule.Quotient.mk_eq_zero W).2 (W.smul_mem _ v.2)
        rw [h1, map_add, h2, add_zero]
        rfl }
  let Ψ : k ⊗[E] WE →ₗ[k] (ι → k) := (inc ∘ₗ WE.subtype).liftBaseChange k
  have hΨ : Function.Injective Ψ := by
    have : Module.Flat E k := Module.Flat.of_free
    have h1 : Function.Injective (WE.subtype.lTensor k) := Module.Flat.lTensor_preserves_injective_linearMap _ WE.injective_subtype
    have h2 : ∀ z, Ψ z = TensorProduct.piScalarRight E E k ι (WE.subtype.lTensor k z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a v => funext i; simp [Ψ, inc, Algebra.smul_def, mul_comm]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    intro a b hab
    rw [h2, h2] at hab
    exact h1 ((TensorProduct.piScalarRight E E k ι).injective hab)
  let z : k ⊗[E] WE := ∑ l ∈ s.attach, x l.1 ⊗ₜ[E] ⟨w l.1, hw l.1 l.2⟩
  have hz : z = 0 := by
    apply hΨ
    rw [map_zero, map_sum, ← h, ← Finset.sum_attach s]
    exact Finset.sum_congr rfl fun l _ => LinearMap.liftBaseChange_tmul _ _ _ _
  have h3 := congrArg (Db.liftBaseChange k) hz
  rw [map_zero, map_sum] at h3
  rw [← Submodule.Quotient.mk_eq_zero W, ← Submodule.mkQ_apply, map_sum, ← Finset.sum_attach s, ← h3]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, LinearMap.liftBaseChange_tmul]; rfl

/-- A subspace has a spanning family in reduced form: the coordinates outside `S` are `0` or `1`, and a vector of `W` is determined by them. -/
theorem exists_reduced_basis (W : Submodule k (ι → k)) :
    ∃ (S : Set ι) (w : ι → ι → k), (∀ m, w m ∈ W) ∧ W ≤ Submodule.span k (Set.range w) ∧ (∀ m, ∀ i ∉ S, w m i = 0 ∨ w m i = 1) ∧
      ∀ v ∈ W, (∀ i ∉ S, v i = 0) → v = 0 := by
  classical
  have := Fintype.ofFinite ι
  let e : ι → (ι → k) := fun i => Pi.single i 1
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k fun i => W.mkQ (e i)
  have hv : ∀ v : ι → k, v = ∑ i, v i • e i := fun v => by
    funext j; simp [e, Pi.single_apply]
  have hiv : ∀ v ∈ W, (∀ i ∉ Set.range a, v i = 0) → v = 0 := by
    intro v hvW h0
    have := Finite.of_injective a ha
    have := Fintype.ofFinite κ
    have h1 : ∑ j, v (a j) • W.mkQ (e (a j)) = 0 := by
      have h2 : ∑ j, v (a j) • e (a j) = v := by
        conv_rhs => rw [hv v]
        rw [← Finset.sum_image (s := Finset.univ) (g := a) (f := fun i => v i • e i) (fun _ _ _ _ h => ha h)]
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        rw [h0 i (fun ⟨j, hj⟩ => hi (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)), zero_smul]
      simp only [← map_smul]
      rw [← map_sum, h2]
      exact (Submodule.Quotient.mk_eq_zero W).2 hvW
    have h3 := Fintype.linearIndependent_iff.1 hli (fun j => v (a j)) h1
    funext i
    by_cases hi : i ∈ Set.range a
    · obtain ⟨j, rfl⟩ := hi; exact h3 j
    · exact h0 i hi
  have hex : ∀ m, ∃ f : κ →₀ k, (f.sum fun j r => r • W.mkQ (e (a j))) = W.mkQ (e m) := fun m => by
    have h1 : W.mkQ (e m) ∈ Submodule.span k (Set.range ((fun i => W.mkQ (e i)) ∘ a)) := by rw [hspan]; exact Submodule.subset_span ⟨m, rfl⟩
    exact Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  choose f hf using hex
  let w : ι → ι → k := fun m => if m ∈ Set.range a then 0 else e m - (f m).sum fun j r => r • e (a j)
  have hwr : ∀ m ∈ Set.range a, w m = 0 := fun m hm => ite_eq_left hm
  have hw0 : ∀ m ∉ Set.range a, ∀ i ∉ Set.range a, w m i = e m i := by
    intro m hm i hi
    simp only [w, hm, ite_false, Pi.sub_apply, Finsupp.sum, Finset.sum_apply]
    rw [Finset.sum_eq_zero, sub_zero]
    intro j _
    have : i ≠ a j := fun h => hi ⟨j, h.symm⟩
    simp [e, this]
  have hwW : ∀ m, w m ∈ W := by
    intro m
    by_cases hm : m ∈ Set.range a
    · simp only [w, hm, ite_true]; exact W.zero_mem
    · simp only [w, hm, ite_false]
      rw [← Submodule.Quotient.mk_eq_zero W, ← Submodule.mkQ_apply, map_sub, ← hf m, Finsupp.sum, Finsupp.sum, map_sum]
      simp
  refine ⟨Set.range a, w, hwW, fun v hvW => ?_, fun m i hi => ?_, hiv⟩
  · have h1 : v - ∑ m, v m • w m = 0 := by
      refine hiv _ (W.sub_mem hvW (W.sum_mem fun m _ => W.smul_mem _ (hwW m))) fun i hi => ?_
      rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single i]
      · rw [Pi.smul_apply, hw0 i hi i hi]; simp [e]
      · intro m _ hmi
        rw [Pi.smul_apply]
        by_cases hm : m ∈ Set.range a
        · simp [hwr m hm]
        · rw [hw0 m hm i hi]; simp [e, hmi.symm]
      · simp
    rw [sub_eq_zero.1 h1]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  · by_cases hm : m ∈ Set.range a
    · left; simp [hwr m hm]
    · rw [hw0 m hm i hi]
      by_cases h : i = m
      · right; simp [e, h]
      · left; simp [e, h]

/-- `W` is stable under the derivations of the subfields of `k`. -/
def DerivationStable (F : Type u) {k : Type u} [Field F] [Field k] [Algebra F k] {ι : Type*} (W : Submodule k (ι → k)) : Prop :=
  ∀ (E : IntermediateField F k) (D : Derivation F E k) (w : ι → E), (fun i => (w i : k)) ∈ W → (fun i => D (w i)) ∈ W

/-- A derivation vanishing on generators of a field vanishes. -/
theorem derivation_eq_zero_of_adjoin (G : Set k) (D : Derivation F (IntermediateField.adjoin F G) k)
    (h : ∀ x (hx : x ∈ G), D ⟨x, IntermediateField.subset_adjoin F G hx⟩ = 0) : D = 0 := by
  have key : ∀ x (hx : x ∈ IntermediateField.adjoin F G), D ⟨x, hx⟩ = 0 := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap x => exact D.map_algebraMap x
    | add x y hx hy h6 h7 => exact (D.map_add ⟨x, hx⟩ ⟨y, hy⟩).trans (by rw [h6, h7, add_zero])
    | inv x hx h6 => exact (D.leibniz_inv ⟨x, hx⟩).trans (by rw [h6, smul_zero])
    | mul x y hx hy h6 h7 => exact (D.leibniz ⟨x, hx⟩ ⟨y, hy⟩).trans (by rw [h6, h7, smul_zero, smul_zero, add_zero])
  exact Derivation.ext fun x => key x.1 x.2

/-- An element of a separable subextension is separable. -/
theorem isSeparable_coe {E : IntermediateField F k} (h : Algebra.IsSeparable F E) (x : E) : IsSeparable F (x : k) :=
  (h.isSeparable F x).map E.val E.val.injective

/-- If every derivation of `F(G)`, `G` finite, vanishes on `G`, then the elements of `G` are separable. -/
theorem isSeparable_of_mem {G : Set k} (hG : G.Finite)
    (h : ∀ (D : Derivation F (IntermediateField.adjoin F G) k) (x) (hx : x ∈ G), D ⟨x, IntermediateField.subset_adjoin F G hx⟩ = 0) {x : k} (hx : x ∈ G) :
    IsSeparable F x := by
  have h1 : Algebra.EssFiniteType F (IntermediateField.adjoin F G) := IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite hG)
  have h6 : ∀ D : Derivation F (IntermediateField.adjoin F G) k, D = 0 := fun D => derivation_eq_zero_of_adjoin G D (h D)
  generalize hE : IntermediateField.adjoin F G = E at h1 h6
  have hxE : x ∈ E := hE ▸ IntermediateField.subset_adjoin F G hx
  exact isSeparable_coe (isSeparable_of_derivation E h6) ⟨x, hxE⟩

omit [Finite ι] in
/-- A derivation kills the coordinates of a reduced vector of a derivation-stable subspace. -/
theorem derivation_reduced {W : Submodule k (ι → k)} (hW : DerivationStable F W) {S : Set ι} (h4 : ∀ v ∈ W, (∀ i ∉ S, v i = 0) → v = 0)
    {E : IntermediateField F k} (D : Derivation F E k) (w : ι → E) (hw : (fun i => (w i : k)) ∈ W) (h3 : ∀ i ∉ S, (w i : k) = 0 ∨ (w i : k) = 1) (i : ι) : D (w i) = 0 := by
  refine congrFun (h4 _ (hW E D w hw) fun i hi => ?_) i
  rcases h3 i hi with h | h
  · have h' : w i = 0 := Subtype.ext h
    rw [h', map_zero]
  · have h' : w i = 1 := Subtype.ext h
    rw [h', D.map_one_eq_zero]

/-- If `W` is stable under derivations, its reduced spanning family has separable coordinates. -/
theorem exists_separable_spanning {W : Submodule k (ι → k)} (hW : DerivationStable F W) :
    ∃ (S : Set ι) (w : ι → ι → k), (∀ m, w m ∈ W) ∧ W ≤ Submodule.span k (Set.range w) ∧ (∀ m, ∀ i ∉ S, w m i = 0 ∨ w m i = 1) ∧
      (∀ v ∈ W, (∀ i ∉ S, v i = 0) → v = 0) ∧ ∀ m i, IsSeparable F (w m i) := by
  obtain ⟨S, w, h1, h2, h3, h4⟩ := exists_reduced_basis W
  refine ⟨S, w, h1, h2, h3, h4, fun m i => isSeparable_of_mem (Set.finite_range fun p : ι × ι => w p.1 p.2) ?_ ⟨(m, i), rfl⟩⟩
  rintro D _ ⟨⟨m, i⟩, rfl⟩
  exact derivation_reduced hW h4 D (fun i => ⟨w m i, IntermediateField.subset_adjoin F _ ⟨(m, i), rfl⟩⟩) (h1 m) (h3 m) i

/-- The conjugate of a subspace by an automorphism. -/
def conj (γ : k ≃ₐ[F] k) (W : Submodule k (ι → k)) : Set (ι → k) := (fun (v : ι → k) i => γ (v i)) '' W

/-- A subspace stable under derivations has finitely many conjugates. -/
theorem finite_conjugates {W : Submodule k (ι → k)} (hW : DerivationStable F W) : (Set.range fun γ : k ≃ₐ[F] k => conj γ W).Finite := by
  obtain ⟨-, w, h1, h2, -, -, h5⟩ := exists_separable_spanning hW
  let R : Set (ι → ι → k) := Set.pi Set.univ fun m => Set.pi Set.univ fun i => (minpoly F (w m i)).rootSet k
  have hR : R.Finite := Set.Finite.pi fun m => Set.Finite.pi fun i => Polynomial.rootSet_finite _ _
  refine (hR.image fun w' => (Submodule.span k (Set.range w') : Set (ι → k))).subset ?_
  rintro _ ⟨γ, rfl⟩
  refine ⟨fun m i => γ (w m i), fun m _ i _ => ?_, ?_⟩
  · rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (h5 m i).isIntegral)]
    exact (Polynomial.aeval_algHom_apply γ.toAlgHom (w m i) _).trans (by rw [minpoly.aeval, map_zero])
  · have hWs : (W : Set (ι → k)) = Submodule.span k (Set.range w) := by
      rw [SetLike.coe_set_eq]
      exact le_antisymm h2 (Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact h1 m))
    have key : ∀ (δ : k ≃ₐ[F] k) (u : ι → ι → k), ∀ v ∈ Submodule.span k (Set.range u), (fun i => δ (v i)) ∈ Submodule.span k (Set.range fun m i => δ (u m i)) := by
      intro δ u v hv
      induction hv using Submodule.span_induction with
      | mem x hx => obtain ⟨m, rfl⟩ := hx; exact Submodule.subset_span ⟨m, rfl⟩
      | zero => simp only [Pi.zero_apply, map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => simp only [Pi.add_apply, map_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => simp only [Pi.smul_apply, smul_eq_mul, map_mul]; exact Submodule.smul_mem _ (δ r) hx
    change ((Submodule.span k (Set.range fun m i => γ (w m i)) : Submodule k (ι → k)) : Set (ι → k)) = conj γ W
    ext v
    rw [conj, hWs]
    constructor
    · intro hv
      refine ⟨fun i => γ.symm (v i), ?_, by funext i; simp⟩
      simpa using key γ.symm _ v hv
    · rintro ⟨v, hv, rfl⟩
      exact key γ w v hv

/-- **Descent.** A subspace stable under derivations and under the automorphisms of `k / F` is spanned by vectors with coordinates in `F`. -/
theorem le_span_rational [IsAlgClosed k] {W : Submodule k (ι → k)} (hW : DerivationStable F W) (hγ : ∀ γ : k ≃ₐ[F] k, ∀ v ∈ W, (fun i => γ (v i)) ∈ W) :
    W ≤ Submodule.span k {v | v ∈ W ∧ ∀ i, v i ∈ (algebraMap F k).range} := by
  obtain ⟨S, w, h1, h2, h3, h4, h5⟩ := exists_separable_spanning hW
  refine h2.trans (Submodule.span_mono ?_)
  rintro _ ⟨m, rfl⟩
  refine ⟨h1 m, fun i => mem_range_of_forall_algEquiv (h5 m i) fun γ => ?_⟩
  have h6 := h4 _ (W.sub_mem (hγ γ _ (h1 m)) (h1 m)) fun i hi => by
    rcases h3 m i hi with h | h <;> simp [h]
  exact sub_eq_zero.1 (congrFun h6 i)

end FieldOfDefinition
