/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootSubgroups.Graded
import AlgGroups.Structure.RootSubgroups.Cotangent
import AlgGroups.Structure.RootSubgroups.Ga
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# `k[U_G(λ)]` is a polynomial ring

* `adjoin_eq_top_of_cotangent` (**graded Nakayama**, no group theory): let `B` be an `ℕ`-graded
  `k`-algebra with `B₀ = k`, and let `I` be an ideal with `I ∩ B₀ = 0` containing every homogeneous
  element of positive degree (so `I = ⨁_{n>0} Bₙ`).  If homogeneous `x_i ∈ I` have classes spanning
  `I/I²` over `k`, then they generate `B` as a `k`-algebra.
* `exists_algEquiv_mvPolynomial_dynamicUnipotent`: for `G` reduced of finite type over `k = k̄` and
  any cocharacter `λ`, `k[U_G(λ)] ≅ k[X_1, …, X_d]` with `d = dim Lie U_G(λ)`, the `X_i` mapping to
  homogeneous elements of positive `λ`-degree.
* `bialgEquiv_gaHopf_dynamicUnipotent`: if moreover `dim Lie U_G(λ) = 1`, then `k[U_G(λ)] ≅ k[𝔾ₐ]`
  as bialgebras, `X ↦ x` with `x` homogeneous of positive degree.
-/

open scoped TensorProduct DirectSum

namespace AlgebraicGeometry.GroupScheme

universe u

/-! ### Graded Nakayama -/

section GradedNakayama

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

/-- If the classes of `x_i ∈ I` span `I/I²` over `k`, then every `b ∈ I` is
`s + q` with `s ∈ span_k {x_i}` and `q ∈ I²`. -/
lemma exists_sub_mem_sq_of_cotangent {ι : Type*} [Finite ι] (I : Ideal B) (x : ι → B)
    (hxI : ∀ i, x i ∈ I)
    (hspan : Submodule.span k (Set.range fun i => I.toCotangent ⟨x i, hxI i⟩) = ⊤)
    {b : B} (hb : b ∈ I) :
    ∃ s ∈ Submodule.span k (Set.range x), b - s ∈ I ^ 2 := by
  classical
  have := Fintype.ofFinite ι
  have hv : I.toCotangent ⟨b, hb⟩ ∈
      Submodule.span k (Set.range fun i => I.toCotangent ⟨x i, hxI i⟩) :=
    hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hv
  have hsI : (∑ i, c i • x i) ∈ I :=
    Ideal.sum_mem _ fun i _ => by
      rw [Algebra.smul_def]; exact I.mul_mem_left _ (hxI i)
  refine ⟨∑ i, c i • x i, Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
  have e : (⟨∑ i, c i • x i, hsI⟩ : I) = ∑ i, c i • (⟨x i, hxI i⟩ : I) := by
    ext; simp
  have h : I.toCotangent ⟨b, hb⟩ = I.toCotangent ⟨_, hsI⟩ := by
    rw [← hc, e]
    change _ = (I.toCotangent.restrictScalars k) _
    rw [map_sum]
    simp only [map_smul, LinearMap.restrictScalars_apply]
  exact (Ideal.toCotangent_eq I).1 h

variable (𝒜 : ℕ → Submodule k B) [GradedAlgebra 𝒜]

/-- **Graded Nakayama.**  Let `B = ⨁ₙ 𝒜 n` with `𝒜 0 = k · 1`, and let `I` be an ideal with
`I ∩ 𝒜 0 = 0` containing all `𝒜 n`, `n > 0` (i.e. `I = ⨁_{n>0} 𝒜 n`).  If `x_i ∈ I` are homogeneous
and their classes span `I/I²` over `k`, then `k[x_i] = B`. -/
theorem adjoin_eq_top_of_cotangent {ι : Type*} [Finite ι] (I : Ideal B)
    (h𝒜0 : ∀ b ∈ 𝒜 0, ∃ r : k, algebraMap k B r = b)
    (hI0 : ∀ b ∈ I, (DirectSum.decompose 𝒜 b 0 : B) = 0)
    (hIpos : ∀ n, 0 < n → ∀ b ∈ 𝒜 n, b ∈ I)
    (x : ι → B) (deg : ι → ℕ) (hx : ∀ i, x i ∈ 𝒜 (deg i)) (hxI : ∀ i, x i ∈ I)
    (hspan : Submodule.span k (Set.range fun i => I.toCotangent ⟨x i, hxI i⟩) = ⊤) :
    Algebra.adjoin k (Set.range x) = ⊤ := by
  classical
  set S := Algebra.adjoin k (Set.range x) with hS
  have key : ∀ n, ∀ b ∈ 𝒜 n, b ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro b hb
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨r, rfl⟩ := h𝒜0 b hb
      exact S.algebraMap_mem r
    obtain ⟨s, hs, hq⟩ := exists_sub_mem_sq_of_cotangent I x hxI hspan (hIpos n hn b hb)
    have hb' : b = GradedAlgebra.proj 𝒜 n s + GradedAlgebra.proj 𝒜 n (b - s) := by
      rw [← map_add, add_sub_cancel, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same 𝒜 hb]
    rw [hb']
    refine S.add_mem ?_ ?_
    · clear hb' hq
      induction hs using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        rw [GradedAlgebra.proj_apply]
        by_cases h : deg i = n
        · rw [DirectSum.decompose_of_mem_same 𝒜 (h ▸ hx i)]
          exact Algebra.subset_adjoin ⟨i, rfl⟩
        · rw [DirectSum.decompose_of_mem_ne 𝒜 (hx i) h]
          exact S.zero_mem
      | zero => rw [map_zero]; exact S.zero_mem
      | add y z _ _ hy hz => rw [map_add]; exact S.add_mem hy hz
      | smul r y _ hy => rw [map_smul]; exact S.smul_mem hy r
    · rw [pow_two] at hq
      refine Submodule.mul_induction_on hq ?_ ?_
      · intro a ha a' ha'
        rw [← DirectSum.sum_support_decompose 𝒜 a, ← DirectSum.sum_support_decompose 𝒜 a',
          Finset.sum_mul_sum, map_sum]
        refine Subalgebra.sum_mem _ fun i _ => ?_
        rw [map_sum]
        refine Subalgebra.sum_mem _ fun j _ => ?_
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [hI0 a ha, zero_mul, map_zero]; exact S.zero_mem
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [hI0 a' ha', mul_zero, map_zero]; exact S.zero_mem
        have hmem : (DirectSum.decompose 𝒜 a i : B) * (DirectSum.decompose 𝒜 a' j : B) ∈
            𝒜 (i + j) := SetLike.mul_mem_graded (SetLike.coe_mem _) (SetLike.coe_mem _)
        rw [GradedAlgebra.proj_apply]
        by_cases h : i + j = n
        · rw [DirectSum.decompose_of_mem_same 𝒜 (h ▸ hmem)]
          exact S.mul_mem (ih i (by omega) _ (SetLike.coe_mem _))
            (ih j (by omega) _ (SetLike.coe_mem _))
        · rw [DirectSum.decompose_of_mem_ne 𝒜 hmem h]
          exact S.zero_mem
      · intro y z hy hz
        rw [map_add]; exact S.add_mem hy hz
  refine eq_top_iff.2 fun b _ => ?_
  rw [← DirectSum.sum_support_decompose 𝒜 b]
  exact Subalgebra.sum_mem _ fun i _ => key i _ (SetLike.coe_mem _)

end GradedNakayama


/-- A polynomial ring in one variable, presented by `Fin d` variables with `d = 1`. -/
lemma polynomial_aeval_bijective_of_fin_one {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
    {d : ℕ} (hd : d = 1) (x : Fin d → B)
    (h : Function.Bijective (MvPolynomial.aeval (R := k) x)) :
    Function.Bijective (Polynomial.aeval (R := k) (x ⟨0, by omega⟩)) := by
  subst hd
  let E : MvPolynomial (Fin 1) k ≃ₐ[k] Polynomial k :=
    MvPolynomial.uniqueAlgEquiv k (Fin 1)
  have hcomp : (MvPolynomial.aeval (R := k) x) =
      (Polynomial.aeval (R := k) (x 0)).comp E.toAlgHom := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [Fin.fin_one_eq_zero i]
    simp [E]
  have : (Polynomial.aeval (R := k) (x 0) : Polynomial k → B) =
      (MvPolynomial.aeval (R := k) x) ∘ E.symm := by
    rw [hcomp]; ext p; simp
  change Function.Bijective (Polynomial.aeval (R := k) (x 0))
  rw [this]
  exact h.comp E.symm.bijective

/-! ### `k[U_G(λ)]` is polynomial -/

section Dynamic

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (c : Cocharacter k (Spec[k] A))

local notation "I_U" => dynamicUnipotentIdeal k A c

/-- **Bridge**: the augmentation ideal of `B = k[U_G(λ)]` meets `B₀` in `0`. -/
lemma decompose_zero_of_mem_augIdeal {b : A ⧸ I_U} (hb : b ∈ augIdeal k (A ⧸ I_U)) :
    (DirectSum.decompose (uniGradeSubmodule c) b 0 : A ⧸ I_U) = 0 := by
  rw [decompose_uniGrade, Nat.cast_zero, uniGrade_zero, mem_augIdeal.1 hb, map_zero]

/-- **Bridge**: homogeneous elements of positive degree lie in the augmentation ideal. -/
lemma mem_augIdeal_of_mem_uniGradeSubmodule {n : ℕ} (hn : 0 < n) {b : A ⧸ I_U}
    (hb : b ∈ uniGradeSubmodule c n) : b ∈ augIdeal k (A ⧸ I_U) :=
  mem_augIdeal.2 (counit_of_mem_uniGradeSubmodule c hn.ne' hb)

/-- The cotangent space `𝔪/𝔪²` of `k[U_G(λ)]` is spanned by classes of homogeneous elements of
positive degree. -/
lemma span_cotangent_homogeneous :
    Submodule.span k {v : (augIdeal k (A ⧸ I_U)).Cotangent | ∃ (n : ℕ) (b : A ⧸ I_U)
      (hn : 0 < n) (hb : b ∈ uniGradeSubmodule c n),
        v = (augIdeal k (A ⧸ I_U)).toCotangent ⟨b, mem_augIdeal_of_mem_uniGradeSubmodule c hn hb⟩}
      = ⊤ := by
  classical
  set 𝒜 := uniGradeSubmodule c
  set L := (PointDerivation.cotR (R := k) (B := A ⧸ I_U)).comp PointDerivation.projAug
  have hL : ∀ (n : ℕ) (b : A ⧸ I_U) (hn : 0 < n) (hb : b ∈ 𝒜 n),
      L b = (augIdeal k (A ⧸ I_U)).toCotangent
        ⟨b, mem_augIdeal_of_mem_uniGradeSubmodule c hn hb⟩ := by
    intro n b hn hb
    simp only [L, LinearMap.comp_apply, PointDerivation.cotR_apply]
    congr 1
    ext
    simp [counit_of_mem_uniGradeSubmodule c hn.ne' hb]
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨y, rfl⟩ := PointDerivation.cotR_surjective (R := k) (B := A ⧸ I_U) v
  have hy : PointDerivation.cotR (R := k) y = L (y : A ⧸ I_U) := by
    simp only [L, LinearMap.comp_apply]
    congr 1
    ext
    simp [mem_augIdeal.1 y.2]
  rw [hy, ← DirectSum.sum_support_decompose 𝒜 (y : A ⧸ I_U), map_sum]
  refine Submodule.sum_mem _ fun n _ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [decompose_zero_of_mem_augIdeal c y.2, map_zero]; exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨n, _, hn, SetLike.coe_mem _, hL n _ hn (SetLike.coe_mem _)⟩

/-- **`k[U_G(λ)]` is a polynomial ring** (S0.f): for `A` reduced of finite type over `k = k̄`,
with `d = dim_k Lie U_G(λ)`, there are homogeneous `x_1, …, x_d ∈ k[U_G(λ)]` of positive
`λ`-degrees such that `k[X_1, …, X_d] → k[U_G(λ)]`, `X_i ↦ x_i`, is bijective. -/
theorem exists_algEquiv_mvPolynomial_dynamicUnipotent [IsAlgClosed k] [Algebra.FiniteType k A]
    [_root_.IsReduced A] :
    ∃ (deg : Fin (Module.finrank k (PointDerivation k (A ⧸ I_U))) → ℕ)
      (x : Fin (Module.finrank k (PointDerivation k (A ⧸ I_U))) → A ⧸ I_U),
      (∀ i, 0 < deg i) ∧ (∀ i, x i ∈ uniGradeSubmodule c (deg i)) ∧
        Function.Bijective (MvPolynomial.aeval (R := k) x) := by
  classical
  set B := A ⧸ I_U
  set d := Module.finrank k (PointDerivation k B)
  have _ : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_U) Ideal.Quotient.mk_surjective
  have _ : _root_.IsReduced B := isReduced_dynamicUnipotent c
  have _ : IsDomain B := isDomain_dynamicUnipotent c
  set V := (augIdeal k B).Cotangent
  set s : Set V := {v | ∃ (n : ℕ) (b : B) (hn : 0 < n) (hb : b ∈ uniGradeSubmodule c n),
    v = (augIdeal k B).toCotangent ⟨b, mem_augIdeal_of_mem_uniGradeSubmodule c hn hb⟩}
  obtain ⟨t, hts, hspant, hli⟩ := exists_linearIndependent k s
  have htop : Submodule.span k t = ⊤ := by rw [hspant]; exact span_cotangent_homogeneous c
  let bas : Module.Basis t k V := Module.Basis.mk hli (by rw [Subtype.range_coe, htop])
  have _ : Finite t := Module.Finite.finite_basis bas
  have hcard : Nat.card t = d := by
    rw [← Module.finrank_eq_nat_card_basis bas, PointDerivation.finrank_cotangent_eq]
  let e : Fin d ≃ t := ((Finite.equivFin t).trans (finCongr hcard)).symm
  have hlift : ∀ v : t, ∃ (n : ℕ) (b : B) (hn : 0 < n) (hb : b ∈ uniGradeSubmodule c n),
      (v : V) = (augIdeal k B).toCotangent ⟨b, mem_augIdeal_of_mem_uniGradeSubmodule c hn hb⟩ :=
    fun v => hts v.2
  choose deg x hdeg hx hxv using hlift
  refine ⟨fun i => deg (e i), fun i => x (e i), fun i => hdeg _, fun i => hx _, ?_⟩
  -- surjectivity by graded Nakayama
  have hxI : ∀ i, x (e i) ∈ augIdeal k B := fun i =>
    mem_augIdeal_of_mem_uniGradeSubmodule c (hdeg _) (hx _)
  have hspan : Submodule.span k (Set.range fun i => (augIdeal k B).toCotangent
      ⟨x (e i), hxI i⟩) = ⊤ := by
    have : (Set.range fun i => (augIdeal k B).toCotangent ⟨x (e i), hxI i⟩) = t := by
      have h1 : (fun i => (augIdeal k B).toCotangent ⟨x (e i), hxI i⟩) =
          Subtype.val ∘ e := funext fun i => (hxv (e i)).symm
      rw [h1, e.surjective.range_comp, Subtype.range_coe]
    rw [this, htop]
  have hadj := adjoin_eq_top_of_cotangent (uniGradeSubmodule c) (augIdeal k B)
    (fun b hb => (mem_uniGradeSubmodule_zero_iff c).1 hb)
    (fun b hb => decompose_zero_of_mem_augIdeal c hb)
    (fun n hn b hb => mem_augIdeal_of_mem_uniGradeSubmodule c hn hb)
    (fun i => x (e i)) (fun i => deg (e i)) (fun i => hx _) hxI hspan
  set φ := MvPolynomial.aeval (R := k) (fun i => x (e i))
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hadj]
  refine ⟨?_, hsurj⟩
  -- injectivity by dimension
  have hker_top : RingHom.ker (φ : MvPolynomial (Fin d) k →+* B) ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial (Fin d) k) ∈ RingHom.ker (φ : MvPolynomial (Fin d) k →+* B) := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have hdim : algDim (MvPolynomial (Fin d) k ⧸ RingHom.ker (φ : MvPolynomial (Fin d) k →+* B)) =
      algDim (MvPolynomial (Fin d) k) := by
    rw [algDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv,
      algDim_mvPolynomial, ← algDim_eq_finrank_pointDerivation (k := k)]
  have hbot := eq_bot_of_algDim_quotient_eq (k := k) hker_top hdim
  exact (injective_iff_map_eq_zero φ).2 fun p hp =>
    (Ideal.mem_bot.1 (hbot ▸ (RingHom.mem_ker.2 hp : p ∈ RingHom.ker (φ : MvPolynomial (Fin d) k →+* B))))

/-- The comultiplication of `k[U_G(λ)]` is graded: `Δ Bₙ ⊆ ∑_{i+j=n} Bᵢ ⊗ Bⱼ`. -/
lemma gradedComul_uniGradeSubmodule : GradedComul (uniGradeSubmodule c) := by
  intro n b hb
  rw [comul_eq_sum_of_mem_uniGradeSubmodule c hb]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hcast : ((n : ℤ) - (i : ℕ)) = ((n - i : ℕ) : ℤ) := by push_cast [Nat.cast_sub (by omega : i ≤ n)]; ring
  rw [hcast]
  refine Submodule.mem_iSup_of_mem (i, n - i) (Submodule.mem_iSup_of_mem
    (by rw [Finset.mem_antidiagonal]; omega) ?_)
  generalize Coalgebra.comul (R := k) b = z
  induction z using TensorProduct.inductionOn with
  | tmul p q =>
    rw [TensorProduct.map_tmul]
    exact Submodule.apply_mem_map₂ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq

/-- **One-dimensional `U_G(λ)` is `𝔾ₐ`** (S0.f'): if `dim_k Lie U_G(λ) = 1`, then
`k[U_G(λ)] ≅ k[𝔾ₐ]` as bialgebras, sending `X` to a homogeneous `x` of positive `λ`-degree. -/
theorem bialgEquiv_gaHopf_dynamicUnipotent [IsAlgClosed k] [Algebra.FiniteType k A]
    [_root_.IsReduced A] (hd : Module.finrank k (PointDerivation k (A ⧸ I_U)) = 1) :
    ∃ (n₀ : ℕ) (x : A ⧸ I_U) (e : GaHopf k ≃ₐc[k] A ⧸ I_U),
      0 < n₀ ∧ x ∈ uniGradeSubmodule c n₀ ∧ e (GaHopf.X k) = x := by
  obtain ⟨deg, x, hdeg, hx, hbij⟩ := exists_algEquiv_mvPolynomial_dynamicUnipotent c
  have h1 := polynomial_aeval_bijective_of_fin_one hd x hbij
  set i₀ : Fin (Module.finrank k (PointDerivation k (A ⧸ I_U))) := ⟨0, by omega⟩
  refine ⟨deg i₀, x i₀, bialgEquivGaHopfOfGraded (uniGradeSubmodule c) (hdeg i₀) (hx i₀) h1
    (gradedComul_uniGradeSubmodule c), hdeg i₀, hx i₀, ?_⟩
  change GaHopf.aeval k (x i₀) (GaHopf.X k) = _
  simp

end Dynamic

end AlgebraicGeometry.GroupScheme
