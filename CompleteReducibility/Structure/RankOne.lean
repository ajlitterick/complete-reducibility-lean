import CompleteReducibility.Structure.Regular

/-!
# Groups with a Weyl group of order two

`k` is an algebraically closed field, `G = Spec A` a connected reductive group (`A` a commutative
Hopf domain of finite type) and `T = Spec (A ⧸ I)` a maximal torus of `G`.

## Main results

* `algDim_le_quotient_add_one_of_zeros`: if `f ∈ A` vanishes at the identity and its zeros in
  `G(k)` lie in the closed subscheme `Spec (A ⧸ I)`, then `dim G ≤ dim (A ⧸ I) + 1`.
* `LaurentAction`: an action `t ↦ g t` of `kˣ` on `kᵐ` given by a Laurent polynomial
  `g t = ∑ n ∈ S, t ^ n • M n`; the `M n` are orthogonal idempotents with sum `1`, and the
  components of highest and lowest weight of a point of a stable projective closed cone lie in
  the cone.
* `LaurentAction.exists_linear_separating`: if the stable projective closed cone contains at most
  two lines of weight vectors, there is a linear form vanishing on exactly one of them.
* `algDim_eq_algDim_dynamicParabolicIdeal_add_one`: if `W(G, T)` has exactly two elements and
  `L_G(c) = T`, then `dim G = dim P_G(c) + 1`.
* `finrank_pdWeightSpace_eq_one_of_mem_rootSet`: root spaces are one-dimensional.
* `eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq`: if `α` and `-α` are roots, the only roots with a
  nonzero multiple in `ℤ α` are `α` and `-α`.
* `exists_coroot_of_forall_sub_smul_eq_zsmul`: if `s ∈ W(G, T)` has `s • α = -α` and
  `x - s • x ∈ ℤ α` for all `x ∈ X(T)`, then `s • x = x - a(x) α` with `a(α) = 2`.

Not proved here: that `x - s • x ∈ ℤ α` for the reflection `s` of `exists_weyl_reflection`; see
`hasReflections` in `CompleteReducibility.Structure.Reflections`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### A hypersurface through the identity -/

section Krull

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- The maximal ideals of the `k`-points of `G = Spec A` all have the same height. -/
lemma height_ker_kPoint (g : WithConv (A →ₐ[k] k)) :
    (RingHom.ker g.ofConv.toRingHom).height =
      (RingHom.ker (1 : WithConv (A →ₐ[k] k)).ofConv.toRingHom).height := by
  have h : RingHom.ker g.ofConv.toRingHom =
      Ideal.comap (leftTransAlgEquiv g).toRingEquiv
        (RingHom.ker (1 : WithConv (A →ₐ[k] k)).ofConv.toRingHom) := by
    ext a
    have h1 : (1 : WithConv (A →ₐ[k] k)).ofConv (leftTransAlgHom g a) = g.ofConv a := by
      have := comp_leftTransAlgHom (1 : WithConv (A →ₐ[k] k)) g
      rw [mul_one] at this
      exact DFunLike.congr_fun this a
    change g.ofConv a = 0 ↔ (1 : WithConv (A →ₐ[k] k)).ofConv (leftTransAlgHom g a) = 0
    rw [h1]
  rw [h, RingEquiv.height_comap]

/-- The maximal ideal of the identity of `G = Spec A` has height `dim G`. -/
lemma height_ker_one [Nontrivial A] :
    ((RingHom.ker (1 : WithConv (A →ₐ[k] k)).ofConv.toRingHom).height : WithBot ℕ∞) =
      ringKrullDim A := by
  rw [← Ideal.sup_isMaximal_height_eq_ringKrullDim, WithBot.coe_inj]
  have hmax : (RingHom.ker (1 : WithConv (A →ₐ[k] k)).ofConv.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun x =>
      ⟨algebraMap k A x, (1 : WithConv (A →ₐ[k] k)).ofConv.commutes x⟩
  refine le_antisymm (le_iSup₂_of_le _ hmax le_rfl) (iSup₂_le fun m hm => ?_)
  obtain ⟨φ, rfl⟩ := exists_algHom_ker_eq_of_isMaximal (k := k) m
  exact (height_ker_kPoint (WithConv.toConv φ)).le

/-- If `f ∈ A` vanishes at the identity of `G = Spec A` and every zero of `f` in `G(k)` lies in
the closed subscheme `Spec (A ⧸ I)`, then `dim G ≤ dim (A ⧸ I) + 1`. -/
theorem algDim_le_quotient_add_one_of_zeros [Nontrivial A] (I : Ideal A) (f : A)
    (hf : (1 : WithConv (A →ₐ[k] k)).ofConv f = 0)
    (hZ : ∀ g : WithConv (A →ₐ[k] k), g.ofConv f = 0 → KillsIdeal k A I g) :
    algDim A ≤ algDim (A ⧸ I) + 1 := by
  have hprime : (RingHom.ker (1 : WithConv (A →ₐ[k] k)).ofConv.toRingHom).IsPrime :=
    RingHom.ker_isPrime _
  have hfp : f ∈ RingHom.ker (1 : WithConv (A →ₐ[k] k)).ofConv.toRingHom := hf
  have hspan : Ideal.span {f} ≤ RingHom.ker (1 : WithConv (A →ₐ[k] k)).ofConv.toRingHom :=
    (Ideal.span_singleton_le_iff_mem _).mpr hfp
  have hrad_le : (Ideal.span {f}).radical ≤
      RingHom.ker (1 : WithConv (A →ₐ[k] k)).ofConv.toRingHom :=
    hprime.radical_le_iff.mpr hspan
  have hrad_top : (Ideal.span {f}).radical ≠ ⊤ := fun h =>
    hprime.ne_top (top_le_iff.mp (h ▸ hrad_le))
  have hspan_top : Ideal.span {f} ≠ ⊤ := fun h => hrad_top (by rw [h, Ideal.radical_top])
  have _ : _root_.IsReduced (A ⧸ (Ideal.span {f}).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have hle : I ≤ (Ideal.span {f}).radical := fun a ha =>
    mem_of_forall_killsIdeal (k := k) _ fun g hg =>
      hZ g (hg f (Ideal.le_radical (Ideal.mem_span_singleton_self f))) a ha
  have h1 : algDim (A ⧸ Ideal.span {f}) ≤ algDim (A ⧸ I) := by
    rw [← algDim_quotient_radical]
    exact algDim_quotient_mono (k := k) hle hrad_top
  have _ : Nontrivial (A ⧸ Ideal.span {f}) := Ideal.Quotient.nontrivial_iff.mpr hspan_top
  have _ : Algebra.FiniteType k (A ⧸ Ideal.span {f}) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have h2 := Ideal.height_le_ringKrullDim_quotient_add_one hfp
  rw [height_ker_one, ringKrullDim_eq_algDim (k := k), ringKrullDim_eq_algDim (k := k)] at h2
  have h3 : algDim A ≤ algDim (A ⧸ Ideal.span {f}) + 1 := by exact_mod_cast h2
  omega

end Krull

/-! ### Laurent polynomial actions of `kˣ` on `kᵐ` -/

section Laurent

variable {m : ℕ}

/-- A Laurent polynomial with coefficients in `kᵐ` that vanishes on `kˣ` is zero. -/
lemma laurent_vec_eq_zero (S : Finset ℤ) (w : ℤ → Fin m → k)
    (h : ∀ t : kˣ, ∑ n ∈ S, (t : k) ^ n • w n = 0) : ∀ n ∈ S, w n = 0 := by
  classical
  intro n hn
  funext i
  have hf : (∑ n' ∈ S, AddMonoidAlgebra.single n' (w n' i) : GmHopf k) = 0 := by
    refine eq_zero_of_forall_laurentEvalT_eq_zero _ fun t => ?_
    rw [map_sum]
    have h1 := congrFun (h t) i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h1
    simp only [laurentEvalT_single]
    exact h1
  have h2 := congrArg (coeffLM k n) hf
  rw [map_sum, map_zero, Finset.sum_eq_single n] at h2
  · rwa [coeffLM_single_same] at h2
  · intro b _ hb
    exact coeffLM_single_of_ne hb _
  · intro h'; exact absurd hn h'

/-- Two integer powers that agree on `kˣ` have the same exponent. -/
lemma eq_of_forall_zpow_eq {a b : ℤ} (h : ∀ t : kˣ, (t : k) ^ a = (t : k) ^ b) : a = b := by
  classical
  by_contra hab
  have h0 := laurent_vec_eq_zero (m := 1) {a, b}
    (fun n _ => if n = a then (1 : k) else -1) (fun t => by
      funext i
      rw [Finset.sum_pair hab]
      simp [Ne.symm hab, h t]) a (by simp)
  have := congrFun h0 0
  simp at this

/-- An action `t ↦ g t` of `kˣ` on `kᵐ` given by a Laurent polynomial
`g t = ∑ n ∈ S, t ^ n • M n` with coefficients the linear maps `M n`. -/
structure LaurentAction (g : kˣ → (Fin m → k) →ₗ[k] (Fin m → k)) (S : Finset ℤ)
    (M : ℤ → (Fin m → k) →ₗ[k] (Fin m → k)) : Prop where
  expand : ∀ t v, g t v = ∑ n ∈ S, (t : k) ^ n • M n v
  mul : ∀ s t v, g (s * t) v = g s (g t v)
  one : ∀ v, g 1 v = v

namespace LaurentAction

variable {g : kˣ → (Fin m → k) →ₗ[k] (Fin m → k)} {S : Finset ℤ}
  {M : ℤ → (Fin m → k) →ₗ[k] (Fin m → k)}

omit [IsAlgClosed k] in
/-- The action `t ↦ g t⁻¹`, with the weights negated. -/
lemma neg (h : LaurentAction g S M) :
    LaurentAction (fun t => g t⁻¹) (S.map (Equiv.neg ℤ).toEmbedding) (fun n => M (-n)) where
  expand t v := by
    rw [h.expand, Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [zpow_neg]
  mul s t v := by
    rw [mul_inv, h.mul]
  one v := by
    rw [inv_one, h.one]

/-- `M b v` is a vector of weight `b`. -/
lemma apply_weight (h : LaurentAction g S M) (s : kˣ) {b : ℤ} (hb : b ∈ S) (v : Fin m → k) :
    g s (M b v) = (s : k) ^ b • M b v := by
  have h0 := laurent_vec_eq_zero S (fun n => g s (M n v) - (s : k) ^ n • M n v) (fun t => by
    have h1 := h.mul s t v
    rw [h.expand (s * t), h.expand t, map_sum] at h1
    simp only [smul_sub, Finset.sum_sub_distrib, map_smul] at h1 ⊢
    rw [sub_eq_zero, ← h1]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Units.val_mul, mul_zpow, mul_smul, smul_comm]) b hb
  exact sub_eq_zero.mp h0

/-- The coefficients `M n` are orthogonal idempotents. -/
lemma apply_apply (h : LaurentAction g S M) {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S)
    (v : Fin m → k) : M a (M b v) = if a = b then M b v else 0 := by
  classical
  have h0 := laurent_vec_eq_zero S
    (fun n => M n (M b v) - if n = b then M b v else 0) (fun t => by
    have h1 := h.apply_weight t hb v
    rw [h.expand t] at h1
    simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero]
    rw [h1, Finset.sum_ite_eq' S b]
    simp [hb]) a ha
  exact sub_eq_zero.mp h0

lemma apply_self (h : LaurentAction g S M) {a : ℤ} (ha : a ∈ S) (v : Fin m → k) :
    M a (M a v) = M a v := by
  simp [h.apply_apply ha ha]

lemma apply_of_ne (h : LaurentAction g S M) {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (v : Fin m → k) : M a (M b v) = 0 := by
  simp [h.apply_apply ha hb, hab]

omit [IsAlgClosed k] in
/-- A vector is the sum of its weight components. -/
lemma sum_apply (h : LaurentAction g S M) (v : Fin m → k) : ∑ n ∈ S, M n v = v := by
  have h1 := h.expand 1 v
  rw [h.one] at h1
  simpa using h1.symm

/-- Two weights of the same nonzero vector agree. -/
lemma eq_of_apply_eq_self (h : LaurentAction g S M) {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S)
    {w : Fin m → k} (hw : w ≠ 0) (h1 : M a w = w) (h2 : M b w = w) : a = b := by
  by_contra hab
  apply hw
  rw [← h1, ← h2, h.apply_of_ne ha hb hab]

/-- The component of highest weight of a point of a stable projective closed cone lies in the
cone. -/
lemma apply_top_mem (h : LaurentAction g S M) {Z : Set (Fin m → k)} (hZ : IsProjectiveClosed Z)
    (hgZ : ∀ t, ∀ v ∈ Z, g t v ∈ Z) {v : Fin m → k} (hv : v ∈ Z) {N : ℤ} (hN : N ∈ S)
    (hNv : M N v ≠ 0) (htop : ∀ n ∈ S, N < n → M n v = 0) : M N v ∈ Z := by
  classical
  have _ : Infinite k := infinite_of_isAlgClosed (k := k)
  obtain ⟨F, hF⟩ := hZ.exists_polys
  rw [hF _ hNv]
  intro f hf
  let q : Fin m → Polynomial k := fun i =>
    ∑ n ∈ S.filter (· ≤ N), Polynomial.C (M n v i) * Polynomial.X ^ (N - n).toNat
  have heval : ∀ (f' : MvPolynomial (Fin m) k) (x : k),
      (MvPolynomial.aeval q f').eval x = MvPolynomial.eval (fun i => (q i).eval x) f' := by
    intro f' x
    induction f' using MvPolynomial.induction_on with
    | C r => simp
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p₁ i h₁ => simp [h₁]
  have hq : ∀ u : kˣ, (fun i => (q i).eval (u : k)) = (u : k) ^ N • g u⁻¹ v := by
    intro u
    funext i
    rw [h.expand]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    split_ifs with hle
    · have e : (u : k) ^ (N - n).toNat = (u : k) ^ N * ((u⁻¹ : kˣ) : k) ^ n := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hle), zpow_sub₀ u.ne_zero,
          Units.val_inv_eq_inv_val, inv_zpow, div_eq_mul_inv]
      rw [e]; ring
    · rw [htop n hn (not_le.mp hle)]; simp
  have hroot : ∀ u : kˣ, (MvPolynomial.aeval q f).eval (u : k) = 0 := by
    intro u
    rw [heval, hq]
    have hmem : (u : k) ^ N • g u⁻¹ v ∈ Z :=
      hZ.smul_mem _ (zpow_ne_zero _ u.ne_zero) _ (hgZ _ v hv)
    exact (hF _ (hZ.ne_zero _ hmem)).mp hmem f hf
  have hp0 : MvPolynomial.aeval q f = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.Infinite.mono (s := ({0} : Set k)ᶜ) (fun x hx => ?_)
      (Set.Finite.infinite_compl (Set.finite_singleton 0))
    exact hroot (Units.mk0 x hx)
  have h0 : (MvPolynomial.aeval q f).eval 0 = 0 := by rw [hp0, Polynomial.eval_zero]
  have e0 : (fun i => (q i).eval 0) = M N v := by
    funext i
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_eq_single N]
    · simp
    · intro n hn hne
      have hlt : n < N := lt_of_le_of_ne (Finset.mem_filter.mp hn).2 hne
      have hpos : (N - n).toNat ≠ 0 := by omega
      simp [zero_pow hpos]
    · intro h'
      have hmem : N ∈ S.filter (· ≤ N) := Finset.mem_filter.mpr ⟨hN, le_refl N⟩
      exact absurd hmem h'
  rw [heval, e0] at h0
  exact h0

/-- The component of lowest weight of a point of a stable projective closed cone lies in the
cone. -/
lemma apply_bot_mem (h : LaurentAction g S M) {Z : Set (Fin m → k)} (hZ : IsProjectiveClosed Z)
    (hgZ : ∀ t, ∀ v ∈ Z, g t v ∈ Z) {v : Fin m → k} (hv : v ∈ Z) {N : ℤ} (hN : N ∈ S)
    (hNv : M N v ≠ 0) (hbot : ∀ n ∈ S, n < N → M n v = 0) : M N v ∈ Z := by
  have h1 := h.neg.apply_top_mem hZ (fun t v hv => hgZ t⁻¹ v hv) hv (N := -N)
    (Finset.mem_map.mpr ⟨N, hN, rfl⟩) (by simpa using hNv) (fun n hn hlt => by
      obtain ⟨n', hn', rfl⟩ := Finset.mem_map.mp hn
      have e : (Equiv.neg ℤ).toEmbedding n' = -n' := rfl
      rw [e] at hlt ⊢
      rw [neg_neg]
      exact hbot n' hn' (by omega))
  simpa using h1

/-- Suppose the weight vectors in the stable projective closed cone `Z` lie on the lines of `u₀`
(of weight `a`) and `u₁` (of weight `a' ≥ a`), and the linear form `ℓ` vanishes at `u₀` and not at
`u₁`. Then `v ↦ ℓ (M a' v)` vanishes at `u₀`, and its zeros in `Z` lie on the line of `u₀`. -/
theorem linear_separating_of_le (h : LaurentAction g S M) {Z : Set (Fin m → k)}
    (hZ : IsProjectiveClosed Z) (hgZ : ∀ t, ∀ v ∈ Z, g t v ∈ Z) {u₀ u₁ : Fin m → k}
    (hfix : ∀ w ∈ Z, ∀ n ∈ S, M n w = w → (∃ c : k, w = c • u₀) ∨ ∃ c : k, w = c • u₁)
    {a a' : ℤ} (ha : a ∈ S) (ha' : a' ∈ S) (h0 : M a u₀ = u₀) (h1 : M a' u₁ = u₁) (haa : a ≤ a')
    (ℓ : (Fin m → k) →ₗ[k] k) (hℓ0 : ℓ u₀ = 0) (hℓ1 : ℓ u₁ ≠ 0) :
    ℓ (M a' u₀) = 0 ∧ ∀ v ∈ Z, ℓ (M a' v) = 0 → ∃ c : k, v = c • u₀ := by
  classical
  refine ⟨?_, fun v hv hℓ => ?_⟩
  · by_cases e : a' = a
    · rw [e, h0, hℓ0]
    · rw [← h0, h.apply_of_ne ha' ha e, map_zero]
  have hv0 : v ≠ 0 := hZ.ne_zero v hv
  have hW0 : ∀ n ∈ S, ∀ w : Fin m → k, w ≠ 0 → M n w = w → (∃ c : k, w = c • u₀) → n = a := by
    rintro n hn w hw hnw ⟨c, rfl⟩
    exact h.eq_of_apply_eq_self hn ha hw hnw (by rw [map_smul, h0])
  have hW1 : ∀ n ∈ S, ∀ w : Fin m → k, w ≠ 0 → M n w = w → (∃ c : k, w = c • u₁) → n = a' := by
    rintro n hn w hw hnw ⟨c, rfl⟩
    exact h.eq_of_apply_eq_self hn ha' hw hnw (by rw [map_smul, h1])
  have hne : (S.filter fun n => M n v ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    apply hv0
    rw [← h.sum_apply v]
    exact Finset.sum_eq_zero fun n hn => not_not.mp (hemp hn)
  have hNmem := Finset.max'_mem _ hne
  have hN'mem := Finset.min'_mem _ hne
  have hle_max : ∀ n ∈ S.filter (fun n => M n v ≠ 0),
      n ≤ (S.filter fun n => M n v ≠ 0).max' hne := fun n hn => Finset.le_max' _ n hn
  have hmin_le : ∀ n ∈ S.filter (fun n => M n v ≠ 0),
      (S.filter fun n => M n v ≠ 0).min' hne ≤ n := fun n hn => Finset.min'_le _ n hn
  generalize (S.filter fun n => M n v ≠ 0).max' hne = N at hNmem hle_max
  generalize (S.filter fun n => M n v ≠ 0).min' hne = N' at hN'mem hmin_le
  obtain ⟨hNS, hNv⟩ := Finset.mem_filter.mp hNmem
  obtain ⟨hN'S, hN'v⟩ := Finset.mem_filter.mp hN'mem
  have htop : ∀ n ∈ S, N < n → M n v = 0 := fun n hn hlt => by
    by_contra hne'
    exact absurd (hle_max n (Finset.mem_filter.mpr ⟨hn, hne'⟩)) (not_le.mpr hlt)
  have hbot : ∀ n ∈ S, n < N' → M n v = 0 := fun n hn hlt => by
    by_contra hne'
    exact absurd (hmin_le n (Finset.mem_filter.mpr ⟨hn, hne'⟩)) (not_le.mpr hlt)
  have hN'N : N' ≤ N := hmin_le N hNmem
  have htopZ := h.apply_top_mem hZ hgZ hv hNS hNv htop
  have hbotZ := h.apply_bot_mem hZ hgZ hv hN'S hN'v hbot
  have hNa : N = a := by
    rcases hfix _ htopZ N hNS (h.apply_self hNS v) with hc | ⟨c, hc⟩
    · exact hW0 N hNS _ hNv (h.apply_self hNS v) hc
    · exfalso
      have e := hW1 N hNS _ hNv (h.apply_self hNS v) ⟨c, hc⟩
      rw [e] at hc hNv
      rw [hc, map_smul, smul_eq_mul] at hℓ
      rcases mul_eq_zero.mp hℓ with h' | h'
      · apply hNv; rw [hc, h', zero_smul]
      · exact hℓ1 h'
  have hN'a : N' = a := by
    rcases hfix _ hbotZ N' hN'S (h.apply_self hN'S v) with hc | hc
    · exact hW0 N' hN'S _ hN'v (h.apply_self hN'S v) hc
    · have e := hW1 N' hN'S _ hN'v (h.apply_self hN'S v) hc
      omega
  have hzero : ∀ n ∈ S, n ≠ a → M n v = 0 := by
    intro n hn hna
    by_contra hne'
    have h1 := hle_max n (Finset.mem_filter.mpr ⟨hn, hne'⟩)
    have h2 := hmin_le n (Finset.mem_filter.mpr ⟨hn, hne'⟩)
    omega
  have hva : M a v = v := by
    conv_rhs => rw [← h.sum_apply v]
    rw [Finset.sum_eq_single a (fun n hn hna => hzero n hn hna) (fun h' => absurd ha h')]
  rcases hfix v hv a ha hva with hc | ⟨c, hc⟩
  · exact hc
  · refine ⟨0, ?_⟩
    have e : M a' v = v := by rw [hc, map_smul, h1]
    rw [e, hc, map_smul, smul_eq_mul] at hℓ
    rcases mul_eq_zero.mp hℓ with h' | h'
    · rw [hc, h', zero_smul, zero_smul]
    · exact absurd h' hℓ1

/-- Suppose the weight vectors in the stable projective closed cone `Z` lie on the lines of the
weight vectors `u₀` and `u₁`, and `u₁` is not a multiple of `u₀`. Then there is a linear form
vanishing at `u₀` whose zeros in `Z` lie on the line of `u₀`. -/
theorem exists_linear_separating (h : LaurentAction g S M) {Z : Set (Fin m → k)}
    (hZ : IsProjectiveClosed Z) (hgZ : ∀ t, ∀ v ∈ Z, g t v ∈ Z) {u₀ u₁ : Fin m → k}
    (hfix : ∀ w ∈ Z, ∀ n ∈ S, M n w = w → (∃ c : k, w = c • u₀) ∨ ∃ c : k, w = c • u₁)
    {a a' : ℤ} (ha : a ∈ S) (ha' : a' ∈ S) (h0 : M a u₀ = u₀) (h1 : M a' u₁ = u₁)
    (hindep : ∀ c : k, u₁ ≠ c • u₀) :
    ∃ ℓ' : (Fin m → k) →ₗ[k] k, ℓ' u₀ = 0 ∧ ∀ v ∈ Z, ℓ' v = 0 → ∃ c : k, v = c • u₀ := by
  have hnotMem : u₁ ∉ Submodule.span k {u₀} := fun hmem => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact hindep c hc.symm
  obtain ⟨ℓ, hℓ1, hℓmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnotMem inferInstance
  have hℓ0 : ℓ u₀ = 0 := by
    have hmem : ℓ u₀ ∈ (Submodule.span k {u₀}).map ℓ :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self u₀)
    rw [hℓmap] at hmem
    exact (Submodule.mem_bot k).mp hmem
  rcases le_total a a' with haa | haa
  · obtain ⟨h2, h3⟩ := h.linear_separating_of_le hZ hgZ hfix ha ha' h0 h1 haa ℓ hℓ0 hℓ1
    exact ⟨ℓ ∘ₗ M a', h2, h3⟩
  · obtain ⟨h2, h3⟩ := h.neg.linear_separating_of_le hZ (fun t v hv => hgZ t⁻¹ v hv)
      (u₀ := u₀) (u₁ := u₁) (a := -a) (a' := -a')
      (fun w hw n hn hnw => by
        obtain ⟨n', hn', rfl⟩ := Finset.mem_map.mp hn
        have e : (Equiv.neg ℤ).toEmbedding n' = -n' := rfl
        rw [e, neg_neg] at hnw
        exact hfix w hw n' hn' hnw)
      (Finset.mem_map.mpr ⟨a, ha, rfl⟩) (Finset.mem_map.mpr ⟨a', ha', rfl⟩)
      (by simpa using h0) (by simpa using h1) (by omega) ℓ hℓ0 hℓ1
    rw [neg_neg] at h2 h3
    exact ⟨ℓ ∘ₗ M a', h2, h3⟩

end LaurentAction

end Laurent

/-! ### The action of a cocharacter on a representation -/

section Eigen

variable {m : ℕ} {g : kˣ → (Fin m → k) →ₗ[k] (Fin m → k)} {S : Finset ℤ}
  {M : ℤ → (Fin m → k) →ₗ[k] (Fin m → k)}

/-- A nonzero vector spanning a stable line is a weight vector. -/
lemma LaurentAction.exists_apply_eq_self (h : LaurentAction g S M) {w : Fin m → k} (hw : w ≠ 0)
    (he : ∀ t, ∃ χ : k, g t w = χ • w) : ∃ a ∈ S, M a w = w := by
  classical
  have hex : ∃ a ∈ S, M a w ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hw
    rw [← h.sum_apply w]
    exact Finset.sum_eq_zero hall
  obtain ⟨a, ha, haw⟩ := hex
  have hchar : ∀ b ∈ S, M b w ≠ 0 → ∀ t : kˣ, ∀ χ : k, g t w = χ • w → χ = (t : k) ^ b := by
    intro b hb hbw t χ hχ
    have h1 : M b (g t w) = (t : k) ^ b • M b w := by
      rw [h.expand, map_sum, Finset.sum_eq_single b]
      · rw [map_smul, h.apply_self hb]
      · intro n hn hnb
        rw [map_smul, h.apply_of_ne hb hn (Ne.symm hnb), smul_zero]
      · intro h'; exact absurd hb h'
    rw [hχ, map_smul] at h1
    by_contra hne
    apply hbw
    have h2 : (χ - (t : k) ^ b) • M b w = 0 := by rw [sub_smul, h1, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
  have hzero : ∀ b ∈ S, b ≠ a → M b w = 0 := by
    intro b hb hba
    by_contra hbw
    apply hba
    refine eq_of_forall_zpow_eq (k := k) fun t => ?_
    obtain ⟨χ, hχ⟩ := he t
    rw [← hchar b hb hbw t χ hχ, ← hchar a ha haw t χ hχ]
  refine ⟨a, ha, ?_⟩
  conv_rhs => rw [← h.sum_apply w]
  rw [Finset.sum_eq_single a (fun n hn hna => hzero n hn hna) (fun h' => absurd ha h')]

end Eigen

section CocharAction

variable {A : Type u} [CommRing A] [HopfAlgebra k A] {m : ℕ}

omit [IsAlgClosed k] in
/-- A Laurent polynomial is the sum of its monomials over any large enough finite set. -/
lemma exists_finset_laurentEvalT_eq (P : GmHopf k) :
    ∃ S₀ : Finset ℤ, ∀ S : Finset ℤ, S₀ ⊆ S → ∀ t : kˣ,
      laurentEvalT (k := k) k t P = ∑ n ∈ S, (t : k) ^ n * coeffLM k n P := by
  classical
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨∅, fun S _ t => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨S₁, h₁⟩ := hP
    obtain ⟨S₂, h₂⟩ := hQ
    refine ⟨S₁ ∪ S₂, fun S hS t => ?_⟩
    rw [map_add, h₁ S (Finset.union_subset_left hS) t, h₂ S (Finset.union_subset_right hS) t,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_add, mul_add]
  | single n r =>
    refine ⟨{n}, fun S hS t => ?_⟩
    rw [laurentEvalT_single, Finset.sum_eq_single n]
    · rw [coeffLM_single_same, smul_eq_mul]
    · intro b _ hb
      rw [coeffLM_single_of_ne (Ne.symm hb), mul_zero]
    · intro h'; exact absurd (hS (Finset.mem_singleton_self n)) h'

omit [IsAlgClosed k] in
lemma orbitCoord_eq_sum_smul (ρ : Comodule k A (Fin m → k)) (v : Fin m → k) (i : Fin m) :
    orbitCoord ρ v i = ∑ j, v j • ρ.matrixCoeff (Pi.basisFun k (Fin m)) i j := by
  rw [orbitCoord]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, mul_comm]

/-- The component of weight `n` of a vector of the representation `ρ` of `G`, for the action of
`kˣ` through the cocharacter `c`. -/
noncomputable def cocharWeightComp (ρ : Comodule k A (Fin m → k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ) :
    (Fin m → k) →ₗ[k] (Fin m → k) where
  toFun v i := coeffLM k n (cocharAlg k c (orbitCoord ρ v i))
  map_add' v w := by
    funext i
    simp only [orbitCoord_eq_sum_smul, Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
  map_smul' r v := by
    funext i
    simp only [orbitCoord_eq_sum_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      map_smul, RingHom.id_apply]

omit [IsAlgClosed k] in
lemma cocharWeightComp_apply (ρ : Comodule k A (Fin m → k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ) (v : Fin m → k) (i : Fin m) :
    cocharWeightComp ρ c n v i = coeffLM k n (cocharAlg k c (orbitCoord ρ v i)) := rfl

omit [IsAlgClosed k] in
/-- The action of `kˣ` on a representation of `G` through a cocharacter is given by a Laurent
polynomial, with coefficients the weight components. -/
theorem exists_laurentAction_cocharEval (ρ : Comodule k A (Fin m → k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ S : Finset ℤ, LaurentAction
      (fun t => (ρ.toAutHom (cocharEval (k := k) c t)).toLinearMap) S (cocharWeightComp ρ c) := by
  classical
  choose S₀ hS₀ using fun ij : Fin m × Fin m => exists_finset_laurentEvalT_eq (k := k)
    (cocharAlg k c (ρ.matrixCoeff (Pi.basisFun k (Fin m)) ij.1 ij.2))
  refine ⟨Finset.univ.biUnion S₀, ?_, ?_, ?_⟩
  · intro t v
    funext i
    change ρ.toAutHom (cocharEval (k := k) c t) v i = _
    rw [← eval_orbitCoord, cocharEval_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, cocharWeightComp_apply, orbitCoord_eq_sum_smul,
      map_sum, map_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hS₀ (i, j) _ (Finset.subset_biUnion_of_mem S₀ (Finset.mem_univ _)) t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  · intro s t v
    change ρ.toAutHom (cocharEval (k := k) c (s * t)) v =
      ρ.toAutHom (cocharEval (k := k) c s) (ρ.toAutHom (cocharEval (k := k) c t) v)
    rw [cocharEval_mul, map_mul]
    rfl
  · intro v
    have h1 : cocharEval (k := k) c 1 = 1 := by
      have h2 := cocharEval_mul (k := k) c 1 1
      rw [mul_one] at h2
      exact mul_left_cancel (h2.symm.trans (mul_one _).symm)
    change ρ.toAutHom (cocharEval (k := k) c 1) v = v
    rw [h1, map_one]
    rfl

end CocharAction

/-! ### Borel subgroups containing the image of a cocharacter -/

section FixedLines

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- Let `T` be a maximal torus of the connected group `G` and `c` a cocharacter with
`L_G(c) = T`. A Borel subgroup of `G` containing `c(kˣ)` contains `T`. -/
lemma borel_le_of_forall_killsIdeal_cocharEval {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hL : dynamicLeviIdeal k A c = I)
    {I_B : Ideal A} (hB : IsBorelIdeal k A I_B)
    (hc : ∀ t : kˣ, KillsIdeal k A I_B (cocharEval (k := k) c t)) : I_B ≤ I := by
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨hB_hopf, hB_dom, _, _⟩ := id hB
  obtain ⟨I_S, _, _, hS, hmem, heq⟩ := exists_torus_centralizerIdeal_eq_dynamicLeviIdeal (k := k) c
  have hfacB : CocharFactorsThrough I_B c := (cocharFactorsThrough_iff_forall_cocharEval _ c).mpr hc
  have hBS : I_B ≤ I_S := fun a ha => (hmem a).mpr (hfacB a ha)
  have hfacT := cocharFactorsThrough_of_dynamicLeviIdeal_le c hT hL.le
  have hTS : I ≤ I_S := fun a ha => (hmem a).mpr (hfacT a ha)
  obtain ⟨l, hl, hconj⟩ := exists_centralizer_conj_into_borel I_S hS I_B hB hBS I
    (torus_solvable I hT.isTorus) (heq.trans hL).le hTS
  have hlT : KillsIdeal k A I l := fun a ha => hl a ((heq.trans hL).symm ▸ ha)
  refine le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_
  have h1 := hconj x hx
  have hlx : l⁻¹ * x = x * l⁻¹ := by
    have h2 := mul_comm_of_killsIdeal_isTorus I hT.isTorus hlT hx
    calc l⁻¹ * x = l⁻¹ * (x * l) * l⁻¹ := by group
      _ = l⁻¹ * (l * x) * l⁻¹ := by rw [h2]
      _ = x * l⁻¹ := by group
  have e : l⁻¹ * x * l = x := by rw [hlx]; group
  rwa [e] at h1

/-- Let `T` be a maximal torus of the connected reductive group `G` and `B ⊇ T` a Borel
subgroup. A point of `N_G(T)(k)` lying in `B` lies in `T`. -/
lemma killsIdeal_of_mem_normalizerPoints_of_killsIdeal_borel
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I : Ideal A} (hT : IsMaxTorusIdeal k A I) {I_B : Ideal A} (hB : IsBorelIdeal k A I_B)
    (hBT : I_B ≤ I) {n : WithConv (A →ₐ[k] k)} (hn : n ∈ normalizerPoints k I)
    (hnB : KillsIdeal k A I_B n) : KillsIdeal k A I n := by
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨hB_hopf, hB_dom, hB_solv, _⟩ := id hB
  have hn' := (mem_normalizerPoints_iff I n).mp hn
  have hc : n ∈ centralizerPoints k I := (mem_centralizerPoints_iff I n).mpr fun t ht =>
    conj_eq_self_of_killsIdeal_solvable_of_normalizes I hT.isTorus I_B hB_solv hBT hnB
      (fun t ht => (hn' t ht).1) ht
  rw [centralizerPoints_eq_killSubgroup_of_isReductive I hred hT] at hc
  exact (mem_killSubgroup_iff I n).mp hc

/-- Let `T` be a maximal torus of the connected group `G`, `B ⊇ T` a Borel subgroup and
`g ∈ G(k)` with `T ⊆ g B g⁻¹`. Then `g ∈ N_G(T)(k) B(k)`. -/
lemma exists_killsIdeal_borel_mul_inv_mem_normalizerPoints {I_T : Ideal A}
    (hT : IsMaxTorusIdeal k A I_T) {I_B : Ideal A} (hB : IsBorelIdeal k A I_B) (hBT : I_B ≤ I_T)
    (g : WithConv (A →ₐ[k] k)) (hB'T : Ideal.comap (conjAlgEquiv g).toRingHom I_B ≤ I_T) :
    ∃ b : WithConv (A →ₐ[k] k), KillsIdeal k A I_B b ∧ g * b⁻¹ ∈ normalizerPoints k I_T := by
  obtain ⟨hB_hopf, hB_dom, hB_solv, _⟩ := id hB
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have _ : Algebra.FiniteType k (A ⧸ I_B) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_B) Ideal.Quotient.mk_surjective
  obtain ⟨hgB_hopf, hgB_dom, _, hgB, _, _⟩ := conj_hopfIdeal_properties g I_B
  have hT' := hT.conj g⁻¹
  obtain ⟨hT'h, hT'd, _, hT'k, _, _⟩ := conj_hopfIdeal_properties g⁻¹ I_T
  have hBT' : I_B ≤ Ideal.comap (conjAlgEquiv g⁻¹).toRingHom I_T :=
    le_of_forall_killsIdeal (k := k) _ _ fun x hx => by
      have h1 := (hT'k x).mp hx
      have h3 := (hgB _).mp (fun a ha => h1 a (hB'T ha))
      have e : g⁻¹ * (g⁻¹⁻¹ * x * g⁻¹) * g = x := by group
      rwa [e] at h3
  have hM1 := hT.map_mk I_B hBT
  have hM2 := hT'.map_mk I_B hBT'
  have _ := hM1.isHopfIdeal
  have _ := hM1.isDomain
  have _ := hM2.isHopfIdeal
  have _ := hM2.isDomain
  obtain ⟨u, _, hu⟩ := maximalTori_conjugate_in_solvable_of_maximal hB_solv _ hM1.isTorus
    hM1.forall_eq _ hM2.isTorus hM2.forall_eq
  obtain ⟨_, _, _, huk, _, _⟩ := conj_hopfIdeal_properties u
    (Ideal.map (Ideal.Quotient.mk I_B) (Ideal.comap (conjAlgEquiv g⁻¹).toRingHom I_T))
  have hb : KillsIdeal k A I_B
      (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) u) :=
    killsIdeal_kPointsPullHom_mk I_B u
  generalize hbdef : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) u = b at hb
  have hmem : ∀ x, KillsIdeal k A I_B x ↔ x ∈ killSubgroup (k := k) I_B :=
    fun x => (mem_killSubgroup_iff I_B x).symm
  have key : ∀ x, KillsIdeal k A I_B x →
      (KillsIdeal k A I_T x ↔ KillsIdeal k A I_T (g * b⁻¹ * x * b * g⁻¹)) := by
    intro x hx
    obtain ⟨x', rfl⟩ := exists_kPointsPullHom_mk_eq I_B hx
    rw [← killsIdeal_map_mk_iff I_B I_T x', ← hu, huk, killsIdeal_map_mk_iff, map_mul, map_mul,
      map_inv, hbdef, hT'k]
    have e : g⁻¹⁻¹ * (b⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) x' * b) *
        g⁻¹ = g * b⁻¹ * kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I_B) x' * b * g⁻¹ := by
      group
    rw [e]
  refine ⟨b, hb, ?_⟩
  rw [mem_normalizerPoints_iff]
  intro y hy
  constructor
  · have h := (key y (fun a ha => hy a (hBT ha))).mp hy
    have e : g * b⁻¹ * y * (g * b⁻¹)⁻¹ = g * b⁻¹ * y * b * g⁻¹ := by group
    rwa [e]
  · have h1 : KillsIdeal k A I_B (g⁻¹ * y * g) := by
      have h2 : KillsIdeal k A (Ideal.comap (conjAlgEquiv g⁻¹).toRingHom I_T) (g⁻¹ * y * g) := by
        rw [hT'k]
        have e : g⁻¹⁻¹ * (g⁻¹ * y * g) * g⁻¹ = y := by group
        rwa [e]
      exact fun a ha => h2 a (hBT' ha)
    have h3 : KillsIdeal k A I_B (b * (g⁻¹ * y * g) * b⁻¹) := by
      rw [hmem] at h1 hb ⊢
      exact mul_mem (mul_mem hb h1) (inv_mem hb)
    have e1 : (g * b⁻¹)⁻¹ * y * (g * b⁻¹) = b * (g⁻¹ * y * g) * b⁻¹ := by group
    rw [e1, key _ h3]
    have e2 : g * b⁻¹ * (b * (g⁻¹ * y * g) * b⁻¹) * b * g⁻¹ = y := by group
    rwa [e2]

end FixedLines

/-! ### The dimension of a group with Weyl group of order two -/

section RankOneDim

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- A Borel subgroup `B` of `G` is the exact stabilizer of a line in a representation of `G`
in which the orbit of the line is closed. -/
lemma exists_rep_stabLine_eq_borel {I_B : Ideal A} (hB : IsBorelIdeal k A I_B) :
    ∃ (m : ℕ) (ρ : Comodule k A (Fin m → k)) (u₀ : Fin m → k),
      (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ u₀) ∧
      IsProjectiveClosed { u | ∃ (a : k) (g : WithConv (A →ₐ[k] k)),
        a ≠ 0 ∧ u = a • ρ.toAutHom g u₀ } := by
  classical
  have _ : I_B.IsHopfIdeal k := hB.1
  obtain ⟨N₁, ρ₁, _, hchevk⟩ := chevalley_semi_invariant (k := k) (A := A) I_B
  let w₀ : Fin (N₁ + 1) → k := Pi.single (0 : Fin (N₁ + 1)) (1 : k)
  have hw₀_ne : w₀ ≠ 0 := fun h => one_ne_zero (α := k) (by simpa [w₀] using congrFun h 0)
  have hstab₁ : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_B g ↔ g ∈ stabLineSubgroup ρ₁ w₀ := fun g => by
    rw [hchevk g]
    change _ ↔ ∃ c : k, c ≠ 0 ∧ ρ₁.toAutHom g w₀ = c • w₀
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_, hc⟩
      intro hc0; rw [hc0, zero_smul] at hc
      exact hw₀_ne ((ρ₁.toAutHom g).injective (hc.trans (map_zero _).symm))
    · rintro ⟨c, _, hc⟩; exact ⟨c, hc⟩
  obtain ⟨mF, _, ρF, v₀, _, hstab, hO⟩ :=
    exists_closed_orbit_tensor_with_borel I_B hB ρ₁ w₀ hw₀_ne hstab₁
  exact ⟨_, tensorComoduleFin ρF ρ₁, tensorVecFin v₀ w₀, hstab, hO⟩

/-- Let `G` be connected reductive with maximal torus `T` such that `N_G(T)(k) = T(k) ∪ n₀ T(k)`
with `n₀ ∉ T(k)`, and let `c` be a cocharacter with `L_G(c) = T`. Then some `f ∈ A` vanishes at
the identity and has all its zeros in `G(k)` inside `P_G(c)(k)`. -/
theorem exists_vanishing_in_dynamicParabolic
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    {n₀ : WithConv (A →ₐ[k] k)} (hn₀ : n₀ ∈ normalizerPoints k I)
    (hn₀T : ¬ KillsIdeal k A I n₀)
    (hW : ∀ n ∈ normalizerPoints k I, KillsIdeal k A I n ∨ KillsIdeal k A I (n₀⁻¹ * n))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hL : dynamicLeviIdeal k A c = I)
    (hB : IsBorelIdeal k A (dynamicParabolicIdeal k A c)) :
    ∃ f : A, (1 : WithConv (A →ₐ[k] k)).ofConv f = 0 ∧
      ∀ g : WithConv (A →ₐ[k] k), g.ofConv f = 0 →
        KillsIdeal k A (dynamicParabolicIdeal k A c) g := by
  classical
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have hBT : dynamicParabolicIdeal k A c ≤ I :=
    hL ▸ dynamicParabolicIdeal_le_dynamicLeviIdeal k A c
  generalize dynamicParabolicIdeal k A c = I_B at hB hBT ⊢
  obtain ⟨hB_hopf, hB_dom, hB_solv, _⟩ := id hB
  have hn₀B : ¬ KillsIdeal k A I_B n₀ := fun h =>
    hn₀T (killsIdeal_of_mem_normalizerPoints_of_killsIdeal_borel hred hT hB hBT hn₀ h)
  obtain ⟨m, ρ, u₀, hstab, hOcl⟩ := exists_rep_stabLine_eq_borel hB
  obtain ⟨S, hLA⟩ := exists_laurentAction_cocharEval ρ c
  have hgO : ∀ t : kˣ, ∀ v ∈ { u | ∃ (a : k) (g : WithConv (A →ₐ[k] k)),
      a ≠ 0 ∧ u = a • ρ.toAutHom g u₀ },
      (ρ.toAutHom (cocharEval (k := k) c t)).toLinearMap v ∈ { u | ∃ (a : k)
        (g : WithConv (A →ₐ[k] k)), a ≠ 0 ∧ u = a • ρ.toAutHom g u₀ } := by
    rintro t _ ⟨a, g, ha, rfl⟩
    refine ⟨a, cocharEval (k := k) c t * g, ha, ?_⟩
    rw [map_mul]
    change ρ.toAutHom _ (a • _) = a • ρ.toAutHom _ (ρ.toAutHom g u₀)
    rw [map_smul]
  have hu₀O : u₀ ∈ { u | ∃ (a : k) (g : WithConv (A →ₐ[k] k)),
      a ≠ 0 ∧ u = a • ρ.toAutHom g u₀ } :=
    ⟨1, 1, one_ne_zero, by rw [map_one, one_smul]; rfl⟩
  have hu₀ : u₀ ≠ 0 := hOcl.ne_zero _ hu₀O
  have hcT : ∀ t : kˣ, KillsIdeal k A I (cocharEval (k := k) c t) :=
    (cocharFactorsThrough_iff_forall_cocharEval I c).mp
      (cocharFactorsThrough_of_dynamicLeviIdeal_le c hT hL.le)
  have hstabB : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_B g →
      ∃ a : k, a ≠ 0 ∧ ρ.toAutHom g u₀ = a • u₀ := fun g hg => (hstab g).mp hg
  have hu₁ : ρ.toAutHom n₀ u₀ ≠ 0 := (ρ.toAutHom n₀).map_ne_zero_iff.mpr hu₀
  obtain ⟨a, ha, h0⟩ := hLA.exists_apply_eq_self hu₀ (fun t => by
    obtain ⟨χ, _, h⟩ := hstabB _ (fun x hx => hcT t x (hBT hx))
    exact ⟨χ, h⟩)
  obtain ⟨a', ha', h1⟩ := hLA.exists_apply_eq_self hu₁ (fun t => by
    have hconj : KillsIdeal k A I (n₀⁻¹ * cocharEval (k := k) c t * n₀) :=
      ((mem_normalizerPoints_iff I n₀).mp hn₀ _ (hcT t)).2
    obtain ⟨χ, _, h⟩ := hstabB _ (fun x hx => hconj x (hBT hx))
    refine ⟨χ, ?_⟩
    change ρ.toAutHom (cocharEval (k := k) c t) (ρ.toAutHom n₀ u₀) = χ • ρ.toAutHom n₀ u₀
    rw [← map_smul, ← h]
    have e : cocharEval (k := k) c t * n₀ = n₀ * (n₀⁻¹ * cocharEval (k := k) c t * n₀) := by
      group
    change (ρ.toAutHom (cocharEval (k := k) c t) * ρ.toAutHom n₀) u₀ =
      (ρ.toAutHom n₀ * ρ.toAutHom (n₀⁻¹ * cocharEval (k := k) c t * n₀)) u₀
    rw [← map_mul, ← map_mul, ← e])
  have hindep : ∀ b : k, ρ.toAutHom n₀ u₀ ≠ b • u₀ := fun b hEq =>
    hn₀B ((hstab n₀).mpr ⟨b, fun h0' => hu₁ (by rw [hEq, h0', zero_smul]), hEq⟩)
  have hfix : ∀ w ∈ { u | ∃ (a : k) (g : WithConv (A →ₐ[k] k)),
      a ≠ 0 ∧ u = a • ρ.toAutHom g u₀ }, ∀ n ∈ S, cocharWeightComp ρ c n w = w →
      (∃ b : k, w = b • u₀) ∨ ∃ b : k, w = b • ρ.toAutHom n₀ u₀ := by
    rintro w ⟨a₁, g, ha₁, rfl⟩ n hn hnw
    have hw : ∀ t : kˣ, ρ.toAutHom (cocharEval (k := k) c t) (ρ.toAutHom g u₀) =
        (t : k) ^ n • ρ.toAutHom g u₀ := by
      intro t
      have h2 := hLA.apply_weight t hn (a₁ • ρ.toAutHom g u₀)
      rw [hnw] at h2
      have h3 : a₁ • ρ.toAutHom (cocharEval (k := k) c t) (ρ.toAutHom g u₀) =
          a₁ • ((t : k) ^ n • ρ.toAutHom g u₀) := by
        rw [smul_comm a₁, ← h2]
        exact (map_smul (ρ.toAutHom (cocharEval (k := k) c t)) a₁ _).symm
      exact smul_right_injective _ ha₁ h3
    have hcB : ∀ t : kˣ, KillsIdeal k A I_B (g⁻¹ * cocharEval (k := k) c t * g) := fun t =>
      (hstab _).mpr ⟨(t : k) ^ n, zpow_ne_zero _ t.ne_zero, by
        rw [map_mul, map_mul]
        change ρ.toAutHom g⁻¹ (ρ.toAutHom (cocharEval (k := k) c t) (ρ.toAutHom g u₀)) = _
        rw [hw t, map_smul]
        congr 1
        change (ρ.toAutHom g⁻¹ * ρ.toAutHom g) u₀ = u₀
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl⟩
    have hB' := isBorelIdeal_conj hB g
    obtain ⟨_, _, _, hk', _, _⟩ := conj_hopfIdeal_properties g I_B
    have hB'T : Ideal.comap (conjAlgEquiv g).toRingHom I_B ≤ I :=
      borel_le_of_forall_killsIdeal_cocharEval hT c hL hB' (fun t => (hk' _).mpr (hcB t))
    obtain ⟨b, hb, hnb⟩ := exists_killsIdeal_borel_mul_inv_mem_normalizerPoints hT hB hBT g hB'T
    obtain ⟨β, hβ, hbu⟩ := hstabB b hb
    have hg : g = (g * b⁻¹) * b := by group
    have hgu : ρ.toAutHom g u₀ = β • ρ.toAutHom (g * b⁻¹) u₀ := by
      conv_lhs => rw [hg, map_mul]
      change ρ.toAutHom (g * b⁻¹) (ρ.toAutHom b u₀) = _
      rw [hbu, map_smul]
    rcases hW _ hnb with h | h
    · obtain ⟨γ, _, hγ⟩ := hstabB _ (fun x hx => h x (hBT hx))
      exact Or.inl ⟨a₁ * β * γ, by rw [hgu, hγ, smul_smul, smul_smul]⟩
    · obtain ⟨γ, _, hγ⟩ := hstabB _ (fun x hx => h x (hBT hx))
      refine Or.inr ⟨a₁ * β * γ, ?_⟩
      have e : g * b⁻¹ = n₀ * (n₀⁻¹ * (g * b⁻¹)) := by group
      rw [hgu, e, map_mul]
      change a₁ • β • ρ.toAutHom n₀ (ρ.toAutHom (n₀⁻¹ * (g * b⁻¹)) u₀) = _
      rw [hγ, map_smul, smul_smul, smul_smul]
  obtain ⟨ℓ, hℓ0, hℓ⟩ := hLA.exists_linear_separating hOcl hgO hfix ha ha' h0 h1 hindep
  have hf : ∀ g : WithConv (A →ₐ[k] k),
      g.ofConv (∑ i, ℓ (fun j => if i = j then 1 else 0) • orbitCoord ρ u₀ i) =
        ℓ (ρ.toAutHom g u₀) := by
    intro g
    rw [map_sum, LinearMap.pi_apply_eq_sum_univ ℓ (ρ.toAutHom g u₀)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, eval_orbitCoord, smul_eq_mul, smul_eq_mul, mul_comm]
  refine ⟨∑ i, ℓ (fun j => if i = j then 1 else 0) • orbitCoord ρ u₀ i, ?_, fun g hg => ?_⟩
  · rw [hf, map_one]
    exact hℓ0
  · rw [hf] at hg
    obtain ⟨a₂, ha₂⟩ := hℓ _ ⟨1, g, one_ne_zero, (one_smul _ _).symm⟩ hg
    exact (hstab g).mpr ⟨a₂, fun h0' =>
      (ρ.toAutHom g).map_ne_zero_iff.mpr hu₀ (by rw [ha₂, h0', zero_smul]), ha₂⟩

/-- **A group with Weyl group of order two has a Borel subgroup of codimension one.** Let `G` be
connected reductive with maximal torus `T` such that `N_G(T)(k) = T(k) ∪ n₀ T(k)` with
`n₀ ∉ T(k)`, and let `c` be a cocharacter with `L_G(c) = T`. Then `dim G = dim P_G(c) + 1`. -/
theorem algDim_eq_algDim_dynamicParabolicIdeal_add_one
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    {n₀ : WithConv (A →ₐ[k] k)} (hn₀ : n₀ ∈ normalizerPoints k I)
    (hn₀T : ¬ KillsIdeal k A I n₀)
    (hW : ∀ n ∈ normalizerPoints k I, KillsIdeal k A I n ∨ KillsIdeal k A I (n₀⁻¹ * n))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hL : dynamicLeviIdeal k A c = I) :
    algDim A = algDim (A ⧸ dynamicParabolicIdeal k A c) + 1 := by
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have hW' : ∀ n n' : WithConv (A →ₐ[k] k), n ∈ normalizerPoints k I →
      n' ∈ normalizerPoints k I →
      KillsIdeal k A I n ∨ KillsIdeal k A I n' ∨ KillsIdeal k A I (n⁻¹ * n') := by
    intro n n' hn hn'
    rcases hW n hn with h | h
    · exact Or.inl h
    rcases hW n' hn' with h' | h'
    · exact Or.inr (Or.inl h')
    · refine Or.inr (Or.inr ?_)
      have e : n⁻¹ * n' = (n₀⁻¹ * n)⁻¹ * (n₀⁻¹ * n') := by group
      rw [e, ← mem_killSubgroup_iff]
      exact mul_mem (inv_mem ((mem_killSubgroup_iff I _).mpr h)) ((mem_killSubgroup_iff I _).mpr h')
  have hB := isBorelIdeal_dynamicParabolicIdeal_of_weyl_le_two hred hT hW' c hL
  have hBT : dynamicParabolicIdeal k A c ≤ I :=
    hL ▸ dynamicParabolicIdeal_le_dynamicLeviIdeal k A c
  obtain ⟨f, hf1, hfZ⟩ := exists_vanishing_in_dynamicParabolic hred hT hn₀ hn₀T hW c hL hB
  have hle := algDim_le_quotient_add_one_of_zeros (k := k) (dynamicParabolicIdeal k A c) f hf1 hfZ
  obtain ⟨hB_hopf, hB_dom, _, _⟩ := id hB
  have hbot : dynamicParabolicIdeal k A c ≠ ⊥ := fun hbot =>
    hn₀T (killsIdeal_of_mem_normalizerPoints_of_killsIdeal_borel hred hT hB hBT hn₀
      (fun x hx => by rw [hbot] at hx; rw [Ideal.mem_bot.mp hx, map_zero]))
  have hlt := algDim_quotient_lt_of_ne_bot (k := k) hbot
    ((Ideal.Quotient.isDomain_iff_prime _).mp hB_dom).ne_top
  omega

end RankOneDim

/-! ### Root spaces are one-dimensional -/

section RootSpaces

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

omit [IsDomain (A ⧸ I)] in
/-- If a sum of weight spaces of `T` on `Lie G` is one-dimensional, it equals each nonzero weight
space occurring in it. -/
lemma pdWeightSpace_eq_iSup_of_finrank_eq_one
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (q : CharLattice k I → Prop)
    (h1 : Module.finrank k ↥(⨆ β, ⨆ (_ : q β), pdWeightSpace I hT β) = 1)
    {β : CharLattice k I} (hq : q β) (hβ : pdWeightSpace I hT β ≠ ⊥) :
    pdWeightSpace I hT β = ⨆ β, ⨆ (_ : q β), pdWeightSpace I hT β := by
  obtain ⟨hfin, _⟩ := algDim_eq_finrank_pointDerivation (k := k) (A := A)
  have hle : pdWeightSpace I hT β ≤ ⨆ β, ⨆ (_ : q β), pdWeightSpace I hT β :=
    le_iSup₂_of_le (f := fun β (_ : q β) => pdWeightSpace I hT β) β hq le_rfl
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rw [h1]
  by_contra hlt
  have h0 : Module.finrank k ↥(pdWeightSpace I hT β) = 0 := by omega
  exact hβ (Submodule.finrank_eq_zero.mp h0)

omit [IsDomain (A ⧸ I)] in
/-- Two roots occurring in a one-dimensional sum of weight spaces are equal. -/
lemma eq_of_finrank_iSup_pdWeightSpace_eq_one
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (q : CharLattice k I → Prop)
    (h1 : Module.finrank k ↥(⨆ β, ⨆ (_ : q β), pdWeightSpace I hT β) = 1)
    {β β' : CharLattice k I} (hq : q β) (hβ : pdWeightSpace I hT β ≠ ⊥)
    (hq' : q β') (hβ' : pdWeightSpace I hT β' ≠ ⊥) : β = β' := by
  by_contra hne
  have e := (pdWeightSpace_eq_iSup_of_finrank_eq_one I hT q h1 hq hβ).trans
    (pdWeightSpace_eq_iSup_of_finrank_eq_one I hT q h1 hq' hβ').symm
  have hd := (iSupIndep_pdWeightSpace I hT).pairwiseDisjoint hne
  rw [Function.onFun, e, disjoint_self] at hd
  exact hβ' hd

/-- Let `H = Spec (A ⧸ J)` be a closed subgroup of the connected reductive group `G` containing
the maximal torus `T`. If the image of `N_G(T)(k) ∩ H(k)` in `W(G, T)` is not trivial, then some
point of `N_H(T)(k)` lies outside `T(k)`. -/
lemma exists_mem_normalizerPoints_map_not_killsIdeal
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] (hJI : J ≤ I)
    {s : WeylGroup k I} (hs' : s ∈ leviWeyl k I J) (hs1 : s ≠ 1) :
    ∃ n' : WithConv ((A ⧸ J) →ₐ[k] k), n' ∈ normalizerPoints k (I.map (Ideal.Quotient.mk J)) ∧
      ¬ KillsIdeal k (A ⧸ J) (I.map (Ideal.Quotient.mk J)) n' := by
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hmaxH := IsMaxTorusIdeal.map_mk J hT hJI
  have _ : IsDomain ((A ⧸ J) ⧸ I.map (Ideal.Quotient.mk J)) := hmaxH.isDomain
  -- a point of `N_H(T)(k)` outside `T(k)`
  obtain ⟨⟨n, hnN⟩, hnJ, rfl⟩ := hs'
  have hnJ' : KillsIdeal k A J n := (mem_killSubgroup_iff J n).mp (Subgroup.mem_subgroupOf.mp hnJ)
  obtain ⟨n', rfl⟩ := exists_kPointsPullHom_mk_eq J hnJ'
  have hn'N : n' ∈ normalizerPoints k (I.map (Ideal.Quotient.mk J)) := by
    rw [mem_normalizerPoints_iff] at hnN ⊢
    intro h hh
    obtain ⟨h1, h2⟩ := hnN _ ((killsIdeal_map_mk_iff J I h).mp hh)
    constructor
    · rw [killsIdeal_map_mk_iff, map_mul, map_mul, map_inv]; exact h1
    · rw [killsIdeal_map_mk_iff, map_mul, map_mul, map_inv]; exact h2
  have hn'T : ¬ KillsIdeal k (A ⧸ J) (I.map (Ideal.Quotient.mk J)) n' := fun h => hs1 (by
    have h2 := (killsIdeal_map_mk_iff J I n').mp h
    refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr ?_)
    rw [centralizerPoints_eq_killSubgroup_of_isReductive I hred hT, mem_killSubgroup_iff]
    exact h2)
  exact ⟨n', hn'N, hn'T⟩

omit [IsDomain (A ⧸ I)] in
/-- Let `H = Spec (A ⧸ J)` be a closed connected subgroup of `G` containing the torus `T`, whose
Lie algebra is the sum of the weight spaces of `T` with weights satisfying `q`, and `c` a
cocharacter through `T` with `dim H = dim P_H(c) + 1`. Then the sum of the weight spaces with
weights `β` satisfying `q` and `⟨β, c⟩ < 0` is one-dimensional. -/
lemma finrank_iSup_pdWeightSpace_neg_eq_one_of_algDim
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] (q : CharLattice k I → Prop)
    (hLieJ : pointDerivationKill (k := k) J = ⨆ β, ⨆ (_ : q β), pdWeightSpace I hT β)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hcJ : CocharFactorsThrough J c)
    [IsDomain ((A ⧸ J) ⧸ dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ))]
    (hK1 : algDim (A ⧸ J) =
      algDim ((A ⧸ J) ⧸ dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ)) + 1) :
    Module.finrank k ↥(⨆ β, ⨆ (_ : q β ∧ cocharLatticeOf I c hc β < 0),
      pdWeightSpace I hT β) = 1 := by
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  -- dimensions of Lie algebras
  have _ : Algebra.FiniteType k
      ((A ⧸ J) ⧸ dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  obtain ⟨hfinG, _⟩ := algDim_eq_finrank_pointDerivation (k := k) (A := A)
  obtain ⟨_, hdimH⟩ := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ J)
  obtain ⟨_, hdimP⟩ := algDim_eq_finrank_pointDerivation (k := k)
    (A := (A ⧸ J) ⧸ dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ))
  have e1 : Module.finrank k (PointDerivation k (A ⧸ J)) =
      Module.finrank k ↥(pointDerivationKill (k := k) J) :=
    (pointDerivationQuotEquiv (k := k) J).finrank_eq
  have e2 := (pointDerivationQuotEquiv (k := k)
    (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ))).finrank_eq
  let f : PointDerivation k (A ⧸ J) →ₗ[k] PointDerivation k A :=
    (pointDerivationKill (k := k) J).subtype ∘ₗ (pointDerivationQuotEquiv (k := k) J).toLinearMap
  have hf_inj : Function.Injective f :=
    (Submodule.injective_subtype _).comp (pointDerivationQuotEquiv (k := k) J).injective
  have hf_apply : ∀ D, f D = pdRestrict J D := fun D => rfl
  have hmap : (pointDerivationKill (k := k)
      (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ))).map f =
      pointDerivationKill (k := k) J ⊓
        pointDerivationKill (k := k) (dynamicParabolicIdeal k A c) := by
    ext D
    constructor
    · rintro ⟨D', hD', rfl⟩
      rw [hf_apply]
      exact ⟨pdRestrict_mem J D',
        (mem_pointDerivationKill_dynamicParabolicIdeal_cocharRestrict_iff J c hcJ D').mp hD'⟩
    · rintro ⟨hDJ, hDP⟩
      refine ⟨(pointDerivationQuotEquiv (k := k) J).symm ⟨D, hDJ⟩, ?_, ?_⟩
      · refine (mem_pointDerivationKill_dynamicParabolicIdeal_cocharRestrict_iff J c hcJ _).mpr ?_
        have e : pdRestrict J ((pointDerivationQuotEquiv (k := k) J).symm ⟨D, hDJ⟩) = D := by
          change ((pointDerivationQuotEquiv (k := k) J)
            ((pointDerivationQuotEquiv (k := k) J).symm ⟨D, hDJ⟩)).1 = D
          rw [LinearEquiv.apply_symm_apply]
        rw [e]; exact hDP
      · change ((pointDerivationQuotEquiv (k := k) J)
          ((pointDerivationQuotEquiv (k := k) J).symm ⟨D, hDJ⟩)).1 = D
        rw [LinearEquiv.apply_symm_apply]
  have e3 := (Submodule.equivMapOfInjective f hf_inj (pointDerivationKill (k := k)
      (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ)))).finrank_eq
  rw [hmap] at e3
  -- weight spaces
  have hP := pointDerivationKill_dynamicParabolicIdeal_eq_iSup I hT c hc
  have hinf : pointDerivationKill (k := k) J ⊓
      pointDerivationKill (k := k) (dynamicParabolicIdeal k A c) =
      ⨆ β, ⨆ (_ : q β ∧ 0 ≤ cocharLatticeOf I c hc β),
        pdWeightSpace I hT β := by
    ext D
    rw [Submodule.mem_inf, hLieJ, hP, mem_iSup_pdWeightSpace_iff, mem_iSup_pdWeightSpace_iff,
      mem_iSup_pdWeightSpace_iff]
    constructor
    · rintro ⟨h1, h2⟩ β hnot
      by_cases hq : q β
      · exact h2 β (fun h0 => hnot ⟨hq, h0⟩)
      · exact h1 β hq
    · intro h
      exact ⟨fun β hq => h β (fun hh => hq hh.1), fun β h0 => h β (fun hh => h0 hh.2)⟩
  have hsup : (⨆ β, ⨆ (_ : q β ∧ 0 ≤ cocharLatticeOf I c hc β),
        pdWeightSpace I hT β) ⊔
      (⨆ β, ⨆ (_ : q β ∧ cocharLatticeOf I c hc β < 0),
        pdWeightSpace I hT β) = pointDerivationKill (k := k) J := by
    rw [hLieJ]
    refine le_antisymm (sup_le (iSup₂_le fun β h => ?_) (iSup₂_le fun β h => ?_))
      (iSup₂_le fun β hq => ?_)
    · exact le_iSup₂_of_le (f := fun β (_ : q β) =>
        pdWeightSpace I hT β) β h.1 le_rfl
    · exact le_iSup₂_of_le (f := fun β (_ : q β) =>
        pdWeightSpace I hT β) β h.1 le_rfl
    · by_cases h0 : 0 ≤ cocharLatticeOf I c hc β
      · exact le_sup_of_le_left (le_iSup₂_of_le (f := fun β
          (_ : q β ∧ 0 ≤ cocharLatticeOf I c hc β) =>
          pdWeightSpace I hT β) β ⟨hq, h0⟩ le_rfl)
      · exact le_sup_of_le_right (le_iSup₂_of_le (f := fun β
          (_ : q β ∧ cocharLatticeOf I c hc β < 0) =>
          pdWeightSpace I hT β) β ⟨hq, not_le.mp h0⟩ le_rfl)
  have hdisj : (⨆ β, ⨆ (_ : q β ∧
        0 ≤ cocharLatticeOf I c hc β), pdWeightSpace I hT β) ⊓
      (⨆ β, ⨆ (_ : q β ∧ cocharLatticeOf I c hc β < 0),
        pdWeightSpace I hT β) = ⊥ := by
    rw [eq_bot_iff]
    rintro D ⟨h1, h2⟩
    rw [SetLike.mem_coe, mem_iSup_pdWeightSpace_iff] at h1 h2
    have h3 : D ∈ ⨆ β, ⨆ (_ : False), pdWeightSpace I hT β := by
      rw [mem_iSup_pdWeightSpace_iff]
      intro β _
      by_cases h0 : 0 ≤ cocharLatticeOf I c hc β
      · exact h2 β (fun hh => absurd h0 (not_le.mpr hh.2))
      · exact h1 β (fun hh => h0 hh.2)
    simpa using h3
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (⨆ β, ⨆ (_ : q β ∧ 0 ≤ cocharLatticeOf I c hc β),
      pdWeightSpace I hT β)
    (⨆ β, ⨆ (_ : q β ∧ cocharLatticeOf I c hc β < 0),
      pdWeightSpace I hT β)
  rw [hsup, hdisj, finrank_bot, ← hinf] at hadd
  omega


/-- Let `α` be a root of the connected reductive group `G` with respect to the maximal torus `T`,
`cα` a cocharacter through `T` as in `exists_cochar_forall_rootSet_eq_zero_iff` and `c` a
cocharacter through `T` with `L_G(c) = T`. Then the sum of the root spaces of the roots `β` with
a nonzero multiple in `ℤ α` and `⟨β, c⟩ < 0` is one-dimensional. -/
theorem finrank_iSup_pdWeightSpace_neg_eq_one
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus)
    (cα : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hcα : CocharFactorsThrough I cα)
    (hroot : ∀ β ∈ rootSet I hT.isTorus, cocharLatticeOf I cα hcα β = 0 →
      ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α)
    (hLie : pointDerivationKill (k := k) (dynamicLeviIdeal k A cα) =
      ⨆ β, ⨆ (_ : ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α), pdWeightSpace I hT.isTorus β)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hL : dynamicLeviIdeal k A c = I) :
    Module.finrank k ↥(⨆ β, ⨆ (_ : (∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α) ∧
      cocharLatticeOf I c hc β < 0), pdWeightSpace I hT.isTorus β) = 1 := by
  obtain ⟨s, hs, hs1⟩ := exists_ne_one_mem_leviWeyl I hred hT α hα cα hcα hroot hLie
  obtain ⟨J, hJ⟩ : ∃ J : Ideal A, J = dynamicLeviIdeal k A cα := ⟨_, rfl⟩
  have hJ_hopf : J.IsHopfIdeal k := hJ ▸ inferInstance
  obtain ⟨hJ_dom, hJ_red⟩ : IsDomain (A ⧸ J) ∧
      IsReductive k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) := by
    subst hJ; exact isReductive_dynamicLevi hred cα
  have hJI : J ≤ I := hJ ▸ dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hcα
  have _ : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  have hmaxH := IsMaxTorusIdeal.map_mk J hT hJI
  have _ : IsDomain ((A ⧸ J) ⧸ I.map (Ideal.Quotient.mk J)) := hmaxH.isDomain
  have hcJ : CocharFactorsThrough J c := fun a ha => hc a (hJI ha)
  have hLH : dynamicLeviIdeal k (A ⧸ J) (cocharRestrict J c hcJ) =
      I.map (Ideal.Quotient.mk J) := by
    rw [← map_mk_dynamicLeviIdeal, hL]
  have hWH := normalizerPoints_map_mk_le_two I hred hT J hJI (fun w w' hw hw' => by
    subst hJ
    exact leviWeyl_le_two I hT.isTorus α cα hcα hroot hw hw')
  have hLieJ : pointDerivationKill (k := k) J =
      ⨆ β, ⨆ (_ : ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α), pdWeightSpace I hT.isTorus β := by
    rw [hJ]; exact hLie
  have hs' : s ∈ leviWeyl k I J := by subst hJ; exact hs
  clear hLie hs hJ
  obtain ⟨n', hn'N, hn'T⟩ :=
    exists_mem_normalizerPoints_map_not_killsIdeal I hred hT J hJI hs' hs1
  have hK1 := algDim_eq_algDim_dynamicParabolicIdeal_add_one hJ_red hmaxH hn'N hn'T
    (fun n hn => (hWH n' n hn'N hn).resolve_left hn'T) (cocharRestrict J c hcJ) hLH
  have hQp : IsBorelIdeal k (A ⧸ J)
      (dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ)) := by
    apply isBorelIdeal_dynamicParabolicIdeal_of_weyl_le_two hJ_red hmaxH hWH
    exact hLH
  obtain ⟨_, hQp_dom, _, _⟩ := id hQp
  exact finrank_iSup_pdWeightSpace_neg_eq_one_of_algDim I hT.isTorus J _ hLieJ c hc hcJ hK1

/-- Let `α` be a root of the connected reductive group `G` with respect to the maximal torus `T`
and `y ∈ Y(T)` regular. Every root `β` with a nonzero multiple in `ℤ α` has a one-dimensional
root space, and two such roots on which `y` has the same sign are equal. -/
theorem finrank_pdWeightSpace_eq_one_and_eq_of_sign
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus)
    (y : CocharLattice k I) (hy : IsRegularCochar I hT.isTorus y)
    {β : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus)
    (hβα : ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α) :
    Module.finrank k ↥(pdWeightSpace I hT.isTorus β) = 1 ∧
      ∀ β' ∈ rootSet I hT.isTorus, (∃ m n : ℤ, m ≠ 0 ∧ m • β' = n • α) →
        (y β < 0 ↔ y β' < 0) → β = β' := by
  obtain ⟨cα, hcα, _, hroot, hLie⟩ := exists_cochar_forall_rootSet_eq_zero_iff I hT.isTorus α
  have hroot' : ∀ β ∈ rootSet I hT.isTorus, cocharLatticeOf I cα hcα β = 0 →
      ∃ m n : ℤ, m ≠ 0 ∧ m • β = n • α := fun β hβ h => (hroot β hβ).mp h
  have hy' : IsRegularCochar I hT.isTorus (-y) := fun γ hγ => by
    rw [AddMonoidHom.neg_apply, neg_ne_zero]; exact hy γ hγ
  obtain ⟨c₁, hc₁, h₁⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  obtain ⟨c₂, hc₂, h₂⟩ := exists_cocharLatticeOf_eq I hT.isTorus (-y)
  have hL₁ := dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c₁ hc₁ (h₁ ▸ hy)
  have hL₂ := dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c₂ hc₂ (h₂ ▸ hy')
  have hF₁ := finrank_iSup_pdWeightSpace_neg_eq_one I hred hT α hα cα hcα hroot' hLie c₁ hc₁ hL₁
  have hF₂ := finrank_iSup_pdWeightSpace_neg_eq_one I hred hT α hα cα hcα hroot' hLie c₂ hc₂ hL₂
  rw [h₁] at hF₁
  rw [h₂] at hF₂
  have hneg : ∀ γ : CharLattice k I, (-y) γ < 0 ↔ 0 < y γ := fun γ => by
    rw [AddMonoidHom.neg_apply, neg_lt_zero]
  rcases lt_or_gt_of_ne (hy β hβ) with hlt | hgt
  · refine ⟨?_, fun β' hβ' hβ'α hiff => ?_⟩
    · rw [pdWeightSpace_eq_iSup_of_finrank_eq_one I hT.isTorus _ hF₁ ⟨hβα, hlt⟩ hβ.2, hF₁]
    · exact eq_of_finrank_iSup_pdWeightSpace_eq_one I hT.isTorus _ hF₁ ⟨hβα, hlt⟩ hβ.2
        ⟨hβ'α, hiff.mp hlt⟩ hβ'.2
  · refine ⟨?_, fun β' hβ' hβ'α hiff => ?_⟩
    · rw [pdWeightSpace_eq_iSup_of_finrank_eq_one I hT.isTorus _ hF₂
        ⟨hβα, (hneg β).mpr hgt⟩ hβ.2, hF₂]
    · have hgt' : 0 < y β' := by
        rcases lt_or_gt_of_ne (hy β' hβ') with h | h
        · exact absurd (hiff.mpr h) (not_lt.mpr hgt.le)
        · exact h
      exact eq_of_finrank_iSup_pdWeightSpace_eq_one I hT.isTorus _ hF₂
        ⟨hβα, (hneg β).mpr hgt⟩ hβ.2 ⟨hβ'α, (hneg β').mpr hgt'⟩ hβ'.2

/-- **Root spaces are one-dimensional.** For a root `α` of the connected reductive group `G`
with respect to the maximal torus `T`, the `α`-weight space of `T` on `Lie G` has dimension
one. -/
theorem finrank_pdWeightSpace_eq_one_of_mem_rootSet
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus) :
    Module.finrank k ↥(pdWeightSpace I hT.isTorus α) = 1 := by
  obtain ⟨y, hy⟩ := exists_isRegularCochar I hT.isTorus
  exact (finrank_pdWeightSpace_eq_one_and_eq_of_sign I hred hT α hα y hy hα
    ⟨1, 1, one_ne_zero, rfl⟩).1

/-- **The only rational multiples of a root that are roots are `± α`.** Let `α` be a root of the
connected reductive group `G` with respect to the maximal torus `T` such that `-α` is a root.
Then a root `β` with `m β = n α`, `m ≠ 0`, is `α` or `-α`. -/
theorem eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus) (hnα : -α ∈ rootSet I hT.isTorus)
    {β : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus) {m n : ℤ} (hm : m ≠ 0)
    (h : m • β = n • α) : β = α ∨ β = -α := by
  obtain ⟨y, hy⟩ := exists_isRegularCochar I hT.isTorus
  obtain ⟨_, huniq⟩ := finrank_pdWeightSpace_eq_one_and_eq_of_sign I hred hT α hα y hy hβ
    ⟨m, n, hm, h⟩
  have hyα := hy α hα
  have hyβ := hy β hβ
  by_cases hs : (y β < 0 ↔ y α < 0)
  · exact Or.inl (huniq α hα ⟨1, 1, one_ne_zero, rfl⟩ hs)
  · refine Or.inr (huniq (-α) hnα ⟨1, -1, one_ne_zero, by simp⟩ ?_)
    rw [map_neg, neg_lt_zero]
    constructor
    · intro h1
      by_contra h2
      exact hs ⟨fun _ => lt_of_le_of_ne (not_lt.mp h2) hyα, fun _ => h1⟩
    · intro h1
      by_contra h2
      exact hs ⟨fun h3 => absurd h3 h2, fun h3 => absurd h1 (not_lt.mpr h3.le)⟩

end RootSpaces

/-! ### From integrality to the reflection formula -/

section ReflectionFormula

/-- Let `s` act on the lattice `X` with `s • α = -α` and `x - s • x ∈ ℤ α` for all `x`, where
`α` is not killed by some `y : X → ℤ`. Then `s • x = x - a(x) α` for an additive `a : X → ℤ` with
`a(α) = 2`. -/
lemma exists_addMonoidHom_reflection {W X : Type*} [Group W] [AddCommGroup X]
    [DistribMulAction W X] (y : X →+ ℤ) {α : X} (hy : y α ≠ 0) (s : W) (hsα : s • α = -α)
    (hint : ∀ x : X, ∃ j : ℤ, x - s • x = j • α) :
    ∃ a : X →+ ℤ, a α = 2 ∧ ∀ x : X, s • x = x - a x • α := by
  have key : ∀ (x : X) (j : ℤ), x - s • x = j • α → y (x - s • x) / y α = j := by
    intro x j h
    rw [h, map_zsmul, smul_eq_mul, Int.mul_ediv_cancel _ hy]
  refine ⟨{ toFun := fun x => y (x - s • x) / y α, map_zero' := ?_, map_add' := ?_ }, ?_, ?_⟩
  · simp
  · intro x x'
    obtain ⟨j, hj⟩ := hint x
    obtain ⟨j', hj'⟩ := hint x'
    have h : (x + x') - s • (x + x') = (j + j') • α := by
      rw [smul_add, add_smul, ← hj, ← hj']; abel
    rw [key _ _ h, key _ _ hj, key _ _ hj']
  · change y (α - s • α) / y α = 2
    exact key α 2 (by rw [hsα, sub_neg_eq_add, two_smul])
  · intro x
    obtain ⟨j, hj⟩ := hint x
    change s • x = x - (y (x - s • x) / y α) • α
    rw [key x j hj, ← hj]; abel

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- Let `T = Spec (A ⧸ I)` be a torus of `G`, `α ≠ 0` a character of `T` and `s ∈ W(G, T)` with
`s • α = -α` and `x - s • x ∈ ℤ α` for all `x ∈ X(T)`. Then `s • x = x - a(x) α` for an additive
`a : X(T) → ℤ` with `a(α) = 2`. -/
theorem exists_coroot_of_forall_sub_smul_eq_zsmul (I : Ideal A) [I.IsHopfIdeal k]
    [IsDomain (A ⧸ I)] (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {α : CharLattice k I} (hα : α ≠ 0) (s : WeylGroup k I) (hsα : s • α = -α)
    (hint : ∀ x : CharLattice k I, ∃ j : ℤ, x - s • x = j • α) :
    ∃ a : CharLattice k I →+ ℤ, a α = 2 ∧ ∀ x : CharLattice k I, s • x = x - a x • α := by
  obtain ⟨y, hy⟩ := exists_cocharLattice_apply_ne_zero I hT hα
  exact exists_addMonoidHom_reflection y hy s hsα hint

end ReflectionFormula

end GroupScheme
end AlgebraicGeometry
