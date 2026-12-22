import AlgGroups.Structure.Disconnected.WeylDatum
import AlgGroups.Structure.CentralizerE
import AlgGroups.Structure.WeylLength
import AlgGroups.Structure.Dynamic.ParabolicIntersection

/-!
# An `N_G(T)`-invariant length on cocharacters, `G` possibly disconnected

Let `G = Spec A` be reductive, `T = Spec (A ⧸ I_T)` a maximal torus and `W = N_G(T)/C_G(T)`.

* `exists_weylGroup_smul_cocharLatticeOf`: if `γ, γ'` are cocharacters of `T` and `γ' = g γ g⁻¹` with `g ∈ G(k)`,
  then `[γ'] = w • [γ]` for some `w ∈ W`. Proof: `T` and `g T g⁻¹` are maximal tori of the connected group
  `L_G(γ')°`, so some `q ∈ L_G(γ')°(k)` conjugates `g T g⁻¹` to `T`; then `q g ∈ N_G(T)(k)` and
  `q g γ (q g)⁻¹ = γ'`. (`AlgGroups.Structure.WeylLength` has the case of connected `G`, with `L_G(γ')`.)
* `exists_invForm`: a finite group acting on a finitely generated `X` preserves a positive definite form on
  `Hom(X, ℚ)` with integer values on `Hom(X, ℤ)`.
* `exists_length`: the length `‖γ‖ = √b(y, y)`, `y ∈ Y(T)` the class of any conjugate of `γ` in `T`, for a
  `W`-invariant integral form `b` on `Y(T)`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### The invariant form -/

section Form

variable {W X : Type*} [Group W] [AddCommGroup X] [DistribMulAction W X]

/-- The form `(u, v) ↦ Σ_{w ∈ W} Σ_{x ∈ S} u(w x) v(w x)` on `Hom(X, R)`. -/
private noncomputable def sumForm (W : Type*) [Group W] [DistribMulAction W X] [Fintype W] (S : Finset X)
    (R : Type*) [CommRing R] : LinearMap.BilinForm R (X →+ R) :=
  LinearMap.mk₂ R (fun u v => ∑ w : W, ∑ x ∈ S, u (w • x) * v (w • x))
    (fun u₁ u₂ v => by simp only [AddMonoidHom.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c u v => by simp only [AddMonoidHom.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun u v₁ v₂ => by simp only [AddMonoidHom.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c u v => by simp only [AddMonoidHom.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm])

private lemma sumForm_apply [Fintype W] (S : Finset X) (R : Type*) [CommRing R] (u v : X →+ R) :
    sumForm W S R u v = ∑ w : W, ∑ x ∈ S, u (w • x) * v (w • x) := rfl

/-- A finite group `W` acting on a finitely generated abelian group `X` preserves an inner product on
`Hom(X, ℚ)` which takes integer values on `Hom(X, ℤ)`. -/
theorem exists_invForm (W : Type*) [Group W] [DistribMulAction W X] [Finite W] [Module.Finite ℤ X] :
    ∃ (b : LinearMap.BilinForm ℤ (X →+ ℤ)) (B : LinearMap.BilinForm ℚ (X →+ ℚ)),
      IsInvForm W B ∧ ∀ y z, B (toQ y) (toQ z) = (b y z : ℚ) := by
  have := Fintype.ofFinite W
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ X).FG)
  refine ⟨sumForm W S ℤ, sumForm W S ℚ, ⟨fun u v => ?_, fun u hu => ?_, fun g u v => ?_⟩, fun y z => ?_⟩
  · simp only [sumForm_apply, mul_comm]
  · obtain ⟨x, hx, hux⟩ : ∃ x ∈ S, u x ≠ 0 := by
      by_contra! h
      have hl : u.toIntLinearMap = 0 := LinearMap.ext_on hS fun x hx => by simpa using h x hx
      exact hu (AddMonoidHom.ext fun x => by simpa using LinearMap.congr_fun hl x)
    rw [sumForm_apply]
    refine Finset.sum_pos' (fun w _ => Finset.sum_nonneg fun x _ => mul_self_nonneg _)
      ⟨1, Finset.mem_univ _, Finset.sum_pos' (fun x _ => mul_self_nonneg _) ⟨x, hx, ?_⟩⟩
    rw [one_smul]
    exact mul_self_pos.mpr hux
  · rw [sumForm_apply, sumForm_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun w => Finset.sum_congr rfl fun x _ => ?_
    simp [mul_smul]
  · simp [sumForm_apply, toQ]

end Form

/-! ### Conjugate cocharacters of `T` -/

section Group

open scoped MonObj

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [_root_.IsReduced A]

/-- **Cocharacters of `T` conjugate under `G(k)` are conjugate under `N_G(T)(k)`**, for `G` not assumed
connected or reductive: if `γ'(t) = g γ(t) g⁻¹` for all `t`, then `[γ'] = w • [γ]` in `Y(T)` for some `w ∈ W`. -/
theorem exists_weylGroup_smul_cocharLatticeOf {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsMaxTorusIdeal k A I) (γ γ' : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hγ : CocharFactorsThrough I γ) (hγ' : CocharFactorsThrough I γ') (g : WithConv (A →ₐ[k] k))
    (h : ∀ t : kˣ, cocharEval (k := k) γ' t = g * cocharEval (k := k) γ t * g⁻¹) :
    ∃ w : WeylGroup k I, cocharLatticeOf I γ' hγ' = w • cocharLatticeOf I γ hγ := by
  -- `T' = g T g⁻¹` and `H = L_G(γ')°`
  obtain ⟨_, _, _, hT'k, _, _⟩ := conj_hopfIdeal_properties g I
  have hT' := hT.conj g
  set T' : Ideal A := Ideal.comap (conjAlgEquiv g).toRingHom I
  set L := dynamicLeviIdeal k A γ' with hL
  have _ : Algebra.FiniteType k (A ⧸ L) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k L) Ideal.Quotient.mk_surjective
  set H : Ideal A := Ideal.comap (Ideal.Quotient.mk L) (identityComponentIdeal k (A ⧸ L)) with hH
  have _ : H.IsHopfIdeal k := isHopfIdeal_comap_mk (k := k) _ _
  have _ : H.IsPrime := Ideal.comap_isPrime _ _
  have _ : IsDomain (A ⧸ H) := Ideal.Quotient.isDomain H
  have _ : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  have _ : T'.IsPrime := (Ideal.Quotient.isDomain_iff_prime T').mp inferInstance
  have hLH : L ≤ H := fun a ha => by
    rw [hH, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact zero_mem _
  have hLI : L ≤ I := dynamicLeviIdeal_le_of_cocharFactorsThrough hT.toIsTorusIdeal hγ'
  have hLT' : L ≤ T' := by
    refine le_of_forall_killsIdeal (k := k) _ T' fun x hx => ?_
    rw [hL, killsIdeal_dynamicLeviIdeal_iff_commute]
    intro t
    have e := mul_comm_of_killsIdeal_isTorus I hT.isTorus
      ((cocharFactorsThrough_iff_forall_cocharEval I γ).mp hγ t) ((hT'k x).mp hx)
    rw [h t]
    calc g * cocharEval (k := k) γ t * g⁻¹ * x
        = g * (cocharEval (k := k) γ t * (g⁻¹ * x * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * x * g) * cocharEval (k := k) γ t) * g⁻¹ := by rw [e]
      _ = x * (g * cocharEval (k := k) γ t * g⁻¹) := by group
  obtain ⟨q, hq, hq1, hq2⟩ := BMR.exists_conj_of_isMaxTorusIdeal H hT hT'
    (comap_identityComponentIdeal_le L I hLI (killsIdeal_one I))
    (comap_identityComponentIdeal_le L T' hLT' (killsIdeal_one T'))
  have hqc := (killsIdeal_dynamicLeviIdeal_iff_commute γ' q).mp fun a ha => hq a (hLH ha)
  have hn : q * g ∈ normalizerPoints k I := by
    rw [mem_normalizerPoints_iff]
    refine fun x hx => ⟨?_, ?_⟩
    · have h1 := hq1 (g * x * g⁻¹) ((hT'k _).mpr (by
        rwa [show g⁻¹ * (g * x * g⁻¹) * g = x by group]))
      rwa [show q * g * x * (q * g)⁻¹ = q * (g * x * g⁻¹) * q⁻¹ by group]
    · have h1 := (hT'k _).mp (hq2 x hx)
      rwa [show (q * g)⁻¹ * x * (q * g) = g⁻¹ * (q⁻¹ * x * q) * g by group]
  -- `n = q g` satisfies `n γ n⁻¹ = γ'`; compare with the cocharacter of class `[n] • [γ]`
  refine ⟨QuotientGroup.mk ⟨q * g, hn⟩, ?_⟩
  obtain ⟨c, hc, hceq⟩ := exists_cocharLatticeOf_eq I hT.isTorus
    ((QuotientGroup.mk ⟨q * g, hn⟩ : WeylGroup k I) • cocharLatticeOf I γ hγ)
  obtain ⟨_, he⟩ := BMR.cocharFactorsThrough_and_cocharLatticeOf_of_cocharEval I c c γ' hc hc 0 fun t => by
    rw [pow_zero, one_mul,
      cocharEval_eq_conj_of_cocharLatticeOf_eq_smul I hT.isTorus ⟨q * g, hn⟩ γ c hγ hc hceq]
    calc cocharEval (k := k) γ' t = cocharEval (k := k) γ' t * q * q⁻¹ := by group
      _ = q * cocharEval (k := k) γ' t * q⁻¹ := by rw [hqc t]
      _ = q * g * cocharEval (k := k) γ t * (q * g)⁻¹ := by rw [h t]; group
  rw [he, zero_smul, zero_add, hceq]

omit [_root_.IsReduced A] in
/-- Every cocharacter of `G` is `G(k)`-conjugate to one of the maximal torus `T`, for `G` not assumed
connected. -/
theorem exists_cocharFactorsThrough_cocharConj_disc {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ g : WithConv (A →ₐ[k] k), CocharFactorsThrough I (cocharConj g γ) := by
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have _ : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp hT.isDomain
  have hle : identityComponentIdeal k A ≤ I := identityComponentIdeal_le_of_isPrime I
  obtain ⟨g, hg⟩ := exists_cocharFactorsThrough_cocharConj_of_le (identityComponentIdeal k A) γ
    (cocharFactorsThrough_identityComponentIdeal' γ) (hT.map_mk _ hle)
  rw [comap_map_mk_of_le hle] at hg
  exact ⟨_, hg⟩

/-! ### The length -/

/-- **An `N_G(T)`-invariant integral form on `Y(T)` and the length it defines on `Y(G)`**, for `G` reductive
and possibly disconnected. (Reductivity is not used in the proof.) -/
theorem exists_length (_hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I_T : Ideal A} [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)] (hT : IsMaxTorusIdeal k A I_T) :
    ∃ (b : LinearMap.BilinForm ℤ (CocharLattice k I_T))
      (B : LinearMap.BilinForm ℚ (CharLattice k I_T →+ ℚ))
      (N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ),
      IsInvForm (WeylGroup k I_T) B ∧ (∀ y z, B (toQ y) (toQ z) = (b y z : ℚ)) ∧
      IsConjInvariantLength k A N ∧
      ∀ (gam : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hg : CocharFactorsThrough I_T gam),
        N gam ^ 2 = ((b (cocharLatticeOf I_T gam hg) (cocharLatticeOf I_T gam hg) : ℤ) : ℝ) := by
  have _ : Finite (WeylGroup k I_T) := finite_weylGroup I_T hT.isTorus
  have _ : Module.Finite ℤ (CharLattice k I_T) := moduleFinite_charLattice I_T hT.isTorus
  obtain ⟨b, B, hB, hBb⟩ := exists_invForm (X := CharLattice k I_T) (WeylGroup k I_T)
  have hpos : ∀ y : CocharLattice k I_T, y ≠ 0 → 0 < b y y := fun y hy => by
    have h0 : toQ y ≠ 0 := fun h => hy (AddMonoidHom.ext fun x => by
      have := DFunLike.congr_fun h x
      simpa [toQ] using this)
    have := hB.pos _ h0
    rw [hBb] at this
    exact_mod_cast this
  have hnn : ∀ y : CocharLattice k I_T, 0 ≤ b y y := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · exact (hpos y hy).le
  have hinv : ∀ (w : WeylGroup k I_T) (y : CocharLattice k I_T), b (w • y) (w • y) = b y y := fun w y => by
    have h1 : toQ (w • y) = (toQ y).comp (DistribSMul.toAddMonoidHom (CharLattice k I_T) w⁻¹) :=
      AddMonoidHom.ext fun x => by simp [toQ, weylGroup_smul_cocharLattice_apply]
    have h2 := hB.inv w⁻¹ (toQ y) (toQ y)
    rw [← h1, hBb, hBb] at h2
    exact_mod_cast h2
  choose g₀ hg₀ using exists_cocharFactorsThrough_cocharConj_disc hT
  let N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ := fun γ =>
    √((b (cocharLatticeOf I_T _ (hg₀ γ)) (cocharLatticeOf I_T _ (hg₀ γ)) : ℤ) : ℝ)
  -- `N γ` may be computed from any conjugate of `γ` in `T`
  have hN : ∀ (γ δ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hδ : CocharFactorsThrough I_T δ)
      (g : WithConv (A →ₐ[k] k)),
      (∀ t : kˣ, cocharEval (k := k) δ t = g * cocharEval (k := k) γ t * g⁻¹) →
      N γ = √((b (cocharLatticeOf I_T δ hδ) (cocharLatticeOf I_T δ hδ) : ℤ) : ℝ) := fun γ δ hδ g h => by
    obtain ⟨w, hw⟩ := exists_weylGroup_smul_cocharLatticeOf hT _ δ (hg₀ γ) hδ (g * (g₀ γ)⁻¹) fun t => by
      rw [h t, cocharEval_cocharConj]; group
    rw [hw, hinv]
  refine ⟨b, B, N, hB, hBb, ⟨?_, fun γ hγ => ?_, fun p γ => ?_⟩, fun γ hγ => ?_⟩
  · rw [hN _ _ (cocharFactorsThrough_trivialCocharacter I_T) 1 fun t => by group,
      cocharLatticeOf_trivialCocharacter]
    simp
  · refine Real.sqrt_pos.mpr (Int.cast_pos.mpr (hpos _ fun h0 => hγ ?_))
    refine eq_trivialCocharacter_of_cocharConj_eq (g₀ γ) (cocharLatticeOf_injective I_T hT.isTorus (hg₀ γ)
      (cocharFactorsThrough_trivialCocharacter I_T) ?_)
    rw [h0, cocharLatticeOf_trivialCocharacter]
  · obtain ⟨q, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective p
    change N (cocharConj q γ) = N γ
    rw [hN γ _ (hg₀ γ) (g₀ γ) fun t => cocharEval_cocharConj _ γ t]
    exact hN _ _ (hg₀ γ) (g₀ γ * q⁻¹) fun t => by
      rw [cocharEval_cocharConj, cocharEval_cocharConj]; group
  · rw [hN γ γ hγ 1 fun t => by group, Real.sq_sqrt (by exact_mod_cast hnn _)]

end Group

end GroupScheme
end AlgebraicGeometry
