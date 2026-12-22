import AlgGroups.Structure.Isogeny.Root
import AlgGroups.Structure.Lie.SubtorusWeights

/-!
# Cocharacters, parabolic subgroups and Levi subgroups along a central isogeny

* `IsCocharPow c₁ c n`: `c₁(t) = c(t ^ n)`. For `n ≥ 1`, `P(c₁) = P(c)` and `L(c₁) = L(c)`
  (`IsCocharPow.mem_parSubgroup_iff`, `IsCocharPow.leviSubgroup_eq`), and the weight spaces correspond
  (`IsCocharPow.dynWeightSpace_eq`).
* `mem_parSubgroup_conj_iff`, `mem_leviSubgroup_conj_iff`, `map_cocharConj`: conjugate cocharacters.
* `IsCentralIsogenyData.mem_parSubgroup_iff`, `IsCentralIsogenyData.mem_leviSubgroup_iff`: for a central isogeny
  `π : K̃ → K` and any cocharacter `c` of `K̃`, `P(c) = π⁻¹ P(π ∘ c)` and `L(c) = π⁻¹ L(π ∘ c)` on `k`-points.
* `exists_lift_cochar`: some positive multiple of any cocharacter of `K` lifts to `K̃`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

/-! ### Powers of a cocharacter -/

section Pow

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- `c₁(t) = c(t ^ n)`. -/
def IsCocharPow (c₁ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℕ) : Prop :=
  ∀ lam : kˣ, cocharEval (k := k) c₁ lam = cocharEval (k := k) c (lam ^ n)

lemma exists_unit_pow_eq {n : ℕ} (hn : 0 < n) (t : kˣ) : ∃ s : kˣ, s ^ n = t := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t : k) hn
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact t.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

omit [IsAlgClosed k] in
/-- Substituting `t ^ n` for `t` in a Laurent polynomial. -/
lemma laurentEvalT_mapDomain (n : ℕ) (p : GmHopf k) (lam : kˣ) :
    laurentEvalT (k := k) k lam
        (AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.mulLeft (n : ℤ)) p) =
      laurentEvalT (k := k) k (lam ^ n) p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | single i r =>
    rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
      laurentEvalT_single, laurentEvalT_single]
    congr 1
    rw [Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]; rfl

/-- `P(c₁) = P(c)` for `c₁(t) = c(t ^ n)`, `n ≥ 1`. -/
lemma IsCocharPow.mem_parSubgroup_iff {c₁ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {n : ℕ}
    (h : IsCocharPow c₁ c n) (hn : 0 < n) (x : WithConv (A →ₐ[k] k)) :
    x ∈ parSubgroup k k c₁ ↔ x ∈ parSubgroup k k c := by
  let φ : ℤ →+ ℤ := AddMonoidHom.mulLeft (n : ℤ)
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hφ : Function.Injective φ := fun a b hab => mul_left_cancel₀ hn'.ne' hab
  have key : ∀ a : A, (orbitHom k k c₁ x).ofConv a =
      AddMonoidAlgebra.mapDomainAlgHom k k φ ((orbitHom k k c x).ofConv a) := by
    intro a
    refine sub_eq_zero.mp (eq_zero_of_forall_laurentEvalT_eq_zero _ fun lam => ?_)
    rw [map_sub, laurentEvalT_mapDomain, sub_eq_zero]
    have h1 := convPost_laurentEvalT_orbitHom c₁ lam x
    rw [h lam, ← convPost_laurentEvalT_orbitHom c (lam ^ n) x] at h1
    have h2 := AlgHom.congr_fun (congrArg WithConv.ofConv h1) a
    rwa [convPost_ofConv_apply, convPost_ofConv_apply] at h2
  have hco : ∀ (a : A) (i : ℤ), x.ofConv (dynCoeff k c₁ (n * i) a) =
      x.ofConv (dynCoeff k c i a) := by
    intro a i
    rw [← orbitHom_coeff, ← orbitHom_coeff, key]
    exact Finsupp.mapDomain_apply_of_injective hφ _ i
  have hco0 : ∀ (a : A) (j : ℤ), j ∉ Set.range φ → x.ofConv (dynCoeff k c₁ j a) = 0 := by
    intro a j hj
    rw [← orbitHom_coeff, key]
    exact Finsupp.mapDomain_of_notMem_range _ j hj
  rw [GroupScheme.mem_parSubgroup_iff, GroupScheme.mem_parSubgroup_iff]
  constructor
  · intro hx a i hi
    rw [← hco]
    exact hx a _ (mul_neg_of_pos_of_neg hn' hi)
  · intro hx a j hj
    by_cases hr : j ∈ Set.range φ
    · obtain ⟨i, rfl⟩ := hr
      change x.ofConv (dynCoeff k c₁ (n * i) a) = 0
      rw [hco]
      exact hx a i (neg_of_mul_neg_right hj hn'.le)
    · exact hco0 a j hr

/-- `L(c₁) = L(c)` for `c₁(t) = c(t ^ n)`, `n ≥ 1`. -/
lemma IsCocharPow.leviSubgroup_eq {c₁ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {n : ℕ}
    (h : IsCocharPow c₁ c n) (hn : 0 < n) : leviSubgroup k k c₁ = leviSubgroup k k c := by
  ext x
  rw [← killsIdeal_levi_iff, ← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_iff_commute,
    killsIdeal_dynamicLeviIdeal_iff_commute]
  constructor
  · intro hx t
    obtain ⟨s, rfl⟩ := exists_unit_pow_eq hn t
    rw [← h]; exact hx s
  · intro hx t
    rw [h]; exact hx _

/-- The `c₁`-weight-`n m` space is the `c`-weight-`m` space for `c₁(t) = c(t ^ n)`, `n ≥ 1`. -/
lemma IsCocharPow.dynWeightSpace_eq [Algebra.FiniteType k A] [IsDomain A]
    {c₁ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {n : ℕ}
    (h : IsCocharPow c₁ c n) (hn : 0 < n) (m : ℤ) :
    dynWeightSpace c₁ (n * m) = dynWeightSpace c m := by
  have e : ∀ s : kˣ, (s : k) ^ ((n : ℤ) * m) = ((s ^ n : kˣ) : k) ^ m := fun s => by
    rw [zpow_mul, Units.val_pow_eq_pow_val, zpow_natCast]
  ext D
  constructor
  · intro hD
    refine mem_dynWeightSpace_of_Ad c fun t => ?_
    obtain ⟨s, rfl⟩ := exists_unit_pow_eq hn t
    rw [← h, ← e]
    exact Ad_cocharEval_of_mem_dynWeightSpace c₁ hD s
  · intro hD
    refine mem_dynWeightSpace_of_Ad c₁ fun s => ?_
    rw [h, e]
    exact Ad_cocharEval_of_mem_dynWeightSpace c hD _

/-- If `[c₁] = n [c]` in `Y(T)` then `c₁(t) = c(t ^ n)`. -/
lemma isCocharPow_of_cocharLatticeOf (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {c₁ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (h₁ : CocharFactorsThrough I c₁)
    (hc : CocharFactorsThrough I c) (n : ℕ)
    (h : ∀ x, cocharLatticeOf I c₁ h₁ x = n * cocharLatticeOf I c hc x) :
    IsCocharPow c₁ c n := by
  intro lam
  have h1 : cocharEval (k := k) c (lam ^ (n : ℤ)) =
      cocharEval (k := k) c₁ lam * cocharEval (k := k) c (lam ^ (0 : ℤ)) :=
    cocharEval_zpow_eq_mul I hT hc h₁ hc n 0 (fun x => by rw [h, zero_mul, add_zero]) lam
  have h2 : cocharEval (k := k) c (1 : kˣ) = 1 := by
    have := cocharEval_mul (k := k) c 1 1
    rw [mul_one] at this
    exact (mul_eq_left.mp this.symm)
  rw [zpow_zero, h2, mul_one, zpow_natCast] at h1
  exact h1.symm

end Pow

/-! ### Conjugation -/

section Conj

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
lemma killsIdeal_comap_conj_iff (g x : WithConv (A →ₐ[k] k)) (I : Ideal A) :
    KillsIdeal k A (I.comap (conjAlgEquiv g).toRingHom) x ↔ KillsIdeal k A I (g⁻¹ * x * g) := by
  constructor
  · intro h b hb
    have h' := h (conjAlgEquiv g⁻¹ b) (by
      change conjAlgEquiv g (conjAlgEquiv g⁻¹ b) ∈ I
      rwa [conjAlgEquiv_conjAlgEquiv_inv])
    rwa [ofConv_conjAlgEquiv_apply, inv_inv] at h'
  · intro h a ha
    have h' : (g⁻¹ * x * g).ofConv (conjAlgEquiv g a) = 0 := h _ ha
    rw [ofConv_conjAlgEquiv_apply] at h'
    have he : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rwa [he] at h'

omit [IsAlgClosed k] in
lemma mem_parSubgroup_conj_iff (g x : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    x ∈ parSubgroup k k (cocharConj g c) ↔ g⁻¹ * x * g ∈ parSubgroup k k c := by
  rw [← killsIdeal_parabolic_iff, dynamicParabolicIdeal_cocharConj',
    killsIdeal_comap_conj_iff, killsIdeal_parabolic_iff]

omit [IsAlgClosed k] in
lemma mem_leviSubgroup_conj_iff (g x : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    x ∈ leviSubgroup k k (cocharConj g c) ↔ g⁻¹ * x * g ∈ leviSubgroup k k c := by
  rw [← killsIdeal_levi_iff, dynamicLeviIdeal_cocharConj', killsIdeal_comap_conj_iff,
    killsIdeal_levi_iff]

/-- A cocharacter is determined by its values. -/
lemma cochar_ext_eval {c d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (h : ∀ lam : kˣ, cocharEval (k := k) c lam = cocharEval (k := k) d lam) : c = d := by
  apply Cocharacter.ext k
  rw [← mapMulEquiv_cocharAlg k c, ← mapMulEquiv_cocharAlg k d]
  congr 2
  refine AlgHom.ext fun a => sub_eq_zero.mp (eq_zero_of_forall_laurentEvalT_eq_zero _ fun lam => ?_)
  rw [map_sub, sub_eq_zero]
  exact AlgHom.congr_fun (congrArg WithConv.ofConv (h lam)) a

/-- `π ∘ (g c g⁻¹) = π(g) (π ∘ c) π(g)⁻¹`. -/
lemma map_cocharConj {B : Type u} [CommRing B] [HopfAlgebra k B] (f : A →ₐc[k] B)
    (g : WithConv (B →ₐ[k] k)) (c : Cocharacter k ((Spec ↧B).asOver (Spec ↧k))) :
    Cocharacter.map k (ofBialgHom f) (cocharConj g c) =
      cocharConj (kPointsPullHom f g) (Cocharacter.map k (ofBialgHom f) c) :=
  cochar_ext_eval fun lam => by
    rw [← kPointsPullHom_cocharEval_map, cocharEval_cocharConj, cocharEval_cocharConj, map_mul,
      map_mul, map_inv, kPointsPullHom_cocharEval_map]

end Conj

/-! ### Parabolic and Levi subgroups along an isogeny -/

section RootIsogeny

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']
variable {f : A →ₐc[k] A'} {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
  {hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))}
  {hT' : IsTorus k ((Spec ↧(A' ⧸ I')).asOver (Spec ↧k))} {hle : I ≤ I'.comap f}

/-- If `T̃ ≤ H̃`, `T ≤ H`, `π(H̃) ≤ H` and `dπ⁻¹(Lie H) ∩ ⨁_{α ≠ 0} ≤ Lie H̃` then `π(H̃) = H`
(all groups connected). -/
lemma IsRootIsogeny.comap_eq_of_lie (h : IsRootIsogeny f I I' hT hT' hle)
    (hC : centralizerIdeal k A I = I) (hC' : centralizerIdeal k A' I' = I')
    (Q : Ideal A) [Q.IsHopfIdeal k] [IsDomain (A ⧸ Q)] (hQ : Q ≤ I)
    (J' : Ideal A') [J'.IsHopfIdeal k] [IsDomain (A' ⧸ J')] (hJ' : J' ≤ I')
    (hsub : Q ≤ J'.comap f)
    (hLie : ∀ D ∈ lieNonzero I' hT' ⊥, PointDerivation.map f D ∈ pointDerivationKill (k := k) Q →
      D ∈ pointDerivationKill (k := k) J') : J'.comap f = Q := by
  let g : A →ₐc[k] (A' ⧸ J') := (Bialgebra.Quotient.mkBialgHom (R := k) J').comp f
  obtain ⟨J, hJ⟩ : ∃ J : Ideal A, J'.comap f = J := ⟨_, rfl⟩
  have hker : RingHom.ker g.toAlgHom.toRingHom = J := by
    rw [← hJ]; ext a; exact Ideal.Quotient.eq_zero_iff_mem
  have : J.IsHopfIdeal k := hker ▸ isHopfIdeal_ker_bialgHom g
  have hinjr := restrictHom_injective J' J hJ
  have : IsDomain (A ⧸ J) := hinjr.isDomain (restrictHom f J' J hJ).toAlgHom.toRingHom
  have d1 : algDim (A' ⧸ J') = algDim (A ⧸ J) :=
    algDim_eq_of_injective (restrictHom f J' J hJ) hinjr
      (algDim_kerIdeal_quot_eq_zero f (h.algDim_ker hC hC') J' J _ fun _ => rfl)
  have e1 := finrank_kill_eq hT hC hQ
  have e2 := finrank_kill_eq hT' hC' hJ'
  rw [finrank_kill_eq_algDim, finrank_kill_eq_algDim] at e1 e2
  have hle2 : lieNonzero I hT Q ≤ (lieNonzero I' hT' J').map (PointDerivation.map f) := by
    rintro D ⟨hD, hD0⟩
    have hDb : D ∈ (lieNonzero I' hT' ⊥).map (PointDerivation.map f) := by
      rw [h.map_lieNonzero_bot]
      refine ⟨fun x hx => ?_, hD0⟩
      rw [(Submodule.mem_bot A).1 hx, map_zero]
    obtain ⟨E, hE, rfl⟩ := hDb
    exact ⟨E, ⟨hLie E hE hD, hE.2⟩, rfl⟩
  have : Module.Finite k (PointDerivation k A) := inferInstance
  have e3 := Submodule.finrank_mono hle2
  rw [h.finrank_map_lieNonzero] at e3
  have hJne : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  rw [hJ]
  have hdq := h.algDim_eq
  exact le_antisymm (le_of_le_of_algDim_le (k := k) (hsub.trans hJ.le) hJne (by omega))
    (hsub.trans hJ.le)

omit [IsDomain A] [IsDomain A'] in
/-- A subgroup `H̃` containing `ker π`, with `π(H̃) = H`, is `π⁻¹(H)`. -/
lemma killsIdeal_of_comap_eq {Q : Ideal A} [Q.IsHopfIdeal k]
    {J' : Ideal A'} [J'.IsHopfIdeal k] [IsDomain (A' ⧸ J')] (hJ : J'.comap f = Q)
    (hker : ∀ z, kPointsPullHom (k := k) f z = 1 → KillsIdeal k A' J' z)
    {x : WithConv (A' →ₐ[k] k)} (hx : KillsIdeal k A Q (kPointsPullHom (k := k) f x)) :
    KillsIdeal k A' J' x := by
  obtain ⟨y, hy⟩ := exists_kPointsPullHom_mk_eq Q hx
  obtain ⟨w, rfl⟩ := kPointsPullHom_surjective_of_injective _ (restrictHom_injective J' Q hJ) y
  set p := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J') w
  have hp : KillsIdeal k A' J' p := killsIdeal_kPointsPullHom_mk J' w
  have hpx : kPointsPullHom (k := k) f p = kPointsPullHom (k := k) f x := hy
  have hz := hker (p⁻¹ * x) (by rw [map_mul, map_inv, hpx, inv_mul_cancel])
  have hm := mul_mem ((mem_killSubgroup_iff J' p).2 hp) ((mem_killSubgroup_iff J' _).2 hz)
  rw [mul_inv_cancel_left] at hm
  exact (mem_killSubgroup_iff J' x).1 hm

/-- The kernel of `π` is central, so lies in every `L(c)`. -/
lemma IsRootIsogeny.ker_mem_leviSubgroup (h : IsRootIsogeny f I I' hT hT' hle)
    (hC : centralizerIdeal k A I = I) (hC' : centralizerIdeal k A' I' = I')
    (c : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))) (z : WithConv (A' →ₐ[k] k))
    (hz : kPointsPullHom (k := k) f z = 1) : z ∈ leviSubgroup k k c := by
  rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_iff_commute]
  exact fun lam => (mul_comm_of_finite_normal _
    (finite_ker_of_algDim_eq_zero f (h.algDim_ker hC hC')) (MonoidHom.mem_ker.2 hz) _).symm

omit [Algebra.FiniteType k A] [IsDomain A] [IsDomain A'] [IsDomain (A ⧸ I)]
  [IsDomain (A' ⧸ I')] in
/-- `dπ` is injective on each weight component of a vector with zero `T̃`-weight-`0` part. -/
lemma IsRootIsogeny.pdWeightProj_eq_zero (h : IsRootIsogeny f I I' hT hT' hle)
    {c : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))} (hc : CocharFactorsThrough I' c)
    {D : PointDerivation k A'} (hD : D ∈ lieNonzero I' hT' ⊥) {n : ℤ}
    (h0 : pdWeightProj (Cocharacter.map k (ofBialgHom f) c) n (PointDerivation.map f D) = 0) :
    pdWeightProj c n D = 0 := by
  refine h.eq_zero_of_map_eq_zero ?_ (by rw [pdWeightProj_map, h0])
  rw [torusWeightProj_pdWeightProj I' hT' c hc, LinearMap.mem_ker.1 hD.2, ite_self]

lemma IsRootIsogeny.mem_parSubgroup_of_torus (h : IsRootIsogeny f I I' hT hT' hle)
    (hC : centralizerIdeal k A I = I) (hC' : centralizerIdeal k A' I' = I')
    {c : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))} (hc : CocharFactorsThrough I' c)
    (hPI : dynamicParabolicIdeal k A (Cocharacter.map k (ofBialgHom f) c) ≤ I)
    (hPI' : dynamicParabolicIdeal k A' c ≤ I') {x : WithConv (A' →ₐ[k] k)}
    (hx : kPointsPullHom f x ∈ parSubgroup k k (Cocharacter.map k (ofBialgHom f) c)) :
    x ∈ parSubgroup k k c := by
  have := isDomain_dynamicParabolic (k := k) c
  have := isDomain_dynamicParabolic (k := k) (Cocharacter.map k (ofBialgHom f) c)
  rw [← killsIdeal_parabolic_iff] at hx ⊢
  refine killsIdeal_of_comap_eq (h.comap_eq_of_lie hC hC' _ hPI _ hPI' ?_ ?_) (fun z hz => ?_) hx
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨a, n, hn, rfl⟩
    change f _ ∈ dynamicParabolicIdeal k A' c
    rw [dynCoeff_map]
    exact Ideal.subset_span ⟨f a, n, hn, rfl⟩
  · intro D hD hfD
    rw [mem_pointDerivationKill_dynamicParabolic_iff] at hfD ⊢
    exact fun n hn => h.pdWeightProj_eq_zero hc hD (hfD n hn)
  · exact (killsIdeal_parabolic_iff k z).2
      (leviSubgroup_le_parSubgroup c k (h.ker_mem_leviSubgroup hC hC' c z hz))

lemma IsRootIsogeny.mem_leviSubgroup_of_torus (h : IsRootIsogeny f I I' hT hT' hle)
    (hC : centralizerIdeal k A I = I) (hC' : centralizerIdeal k A' I' = I')
    {c : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))} (hc : CocharFactorsThrough I' c)
    (hPI : dynamicLeviIdeal k A (Cocharacter.map k (ofBialgHom f) c) ≤ I)
    (hPI' : dynamicLeviIdeal k A' c ≤ I') {x : WithConv (A' →ₐ[k] k)}
    (hx : kPointsPullHom f x ∈ leviSubgroup k k (Cocharacter.map k (ofBialgHom f) c)) :
    x ∈ leviSubgroup k k c := by
  have := isDomain_dynamicLevi (k := k) c
  have := isDomain_dynamicLevi (k := k) (Cocharacter.map k (ofBialgHom f) c)
  rw [← killsIdeal_levi_iff] at hx ⊢
  refine killsIdeal_of_comap_eq (h.comap_eq_of_lie hC hC' _ hPI _ hPI' ?_ ?_) (fun z hz => ?_) hx
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨a, n, hn, rfl⟩
    change f _ ∈ dynamicLeviIdeal k A' c
    rw [dynCoeff_map]
    exact Ideal.subset_span ⟨f a, n, hn, rfl⟩
  · intro D hD hfD
    rw [mem_pointDerivationKill_dynamicLevi_iff] at hfD ⊢
    exact fun n hn => h.pdWeightProj_eq_zero hc hD (hfD n hn)
  · exact (killsIdeal_levi_iff k z).2 (h.ker_mem_leviSubgroup hC hC' c z hz)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k A']
  [IsDomain A'] in
lemma kPointsPullHom_mem_parSubgroup {c : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))}
    {x : WithConv (A' →ₐ[k] k)} (hx : x ∈ parSubgroup k k c) :
    kPointsPullHom f x ∈ parSubgroup k k (Cocharacter.map k (ofBialgHom f) c) := by
  rw [GroupScheme.mem_parSubgroup_iff] at hx ⊢
  intro a n hn
  change x.ofConv (f _) = 0
  rw [dynCoeff_map]; exact hx _ n hn

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k A']
  [IsDomain A'] in
lemma kPointsPullHom_mem_leviSubgroup {c : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))}
    {x : WithConv (A' →ₐ[k] k)} (hx : x ∈ leviSubgroup k k c) :
    kPointsPullHom f x ∈ leviSubgroup k k (Cocharacter.map k (ofBialgHom f) c) := by
  rw [GroupScheme.mem_leviSubgroup_iff] at hx ⊢
  intro a n hn
  change x.ofConv (f _) = 0
  rw [dynCoeff_map]; exact hx _ n hn

end RootIsogeny

section Isogeny

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']
variable {f : A →ₐc[k] A'} {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
  {hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))}
  {hred' : IsReductive k ((Spec ↧A').asOver (Spec ↧k))}
  {hT : IsMaxTorusIdeal k A I} {hT' : IsMaxTorusIdeal k A' I'} {hle : I ≤ I'.comap f}

/-- **`P(c) = π⁻¹ P(π ∘ c)`** for a central isogeny `π` and any cocharacter `c` of `K̃`. -/
theorem _root_.AlgebraicGeometry.GroupScheme.IsCentralIsogenyData.mem_parSubgroup_iff
    (h : IsCentralIsogenyData f I I' hred hred' hT hT' hle)
    (c : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))) (x : WithConv (A' →ₐ[k] k)) :
    kPointsPullHom f x ∈ parSubgroup k k (Cocharacter.map k (ofBialgHom f) c) ↔
      x ∈ parSubgroup k k c := by
  refine ⟨fun hx => ?_, kPointsPullHom_mem_parSubgroup⟩
  obtain ⟨g, hg⟩ := exists_cocharFactorsThrough_cocharConj c hT'
  have hg1 := cocharFactorsThrough_map hle hg
  have hx' : kPointsPullHom f (g * x * g⁻¹) ∈
      parSubgroup k k (Cocharacter.map k (ofBialgHom f) (cocharConj g c)) := by
    rw [map_cocharConj, mem_parSubgroup_conj_iff]
    simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hx
  have h1 := h.isRootIsogeny.mem_parSubgroup_of_torus
    (centralizerIdeal_maximalTorus_eq_self hred I hT.isTorus hT.forall_eq)
    (centralizerIdeal_maximalTorus_eq_self hred' I' hT'.isTorus hT'.forall_eq) hg
    ((dynamicParabolicIdeal_le_dynamicLeviIdeal _ _ _).trans
      ((dynamicLeviIdeal_le_iff_cocharFactorsThrough _ hT).2 hg1))
    ((dynamicParabolicIdeal_le_dynamicLeviIdeal _ _ _).trans
      ((dynamicLeviIdeal_le_iff_cocharFactorsThrough _ hT').2 hg)) hx'
  rw [mem_parSubgroup_conj_iff] at h1
  have e : g⁻¹ * (g * x * g⁻¹) * g = x := by group
  rwa [e] at h1

/-- **`L(c) = π⁻¹ L(π ∘ c)`** for a central isogeny `π` and any cocharacter `c` of `K̃`. -/
theorem _root_.AlgebraicGeometry.GroupScheme.IsCentralIsogenyData.mem_leviSubgroup_iff
    (h : IsCentralIsogenyData f I I' hred hred' hT hT' hle)
    (c : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))) (x : WithConv (A' →ₐ[k] k)) :
    kPointsPullHom f x ∈ leviSubgroup k k (Cocharacter.map k (ofBialgHom f) c) ↔
      x ∈ leviSubgroup k k c := by
  refine ⟨fun hx => ?_, kPointsPullHom_mem_leviSubgroup⟩
  obtain ⟨g, hg⟩ := exists_cocharFactorsThrough_cocharConj c hT'
  have hg1 := cocharFactorsThrough_map hle hg
  have hx' : kPointsPullHom f (g * x * g⁻¹) ∈
      leviSubgroup k k (Cocharacter.map k (ofBialgHom f) (cocharConj g c)) := by
    rw [map_cocharConj, mem_leviSubgroup_conj_iff]
    simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hx
  have h1 := h.isRootIsogeny.mem_leviSubgroup_of_torus
    (centralizerIdeal_maximalTorus_eq_self hred I hT.isTorus hT.forall_eq)
    (centralizerIdeal_maximalTorus_eq_self hred' I' hT'.isTorus hT'.forall_eq) hg
    ((dynamicLeviIdeal_le_iff_cocharFactorsThrough _ hT).2 hg1)
    ((dynamicLeviIdeal_le_iff_cocharFactorsThrough _ hT').2 hg) hx'
  rw [mem_leviSubgroup_conj_iff] at h1
  have e : g⁻¹ * (g * x * g⁻¹) * g = x := by group
  rwa [e] at h1

/-- Some positive multiple of each `y ∈ Y(T)` lifts to `Y(T̃)`. -/
lemma exists_nsmul_eq_comp_res (h : IsCentralIsogenyData f I I' hred hred' hT hT' hle)
    (y : CocharLattice k I) : ∃ (n : ℕ) (y' : CocharLattice k I'), 0 < n ∧
      ∀ x, y' (charLatticeRes f I I' hle x) = n * y x := by
  have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  have : Module.Free ℤ (CharLattice k I') := free_charLattice I' hT'.isTorus
  have : Module.Finite ℤ (CharLattice k I') := moduleFinite_charLattice I' hT'.isTorus
  have : Module.Finite ℤ (CocharLattice k I) := moduleFinite_cocharLattice I hT.isTorus
  let L : CocharLattice k I' →ₗ[ℤ] CocharLattice k I :=
    { toFun := fun y => y.comp (charLatticeRes f I I' hle)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L :=
    (injective_iff_map_eq_zero L).2 fun y hy => cochar_comp_res_injective h hy
  have h1 := LinearMap.finrank_range_of_inj hL
  have h2 : Module.finrank ℤ (CocharLattice k I') = Module.finrank ℤ (CocharLattice k I) := by
    rw [finrank_cocharLattice_eq_algDim I' hT'.isTorus,
      finrank_cocharLattice_eq_algDim I hT.isTorus]
    exact h.isRootIsogeny.algDim_eq
  have h3 := (LinearMap.range L).finrank_quotient_add_finrank
  have h4 := (⊤ : Submodule ℤ (CocharLattice k I)).finrank_quotient_add_finrank
  rw [finrank_top] at h4
  obtain ⟨m, hm, y', hy'⟩ := exists_smul_mem_of_finrank_quotient_eq (LinearMap.range L) ⊤ le_top
    (by omega) y Submodule.mem_top
  have hy2 : ∀ x, y' (charLatticeRes f I I' hle x) = m * y x := fun x => by
    have h5 : L y' x = (m • y) x := DFunLike.congr_fun hy' x
    exact h5.trans (by rw [AddMonoidHom.smul_apply, smul_eq_mul])
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · refine ⟨m.natAbs, -y', Int.natAbs_pos.2 hm, fun x => ?_⟩
    rw [AddMonoidHom.neg_apply, hy2, Int.ofNat_natAbs_of_nonpos hneg.le, neg_mul]
  · refine ⟨m.natAbs, y', Int.natAbs_pos.2 hm, fun x => ?_⟩
    rw [hy2, Int.natAbs_of_nonneg hpos.le]

/-- Some positive multiple of a cocharacter of `T` lifts to a cocharacter of `T̃`. -/
theorem exists_lift_of_factorsThrough (h : IsCentralIsogenyData f I I' hred hred' hT hT' hle)
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hc : CocharFactorsThrough I c) :
    ∃ (n : ℕ) (c' : Cocharacter k ((Spec ↧A').asOver (Spec ↧k)))
      (hc' : CocharFactorsThrough I' c'), 0 < n ∧
      IsCocharPow (Cocharacter.map k (ofBialgHom f) c') c n ∧
      ∀ x, cocharLatticeOf I' c' hc' (charLatticeRes f I I' hle x) = n * cocharLatticeOf I c hc x := by
  obtain ⟨n, y', hn, hy'⟩ := exists_nsmul_eq_comp_res h (cocharLatticeOf I c hc)
  obtain ⟨c', hc', rfl⟩ := exists_cocharLatticeOf_eq I' hT'.isTorus y'
  refine ⟨n, c', hc', hn, ?_, hy'⟩
  exact isCocharPow_of_cocharLatticeOf I hT.isTorus (cocharFactorsThrough_map hle hc') hc n
    fun x => by rw [cocharLatticeOf_map_apply (hle := hle) hc']; exact hy' x

/-- Some positive multiple of any cocharacter of `K` lifts to `K̃`. -/
theorem exists_lift_cochar (h : IsCentralIsogenyData f I I' hred hred' hT hT' hle)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ (n : ℕ) (c' : Cocharacter k ((Spec ↧A').asOver (Spec ↧k))), 0 < n ∧
      IsCocharPow (Cocharacter.map k (ofBialgHom f) c') c n := by
  obtain ⟨g, hg⟩ := exists_cocharFactorsThrough_cocharConj c hT
  obtain ⟨n, c', -, hn, hp, -⟩ := exists_lift_of_factorsThrough h hg
  obtain ⟨g', rfl⟩ := kPointsPullHom_surjective_of_injective f h.2.1 g
  refine ⟨n, cocharConj g'⁻¹ c', hn, fun lam => ?_⟩
  rw [map_cocharConj, cocharEval_cocharConj, hp lam, cocharEval_cocharConj, map_inv]
  group

end Isogeny

end GroupScheme
end AlgebraicGeometry
