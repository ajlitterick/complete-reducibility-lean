import AlgGroups.Structure.Dynamic.ParabolicIntersection

/-!
# Lemma 6.2(ii) of Bate–Martin–Röhrle: the direction "R-parabolic in `P_c` implies `P_d(L_c) R_u(P_c)`"

Let `G = Spec A` be a reductive group over an algebraically closed field `k`, not necessarily
connected, and write `P_c`, `L_c`, `U_c` for the dynamic subgroups of a cocharacter `c`.  The
converse direction of Bate–Martin–Röhrle, *A geometric approach to complete reducibility*,
Invent. Math. 161 (2005), Lemma 6.2(ii) is `isRParabolic_of_exists_cocharacter_levi` in
`AlgGroups.Structure.Dynamic.ParabolicIntersection`.

## Main results

* `parabolicsInParabolic_description`: `BMR.ParabolicsInParabolicDescription k A` for reductive `G`: `Q` is R-parabolic with `Q ≤ P_c` iff
  `Q = (P_d ⊓ L_c) ⊔ U_c` for some cocharacter `d` of the subgroup scheme `L_c`.
* `dynamicUnipotent_le_of_dynamicParabolic_le`: if `P_ν ≤ P_c` then `U_c ≤ P_ν` (on `k`-points).
  The paper uses the stronger `R_u(P_c) ≤ R_u(P_ν)`; only `U_c ≤ P_ν` is proved and needed here.
* `exists_killsIdeal_unipotent_commute`: if `P_ν ≤ P_c` there is `u ∈ U_c(k)` such that
  `u⁻¹ ν u` commutes with `c`.
* `killsIdeal_parabolic_of_killsIdeal_unipotent_connected`: the key lemma for a connected
  reductive group, with `c, ν` through a common maximal torus.

## Proof outline

* **Key lemma, connected case.**  `G` connected reductive, `T` a maximal torus, `c, ν` through
  `T` with `P_ν ≤ P_c`.  By the root criterion `dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff`
  this says: `ν(α) ≥ 0` implies `c(α) ≥ 0` for every root `α`.  For `M` large let `e = M c + ν`.
  Lemma 6.2(i) (`exists_dynamicParabolic_nsmul_add_eq_of_commute`) gives `U_c ≤ P_e`, because `P_e = (P_ν ∩ L_c) U_c`; its cocharacter
  `σ_M(t) = c(t)ᴹ ν(t)` has class `M c + ν` in `Y(T)`
  (`cocharFactorsThrough_and_cocharLatticeOf_of_cocharEval`, by evaluating on group-like elements of
  `A ⧸ I`).  For `M` large, `α(e)` has the sign of `α(c)`, and equals `α(ν)` when `α(c) = 0`.
  If `α(e) ≥ 0` then either `α(c) = 0` and `α(ν) ≥ 0`, or `α(c) > 0`; in the latter case `-α` is a
  root (`neg_mem_rootSet`) with `(-α)(c) < 0`, so `(-α)(ν) ≥ 0` is impossible, i.e. `α(ν) > 0`.
  By the root criterion again `P_e ≤ P_ν`.  Hence `U_c ≤ P_e ≤ P_ν`.
* **Reduction to this case** (`killsIdeal_parabolic_of_killsIdeal_unipotent`).  Every cocharacter
  factors through `G°`.  Choose maximal tori of `G°` containing `c(𝔾ₘ)` and `ν(𝔾ₘ)`; their preimages
  `T_c`, `T_ν` are maximal tori of `G` (`IsMaxTorusIdeal.comap_identityComponentIdeal`) and lie in
  `P_c` (`T_ν ≤ P_ν ≤ P_c`).  By conjugacy of maximal tori in the connected group `P_c°`
  (`exists_conj_of_isMaxTorusIdeal`) there is `q ∈ P_c(k)` with `q T_ν q⁻¹ = T_c`.  Then `c` and
  `q ν q⁻¹` factor through `T_c`, and `P_{q ν q⁻¹} = q P_ν q⁻¹ ≤ P_c`.  The connected case, applied
  in `G°` to the restrictions (`cocharRestrict`), gives `U_c ≤ P_{q ν q⁻¹}`; `U_c` is connected
  (`isDomain_dynamicUnipotent`), hence lies in `G°`.  Since `q ∈ P_c` normalises `U_c`,
  `U_c ≤ P_ν`.
* **Commutation** (`exists_killsIdeal_unipotent_commute`).  With the roles of `T_c`, `T_ν`
  exchanged, `q = l v` with `l ∈ L_c`, `v ∈ U_c`, and `q c(s) q⁻¹ = u c(s) u⁻¹` for
  `u = l v l⁻¹ ∈ U_c`.  This lies in the torus `T_ν`, so commutes with `ν(t)`; hence `u⁻¹ ν(t) u`
  commutes with `c(s)`.
* **`parabolicsInParabolic_description`, `⇒`.**  Let `Q = P_ν ≤ P_c`.  Then `U_c ≤ P_ν`.  With `u` as above, `d₀ = u⁻¹ ν u`
  has `P_{d₀} = u⁻¹ P_ν u = P_ν` (as `u ∈ U_c ≤ P_ν`) and its image commutes with `c`, so lies in
  `L_c`: `d₀` is a cocharacter `d` of the subgroup scheme `L_c`
  (`exists_cocharacter_of_cocharFactorsThrough`).  Finally `P_ν = (P_ν ∩ L_c) U_c`: for
  `x ∈ P_ν ≤ P_c` write `x = l v` (`exists_levi_mul_unipotent`); `v ∈ U_c ≤ P_ν`, so `l ∈ P_ν`.

## Differences from the paper

No root subgroups and no comparison of Lie algebras `Lie R_u(P_c) ⊆ Lie R_u(P_ν)` are used.  The
paper uses the inclusion `R_u(P) ⊆ R_u(P_μ)` for `P_μ ⊆ P`, a consequence of the structure of
parabolic subgroups of connected reductive groups.  Here `U_c ≤ P_ν` is obtained from Lemma 6.2(i)
applied to `M c + ν` together with the root-sign criterion for comparing parabolic subgroups
containing a maximal torus (which in turn rests on weight spaces of `T` on `Lie G`, not on root
subgroups).  Reductivity enters through `Φ = -Φ` and through the reductivity of `G°`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace BMR

section Class

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The convolution product of `k`-points evaluates multiplicatively on group-like elements. -/
lemma convMul_apply_groupLike {B : Type u} [CommRing B] [HopfAlgebra k B]
    (g h : WithConv (B →ₐ[k] k)) (x : GroupLike k B) :
    (g * h).ofConv x.val = g.ofConv x.val * h.ofConv x.val := by
  have h1 := AlgHom.convMul_apply g h x.val
  have h2 : Coalgebra.comul (R := k) x.val = x.val ⊗ₜ[k] x.val := x.2.comul_eq_tmul_self
  rw [h2, Algebra.TensorProduct.lift_tmul] at h1
  exact h1

/-- Powers of a `k`-point evaluate as powers on group-like elements. -/
lemma convPow_apply_groupLike {B : Type u} [CommRing B] [HopfAlgebra k B]
    (g : WithConv (B →ₐ[k] k)) (m : ℕ) (x : GroupLike k B) :
    (g ^ m).ofConv x.val = g.ofConv x.val ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    change (1 : WithConv (B →ₐ[k] k)).ofConv x.val = 1
    rw [AlgHom.convOne_apply]
    simp [x.2.counit_eq_one]
  | succ n ih => rw [pow_succ, convMul_apply_groupLike, ih, pow_succ]

end Class

section Class2

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- Evaluation of the pullback of a point of `Spec (A ⧸ I)` to `Spec A`. -/
lemma ofConv_kPointsPullHom_mk (I : Ideal A) [I.IsHopfIdeal k] (y : WithConv ((A ⧸ I) →ₐ[k] k))
    (a : A) :
    (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) y).ofConv a =
      y.ofConv (Ideal.Quotient.mk I a) := rfl

omit [IsAlgClosed k] in
/-- For points `g, h` of `G` lying in `Spec (A ⧸ I)` and `a ∈ A` with `a + I` group-like in `A ⧸ I`:
`(gᵐ h)(a) = g(a)ᵐ h(a)`. -/
lemma ofConv_pow_mul_of_killsIdeal (I : Ideal A) [I.IsHopfIdeal k] {g h : WithConv (A →ₐ[k] k)}
    (hg : KillsIdeal k A I g) (hh : KillsIdeal k A I h) (m : ℕ) (a : A)
    (ha : IsGroupLikeElem k (Ideal.Quotient.mk I a)) :
    (g ^ m * h).ofConv a = g.ofConv a ^ m * h.ofConv a := by
  obtain ⟨g₀, rfl⟩ := exists_kPointsPullHom_mk_eq I hg
  obtain ⟨h₀, rfl⟩ := exists_kPointsPullHom_mk_eq I hh
  rw [← map_pow, ← map_mul, ofConv_kPointsPullHom_mk, ofConv_kPointsPullHom_mk,
    ofConv_kPointsPullHom_mk]
  exact (convMul_apply_groupLike (g₀ ^ m) h₀ ⟨_, ha⟩).trans
    (by rw [convPow_apply_groupLike g₀ m ⟨_, ha⟩])

/-- The class in `Y(T)` of a cocharacter `σ` with `σ(t) = c(t)ᵐ d(t)` for the cocharacters `c, d`
through the torus `T`. -/
lemma cocharFactorsThrough_and_cocharLatticeOf_of_cocharEval
    (I : Ideal A) [I.IsHopfIdeal k]
    (c d σ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (hd : CocharFactorsThrough I d) (m : ℕ)
    (hσ : ∀ t : kˣ, cocharEval (k := k) σ t =
      cocharEval (k := k) c t ^ m * cocharEval (k := k) d t) :
    ∃ hσ' : CocharFactorsThrough I σ, cocharLatticeOf I σ hσ' =
      m • cocharLatticeOf I c hc + cocharLatticeOf I d hd := by
  have hc' := (cocharFactorsThrough_iff_forall_cocharEval I c).mp hc
  have hd' := (cocharFactorsThrough_iff_forall_cocharEval I d).mp hd
  have hσ' : CocharFactorsThrough I σ := by
    rw [cocharFactorsThrough_iff_forall_cocharEval]
    intro t
    rw [hσ t]
    exact (mem_killSubgroup_iff _ _).mp (mul_mem (pow_mem ((mem_killSubgroup_iff _ _).mpr (hc' t)) m)
      ((mem_killSubgroup_iff _ _).mpr (hd' t)))
  refine ⟨hσ', AddMonoidHom.ext fun α => ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul α).val
  have hgl : IsGroupLikeElem k (Ideal.Quotient.mk I a) := by rw [ha]; exact (Additive.toMul α).2
  have key : ∀ (e : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (he : CocharFactorsThrough I e)
      (t : kˣ), (cocharEval (k := k) e t).ofConv a = ((t : k)) ^ (cocharLatticeOf I e he α) := by
    intro e he t
    have h1 := cocharQuot_groupLike I e he (Additive.toMul α)
    rw [← ha, cocharQuot_mk] at h1
    rw [cocharEval_apply, h1, laurentEvalT_single]
    simp
  have h2 : ∀ t : kˣ, (t : k) ^ (cocharLatticeOf I σ hσ' α) =
      (t : k) ^ (m • cocharLatticeOf I c hc + cocharLatticeOf I d hd) α := by
    intro t
    rw [← key σ hσ', hσ t, ofConv_pow_mul_of_killsIdeal I (hc' t) (hd' t) m a hgl, key c hc,
      key d hd]
    simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_smul, Pi.smul_apply, nsmul_eq_mul,
      zpow_add₀ (Units.ne_zero t)]
    rw [← zpow_natCast, ← zpow_mul, mul_comm _ (m : ℤ)]
  have h3 : (AddMonoidAlgebra.single (cocharLatticeOf I σ hσ' α) (1 : k) : GmHopf k) -
      AddMonoidAlgebra.single ((m • cocharLatticeOf I c hc + cocharLatticeOf I d hd) α) 1 = 0 := by
    apply eq_zero_of_forall_laurentEvalT_eq_zero
    intro t
    rw [map_sub, laurentEvalT_single, laurentEvalT_single, h2 t, sub_self]
  exact single_one_injective (sub_eq_zero.mp h3)

end Class2

section Connected

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A]

/-- **The key lemma, connected case.**  Let `G` be connected reductive, `T` a maximal torus and
`c, ν` cocharacters through `T` with `P_ν ≤ P_c` (as ideals, `I(P_c) ≤ I(P_ν)`).  Then
`U_c ≤ P_ν`.

For `M` large the cocharacter `e = M c + ν` of `T` has `P_e = (P_ν ∩ L_c) U_c` by Lemma 6.2(i), and
the signs of the roots on `e` are those on `c`, or on `ν` where `c` vanishes.  Since `Φ = -Φ`
(`neg_mem_rootSet`), the root criterion gives `P_e ≤ P_ν`. -/
theorem killsIdeal_parabolic_of_killsIdeal_unipotent_connected
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    (c ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough I c) (hν : CocharFactorsThrough I ν)
    (hle : dynamicParabolicIdeal k A c ≤ dynamicParabolicIdeal k A ν)
    {g : WithConv (A →ₐ[k] k)} (hg : KillsIdeal k A (dynamicUnipotentIdeal k A c) g) :
    KillsIdeal k A (dynamicParabolicIdeal k A ν) g := by
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  have hΦ := (dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff I hT.isTorus c ν hc hν).mp hle
  have hcomm : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) ν t =
      cocharEval (k := k) ν t * cocharEval (k := k) c s := fun s t =>
    mul_comm_of_killsIdeal_isTorus I hT.isTorus
      ((cocharFactorsThrough_iff_forall_cocharEval I c).mp hc s)
      ((cocharFactorsThrough_iff_forall_cocharEval I ν).mp hν t)
  obtain ⟨N, hN⟩ := exists_nat_forall_smul_add_sign (finite_rootSet I hT.isTorus).toFinset
    (cocharLatticeOf I c hc) (cocharLatticeOf I ν hν)
  obtain ⟨T, hTc, c', d', hc', hd', m₀, hm₀⟩ := exists_dynamicParabolic_nsmul_add_eq_of_commute c ν hcomm
  obtain ⟨hσeval, hσP, -, -⟩ := hm₀ (max m₀ N) (le_max_left _ _)
  obtain ⟨hσ', hσclass⟩ := cocharFactorsThrough_and_cocharLatticeOf_of_cocharEval I c ν _ hc hν
    (max m₀ N) hσeval
  have hle' : dynamicParabolicIdeal k A ν ≤
      dynamicParabolicIdeal k A (T.cocharacter k ((max m₀ N) • c' + d')) := by
    rw [dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff I hT.isTorus _ _ hν hσ']
    intro α hα hσα
    rw [hσclass] at hσα
    obtain ⟨hpos, hneg, hzero⟩ := hN (max m₀ N) (le_max_right _ _) α
      ((finite_rootSet I hT.isTorus).mem_toFinset.mpr hα)
    rcases lt_trichotomy (cocharLatticeOf I c hc α) 0 with h0 | h0 | h0
    · exact absurd hσα (not_le.mpr (hneg h0))
    · rw [hzero h0] at hσα; exact hσα
    · by_contra hν0
      have h1 := hΦ (-α) (neg_mem_rootSet I hred hT hα)
      rw [map_neg, map_neg] at h1
      have := h1 (by linarith [not_le.mp hν0])
      linarith
  have hgU := (killsIdeal_unipotent_iff_mem c g).mp hg
  have hgP : Spec.mapMulEquiv (R := k) (S := A) (T := k) g ∈
      dynamicParabolic k A (T.cocharacter k ((max m₀ N) • c' + d')) := by
    rw [hσP]; exact Subgroup.mem_sup_right hgU
  have hgP' := (killsIdeal_parabolic_iff_mem _ g).mpr hgP
  exact fun a ha => hgP' a (hle' ha)

end Connected

section Reduction

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [_root_.IsReduced A]

attribute [local instance] finiteType_quotient

omit [IsAlgClosed k] [Algebra.FiniteType k A] [_root_.IsReduced A] in
/-- `U_H(c)` is the image of `U_G(c)` for a cocharacter `c` of the closed subgroup
`H = Spec (A ⧸ J)`. -/
private lemma map_mk_dynamicUnipotentIdeal_aux (J : Ideal A) [J.IsHopfIdeal k]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c) :
    Ideal.map (Ideal.Quotient.mk J) (dynamicUnipotentIdeal k A c) =
      dynamicUnipotentIdeal k (A ⧸ J) (cocharRestrict J c hc) := by
  unfold dynamicUnipotentIdeal
  rw [Ideal.map_span]
  congr 1
  have hz : ∀ a : A, Ideal.Quotient.mk J (dynCoeff k c 0 a - algebraMap k A (Coalgebra.counit (R := k) a)) =
      dynCoeff k (cocharRestrict J c hc) 0 (Ideal.Quotient.mk J a) -
        algebraMap k (A ⧸ J) (Coalgebra.counit (R := k) (Ideal.Quotient.mk J a)) := fun a => by
    rw [dynCoeff_cocharRestrict J c hc 0 a, map_sub, Bialgebra.Quotient.counit_mk]
    rfl
  ext x
  constructor
  · rintro ⟨_, (⟨a, n, hn, rfl⟩ | ⟨a, rfl⟩), rfl⟩
    · exact Or.inl ⟨Ideal.Quotient.mk J a, n, hn, (dynCoeff_cocharRestrict J c hc n a).symm⟩
    · exact Or.inr ⟨Ideal.Quotient.mk J a, hz a⟩
  · rintro (⟨y, n, hn, rfl⟩ | ⟨y, rfl⟩)
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨_, Or.inl ⟨a, n, hn, rfl⟩, (dynCoeff_cocharRestrict J c hc n a).symm⟩
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨_, Or.inr ⟨a, rfl⟩, hz a⟩

omit [_root_.IsReduced A] in
/-- The preimage in `A` of a maximal torus of `G° = Spec (A ⧸ J₀)` is a maximal torus of `G`: a torus
ideal of `A` contains the ideal `J₀` of the identity component, and its image in `A ⧸ J₀` is a torus
ideal. -/
lemma _root_.AlgebraicGeometry.GroupScheme.IsMaxTorusIdeal.comap_identityComponentIdeal
    {I : Ideal (A ⧸ identityComponentIdeal k A)}
    (hI : IsMaxTorusIdeal k (A ⧸ identityComponentIdeal k A) I) :
    IsMaxTorusIdeal k A (I.comap (Ideal.Quotient.mk (identityComponentIdeal k A))) := by
  refine ⟨hI.toIsTorusIdeal.comap_mk _, fun K hK hle => ?_⟩
  have _ := hK.isHopfIdeal
  have _ := hK.isDomain
  have hprime : K.IsPrime := (Ideal.Quotient.isDomain_iff_prime K).mp hK.isDomain
  have hJK : identityComponentIdeal k A ≤ K := identityComponentIdeal_le_of_isPrime K
  have h1 : K.map (Ideal.Quotient.mk (identityComponentIdeal k A)) ≤ I :=
    Ideal.map_le_iff_le_comap.mpr hle
  have h2 := hI.eq_of_le _ (hK.map_mk _ hJK) h1
  rw [← h2, comap_map_mk_of_le hJK]

/-- The key lemma for cocharacters `c, ν` of `G` that factor through a maximal torus of `G°`:
restrict to `G°`, apply the connected case, and pull back (`U_c ≤ G°` since `U_c` is connected). -/
private theorem killsIdeal_parabolic_of_killsIdeal_unipotent_of_le
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (c ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {I : Ideal (A ⧸ identityComponentIdeal k A)}
    (hT : IsMaxTorusIdeal k (A ⧸ identityComponentIdeal k A) I)
    (hcJ : CocharFactorsThrough (identityComponentIdeal k A) c)
    (hνJ : CocharFactorsThrough (identityComponentIdeal k A) ν)
    (hc : CocharFactorsThrough (k := k) (A := A ⧸ identityComponentIdeal k A) I (cocharRestrict (identityComponentIdeal k A) c hcJ))
    (hν : CocharFactorsThrough (k := k) (A := A ⧸ identityComponentIdeal k A) I (cocharRestrict (identityComponentIdeal k A) ν hνJ))
    (hle : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicParabolicIdeal k A ν) g →
      KillsIdeal k A (dynamicParabolicIdeal k A c) g)
    {g : WithConv (A →ₐ[k] k)} (hg : KillsIdeal k A (dynamicUnipotentIdeal k A c) g) :
    KillsIdeal k A (dynamicParabolicIdeal k A ν) g := by
  set J := identityComponentIdeal k A with hJ
  have hredB := isReductive_quotient_identityComponentIdeal hred
  have _ : _root_.IsReduced (A ⧸ J) := inferInstance
  have _ := isReduced_dynamicParabolic (k := k) (A := A ⧸ J) (cocharRestrict J c hcJ)
  have _ := isReduced_dynamicParabolic (k := k) (A := A ⧸ J) (cocharRestrict J ν hνJ)
  have hleB : dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J c hcJ) ≤
      dynamicParabolicIdeal k (A ⧸ J) (cocharRestrict J ν hνJ) := by
    refine le_of_forall_killsIdeal (k := k) _ _ fun y hy => ?_
    rw [← map_mk_dynamicParabolicIdeal J ν hνJ, killsIdeal_map_mk_iff_pull] at hy
    rw [← map_mk_dynamicParabolicIdeal J c hcJ, killsIdeal_map_mk_iff_pull]
    exact hle _ hy
  have _ : IsDomain (A ⧸ dynamicUnipotentIdeal k A c) := isDomain_dynamicUnipotent c
  have hprime : (dynamicUnipotentIdeal k A c).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have hgJ : KillsIdeal k A J g := fun a ha =>
    hg a (identityComponentIdeal_le_of_isPrime (dynamicUnipotentIdeal k A c) ha)
  obtain ⟨y, rfl⟩ := exists_kPointsPullHom_mk_eq J hgJ
  have hyU : KillsIdeal k (A ⧸ J) (dynamicUnipotentIdeal k (A ⧸ J) (cocharRestrict J c hcJ)) y := by
    rw [← map_mk_dynamicUnipotentIdeal_aux J c hcJ, killsIdeal_map_mk_iff_pull]; exact hg
  have h := killsIdeal_parabolic_of_killsIdeal_unipotent_connected hredB hT _ _ hc hν hleB hyU
  rw [← map_mk_dynamicParabolicIdeal J ν hνJ, killsIdeal_map_mk_iff_pull] at h
  exact h

end Reduction

section Main

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [_root_.IsReduced A]

attribute [local instance] finiteType_quotient

omit [_root_.IsReduced A] in
/-- Maximal tori of `G` contained in `P_c` are conjugate by a point of `P_c`. -/
private theorem exists_killsIdeal_parabolic_conj (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {I₁ I₂ : Ideal A} (h₁ : IsMaxTorusIdeal k A I₁) (h₂ : IsMaxTorusIdeal k A I₂)
    (hP₁ : dynamicParabolicIdeal k A c ≤ I₁) (hP₂ : dynamicParabolicIdeal k A c ≤ I₂) :
    ∃ q : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicParabolicIdeal k A c) q ∧
      ∀ y, KillsIdeal k A I₂ y → KillsIdeal k A I₁ (q * y * q⁻¹) := by
  have _ := h₁.isDomain
  have _ := h₂.isDomain
  have _ := h₁.isHopfIdeal
  have _ := h₂.isHopfIdeal
  set K := dynamicParabolicScheme k A c with hK
  have hH : ∀ (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)],
      dynamicParabolicIdeal k A c ≤ I → K.identityComponentIdeal k A ≤ I := by
    intro I _ _ hIK
    have : IsReduced (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier.left := by
      change IsReduced (Spec ↧(A ⧸ I)); infer_instance
    have : ConnectedSpace (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier.left := by
      change ConnectedSpace (Spec ↧(A ⧸ I)); infer_instance
    have h := ClosedSubgroupScheme.le_identityComponent_of_connected k A (H := K)
      (K := ClosedSubgroupScheme.ofHopfIdeal k A I)
      ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I _).mpr hIK)
    exact (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I _).mp h
  obtain ⟨q, hqH, hq1, -⟩ := exists_conj_of_isMaxTorusIdeal (K.identityComponentIdeal k A) h₁ h₂
    (hH I₁ hP₁) (hH I₂ hP₂)
  have hIPH : dynamicParabolicIdeal k A c ≤ K.identityComponentIdeal k A :=
    (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mp (K.identityComponent_le k A)
  exact ⟨q, fun a ha => hqH a (hIPH ha), hq1⟩

/-- Maximal tori `T_c`, `T_ν` of `G` through which `c`, `ν` factor, when `P_ν ≤ P_c`; both lie in
`P_c`, and both are the preimages of maximal tori of `G°`. -/
private theorem exists_isMaxTorusIdeal_pair (c ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hle : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicParabolicIdeal k A ν) g →
      KillsIdeal k A (dynamicParabolicIdeal k A c) g) :
    ∃ Ic Iν : Ideal (A ⧸ identityComponentIdeal k A),
      IsMaxTorusIdeal k (A ⧸ identityComponentIdeal k A) Ic ∧
      IsMaxTorusIdeal k (A ⧸ identityComponentIdeal k A) Iν ∧
      CocharFactorsThrough (Ic.comap (Ideal.Quotient.mk (identityComponentIdeal k A))) c ∧
      CocharFactorsThrough (Iν.comap (Ideal.Quotient.mk (identityComponentIdeal k A))) ν ∧
      dynamicParabolicIdeal k A c ≤ Ic.comap (Ideal.Quotient.mk (identityComponentIdeal k A)) ∧
      dynamicParabolicIdeal k A c ≤ Iν.comap (Ideal.Quotient.mk (identityComponentIdeal k A)) := by
  set J := identityComponentIdeal k A with hJ
  have hcJ := cocharFactorsThrough_identityComponentIdeal_of_mem c
  have hνJ := cocharFactorsThrough_identityComponentIdeal_of_mem ν
  obtain ⟨Ic, hIc, hLc⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le (k := k) (A := A ⧸ J)
    (cocharRestrict J c hcJ)
  obtain ⟨Iν, hIν, hLν⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le (k := k) (A := A ⧸ J)
    (cocharRestrict J ν hνJ)
  have hcI := cocharFactorsThrough_of_dynamicLeviIdeal_le_of_commute _ hIc hLc
  have hνI := cocharFactorsThrough_of_dynamicLeviIdeal_le_of_commute _ hIν hLν
  have hTc := IsMaxTorusIdeal.comap_identityComponentIdeal hIc
  have hTν := IsMaxTorusIdeal.comap_identityComponentIdeal hIν
  have hcT : CocharFactorsThrough (Ic.comap (Ideal.Quotient.mk J)) c := fun a ha => by
    rw [← cocharAlg_cocharRestrict J c hcJ]; exact hcI _ ha
  have hνT : CocharFactorsThrough (Iν.comap (Ideal.Quotient.mk J)) ν := fun a ha => by
    rw [← cocharAlg_cocharRestrict J ν hνJ]; exact hνI _ ha
  have _ := hTc.isHopfIdeal
  have _ := hTν.isHopfIdeal
  have hPc : dynamicParabolicIdeal k A c ≤ Ic.comap (Ideal.Quotient.mk J) :=
    (dynamicParabolicIdeal_le_dynamicLeviIdeal k A c).trans
      (dynamicLeviIdeal_le_of_cocharFactorsThrough hTc.toIsTorusIdeal hcT)
  have _ := isReduced_dynamicParabolic (k := k) (A := A) ν
  have hPcν : dynamicParabolicIdeal k A c ≤ dynamicParabolicIdeal k A ν :=
    le_of_forall_killsIdeal (k := k) _ _ hle
  exact ⟨Ic, Iν, hIc, hIν, hcT, hνT, hPc, hPcν.trans
    ((dynamicParabolicIdeal_le_dynamicLeviIdeal k A ν).trans
      (dynamicLeviIdeal_le_of_cocharFactorsThrough hTν.toIsTorusIdeal hνT))⟩

/-- **`U_c ≤ P_ν` when `P_ν ≤ P_c`**, for a reductive group `G`, in terms of `k`-points killing
ideals.  Choose maximal tori `T_c ∋ c(kˣ)` and `T_ν ∋ ν(kˣ)` of `G°`; both lie in `P_c`, so
`q T_ν q⁻¹ = T_c` for some `q ∈ P_c(k)`.  The cocharacter `q ν q⁻¹` factors through `T_c`, so
the connected case applies to `(c, q ν q⁻¹)`; conjugating back by `q ∈ P_c`, which normalises
`U_c`, gives `U_c ≤ P_ν`. -/
theorem killsIdeal_parabolic_of_killsIdeal_unipotent
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (c ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hle : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicParabolicIdeal k A ν) g →
      KillsIdeal k A (dynamicParabolicIdeal k A c) g)
    {g : WithConv (A →ₐ[k] k)} (hg : KillsIdeal k A (dynamicUnipotentIdeal k A c) g) :
    KillsIdeal k A (dynamicParabolicIdeal k A ν) g := by
  set J := identityComponentIdeal k A with hJ
  have hcJ := cocharFactorsThrough_identityComponentIdeal_of_mem c
  obtain ⟨Ic, Iν, hIc, hIν, hcT, hνT, hPc, hPν⟩ := exists_isMaxTorusIdeal_pair c ν hle
  have hTc := IsMaxTorusIdeal.comap_identityComponentIdeal hIc
  have hTν := IsMaxTorusIdeal.comap_identityComponentIdeal hIν
  have hcI := cocharFactorsThrough_cocharRestrict Ic (fun a ha => ha) hcT hcJ
  obtain ⟨q, hqP, hq⟩ := exists_killsIdeal_parabolic_conj c hTc hTν hPc hPν
  have hν'T : CocharFactorsThrough (Ic.comap (Ideal.Quotient.mk J)) (cocharConj q ν) := by
    rw [cocharFactorsThrough_iff_forall_cocharEval]
    intro lam
    rw [cocharEval_cocharConj]
    exact hq _ ((cocharFactorsThrough_iff_forall_cocharEval _ ν).mp hνT lam)
  have hν'J := cocharFactorsThrough_identityComponentIdeal_of_mem (cocharConj q ν)
  have hν'I := cocharFactorsThrough_cocharRestrict Ic (fun a ha => ha) hν'T hν'J
  have hqP' : q ∈ killSubgroup (k := k) (dynamicParabolicIdeal k A c) :=
    (mem_killSubgroup_iff _ _).mpr hqP
  have hle' : ∀ x : WithConv (A →ₐ[k] k),
      KillsIdeal k A (dynamicParabolicIdeal k A (cocharConj q ν)) x →
      KillsIdeal k A (dynamicParabolicIdeal k A c) x := by
    intro x hx
    rw [killsIdeal_dynamicParabolicIdeal_cocharConj_iff] at hx
    have h1 := (mem_killSubgroup_iff _ _).mpr (hle _ hx)
    have h2 := (mem_killSubgroup_iff _ _).mp (mul_mem (mul_mem hqP' h1) (inv_mem hqP'))
    simpa [mul_assoc] using h2
  have hgq := killsIdeal_unipotent_conj c hqP hg
  have h := killsIdeal_parabolic_of_killsIdeal_unipotent_of_le hred c (cocharConj q ν) hIc hcJ hν'J
    hcI hν'I hle' hgq
  rw [killsIdeal_dynamicParabolicIdeal_cocharConj_iff] at h
  simpa [mul_assoc] using h

/-- If `P_ν ≤ P_c` there is `u ∈ U_c(k)` such that `u⁻¹ ν u` commutes with `c`. -/
theorem exists_killsIdeal_unipotent_commute
    (c ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hle : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicParabolicIdeal k A ν) g →
      KillsIdeal k A (dynamicParabolicIdeal k A c) g) :
    ∃ u : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicUnipotentIdeal k A c) u ∧
      ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) (cocharConj u⁻¹ ν) t =
        cocharEval (k := k) (cocharConj u⁻¹ ν) t * cocharEval (k := k) c s := by
  obtain ⟨Ic, Iν, hIc, hIν, hcT, hνT, hPc, hPν⟩ := exists_isMaxTorusIdeal_pair c ν hle
  have hTc := IsMaxTorusIdeal.comap_identityComponentIdeal hIc
  have hTν := IsMaxTorusIdeal.comap_identityComponentIdeal hIν
  have _ := hTν.isHopfIdeal
  obtain ⟨q, hqP, hq⟩ := exists_killsIdeal_parabolic_conj c hTν hTc hPν hPc
  obtain ⟨l, v, hl, hv, hqlv⟩ := exists_levi_mul_unipotent c hqP
  have hlP := killsIdeal_parabolic_of_levi c hl
  have hu : KillsIdeal k A (dynamicUnipotentIdeal k A c) (l * v * l⁻¹) :=
    killsIdeal_unipotent_conj c hlP hv
  refine ⟨l * v * l⁻¹, hu, fun s t => ?_⟩
  have hcs := hq _ ((cocharFactorsThrough_iff_forall_cocharEval _ c).mp hcT s)
  have hνt := (cocharFactorsThrough_iff_forall_cocharEval _ ν).mp hνT t
  have hcomm := mul_comm_of_killsIdeal_isTorus _ hTν.isTorus hcs hνt
  have hl' := (killsIdeal_dynamicLeviIdeal_iff_commute c l).mp hl s
  rw [hqlv] at hcomm
  have h1 : l⁻¹ * cocharEval (k := k) c s * l = cocharEval (k := k) c s := by
    rw [mul_assoc, hl', ← mul_assoc, inv_mul_cancel, one_mul]
  have key : (l * v) * cocharEval (k := k) c s * (l * v)⁻¹ =
      (l * v * l⁻¹) * cocharEval (k := k) c s * (l * v * l⁻¹)⁻¹ := by
    have : (l * v * l⁻¹) * cocharEval (k := k) c s * (l * v * l⁻¹)⁻¹ =
        l * v * (l⁻¹ * cocharEval (k := k) c s * l) * v⁻¹ * l⁻¹ := by group
    rw [this, h1]; group
  rw [key] at hcomm
  rw [cocharEval_cocharConj, inv_inv]
  calc cocharEval (k := k) c s * ((l * v * l⁻¹)⁻¹ * cocharEval (k := k) ν t * (l * v * l⁻¹))
      = (l * v * l⁻¹)⁻¹ * (((l * v * l⁻¹) * cocharEval (k := k) c s * (l * v * l⁻¹)⁻¹) *
          cocharEval (k := k) ν t) * (l * v * l⁻¹) := by group
    _ = (l * v * l⁻¹)⁻¹ * (cocharEval (k := k) ν t * ((l * v * l⁻¹) * cocharEval (k := k) c s *
          (l * v * l⁻¹)⁻¹)) * (l * v * l⁻¹) := by rw [hcomm]
    _ = (l * v * l⁻¹)⁻¹ * cocharEval (k := k) ν t * (l * v * l⁻¹) * cocharEval (k := k) c s := by
      group

end Main


section Final

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- **`R_u(P_c) ≤ P_ν` when `P_ν ≤ P_c`.**  For a reductive group `G` and cocharacters `c, ν`
with `P_ν(k) ≤ P_c(k)` one has `U_c(k) ≤ P_ν(k)`. -/
theorem dynamicUnipotent_le_of_dynamicParabolic_le
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (c ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (h : dynamicParabolic k A ν ≤ dynamicParabolic k A c) :
    dynamicUnipotent k A c ≤ dynamicParabolic k A ν := by
  have := finiteType_of_isReductive hred
  have := isReduced_of_isReductive hred
  intro x hx
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  rw [← killsIdeal_parabolic_iff_mem]
  refine killsIdeal_parabolic_of_killsIdeal_unipotent hred c ν (fun g hg => ?_)
    ((killsIdeal_unipotent_iff_mem c g).mpr hx)
  rw [killsIdeal_parabolic_iff_mem] at hg ⊢
  exact h hg

/-- **Lemma 6.2(ii)** of Bate–Martin–Röhrle for a reductive group `G`, not necessarily
connected: a subgroup `Q` is an R-parabolic subgroup contained in `P_c` if and only if
`Q = P_d(L_c) ⋉ R_u(P_c)` for some cocharacter `d` of `L_c`. -/
theorem parabolicsInParabolic_description (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) : ParabolicsInParabolicDescription k A := by
  have := finiteType_of_isReductive hred
  have := isReduced_of_isReductive hred
  intro c Q
  constructor
  · rintro ⟨⟨ν, rfl⟩, hQc⟩
    have hU := dynamicUnipotent_le_of_dynamicParabolic_le hred c ν hQc
    have hle : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (dynamicParabolicIdeal k A ν) g →
        KillsIdeal k A (dynamicParabolicIdeal k A c) g := fun g hg =>
      (killsIdeal_parabolic_iff_mem c g).mpr (hQc ((killsIdeal_parabolic_iff_mem ν g).mp hg))
    obtain ⟨u, hu, hcomm⟩ := exists_killsIdeal_unipotent_commute c ν hle
    have hd₀L : CocharFactorsThrough (dynamicLeviIdeal k A c) (cocharConj u⁻¹ ν) := by
      rw [cocharFactorsThrough_iff_forall_cocharEval]
      intro t
      rw [killsIdeal_dynamicLeviIdeal_iff_commute]
      intro s
      exact hcomm s t
    obtain ⟨d, hd⟩ := exists_cocharacter_of_cocharFactorsThrough (dynamicLeviIdeal k A c) _ hd₀L
    refine ⟨d, ?_⟩
    have hd' : (dynamicLeviScheme k A c).cocharacter k d = cocharConj u⁻¹ ν := hd
    rw [hd']
    have huP : KillsIdeal k A (dynamicParabolicIdeal k A ν) u :=
      (killsIdeal_parabolic_iff_mem ν u).mpr (hU ((killsIdeal_unipotent_iff_mem c u).mp hu))
    have hPd : dynamicParabolic k A (cocharConj u⁻¹ ν) = dynamicParabolic k A ν := by
      ext x
      obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
      rw [← killsIdeal_parabolic_iff_mem, ← killsIdeal_parabolic_iff_mem,
        killsIdeal_dynamicParabolicIdeal_cocharConj_iff, inv_inv]
      have huP' : u ∈ killSubgroup (k := k) (dynamicParabolicIdeal k A ν) :=
        (mem_killSubgroup_iff _ _).mpr huP
      constructor
      · intro hg
        have := (mem_killSubgroup_iff _ _).mp (mul_mem (mul_mem (inv_mem huP')
          ((mem_killSubgroup_iff _ _).mpr hg)) huP')
        simpa [mul_assoc] using this
      · intro hg
        exact (mem_killSubgroup_iff _ _).mp (mul_mem (mul_mem huP'
          ((mem_killSubgroup_iff _ _).mpr hg)) (inv_mem huP'))
    rw [hPd]
    apply le_antisymm
    · intro x hx
      obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
      have hgc : KillsIdeal k A (dynamicParabolicIdeal k A c) g :=
        (killsIdeal_parabolic_iff_mem c g).mpr (hQc hx)
      obtain ⟨l, v, hl, hv, hlv⟩ := exists_levi_mul_unipotent c hgc
      have hvP := hU ((killsIdeal_unipotent_iff_mem c v).mp hv)
      have hlP : Spec.mapMulEquiv (R := k) (S := A) (T := k) l ∈ dynamicParabolic k A ν := by
        have : Spec.mapMulEquiv (R := k) (S := A) (T := k) l =
            Spec.mapMulEquiv (R := k) (S := A) (T := k) g *
              (Spec.mapMulEquiv (R := k) (S := A) (T := k) v)⁻¹ := by
          rw [hlv, map_mul, mul_inv_cancel_right]
        rw [this]
        exact mul_mem hx (inv_mem hvP)
      rw [hlv, map_mul]
      exact Subgroup.mul_mem_sup ⟨hlP, (killsIdeal_levi_iff_mem c l).mp hl⟩
        ((killsIdeal_unipotent_iff_mem c v).mp hv)
    · exact sup_le inf_le_left hU
  · rintro ⟨d, hQ⟩
    exact isRParabolic_of_exists_cocharacter_levi c d Q hQ

end Final

end BMR
end GroupScheme
end AlgebraicGeometry
