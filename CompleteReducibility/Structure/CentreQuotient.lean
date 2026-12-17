import CompleteReducibility.Structure.LeviCentre
import CompleteReducibility.Structure.UnipotentRadicalParabolic
import CompleteReducibility.Structure.RootDatumBridge

/-!
# The quotient `H / Z(H)` of a connected reductive group by its centre

For `H = Spec A` connected reductive over an algebraically closed field `k`, `IsCentreQuotient φ`
says that the Hopf map `φ : B → A` is injective, surjective on `k`-points and has kernel on
`k`-points exactly the centre of `H(k)`; `exists_isCentreQuotient` produces one with `B` a domain.
Proved about it: `H' = Spec B` is reductive; the image of a maximal torus is a maximal torus, with
preimage of `T'(k)` equal to `T(k)`; Levi subgroups of `H` and `H'` correspond bijectively
(`leviIdealEquiv`), with `π⁻¹ π L(k) = L(k)`; and `leviNormalizer`s correspond on points.

Very good characteristic: `isVeryGoodCharRootDatum_of_correspondence` transfers very-goodness along
a `RootDatumCorrespondence` (bijection of roots plus an injection of character lattices compatible
with roots and coroots), and `isVeryGoodCharGroup_of_rootDatumCorrespondence` is its group-level
form. The correspondence itself is NOT derived here from `IsCentreQuotient`: the point-level
quotient does not determine the roots of `(H', T')` (a Frobenius twist satisfies the same
properties), so a separability input would be needed.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj
open ReflectionParabolic

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace CentreQuotient

section
variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma conj_kills_van (Γ : Subgroup (WithConv (A →ₐ[k] k))) (g : WithConv (A →ₐ[k] k))
    (hg : ∀ s ∈ Γ, g * s * g⁻¹ ∈ Γ) (h : WithConv (A →ₐ[k] k))
    (hh : KillsIdeal k A (vanishingIdeal k A Γ) h) :
    KillsIdeal k A (vanishingIdeal k A Γ) (g * h * g⁻¹) := by
  intro a ha
  rw [← comp_conjAlgEquiv]
  apply hh
  rw [mem_vanishingIdeal_iff] at ha ⊢
  intro s hs
  have := ha _ (hg s hs)
  rw [← comp_conjAlgEquiv] at this
  exact this

lemma exists_pow_central {M : Type u} [AddCommGroup M] (I : Ideal A) [I.IsHopfIdeal k]
    [_root_.IsReduced (A ⧸ I)] (eD : (A ⧸ I) ≃ₐc[k] DiagHopf k M) :
    ∃ m : ℕ, 0 < m ∧ ∀ g : WithConv (A →ₐ[k] k),
      (∀ h, KillsIdeal k A I h → KillsIdeal k A I (g * h * g⁻¹) ∧ KillsIdeal k A I (g⁻¹ * h * g)) →
      ∀ h, KillsIdeal k A I h → g ^ m * h = h * g ^ m := by
  have hf := finite_normalizer_quot_centralizer (k := k) I eD
  simp only at hf
  set N := (normalizerScheme k A I).pointsSubgroup (baseSpec k)
  set C := (centralizerScheme k A I).pointsSubgroup (baseSpec k)
  have hi : (C.subgroupOf N).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  refine ⟨(C.subgroupOf N).index.factorial, Nat.factorial_pos _, fun g hg h hh => ?_⟩
  have hgN : affinePointsEquiv g ∈ N :=
    (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal _ g).2
      ((killsIdeal_normalizerIdeal_kPoints_iff k A I g).2 hg)
  have := Subgroup.pow_mem_of_index_ne_zero_of_dvd hi ⟨_, hgN⟩
    (n := (C.subgroupOf N).index.factorial) (fun m h1 h2 => Nat.dvd_factorial h1 h2)
  rw [Subgroup.mem_subgroupOf] at this
  have h2 : affinePointsEquiv (g ^ (C.subgroupOf N).index.factorial) ∈ C := by
    simpa using this
  have h3 := (killsIdeal_centralizerIdeal_kPoints_iff k A I _).1
    ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal _ _).1 h2) h hh
  rw [mul_inv_eq_iff_eq_mul] at h3
  exact h3

lemma units_pow_surj (m : ℕ) (hm : 0 < m) (t : kˣ) : ∃ s : kˣ, s ^ m = t := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t : k) hm
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hz
    exact t.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma cocharEval_pow (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (t : kˣ) (n : ℕ) :
    cocharEval c (t ^ n) = cocharEval c t ^ n := by
  induction n with
  | zero => simp [cocharEval_one]
  | succ n ih => rw [pow_succ, pow_succ, cocharEval_mul, ih]

lemma center_semisimple [IsDomain A] (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (z : WithConv (A →ₐ[k] k)) (hz : ∀ x, z * x = x * z) : IsSemisimplePoint z := by
  obtain ⟨K, hK⟩ := exists_isMaxTorusIdeal (k := k) A
  have := hK.isHopfIdeal
  have := hK.isDomain
  exact isSemisimplePoint_of_killsIdeal_isTorus K hK.isTorus
    ((center_kPoints_eq_iInter_maximalTori hred z).1 hz K hK.isTorus hK.forall_eq)

/-- An element commuting with a cocharacter modulo the centre commutes with it. -/
lemma commute_of_commute_mod_center [IsDomain A]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (g : WithConv (A →ₐ[k] k))
    (hg : ∀ t, (g * cocharEval c t * g⁻¹ * (cocharEval c t)⁻¹) ∈
      Subgroup.center (WithConv (A →ₐ[k] k))) (t : kˣ) :
    cocharEval c t * g = g * cocharEval c t := by
  let G := WithConv (A →ₐ[k] k)
  let S : Set G := {x | ∃ t, ∃ z ∈ Subgroup.center G, x = cocharEval c t * z}
  have hcomm : ∀ g ∈ S, ∀ h ∈ S, g * h = h * g := by
    rintro _ ⟨t, z, hz, rfl⟩ _ ⟨s, w, hw, rfl⟩
    have e1 : cocharEval c t * cocharEval c s = cocharEval c s * cocharEval c t := by
      rw [← cocharEval_mul, ← cocharEval_mul, mul_comm]
    have hz' := Subgroup.mem_center_iff.1 hz
    have hw' := Subgroup.mem_center_iff.1 hw
    calc cocharEval c t * z * (cocharEval c s * w)
        = cocharEval c t * (z * cocharEval c s) * w := by group
      _ = (cocharEval c t * cocharEval c s) * (z * w) := by rw [← hz']; group
      _ = cocharEval c s * (cocharEval c t * w) * z := by rw [e1, ← hz' w]; group
      _ = _ := by rw [hw']; group
  have hss : ∀ g ∈ S, IsSemisimplePoint g := by
    rintro _ ⟨t, z, hz, rfl⟩
    have hz' := Subgroup.mem_center_iff.1 hz
    exact isSemisimplePoint_mul_of_commute (isSemisimplePoint_cocharEval c t)
      (center_semisimple hred z fun x => (hz' x).symm) (hz' _)
  obtain ⟨hH, hR, ⟨M, iM, _, ⟨eD⟩⟩, hSk, -, -⟩ := exists_diagHopf_of_comm_semisimple_set S hcomm hss
  have key : ∀ x : G, (∀ t, (x * cocharEval c t * x⁻¹ * (cocharEval c t)⁻¹) ∈ Subgroup.center G) →
      ∀ s ∈ Subgroup.closure S, x * s * x⁻¹ ∈ Subgroup.closure S := by
    intro x hx s hs
    have : Subgroup.closure S ≤ (Subgroup.closure S).comap (MulAut.conj x).toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨t, z, hz, rfl⟩
      apply Subgroup.subset_closure
      refine ⟨t, _, mul_mem (hx t) hz, ?_⟩
      have h1 := Subgroup.mem_center_iff.1 (hx t) (cocharEval c t)
      have h2 := Subgroup.mem_center_iff.1 hz x⁻¹
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [← mul_assoc (cocharEval c t), h1, ← mul_assoc, mul_assoc _ z, ← h2]
      group
    exact this hs
  have hg' : ∀ t, (g⁻¹ * cocharEval c t * g⁻¹⁻¹ * (cocharEval c t)⁻¹) ∈ Subgroup.center G := by
    intro t
    have h0 := (Subgroup.center G).inv_mem (hg t)
    have h1 := Subgroup.mem_center_iff.1 h0 g⁻¹
    have : g⁻¹ * cocharEval c t * g⁻¹⁻¹ * (cocharEval c t)⁻¹
      = (g * cocharEval c t * g⁻¹ * (cocharEval c t)⁻¹)⁻¹ := by
      calc _ = g⁻¹ * (g * cocharEval c t * g⁻¹ * (cocharEval c t)⁻¹)⁻¹ * g := by group
        _ = _ := by rw [h1]; group
    rw [this]; exact h0
  obtain ⟨m, hm, hmc⟩ := exists_pow_central _ eD
  have hgm := hmc g (fun h hh => ⟨conj_kills_van _ g (key g hg) h hh, by
    simpa using conj_kills_van _ g⁻¹ (key _ hg') h hh⟩)
  have hfix : ∀ t, (g * cocharEval c t * g⁻¹ * (cocharEval c t)⁻¹) ^ m = 1 := by
    intro t
    set z := g * cocharEval c t * g⁻¹ * (cocharEval c t)⁻¹ with hz
    have hzc := Subgroup.mem_center_iff.1 (hg t)
    rw [← hz] at hzc
    have h1 : ∀ n : ℕ, g ^ n * cocharEval c t = z ^ n * cocharEval c t * g ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : g * cocharEval c t = z * cocharEval c t * g := by rw [hz]; group
        have e2 : g ^ n * z = z * g ^ n := hzc _
        calc g ^ (n+1) * cocharEval c t = g ^ n * (g * cocharEval c t) := by rw [pow_succ]; group
          _ = g ^ n * z * cocharEval c t * g := by rw [e]; group
          _ = z * (g ^ n * cocharEval c t) * g := by rw [e2]; group
          _ = _ := by rw [ih, pow_succ' z, pow_succ g]; group
    have h2 := hgm (cocharEval c t) (hSk _ ⟨t, 1, one_mem _, by simp⟩)
    rw [h1 m] at h2
    have h3 := mul_right_cancel h2
    simpa using h3
  obtain ⟨s, rfl⟩ := units_pow_surj m hm t
  have h4 : g * cocharEval c s ^ m = cocharEval c s ^ m * g := by
    have h5 : g * cocharEval c s * g⁻¹ =
        (g * cocharEval c s * g⁻¹ * (cocharEval c s)⁻¹) * cocharEval c s := by group
    have h6 : (g * cocharEval c s * g⁻¹) ^ m = cocharEval c s ^ m := by
      rw [h5, Commute.mul_pow, hfix, one_mul]
      exact (Subgroup.mem_center_iff.1 (hg s) _).symm
    rw [conj_pow, mul_inv_eq_iff_eq_mul] at h6
    exact h6
  rw [cocharEval_pow, h4]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma mul_groupLike (p q : WithConv (A →ₐ[k] k)) (x : GroupLike k A) :
    (p * q).ofConv (x : A) = p.ofConv (x : A) * q.ofConv (x : A) := by
  have := x.isGroupLikeElem_val.comul_eq_tmul_self
  simp [AlgHom.convMul_apply, this]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma pow_groupLike (p : WithConv (A →ₐ[k] k)) (x : GroupLike k A) (n : ℕ) :
    (p ^ n).ofConv (x : A) = p.ofConv (x : A) ^ n := by
  induction n with
  | zero =>
    have := x.isGroupLikeElem_val.counit_eq_one
    simp [AlgHom.convOne_apply, this]
  | succ n ih => rw [pow_succ, mul_groupLike, ih, pow_succ]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma cochar_quot_point (I : Ideal A) [I.IsHopfIdeal k]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) (t : kˣ) :
    ∃ p : WithConv ((A ⧸ I) →ₐ[k] k),
      kPointsPullHom (Bialgebra.Quotient.mkBialgHom I) p = cocharEval c t ∧
      ∀ x : GroupLike k (A ⧸ I), p.ofConv (x : A ⧸ I) =
        ((t ^ (cocharLatticeOf I c hc (Additive.ofMul x)) : kˣ) : k) := by
  refine ⟨WithConv.toConv ((laurentEvalT k t).comp (cocharQuot I c hc : (A ⧸ I) →ₐ[k] GmHopf k)), ?_, ?_⟩
  · apply WithConv.ofConv_injective
    ext a
    rw [cocharEval_apply, ← cocharQuot_mk I c hc]
    rfl
  · intro x
    have := cocharQuot_groupLike I c hc x
    change (laurentEvalT k t) (cocharQuot I c hc (x : A ⧸ I)) = _
    rw [this]
    change (AddMonoidAlgebra.liftNC _ _) (AddMonoidAlgebra.single _ _) = _
    rw [AddMonoidAlgebra.liftNC_single]
    simp

lemma extend_lattice {X X' : Type u} [AddCommGroup X] [AddCommGroup X'] (f : X' →+ X)
    (hf : Function.Injective f) (r : ℕ) (e : X ≃+ (Fin r → ℤ)) (y' : X' →+ ℤ) :
    ∃ n : ℕ, 0 < n ∧ ∃ y : X →+ ℤ, ∀ x, y (f x) = n * y' x := by
  obtain ⟨h, hh⟩ := Module.Baer.extension_property_addMonoidHom
    (Module.Baer.of_divisible ℚ) f hf ((Int.castAddHom ℚ).comp y')
  let b : Fin r → X := fun i => e.symm (Pi.single i 1)
  let n : ℕ := ∏ i, (h (b i)).den
  have hn : 0 < n := Finset.prod_pos fun i _ => (h (b i)).den_pos
  have hint : ∀ i, ∃ z : ℤ, (z : ℚ) = n * h (b i) := by
    intro i
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun i => (h (b i)).den) (Finset.mem_univ i)
    refine ⟨d * (h (b i)).num, ?_⟩
    have : (n : ℚ) = (h (b i)).den * d := by exact_mod_cast hd
    rw [this]; push_cast
    have := Rat.den_mul_eq_num (h (b i))
    rw [mul_right_comm, this, mul_comm]
  choose z hz using hint
  let y : X →+ ℤ := AddMonoidHom.mk' (fun x => ∑ i, e x i * z i) (by
    intro a b; simp [add_mul, Finset.sum_add_distrib])
  have hy : ∀ x, ((y x : ℤ) : ℚ) = n * h x := by
    intro x
    have hx : x = ∑ i, e x i • b i := by
      apply e.injective
      rw [map_sum]
      ext j
      simp [b, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    change ((∑ i, e x i * z i : ℤ) : ℚ) = _
    rw [map_sum, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    simp [hz]; ring
  refine ⟨n, hn, y, fun x => ?_⟩
  have h1 := hy (f x)
  have h2 : h (f x) = y' x := DFunLike.congr_fun hh x
  rw [h2] at h1
  exact_mod_cast h1

variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B] in
lemma cochar_push (φ : B →ₐc[k] A) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ c' : Cocharacter k ((Spec ↧B).asOver (Spec ↧k)),
      ∀ t, cocharEval c' t = kPointsPullHom φ (cocharEval c t) := by
  have := c.isMonHom
  refine ⟨Cocharacter.map k (ofBialgHom φ) c, fun t => ?_⟩
  apply WithConv.ofConv_injective
  ext a
  rw [cocharEval_apply]
  change _ = (cocharEval c t).ofConv (φ a)
  rw [cocharEval_apply]
  congr 1
  have key : cocharAlg k (Cocharacter.map k (ofBialgHom φ) c) =
      (cocharAlg k c).comp (φ : B →ₐ[k] A) := by
    unfold cocharAlg
    have : (Cocharacter.map k (ofBialgHom φ) c).hom =
      Spec.mapMulEquiv (WithConv.toConv ((Spec.mapMulEquiv.symm c.hom).ofConv.comp (φ : B →ₐ[k] A))) := by
      apply Over.OverMorphism.ext
      have h1 : c.hom = Spec.mapMulEquiv (Spec.mapMulEquiv.symm c.hom) := by simp
      change (c.hom ≫ ofBialgHom φ).left = _
      conv_lhs => rw [h1]
      rw [Over.comp_left, ofBialgHom_left]
      erw [← Spec.map_comp]
      rfl
    rw [this, MulEquiv.symm_apply_apply]
  rw [key]; rfl

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma killSubgroup_solvable (I : Ideal A) [I.IsHopfIdeal k]
    [hUsol : Group.IsSolvable (WithConv ((A ⧸ I) →ₐ[k] k))] :
    Group.IsSolvable (killSubgroup (k := k) I) := by
  have : killSubgroup (k := k) I = (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) I)).range := by
    ext y
    rw [mem_killSubgroup_iff]
    constructor
    · intro hy
      exact exists_kPointsPullHom_mk_eq I hy
    · rintro ⟨x, rfl⟩
      exact killsIdeal_kPointsPullHom_mk I x
  rw [this]
  exact Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective _)

lemma kills_coset [IsDomain A] (P : Subgroup (WithConv (A →ₐ[k] k))) :
    ∃ F : Finset (WithConv (A →ₐ[k] k)), ∀ x ∈ P, ∃ h ∈ F,
      KillsIdeal k A (closureIdentityIdeal P) (h⁻¹ * x) := by
  obtain ⟨F, hF, hF'⟩ := exists_finset_cosets_identityComponent (k := k) (vanishingIdeal k A P)
  refine ⟨F, fun x hxP => ?_⟩
  obtain ⟨h, hh, hq⟩ := hF' x (fun a ha => (mem_vanishingIdeal_iff _ _ _ _).1 ha x hxP)
  refine ⟨h, hh, fun a ha => hq a ?_⟩
  refine closureIdentityIdeal_le P _ ?_ ?_ ha
  · intro a ha
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical ha)]
    exact zero_mem _
  · have := isHopfIdeal_comap_mk (k := k) (vanishingIdeal k A P).radical
      (identityComponentIdeal k (A ⧸ (vanishingIdeal k A P).radical))
    exact killsIdeal_one _

lemma solvable_aux {G H K : Type*} [Group G] [Group H] [Group K] (i : K →* G) (hi : Function.Injective i)
    (π : G →* H) (hc : ∀ g, π g = 1 → g ∈ Subgroup.center G) (S : Subgroup H)
    [hS : Group.IsSolvable S] (hr : ∀ x, π (i x) ∈ S) : Group.IsSolvable K := by
  let f : K →* S := (π.comp i).codRestrict S hr
  have : Group.IsSolvable f.ker := by
    refine Group.isSolvable_of_comm ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : π (i a) = 1 := congrArg Subtype.val ha
    have := Subgroup.mem_center_iff.1 (hc _ ha') (i b)
    apply Subtype.ext
    apply hi
    simpa using this.symm
  exact Group.isSolvable_of_ker_le_range f.ker.subtype f (by simp)

lemma unip_trivial [IsDomain A]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (φ : B →ₐc[k] A)
    (hs : Function.Surjective (kPointsPullHom φ))
    (hker : ∀ g, kPointsPullHom φ g = 1 ↔ g ∈ Subgroup.center (WithConv (A →ₐ[k] k)))
    (U : Ideal B) [U.IsHopfIdeal k] [IsDomain (B ⧸ U)]
    (hUn : ∀ g x : WithConv (B →ₐ[k] k), KillsIdeal k B U x → KillsIdeal k B U (g * x * g⁻¹))
    (hUsol : Group.IsSolvable (WithConv ((B ⧸ U) →ₐ[k] k))) :
    ∀ x : WithConv (B →ₐ[k] k), KillsIdeal k B U x → x = 1 := by
  have hKsol : Group.IsSolvable (killSubgroup (k := k) U) := killSubgroup_solvable U
  obtain ⟨P, hP⟩ : ∃ P : Subgroup (WithConv (A →ₐ[k] k)), ∀ x, x ∈ P ↔
    KillsIdeal k B U (kPointsPullHom φ x) :=
    ⟨(killSubgroup (k := k) U).comap (kPointsPullHom φ), fun x => by
      rw [Subgroup.mem_comap, mem_killSubgroup_iff]⟩
  have hPn : ∀ g, ∀ x ∈ P, g * x * g⁻¹ ∈ P := by
    intro g x hx
    rw [hP] at hx ⊢
    rw [map_mul, map_mul, map_inv]
    exact hUn _ _ hx
  have hclosed : ∀ x, KillsIdeal k A (vanishingIdeal k A P) x → x ∈ P := by
    intro x hx
    rw [hP]
    intro b hb
    change x.ofConv (φ b) = 0
    apply hx
    rw [mem_vanishingIdeal_iff]
    intro s hs'
    exact (hP s).1 hs' b hb
  have hQP : ∀ x, KillsIdeal k A (closureIdentityIdeal P) x → x ∈ P := fun x hx =>
    hclosed x fun a ha => hx a (vanishingIdeal_le_closureIdentityIdeal P ha)
  have hQn : ∀ g x : WithConv (A →ₐ[k] k), KillsIdeal k A (closureIdentityIdeal P) x →
      KillsIdeal k A (closureIdentityIdeal P) (g * x * g⁻¹) := by
    intro g x hx
    obtain ⟨h1, h2, -, h3, -, -⟩ := conj_hopfIdeal_properties (k := k) g (closureIdentityIdeal P)
    have hle : closureIdentityIdeal P ≤
        Ideal.comap (conjAlgEquiv g).toRingEquiv.toRingHom (closureIdentityIdeal P) := by
      have := (Ideal.Quotient.isDomain_iff_prime _).1 h2
      refine closureIdentityIdeal_le P _ ?_ (killsIdeal_one _)
      intro a ha
      refine vanishingIdeal_le_closureIdentityIdeal P ?_
      rw [mem_vanishingIdeal_iff] at ha ⊢
      intro s hs'
      have := ha _ (hPn g s hs')
      rw [← comp_conjAlgEquiv] at this
      exact this
    intro a ha
    refine (h3 (g * x * g⁻¹)).2 ?_ a (hle ha)
    have e : g⁻¹ * (g * x * g⁻¹) * g = x := by group
    rw [e]; exact hx
  have hQsol : Group.IsSolvable (WithConv ((A ⧸ closureIdentityIdeal P) →ₐ[k] k)) :=
    solvable_aux _ (kPointsPullHom_mk_injective (closureIdentityIdeal P)) (kPointsPullHom φ)
      (fun g hg => (hker g).1 hg) (killSubgroup (k := k) U) (fun x => (mem_killSubgroup_iff _ _).2
          ((hP _).1 (hQP _ (killsIdeal_kPointsPullHom_mk _ x))))
  have hrad : radicalIdeal k A ≤ closureIdentityIdeal P :=
    (radical_spec (k := k) (A := A)).2.2.2 _ inferInstance
      (isNormal_ofHopfIdeal_of_conj _ hQn) hQsol
  have hQc : ∀ x, KillsIdeal k A (closureIdentityIdeal P) x →
      x ∈ Subgroup.center (WithConv (A →ₐ[k] k)) := by
    intro x hx
    have := (killsIdeal_radicalIdeal_iff x).1 (fun a ha => hx a (hrad ha))
    rw [Subgroup.mem_center_iff]
    intro g
    exact radicalPoints_central hred g this
  obtain ⟨F, hF⟩ := kills_coset P
  have hfin : {y : WithConv (B →ₐ[k] k) | KillsIdeal k B U y}.Finite := by
    refine ((F.finite_toSet).image (kPointsPullHom φ)).subset ?_
    intro y hy
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨h, hh, hq⟩ := hF x ((hP x).2 hy)
    refine ⟨h, hh, ?_⟩
    have := (hker _).2 (hQc _ hq)
    rwa [map_mul, map_inv, inv_mul_eq_one] at this
  have : Finite (WithConv ((B ⧸ U) →ₐ[k] k)) := by
    have := hfin.to_subtype
    exact Finite.of_injective (fun p => (⟨_, killsIdeal_kPointsPullHom_mk U p⟩ :
      {y : WithConv (B →ₐ[k] k) | KillsIdeal k B U y}))
      (fun a b h => kPointsPullHom_mk_injective U (congrArg Subtype.val h))
  have : Finite ((B ⧸ U) →ₐ[k] k) := Finite.of_injective WithConv.toConv WithConv.toConv_injective
  have h1 := eq_one_of_finite_algHom_of_isDomain (k := k) (C := B ⧸ U) inferInstance
  intro x hx
  obtain ⟨p, rfl⟩ := exists_kPointsPullHom_mk_eq U hx
  rw [h1 p, map_one]

/-- `H/Z(H)` is reductive. -/
lemma reductive_quotient [IsDomain A] [IsDomain B]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (φ : B →ₐc[k] A)
    (hs : Function.Surjective (kPointsPullHom φ))
    (hker : ∀ g, kPointsPullHom φ g = 1 ↔ g ∈ Subgroup.center (WithConv (A →ₐ[k] k))) :
    IsReductive k ((Spec ↧B).asOver (Spec ↧k)) := by
  rw [isReductive_iff_unipotentRadical_trivial]
  obtain ⟨hD, hN, hU, -⟩ := unipotentRadical_spec (k := k) (A := B)
  have h := unip_trivial hred φ hs hker (unipotentRadicalIdeal k B)
    (fun g x hx => killsIdeal_conj_of_isNormal (unipotentRadicalIdeal k B) hN g hx)
    (isSolvable_of_isUnipotent hU)
  apply le_antisymm
  · intro a ha
    exact killsIdeal_one (k := k) (unipotentRadicalIdeal k B) a ha
  · intro a ha
    refine mem_of_forall_killsIdeal (k := k) _ fun g hg => ?_
    rw [h g hg]
    exact ha

/-- A multiple of a cocharacter of a torus exists as a cocharacter. -/
lemma cochar_mult (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) (m : ℕ) :
    ∃ c₂ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), ∀ t, cocharEval c₂ t = cocharEval c t ^ m := by
  obtain ⟨c₂, hc₂, hl⟩ := exists_cocharLatticeOf_eq I hT (m • cocharLatticeOf I c hc)
  obtain ⟨r, ⟨e⟩⟩ := isTorus_iff_exists_bialgEquiv.1 hT
  refine ⟨c₂, fun t => ?_⟩
  obtain ⟨p, hp, hp'⟩ := cochar_quot_point I c hc t
  obtain ⟨q, hq, hq'⟩ := cochar_quot_point I c₂ hc₂ t
  rw [← hp, ← hq, ← map_pow]
  congr 1
  apply WithConv.ofConv_injective
  apply algHom_ext_groupLike e
  intro x
  rw [hq', pow_groupLike, hp', hl]
  simp [mul_comm (m : ℤ), zpow_mul]

/-- Cocharacters of the image of a torus lift up to a positive multiple. -/
lemma lift_torus [IsDomain A] (φ : B →ₐc[k] A) (IT : Ideal A) [IT.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ IT)).asOver (Spec ↧k)))
    (IS : Ideal B) [IS.IsHopfIdeal k] (hIS : ∀ b, b ∈ IS ↔ φ b ∈ IT)
    (hS : IsTorus k ((Spec ↧(B ⧸ IS)).asOver (Spec ↧k)))
    (c₂ : Cocharacter k ((Spec ↧B).asOver (Spec ↧k))) (hc₂ : CocharFactorsThrough IS c₂) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      ∀ t, kPointsPullHom φ (cocharEval c t) = cocharEval c₂ t ^ n := by
  let f : B →ₐc[k] (A ⧸ IT) := (Bialgebra.Quotient.mkBialgHom IT).comp φ
  have hf : ∀ b, f b = Ideal.Quotient.mk IT (φ b) := fun b => rfl
  let fb : (B ⧸ IS) →ₐc[k] (A ⧸ IT) := quotLiftBialgHom IS f (fun a ha => by
    rw [hf]; exact Ideal.Quotient.eq_zero_iff_mem.2 ((hIS a).1 ha))
  have hfb : ∀ b, fb (Ideal.Quotient.mk IS b) = Ideal.Quotient.mk IT (φ b) := fun b => by
    simp only [fb, quotLiftBialgHom_mk, hf]
  have hinj : Function.Injective fb := by
    rw [injective_iff_map_eq_zero]
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hfb, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
    exact (hIS b).2
  obtain ⟨r, ⟨e⟩⟩ := exists_charLattice_addEquiv IT hT
  let F : CharLattice k IS →+ CharLattice k IT := MonoidHom.toAdditive (groupLikeMap fb)
  have hF : Function.Injective F := by
    intro x y h
    have h1 : groupLikeMap fb (Additive.toMul x) = groupLikeMap fb (Additive.toMul y) :=
      congrArg Additive.toMul h
    have h2 := congrArg GroupLike.val h1
    rw [groupLikeMap_val, groupLikeMap_val] at h2
    exact congrArg Additive.ofMul (GroupLike.ext (hinj h2))
  obtain ⟨n, hn, y, hy⟩ := extend_lattice F hF r e (cocharLatticeOf IS c₂ hc₂)
  obtain ⟨c, hc, hl⟩ := exists_cocharLatticeOf_eq IT hT y
  obtain ⟨r', ⟨e'⟩⟩ := isTorus_iff_exists_bialgEquiv.1 hS
  refine ⟨n, hn, c, fun t => ?_⟩
  obtain ⟨p, hp, hp'⟩ := cochar_quot_point IT c hc t
  obtain ⟨q, hq, hq'⟩ := cochar_quot_point IS c₂ hc₂ t
  have h1 : kPointsPullHom fb p = q ^ n := by
    apply WithConv.ofConv_injective
    apply algHom_ext_groupLike e'
    intro x
    rw [pow_groupLike, hq']
    change p.ofConv (fb (x : B ⧸ IS)) = _
    rw [← groupLikeMap_val, hp', hl]
    have := hy (Additive.ofMul x)
    change y (Additive.ofMul (groupLikeMap fb x)) = _ at this
    rw [this, mul_comm, zpow_mul]
    simp
  rw [← hp, ← hq, ← map_pow, ← h1]
  apply WithConv.ofConv_injective
  ext b
  change p.ofConv (Ideal.Quotient.mk IT (φ b)) = p.ofConv (fb (Ideal.Quotient.mk IS b))
  rw [hfb]

lemma center_mem_torus [IsDomain A] (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (IT : Ideal A) (hT : IsMaxTorusIdeal k A IT) (z : WithConv (A →ₐ[k] k))
    (hz : z ∈ Subgroup.center (WithConv (A →ₐ[k] k))) : KillsIdeal k A IT z := by
  have := hT.isHopfIdeal
  have := hT.isDomain
  exact (center_kPoints_eq_iInter_maximalTori hred z).1
    (fun x => (Subgroup.mem_center_iff.1 hz x).symm) IT hT.isTorus hT.forall_eq

/-- Every cocharacter of `H/Z(H)` has a positive multiple that lifts to `H`. -/
lemma levi_lift [IsDomain A] [IsDomain B]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (φ : B →ₐc[k] A)
    (hs : Function.Surjective (kPointsPullHom φ))
    (hker : ∀ g, kPointsPullHom φ g = 1 ↔ g ∈ Subgroup.center (WithConv (A →ₐ[k] k)))
    (c' : Cocharacter k ((Spec ↧B).asOver (Spec ↧k))) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      ∀ t, kPointsPullHom φ (cocharEval c t) = cocharEval c' t ^ n := by
  obtain ⟨T', hT', hle⟩ := IsLeviIdeal.exists_isMaxTorusIdeal_le (k := k) (A := B) ⟨c', rfl⟩
  have hc' := cocharFactorsThrough_of_dynamicLeviIdeal_le c' hT' hle
  have := hT'.isHopfIdeal
  have := hT'.isDomain
  obtain ⟨IT, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have := hT.isHopfIdeal
  have := hT.isDomain
  let f : B →ₐc[k] (A ⧸ IT) := (Bialgebra.Quotient.mkBialgHom IT).comp φ
  obtain ⟨IS, hISdef⟩ : ∃ IS, IS = RingHom.ker f.toAlgHom.toRingHom := ⟨_, rfl⟩
  have hISh : IS.IsHopfIdeal k := by rw [hISdef]; infer_instance
  have hISp : IS.IsPrime := by rw [hISdef]; exact RingHom.ker_isPrime _
  have hISd : IsDomain (B ⧸ IS) := (Ideal.Quotient.isDomain_iff_prime _).2 hISp
  have hIS : ∀ b, b ∈ IS ↔ φ b ∈ IT := fun b => by
    rw [hISdef, RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem (I := IT)]; rfl
  have hpt : ∀ y : WithConv (B →ₐ[k] k), KillsIdeal k B IS y →
      ∃ x, KillsIdeal k A IT x ∧ kPointsPullHom φ x = y := by
    intro y hy
    obtain ⟨g, hg⟩ := exists_kPointsPullHom_eq_of_killsIdeal_ker f (x := y) (by rw [hISdef] at hy; exact hy)
    exact ⟨_, killsIdeal_kPointsPullHom_mk IT g, hg⟩
  have hpt' : ∀ x, KillsIdeal k A IT x → KillsIdeal k B IS (kPointsPullHom φ x) :=
    fun x hx b hb => hx _ ((hIS b).1 hb)
  have hS : IsTorus k ((Spec ↧(B ⧸ IS)).asOver (Spec ↧k)) := by
    rw [isTorus_iff_isSplitTorus_of_isAlgClosed]
    apply isSplitTorus_of_comm_connected_semisimple
    · intro g h
      obtain ⟨x, hx, hx'⟩ := hpt _ (killsIdeal_kPointsPullHom_mk IS g)
      obtain ⟨y, hy, hy'⟩ := hpt _ (killsIdeal_kPointsPullHom_mk IS h)
      apply kPointsPullHom_mk_injective IS
      rw [map_mul, map_mul, ← hx', ← hy', ← map_mul, ← map_mul,
        mul_comm_of_killsIdeal_isTorus IT hT.isTorus hx hy]
    · intro g
      obtain ⟨x, hx, hx'⟩ := hpt _ (killsIdeal_kPointsPullHom_mk IS g)
      refine isSemisimplePoint_of_kPointsPullHom (Bialgebra.Quotient.mkBialgHom IS)
        Ideal.Quotient.mk_surjective ?_
      rw [← hx']
      exact isSemisimplePoint_kPointsPullHom φ (isSemisimplePoint_of_killsIdeal_isTorus IT hT.isTorus hx)
  obtain ⟨I1, h1h, h1d, h1T, h1le, h1max⟩ := exists_maximalTorus_le IS hS
  obtain ⟨g, hg⟩ := maximalTori_conjugate I1 h1T h1max T' hT'.isTorus hT'.forall_eq
  have hkc := (conj_hopfIdeal_properties (k := k) g T').choose_spec.2.2.1
  rw [hg] at hkc
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = cocharConj g c' := ⟨_, rfl⟩
  have hc1e : ∀ t, cocharEval c1 t = g * cocharEval c' t * g⁻¹ := fun t => by
    rw [hc1, cocharEval_cocharConj]
  have hc1k : ∀ t, KillsIdeal k B I1 (cocharEval c1 t) := fun t => by
    rw [hkc, hc1e]
    have e : g⁻¹ * (g * cocharEval c' t * g⁻¹) * g = cocharEval c' t := by group
    rw [e]
    exact (cocharFactorsThrough_iff_forall_cocharEval _ _).1 hc' t
  obtain ⟨r, ⟨eD⟩⟩ := isTorus_iff_exists_bialgEquiv.1 hT.isTorus
  obtain ⟨m, hm, hmc⟩ := exists_pow_central IT eD
  have hpow : ∀ y : WithConv (B →ₐ[k] k), KillsIdeal k B I1 y → KillsIdeal k B IS (y ^ m) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hs y
    have hnorm : ∀ x' : WithConv (A →ₐ[k] k), KillsIdeal k B I1 (kPointsPullHom φ x') →
        ∀ h, KillsIdeal k A IT h → KillsIdeal k A IT (x' * h * x'⁻¹) := by
      intro x' hx' h hh
      have hh' : KillsIdeal k B I1 (kPointsPullHom φ h) := fun b hb => hpt' h hh b (h1le hb)
      have hcm := mul_comm_of_killsIdeal_isTorus I1 h1T hx' hh'
      have hz : x' * h * x'⁻¹ * h⁻¹ ∈ Subgroup.center (WithConv (A →ₐ[k] k)) := by
        rw [← hker, map_mul, map_mul, map_mul, map_inv, map_inv, hcm]; group
      have := mul_mem ((mem_killSubgroup_iff IT _).2 (center_mem_torus hred IT hT _ hz))
        ((mem_killSubgroup_iff IT _).2 hh)
      rw [mem_killSubgroup_iff] at this
      simpa using this
    have hxi : KillsIdeal k B I1 (kPointsPullHom φ x⁻¹) := by
      rw [map_inv, ← mem_killSubgroup_iff]
      exact inv_mem ((mem_killSubgroup_iff _ _).2 hy)
    have h3 := hmc x (fun h hh => ⟨hnorm x hy h hh, by simpa using hnorm x⁻¹ hxi h hh⟩)
    have h4 := (centralizer_maximalTorus_kPoints_eq_self hred IT hT.isTorus hT.forall_eq (x ^ m)).1 h3
    rw [← map_pow]
    exact hpt' _ h4
  obtain ⟨c2, hc2⟩ := cochar_mult I1 h1T c1
    ((cocharFactorsThrough_iff_forall_cocharEval _ _).2 hc1k) m
  have hc2k : CocharFactorsThrough IS c2 := by
    rw [cocharFactorsThrough_iff_forall_cocharEval]
    intro t
    rw [hc2]
    exact hpow _ (hc1k t)
  obtain ⟨n, hn, c, hc⟩ := lift_torus φ IT hT.isTorus IS hIS hS c2 hc2k
  obtain ⟨g₀, hg₀⟩ := hs g
  refine ⟨m * n, Nat.mul_pos hm hn, cocharConj g₀⁻¹ c, fun t => ?_⟩
  have hgi : kPointsPullHom φ g₀⁻¹ = g⁻¹ := by rw [map_inv, hg₀]
  rw [cocharEval_cocharConj, map_mul, map_mul, map_inv (kPointsPullHom φ) g₀⁻¹, hgi, hc, hc2, hc1e,
    conj_pow, conj_pow, pow_mul]

  group

/-- Points of the Levi subgroups of `H` and of `H/Z(H)` attached to corresponding cocharacters. -/
lemma pts_levi_iff [IsDomain A] (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (φ : B →ₐc[k] A)
    (hker : ∀ g, kPointsPullHom φ g = 1 ↔ g ∈ Subgroup.center (WithConv (A →ₐ[k] k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (c' : Cocharacter k ((Spec ↧B).asOver (Spec ↧k)))
    (n : ℕ) (hn : 0 < n) (h : ∀ t, kPointsPullHom φ (cocharEval c t) = cocharEval c' t ^ n)
    (x : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (dynamicLeviIdeal k A c) x ↔ KillsIdeal k B (dynamicLeviIdeal k B c') (kPointsPullHom φ x) := by
  rw [killsIdeal_dynamicLeviIdeal_iff_commute, killsIdeal_dynamicLeviIdeal_iff_commute]
  constructor
  · intro H t
    obtain ⟨s, rfl⟩ := units_pow_surj n hn t
    rw [cocharEval_pow, ← h, ← map_mul, H, map_mul]
  · intro H
    refine commute_of_commute_mod_center hred c x fun t => ?_
    have h1 : kPointsPullHom φ x * cocharEval c' t ^ n = cocharEval c' t ^ n * kPointsPullHom φ x := by
      rw [← cocharEval_pow, H]
    rw [← hker, map_mul, map_mul, map_mul, map_inv, map_inv, h, h1]
    group



omit [Algebra.FiniteType k A] in
/-- The `k`-points of a torus are divisible. -/
lemma exists_pow_eq_of_killsIdeal_torus (J : Ideal A) [J.IsHopfIdeal k]
    (hJ : IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k))) (m : ℕ) (hm : 0 < m)
    (y : WithConv (A →ₐ[k] k)) (hy : KillsIdeal k A J y) :
    ∃ s : WithConv (A →ₐ[k] k), KillsIdeal k A J s ∧ s ^ m = y := by
  haveI : Module.Free ℤ (CharLattice k J) := free_charLattice J hJ
  let e := torusPointsEquiv J hJ
  let t : killSubgroup (k := k) J := ⟨y, (mem_killSubgroup_iff J y).2 hy⟩
  let ψ : CharLattice k J →ₗ[ℤ] Additive kˣ := (MonoidHom.toAdditiveRight (e t)).toIntLinearMap
  let f : Additive kˣ →ₗ[ℤ] Additive kˣ := (m : ℤ) • LinearMap.id
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨b, hb⟩ := zpow_surj_units k (n := (m : ℤ)) (by exact_mod_cast hm.ne') (Additive.toMul a)
    exact ⟨Additive.ofMul b, by
      change (m : ℤ) • Additive.ofMul b = a
      apply Additive.toMul.injective
      simpa using hb⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f ψ hf
  let h' : Multiplicative (CharLattice k J) →* kˣ :=
    AddMonoidHom.toMultiplicativeLeft h.toAddMonoidHom
  let s : killSubgroup (k := k) J := e.symm h'
  refine ⟨s.1, (mem_killSubgroup_iff J s.1).1 s.2, ?_⟩
  have : s ^ m = t := by
    apply e.injective
    rw [map_pow, MulEquiv.apply_symm_apply]
    apply MonoidHom.ext
    intro x
    have h2 : (m : ℤ) • h (Additive.ofMul x) = ψ (Additive.ofMul x) := LinearMap.congr_fun hh _
    have h3 := congrArg Additive.toMul h2
    rw [toMul_zsmul] at h3
    exact h3
  have := congrArg Subtype.val this
  simpa using this
end

end CentreQuotient

/-! ### Main API -/

section Main

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]

/-- `φ : B →ₐc[k] A` is the comorphism of a quotient map `π : H = Spec A → H' = Spec B` which is
injective on the level of rings (so `π` is dominant, and `H'` is the closure of the image), surjective
on `k`-points, with kernel exactly the centre `Z(H)(k)`. -/
structure IsCentreQuotient (φ : B →ₐc[k] A) : Prop where
  injective : Function.Injective φ
  surjective_kPoints : Function.Surjective (kPointsPullHom φ)
  kPointsPullHom_eq_one_iff : ∀ g : WithConv (A →ₐ[k] k),
    kPointsPullHom φ g = 1 ↔ g ∈ Subgroup.center (WithConv (A →ₐ[k] k))

theorem exists_isCentreQuotient (A : Type u) [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A] :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : IsDomain B) (φ : B →ₐc[k] A), IsCentreQuotient φ := by
  have hcen : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (centerIdeal k A) g ↔
      g ∈ Subgroup.center (WithConv (A →ₐ[k] k)) := by
    intro g
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h x
      exact comm_of_killsIdeal_centerIdeal h x
    · intro h
      have := (Ideal.Quotient.isDomain_iff_prime (⊥ : Ideal A)).2 Ideal.isPrime_bot
      refine (killsIdeal_centralizerIdeal_kPoints_iff k A ⊥ g).2 fun x _ => ?_
      rw [← h x]; group
  obtain ⟨B, i1, i2, i3, i4, φ, hi, hs, hker, -⟩ :=
    exists_affine_quotient_of_normal (k := k) (centerIdeal k A) (fun g h hh => by
      rw [comm_of_killsIdeal_centerIdeal hh g]
      have e : h * g * g⁻¹ = h := by group
      rw [e]; exact hh)
  have i5 : IsDomain B := hi.isDomain (φ : B →ₐ[k] A).toRingHom
  exact ⟨B, i1, i2, i3, i5, φ, ⟨hi, hs, fun g => (hker g).trans (hcen g)⟩⟩

namespace IsCentreQuotient

variable {φ : B →ₐc[k] A} (hq : IsCentreQuotient φ)

include hq in
/-- `H'` is connected: `B` is a domain. -/
theorem isDomain [IsDomain A] : IsDomain B :=
  hq.injective.isDomain (φ : B →ₐ[k] A).toRingHom

include hq in
/-- `H/Z(H)` is reductive. -/
theorem isReductive [IsDomain A] (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) :
    IsReductive k ((Spec ↧B).asOver (Spec ↧k)) := by
  haveI := hq.isDomain
  exact CentreQuotient.reductive_quotient hred φ hq.surjective_kPoints hq.kPointsPullHom_eq_one_iff

end IsCentreQuotient

/-! ### Images of closed subgroups -/

/-- The ideal of `B` cutting out the closure of the image `π(L)` of the closed subgroup `L` of
`H` cut out by `J`, where `π : H → H'` has comorphism `φ`. -/
def pushIdeal (φ : B →ₐc[k] A) (J : Ideal A) : Ideal B := Ideal.comap φ.toAlgHom.toRingHom J

lemma mem_pushIdeal {φ : B →ₐc[k] A} {J : Ideal A} {b : B} : b ∈ pushIdeal φ J ↔ φ b ∈ J :=
  Iff.rfl

lemma pushIdeal_mono (φ : B →ₐc[k] A) {J₁ J₂ : Ideal A} (h : J₁ ≤ J₂) :
    pushIdeal φ J₁ ≤ pushIdeal φ J₂ := Ideal.comap_mono h

lemma isHopfIdeal_pushIdeal (φ : B →ₐc[k] A) (J : Ideal A) [J.IsHopfIdeal k] :
    (pushIdeal φ J).IsHopfIdeal k := by
  have h : pushIdeal φ J =
      RingHom.ker ((Bialgebra.Quotient.mkBialgHom (R := k) J).comp φ).toAlgHom.toRingHom := by
    ext b
    rw [RingHom.mem_ker, mem_pushIdeal, ← Ideal.Quotient.eq_zero_iff_mem (I := J)]
    rfl
  rw [h]
  exact isHopfIdeal_ker_bialgHom _

lemma isPrime_pushIdeal (φ : B →ₐc[k] A) (J : Ideal A) [J.IsPrime] : (pushIdeal φ J).IsPrime :=
  Ideal.comap_isPrime _ _

lemma isDomain_quotient_pushIdeal (φ : B →ₐc[k] A) (J : Ideal A) [IsDomain (A ⧸ J)] :
    IsDomain (B ⧸ pushIdeal φ J) := by
  have : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).1 inferInstance
  have := isPrime_pushIdeal φ J
  exact (Ideal.Quotient.isDomain_iff_prime _).2 this

lemma killsIdeal_kPointsPullHom_pushIdeal (φ : B →ₐc[k] A) (J : Ideal A) {x : WithConv (A →ₐ[k] k)}
    (hx : KillsIdeal k A J x) : KillsIdeal k B (pushIdeal φ J) (kPointsPullHom φ x) :=
  fun b hb => hx _ hb

/-- The points of the image of a closed subgroup `L ≤ H` (for `A ⧸ J` reduced) are the images of the
points of `L`. -/
lemma exists_kPointsPullHom_eq_of_killsIdeal_pushIdeal [IsDomain A] (φ : B →ₐc[k] A) (J : Ideal A)
    [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] {y : WithConv (B →ₐ[k] k)}
    (hy : KillsIdeal k B (pushIdeal φ J) y) :
    ∃ x, KillsIdeal k A J x ∧ kPointsPullHom φ x = y := by
  let f : B →ₐc[k] (A ⧸ J) := (Bialgebra.Quotient.mkBialgHom (R := k) J).comp φ
  have hker : RingHom.ker f.toAlgHom.toRingHom = pushIdeal φ J := by
    ext b
    rw [RingHom.mem_ker, mem_pushIdeal, ← Ideal.Quotient.eq_zero_iff_mem (I := J)]
    rfl
  obtain ⟨g, hg⟩ := exists_kPointsPullHom_eq_of_killsIdeal_ker f (x := y) (by rw [hker]; exact hy)
  exact ⟨_, killsIdeal_kPointsPullHom_mk J g, hg⟩

namespace IsCentreQuotient

variable [IsDomain A] [IsDomain B] {φ : B →ₐc[k] A} (hq : IsCentreQuotient φ)

include hq in
lemma center_eq_ker : Subgroup.center (WithConv (A →ₐ[k] k)) = (kPointsPullHom φ).ker := by
  ext g; exact (hq.kPointsPullHom_eq_one_iff g).symm

include hq in
/-- `H(k) / Z(H)(k) ≃ H'(k)`. -/
noncomputable def quotientEquiv :
    WithConv (A →ₐ[k] k) ⧸ Subgroup.center (WithConv (A →ₐ[k] k)) ≃* WithConv (B →ₐ[k] k) :=
  (QuotientGroup.quotientMulEquivOfEq hq.center_eq_ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ hq.surjective_kPoints)

include hq in
lemma quotientEquiv_mk (x : WithConv (A →ₐ[k] k)) :
    hq.quotientEquiv (QuotientGroup.mk' _ x) = kPointsPullHom φ x := rfl

include hq in
/-- Points of the image of a closed subgroup containing the centre. -/
lemma killsIdeal_pushIdeal_kPointsPullHom_iff (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (hJ : ∀ z ∈ Subgroup.center (WithConv (A →ₐ[k] k)), KillsIdeal k A J z)
    (x : WithConv (A →ₐ[k] k)) :
    KillsIdeal k B (pushIdeal φ J) (kPointsPullHom φ x) ↔ KillsIdeal k A J x := by
  constructor
  · intro h
    obtain ⟨x₁, hx₁, hπ⟩ := exists_kPointsPullHom_eq_of_killsIdeal_pushIdeal φ J h
    have hz : x₁⁻¹ * x ∈ Subgroup.center (WithConv (A →ₐ[k] k)) := by
      rw [← hq.kPointsPullHom_eq_one_iff, map_mul, map_inv, hπ, inv_mul_cancel]
    have := mul_mem ((mem_killSubgroup_iff J _).2 hx₁) ((mem_killSubgroup_iff J _).2 (hJ _ hz))
    rw [mem_killSubgroup_iff] at this
    simpa using this
  · exact killsIdeal_kPointsPullHom_pushIdeal φ J


/-! ### The image of a maximal torus -/

include hq in
lemma center_killsIdeal_of_isMaxTorusIdeal
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (I : Ideal A)
    (hT : IsMaxTorusIdeal k A I) :
    ∀ z ∈ Subgroup.center (WithConv (A →ₐ[k] k)), KillsIdeal k A I z :=
  fun z hz => CentreQuotient.center_mem_torus hred I hT z hz

end IsCentreQuotient

instance isHopfIdeal_pushIdeal' (φ : B →ₐc[k] A) (J : Ideal A) [J.IsHopfIdeal k] :
    (pushIdeal φ J).IsHopfIdeal k := isHopfIdeal_pushIdeal φ J

instance isDomain_quotient_pushIdeal' (φ : B →ₐc[k] A) (J : Ideal A) [IsDomain (A ⧸ J)] :
    IsDomain (B ⧸ pushIdeal φ J) := isDomain_quotient_pushIdeal φ J

namespace IsCentreQuotient

variable [IsDomain A] [IsDomain B] {φ : B →ₐc[k] A} (hq : IsCentreQuotient φ)

include hq in
/-- The image of a maximal torus is a torus. -/
theorem isTorus_pushIdeal (I : Ideal A)
    [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) :
    IsTorus k ((Spec ↧(B ⧸ pushIdeal φ I)).asOver (Spec ↧k)) := by
  have hpt : ∀ y : WithConv (B →ₐ[k] k), KillsIdeal k B (pushIdeal φ I) y →
      ∃ x, KillsIdeal k A I x ∧ kPointsPullHom φ x = y :=
    fun y hy => exists_kPointsPullHom_eq_of_killsIdeal_pushIdeal φ I hy
  rw [isTorus_iff_isSplitTorus_of_isAlgClosed]
  apply isSplitTorus_of_comm_connected_semisimple
  · intro g h
    obtain ⟨x, hx, hx'⟩ := hpt _ (killsIdeal_kPointsPullHom_mk (pushIdeal φ I) g)
    obtain ⟨y, hy, hy'⟩ := hpt _ (killsIdeal_kPointsPullHom_mk (pushIdeal φ I) h)
    apply kPointsPullHom_mk_injective (pushIdeal φ I)
    rw [map_mul, map_mul, ← hx', ← hy', ← map_mul, ← map_mul,
      mul_comm_of_killsIdeal_isTorus I hT.isTorus hx hy]
  · intro g
    obtain ⟨x, hx, hx'⟩ := hpt _ (killsIdeal_kPointsPullHom_mk (pushIdeal φ I) g)
    refine isSemisimplePoint_of_kPointsPullHom (Bialgebra.Quotient.mkBialgHom (pushIdeal φ I))
      Ideal.Quotient.mk_surjective ?_
    rw [← hx']
    exact isSemisimplePoint_kPointsPullHom φ
      (isSemisimplePoint_of_killsIdeal_isTorus I hT.isTorus hx)

include hq in
/-- **The image `T' = π(T)` of a maximal torus `T` of `H` is a maximal torus of `H' = H/Z(H)`.** -/
theorem isMaxTorusIdeal_pushIdeal (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) :
    IsMaxTorusIdeal k B (pushIdeal φ I) := by
  have hS := hq.isTorus_pushIdeal I hT
  refine ⟨⟨inferInstance, inferInstance, hS⟩, fun J hJ hle => ?_⟩
  obtain ⟨hJh, hJd, hJT⟩ := hJ
  haveI := hJh
  haveI := hJd
  obtain ⟨r, ⟨eD⟩⟩ := isTorus_iff_exists_bialgEquiv.1 hT.isTorus
  obtain ⟨m, hm, hmc⟩ := CentreQuotient.exists_pow_central I eD
  have hpow : ∀ y : WithConv (B →ₐ[k] k), KillsIdeal k B J y →
      KillsIdeal k B (pushIdeal φ I) (y ^ m) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hq.surjective_kPoints y
    have hnorm : ∀ x' : WithConv (A →ₐ[k] k), KillsIdeal k B J (kPointsPullHom φ x') →
        ∀ h, KillsIdeal k A I h → KillsIdeal k A I (x' * h * x'⁻¹) := by
      intro x' hx' h hh
      have hh' : KillsIdeal k B J (kPointsPullHom φ h) := fun b hb =>
        (killsIdeal_kPointsPullHom_pushIdeal φ I hh) b (hle hb)
      have hcm := mul_comm_of_killsIdeal_isTorus J hJT hx' hh'
      have hz : x' * h * x'⁻¹ * h⁻¹ ∈ Subgroup.center (WithConv (A →ₐ[k] k)) := by
        rw [← hq.kPointsPullHom_eq_one_iff, map_mul, map_mul, map_mul, map_inv, map_inv, hcm]
        group
      have := mul_mem
        ((mem_killSubgroup_iff I _).2 (hq.center_killsIdeal_of_isMaxTorusIdeal hred I hT _ hz))
        ((mem_killSubgroup_iff I _).2 hh)
      rw [mem_killSubgroup_iff] at this
      simpa using this
    have hxi : KillsIdeal k B J (kPointsPullHom φ x⁻¹) := by
      rw [map_inv, ← mem_killSubgroup_iff]
      exact inv_mem ((mem_killSubgroup_iff _ _).2 hy)
    have h3 := hmc x (fun h hh => ⟨hnorm x hy h hh, by simpa using hnorm x⁻¹ hxi h hh⟩)
    have h4 := (centralizer_maximalTorus_kPoints_eq_self hred I hT.isTorus hT.forall_eq (x ^ m)).1 h3
    rw [← map_pow]
    exact killsIdeal_kPointsPullHom_pushIdeal φ I h4
  apply le_antisymm hle
  refine le_of_forall_killsIdeal (k := k) (pushIdeal φ I) J (fun y hy => ?_)
  obtain ⟨s, hs, rfl⟩ := CentreQuotient.exists_pow_eq_of_killsIdeal_torus J hJT m hm y hy
  exact hpow s hs

include hq in
/-- **The preimage of `T'(k)` is `T(k)`**: a point `x` of `H` maps into `T'(k) = π(T(k))` iff
`x ∈ T(k)`. -/
theorem killsIdeal_pushIdeal_kPointsPullHom_iff_torus
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    (x : WithConv (A →ₐ[k] k)) :
    KillsIdeal k B (pushIdeal φ I) (kPointsPullHom φ x) ↔ KillsIdeal k A I x :=
  hq.killsIdeal_pushIdeal_kPointsPullHom_iff I (hq.center_killsIdeal_of_isMaxTorusIdeal hred I hT) x

include hq in
/-- `T'(k) = π(T(k))`. -/
theorem killSubgroup_pushIdeal_eq_map
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) :
    killSubgroup (k := k) (pushIdeal φ I) = (killSubgroup (k := k) I).map (kPointsPullHom φ) := by
  ext y
  rw [mem_killSubgroup_iff, Subgroup.mem_map]
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := exists_kPointsPullHom_eq_of_killsIdeal_pushIdeal φ I hy
    exact ⟨x, (mem_killSubgroup_iff I x).2 hx, hxy⟩
  · rintro ⟨x, hx, rfl⟩
    exact killsIdeal_kPointsPullHom_pushIdeal φ I ((mem_killSubgroup_iff I x).1 hx)

/-! ### Levi subgroups -/

include hq in
/-- Every Levi subgroup of `H` contains the centre. -/
lemma center_killsIdeal_of_isLeviIdeal {J : Ideal A} (hJ : IsLeviIdeal k A J) :
    ∀ z ∈ Subgroup.center (WithConv (A →ₐ[k] k)), KillsIdeal k A J z := by
  obtain ⟨c, rfl⟩ := hJ
  intro z hz
  exact (killsIdeal_dynamicLeviIdeal_iff_commute c z).2 fun t =>
    Subgroup.mem_center_iff.1 hz (cocharEval c t)

include hq in
/-- Two closed subgroups (with connected quotients) of `H` and `H'` correspond under `π` as soon as
their points do. -/
lemma pushIdeal_eq_of_killsIdeal_iff (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (J' : Ideal B) [J'.IsHopfIdeal k] [IsDomain (B ⧸ J')]
    (h : ∀ x, KillsIdeal k A J x ↔ KillsIdeal k B J' (kPointsPullHom φ x)) :
    pushIdeal φ J = J' := by
  apply le_antisymm
  · refine le_of_forall_killsIdeal (k := k) (pushIdeal φ J) J' (fun y hy => ?_)
    obtain ⟨x, rfl⟩ := hq.surjective_kPoints y
    exact killsIdeal_kPointsPullHom_pushIdeal φ J ((h x).2 hy)
  · refine le_of_forall_killsIdeal (k := k) J' (pushIdeal φ J) (fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := exists_kPointsPullHom_eq_of_killsIdeal_pushIdeal φ J hy
    exact (h x).1 hx

include hq in
/-- **The image of a Levi subgroup is a Levi subgroup.** -/
theorem isLeviIdeal_pushIdeal (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {J : Ideal A} (hJ : IsLeviIdeal k A J) : IsLeviIdeal k B (pushIdeal φ J) := by
  obtain ⟨c, rfl⟩ := hJ
  obtain ⟨c', hc'⟩ := CentreQuotient.cochar_push φ c
  have hp := CentreQuotient.pts_levi_iff hred φ hq.kPointsPullHom_eq_one_iff c c' 1 one_pos
    (fun t => by rw [hc', pow_one])
  have hLc : IsLeviIdeal k A (dynamicLeviIdeal k A c) := ⟨c, rfl⟩
  have hLc' : IsLeviIdeal k B (dynamicLeviIdeal k B c') := ⟨c', rfl⟩
  haveI := hLc.isHopfIdeal
  haveI := hLc.isDomain
  haveI := hLc'.isHopfIdeal
  haveI := hLc'.isDomain
  exact ⟨c', hq.pushIdeal_eq_of_killsIdeal_iff _ _ hp⟩

include hq in
/-- **Every Levi subgroup of `H'` is the image of a Levi subgroup of `H`.** -/
theorem exists_isLeviIdeal_pushIdeal_eq (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {J' : Ideal B} (hJ' : IsLeviIdeal k B J') :
    ∃ J : Ideal A, IsLeviIdeal k A J ∧ pushIdeal φ J = J' := by
  obtain ⟨c', rfl⟩ := hJ'
  obtain ⟨n, hn, c, hc⟩ := CentreQuotient.levi_lift hred φ hq.surjective_kPoints
    hq.kPointsPullHom_eq_one_iff c'
  have hp := CentreQuotient.pts_levi_iff hred φ hq.kPointsPullHom_eq_one_iff c c' n hn hc
  have hLc : IsLeviIdeal k A (dynamicLeviIdeal k A c) := ⟨c, rfl⟩
  have hLc' : IsLeviIdeal k B (dynamicLeviIdeal k B c') := ⟨c', rfl⟩
  haveI := hLc.isHopfIdeal
  haveI := hLc.isDomain
  haveI := hLc'.isHopfIdeal
  haveI := hLc'.isDomain
  exact ⟨_, hLc, hq.pushIdeal_eq_of_killsIdeal_iff _ _ hp⟩

include hq in
/-- Points of the image of a Levi subgroup: `π⁻¹(π(L(k))) = L(k)`, as a statement about
`KillsIdeal`. -/
theorem killsIdeal_pushIdeal_kPointsPullHom_iff_levi {J : Ideal A} (hJ : IsLeviIdeal k A J)
    (x : WithConv (A →ₐ[k] k)) :
    KillsIdeal k B (pushIdeal φ J) (kPointsPullHom φ x) ↔ KillsIdeal k A J x := by
  haveI := hJ.isHopfIdeal
  haveI := hJ.isDomain
  exact hq.killsIdeal_pushIdeal_kPointsPullHom_iff J (hq.center_killsIdeal_of_isLeviIdeal hJ) x

include hq in
/-- `π(L(k)) = L'(k)` for `L' = π(L)`. -/
theorem killSubgroup_pushIdeal_eq_map_levi {J : Ideal A} [J.IsHopfIdeal k] (hJ : IsLeviIdeal k A J) :
    killSubgroup (k := k) (pushIdeal φ J) = (killSubgroup (k := k) J).map (kPointsPullHom φ) := by
  haveI := hJ.isDomain
  ext y
  rw [mem_killSubgroup_iff, Subgroup.mem_map]
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := exists_kPointsPullHom_eq_of_killsIdeal_pushIdeal φ J hy
    exact ⟨x, (mem_killSubgroup_iff J x).2 hx, hxy⟩
  · rintro ⟨x, hx, rfl⟩
    exact killsIdeal_kPointsPullHom_pushIdeal φ J ((mem_killSubgroup_iff J x).1 hx)

include hq in
/-- `π⁻¹(L'(k)) = L(k)` for `L' = π(L)`. -/
theorem comap_killSubgroup_pushIdeal_eq_levi {J : Ideal A} [J.IsHopfIdeal k] (hJ : IsLeviIdeal k A J) :
    (killSubgroup (k := k) (pushIdeal φ J)).comap (kPointsPullHom φ) = killSubgroup (k := k) J := by
  haveI := hJ.isDomain
  ext x
  rw [Subgroup.mem_comap, mem_killSubgroup_iff, mem_killSubgroup_iff]
  exact hq.killsIdeal_pushIdeal_kPointsPullHom_iff_levi hJ x

include hq in
/-- `J ↦ π(J)` is injective on Levi ideals. -/
theorem pushIdeal_injOn_levi {J₁ J₂ : Ideal A} (h₁ : IsLeviIdeal k A J₁) (h₂ : IsLeviIdeal k A J₂)
    (h : pushIdeal φ J₁ = pushIdeal φ J₂) : J₁ = J₂ := by
  haveI := h₁.isHopfIdeal
  haveI := h₁.isDomain
  haveI := h₂.isHopfIdeal
  haveI := h₂.isDomain
  have key : ∀ x, KillsIdeal k A J₁ x ↔ KillsIdeal k A J₂ x := fun x => by
    rw [← hq.killsIdeal_pushIdeal_kPointsPullHom_iff_levi h₁,
      ← hq.killsIdeal_pushIdeal_kPointsPullHom_iff_levi h₂, h]
  exact le_antisymm
    (le_of_forall_killsIdeal (k := k) J₁ J₂ fun x hx => (key x).2 hx)
    (le_of_forall_killsIdeal (k := k) J₂ J₁ fun x hx => (key x).1 hx)

include hq in
/-- A Levi subgroup is proper iff its image is proper: `π(L) = H'` iff `L = H`. -/
theorem pushIdeal_eq_bot_iff {J : Ideal A} (hJ : IsLeviIdeal k A J) :
    pushIdeal φ J = ⊥ ↔ J = ⊥ := by
  haveI := hJ.isHopfIdeal
  haveI := hJ.isDomain
  constructor
  · intro h
    refine le_antisymm (le_of_forall_killsIdeal (k := k) J ⊥ fun x _ => ?_) bot_le
    rw [← hq.killsIdeal_pushIdeal_kPointsPullHom_iff_levi hJ, h]
    intro a ha
    rw [Ideal.mem_bot.1 ha, map_zero]
  · rintro rfl
    apply le_antisymm _ bot_le
    intro b hb
    rw [Ideal.mem_bot]
    apply hq.injective
    rw [map_zero]
    exact Ideal.mem_bot.1 hb

include hq in
/-- On points: `L(k) = H(k)` iff `L'(k) = H'(k)`. -/
theorem killSubgroup_pushIdeal_eq_top_iff {J : Ideal A} [J.IsHopfIdeal k] (hJ : IsLeviIdeal k A J) :
    killSubgroup (k := k) (pushIdeal φ J) = ⊤ ↔ killSubgroup (k := k) J = ⊤ := by
  constructor
  · intro h
    rw [← comap_killSubgroup_pushIdeal_eq_levi hq hJ, h, Subgroup.comap_top]
  · intro h
    rw [killSubgroup_pushIdeal_eq_map_levi hq hJ, h, Subgroup.map_top_of_surjective _ hq.surjective_kPoints]

include hq in
/-- **Levi subgroups of `H` and `H'` correspond**: `L ↦ π(L)` (with inverse `L' ↦ π⁻¹(L')`) is a
bijection between the Levi ideals of `A` and of `B`. -/
noncomputable def leviIdealEquiv (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) :
    {J : Ideal A // IsLeviIdeal k A J} ≃ {J' : Ideal B // IsLeviIdeal k B J'} :=
  Equiv.ofBijective (fun J => ⟨pushIdeal φ J.1, hq.isLeviIdeal_pushIdeal hred J.2⟩)
    ⟨fun J₁ J₂ h => Subtype.ext
        (hq.pushIdeal_injOn_levi J₁.2 J₂.2 (congrArg Subtype.val h)),
      fun J' => by
        obtain ⟨J, hJ, e⟩ := hq.exists_isLeviIdeal_pushIdeal_eq hred J'.2
        exact ⟨⟨J, hJ⟩, Subtype.ext e⟩⟩

include hq in
lemma leviIdealEquiv_apply (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (J : {J : Ideal A // IsLeviIdeal k A J}) :
    (hq.leviIdealEquiv hred J).1 = pushIdeal φ J.1 := rfl

include hq in
/-- The inverse of `leviIdealEquiv` is `L' ↦ π⁻¹(L')`, on points. -/
lemma killsIdeal_leviIdealEquiv_symm_iff (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (J' : {J' : Ideal B // IsLeviIdeal k B J'}) (x : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A ((hq.leviIdealEquiv hred).symm J').1 x ↔ KillsIdeal k B J'.1 (kPointsPullHom φ x) := by
  have h := hq.killsIdeal_pushIdeal_kPointsPullHom_iff_levi ((hq.leviIdealEquiv hred).symm J').2 x
  rw [← h]
  have e : pushIdeal φ ((hq.leviIdealEquiv hred).symm J').1 = J'.1 :=
    congrArg Subtype.val ((hq.leviIdealEquiv hred).apply_symm_apply J')
  rw [e]

/-! ### Normalisers of Levi subgroups -/

include hq in
/-- **`π⁻¹(N_{H'}(π L)(k)) = N_H(L)(k)`.** -/
theorem comap_leviNormalizer_pushIdeal {J : Ideal A} (hJ : IsLeviIdeal k A J) :
    (leviNormalizer k (pushIdeal φ J)).comap (kPointsPullHom φ) = leviNormalizer k J := by
  haveI := hJ.isHopfIdeal
  haveI := hJ.isDomain
  have iff : ∀ x, KillsIdeal k A J x ↔ KillsIdeal k B (pushIdeal φ J) (kPointsPullHom φ x) :=
    fun x => (hq.killsIdeal_pushIdeal_kPointsPullHom_iff_levi hJ x).symm
  ext g
  rw [Subgroup.mem_comap, mem_leviNormalizer_iff_points, mem_leviNormalizer_iff_points]
  constructor
  · intro h x
    rw [iff x, iff (g⁻¹ * x * g), map_mul, map_mul, map_inv]
    exact h _
  · intro h y
    obtain ⟨x, rfl⟩ := hq.surjective_kPoints y
    have := h x
    rw [iff x, iff (g⁻¹ * x * g), map_mul, map_mul, map_inv] at this
    exact this

include hq in
/-- **`π(N_H(L)(k)) = N_{H'}(π L)(k)`.** -/
theorem map_leviNormalizer_pushIdeal {J : Ideal A} (hJ : IsLeviIdeal k A J) :
    (leviNormalizer k J).map (kPointsPullHom φ) = leviNormalizer k (pushIdeal φ J) := by
  rw [← hq.comap_leviNormalizer_pushIdeal hJ]
  exact Subgroup.map_comap_eq_self_of_surjective hq.surjective_kPoints _

include hq in
/-- The centre lies in every normaliser of a Levi subgroup. -/
theorem center_le_leviNormalizer {J : Ideal A} (hJ : IsLeviIdeal k A J) :
    Subgroup.center (WithConv (A →ₐ[k] k)) ≤ leviNormalizer k J := by
  haveI := hJ.isHopfIdeal
  haveI := hJ.isDomain
  intro z hz
  rw [mem_leviNormalizer_iff_points]
  intro x
  have : z⁻¹ * x * z = x := by
    rw [mul_assoc, Subgroup.mem_center_iff.1 hz x, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [this]

end IsCentreQuotient

end Main

section RootDatumTransfer

variable {κ κ' X X' Y Y' : Type*} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y]
  [AddCommGroup Y']

/-- A correspondence between two root data: a bijection of the index sets and an injection
`f : X' → X` of the character lattices carrying roots to roots, and such that the coroots of `P'`
are the restrictions along `f` of the coroots of `P`. -/
structure RootDatumCorrespondence (P : RootDatum κ X Y) (P' : RootDatum κ' X' Y') where
  e : κ' ≃ κ
  f : X' →+ X
  injective : Function.Injective f
  root_eq : ∀ i, f (P'.root i) = P.root (e i)
  coroot_eq : ∀ i x, P'.toLinearMap x (P'.coroot i) = P.toLinearMap (f x) (P.coroot (e i))

variable {P : RootDatum κ X Y} {P' : RootDatum κ' X' Y'}

namespace RootDatumCorrespondence

variable (c : RootDatumCorrespondence P P')

lemma pairing_eq (i j : κ') : P'.pairing i j = P.pairing (c.e i) (c.e j) := by
  rw [RootPairing.pairing, RootPairing.pairing, c.coroot_eq, c.root_eq]

lemma pairingIn_eq (i j : κ') : P'.pairingIn ℤ i j = P.pairingIn ℤ (c.e i) (c.e j) := by
  have h1 : P'.pairingIn ℤ i j = P'.pairing i j := P'.algebraMap_pairingIn ℤ i j
  have h2 : P.pairingIn ℤ (c.e i) (c.e j) = P.pairing (c.e i) (c.e j) :=
    P.algebraMap_pairingIn ℤ _ _
  rw [h1, h2, c.pairing_eq]

/-- If `y` lies in the coroot span of `P` and kills every root, then `y = 0`. -/
lemma eq_zero_of_mem_corootSpan_of_forall_root [Finite κ] (P : RootDatum κ X Y) {y : Y}
    (hy : y ∈ P.corootSpan ℤ) (h : ∀ i, P.toLinearMap (P.root i) y = 0) : y = 0 := by
  have : Fintype κ := Fintype.ofFinite κ
  have hker : y ∈ LinearMap.ker P.CorootForm := by
    rw [LinearMap.mem_ker]
    ext z
    rw [RootPairing.corootForm_apply_apply]
    simp [RootPairing.root', h]
  exact (Submodule.disjoint_def.1 P.disjoint_corootSpan_ker_corootForm) y hy hker

/-- **A base of `P'` is carried to a base of `P`.** -/
theorem exists_base [Finite κ] [Finite κ'] (b' : P'.Base) :
    ∃ b : P.Base, b.support = b'.support.map c.e.toEmbedding := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let s : Finset κ := b'.support.map c.e.toEmbedding
  have hcoe : (s : Set κ) = c.e '' b'.support := by simp [s]
  have h₀ : LinearIndepOn ℤ P.root (s : Set κ) := by
    rw [hcoe]
    refine LinearIndepOn.image_of_comp c.e P.root ?_
    have := b'.linearIndepOn_root.map' c.f.toIntLinearMap (LinearMap.ker_eq_bot.2 c.injective)
    have e1 : (fun x : (b'.support : Set κ') => P.root (c.e x.1)) =
        c.f.toIntLinearMap ∘ fun x : (b'.support : Set κ') => P'.root x.1 := by
      funext x
      simp [c.root_eq]
    refine (?_ : LinearIndependent ℤ (fun x : (b'.support : Set κ') => P.root (c.e x.1)))
    rw [e1]
    exact this
  have h₁ : Set.Pairwise (s : Set κ) fun i j => P.pairingIn ℤ i j ≤ 0 := by
    intro i hi j hj hij
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.1 hj
    change P.pairingIn ℤ (c.e i') (c.e j') ≤ 0
    rw [← c.pairingIn_eq]
    exact b'.pairingIn_le_zero_of_ne (fun h => hij (by rw [h])) hi' hj'
  have h₃ : ∀ i, P.root i ∈ Submodule.span ℤ (P.root '' (s : Set κ)) := by
    intro i
    obtain ⟨i', rfl⟩ := c.e.surjective i
    rw [← c.root_eq]
    have key : ∀ w ∈ Submodule.span ℤ (P'.root '' (b'.support : Set κ')),
        c.f w ∈ Submodule.span ℤ (P.root '' (s : Set κ)) := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, hj, rfl⟩
        rw [c.root_eq]
        exact Submodule.subset_span ⟨c.e j, by simp [s, hj], rfl⟩
      · simp
      · intro x y _ _ hx hy
        rw [map_add]; exact add_mem hx hy
      · intro n x _ hx
        rw [map_zsmul]; exact Submodule.smul_mem _ n hx
    exact key _ (b'.root_mem_span_int i')
  have h₂ : ∀ i, P.coroot i ∈ Submodule.span ℤ (P.coroot '' (s : Set κ)) := by
    intro i
    obtain ⟨i', rfl⟩ := c.e.surjective i
    let S := Submodule.span ℤ (P.coroot '' (s : Set κ))
    have key : ∀ w ∈ Submodule.span ℤ (P'.coroot '' (b'.support : Set κ')),
        ∃ z ∈ S, ∀ x', P'.toLinearMap x' w = P.toLinearMap (c.f x') z := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, hj, rfl⟩
        exact ⟨P.coroot (c.e j), Submodule.subset_span ⟨c.e j, by simp [s, hj], rfl⟩,
          fun x' => c.coroot_eq j x'⟩
      · exact ⟨0, S.zero_mem, fun x' => by simp⟩
      · rintro x y _ _ ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩
        exact ⟨z₁ + z₂, S.add_mem hz₁ hz₂, fun x' => by rw [map_add, map_add, h₁, h₂]⟩
      · rintro n x _ ⟨z, hz, h⟩
        exact ⟨n • z, S.smul_mem n hz, fun x' => by rw [map_zsmul, map_zsmul, h]⟩
    obtain ⟨z, hz, hzx⟩ := key _ (b'.coroot_mem_span_int i')
    have hy : P.coroot (c.e i') - z = 0 := by
      refine eq_zero_of_mem_corootSpan_of_forall_root P (sub_mem ?_ ?_) (fun j => ?_)
      · exact Submodule.subset_span ⟨c.e i', rfl⟩
      · exact Submodule.span_mono (Set.image_subset_range _ _) hz
      · obtain ⟨j', rfl⟩ := c.e.surjective j
        rw [← c.root_eq, map_sub, ← hzx, ← c.coroot_eq, sub_self]
    exact sub_eq_zero.1 hy ▸ hz
  exact ⟨RootPairing.Base.mkOfPairwiseLEZero P h₀ h₁ h₂ h₃, rfl⟩

end RootDatumCorrespondence

/-- Bases with the same Cartan matrix (up to a bijection of the supports) have the same
irreducible components, with the same Dynkin types. -/
theorem exists_compDynkinType_eq [Finite κ] [Finite κ'] (b : P.Base) (b' : P'.Base)
    (r : b'.support ≃ b.support)
    (hr : ∀ i j, b.cartanMatrix (r i) (r j) = b'.cartanMatrix i j) (C' : Component b') :
    ∃ C : Component b, compDynkinType b C = compDynkinType b' C' := by
  classical
  have hrel : ∀ i j, cartanRel b (r i) (r j) ↔ cartanRel b' i j := by
    intro i j
    constructor
    · intro h
      have := Relation.ReflTransGen.lift (p := fun u v : b'.support => b'.cartanMatrix u v ≠ 0)
        r.symm (fun u v huv => by
          have := hr (r.symm u) (r.symm v)
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
          change b'.cartanMatrix (r.symm u) (r.symm v) ≠ 0
          rw [← this]; exact huv) _ _ h
      simp only [Function.onFun, Equiv.symm_apply_apply] at this
      exact this
    · intro h
      exact Relation.ReflTransGen.lift (p := fun u v : b.support => b.cartanMatrix u v ≠ 0)
        r (fun u v huv => by
          change b.cartanMatrix (r u) (r v) ≠ 0
          rw [hr]; exact huv) _ _ h
  obtain ⟨i0, rfl⟩ := Quotient.exists_rep C'
  refine ⟨Quotient.mk (cartanSetoid b) (r i0), ?_⟩
  let ρ : compSupport b' (Quotient.mk (cartanSetoid b') i0) ≃
      compSupport b (Quotient.mk (cartanSetoid b) (r i0)) :=
    { toFun := fun i => ⟨r i.1, Quotient.sound ((hrel _ _).2 (Quotient.exact i.2))⟩
      invFun := fun j => ⟨r.symm j.1, Quotient.sound ((hrel _ _).1 (by
        have h := Quotient.exact j.2
        change cartanRel b j.1 (r i0) at h
        simpa using h))⟩
      left_inv := fun i => Subtype.ext (by simp)
      right_inv := fun j => Subtype.ext (by simp) }
  set t := compDynkinType b (Quotient.mk (cartanSetoid b) (r i0)) with ht
  set t' := compDynkinType b' (Quotient.mk (cartanSetoid b') i0) with ht'
  let E := compEquiv b (Quotient.mk (cartanSetoid b) (r i0))
  let E' := compEquiv b' (Quotient.mk (cartanSetoid b') i0)
  refine SimpleDynkinType.eq_of_cartanMatrix_submatrix_eq
    (compDynkinType_isCanonical b _) (compDynkinType_isCanonical b' _)
    (E.trans (ρ.symm.trans E'.symm)) ?_
  ext x y
  have h1 := congrFun (congrFun (compCartan_submatrix_compEquiv b' (Quotient.mk (cartanSetoid b') i0))
    (E'.symm (ρ.symm (E x)))) (E'.symm (ρ.symm (E y)))
  have h2 := congrFun (congrFun (compCartan_submatrix_compEquiv b (Quotient.mk (cartanSetoid b) (r i0))) x) y
  simp only [Matrix.submatrix_apply, Equiv.trans_apply] at h1 h2 ⊢
  have e1 : ∀ w, compEquiv b' (Quotient.mk (cartanSetoid b') i0) (E'.symm w) = w :=
    fun w => E'.apply_symm_apply w
  rw [e1, e1] at h1
  rw [← h1, ← h2]
  simp only [compCartan, Matrix.submatrix_apply]
  have := hr (r.symm (E x).1) (r.symm (E y).1)
  simp only [Equiv.apply_symm_apply] at this
  exact this.symm

/-- **Very good characteristic descends along a root-datum correspondence.** -/
theorem isVeryGoodCharRootDatum_of_correspondence [Finite κ] [Finite κ'] [P.IsReduced]
    [P'.IsReduced] (c : RootDatumCorrespondence P P') {p : ℕ}
    (h : IsVeryGoodCharRootDatum P p) : IsVeryGoodCharRootDatum P' p := by
  classical
  have key : ∀ (b' : P'.Base) (C' : Component b'), ∃ (b : P.Base) (C : Component b),
      compDynkinType b C = compDynkinType b' C' := by
    intro b' C'
    obtain ⟨b, hb⟩ := c.exists_base b'
    let r : b'.support ≃ b.support :=
      { toFun := fun i => ⟨c.e i.1, by rw [hb]; exact Finset.mem_map_of_mem _ i.2⟩
        invFun := fun j => ⟨c.e.symm j.1, by
          have h3 : j.1 ∈ Finset.map c.e.toEmbedding b'.support := hb ▸ j.2
          obtain ⟨i, hi, hij⟩ := Finset.mem_map.1 h3
          have : c.e.symm j.1 = i := by rw [← hij]; simp
          rw [this]; exact hi⟩
        left_inv := fun i => Subtype.ext (by simp)
        right_inv := fun j => Subtype.ext (by simp) }
    have hr : ∀ i j, b.cartanMatrix (r i) (r j) = b'.cartanMatrix i j := by
      intro i j
      exact (c.pairingIn_eq i.1 j.1).symm
    obtain ⟨C, hC⟩ := exists_compDynkinType_eq b b' r hr C'
    exact ⟨b, C, hC⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, b', C', j, hj⟩
    obtain ⟨b, C, hC⟩ := key b' C'
    have hbad' : (compDynkinType b' C').IsBadPrime p := (comp_isBadPrime_iff b' C' hp).1 ⟨j, hj⟩
    rw [← hC] at hbad'
    obtain ⟨j', hj'⟩ := (comp_isBadPrime_iff b C hp).2 hbad'
    exact h.1 ⟨hp, b, C, j', hj'⟩
  · rcases h.2 with h0 | h2
    · exact Or.inl h0
    · refine Or.inr fun b' C' => ?_
      obtain ⟨b, C, hC⟩ := key b' C'
      rw [← hC]
      exact h2 b C

end RootDatumTransfer


section GroupLevel

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [IsDomain B]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (J : Ideal B) [J.IsHopfIdeal k] [IsDomain (B ⧸ J)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable (hredB : IsReductive k ((Spec ↧B).asOver (Spec ↧k))) (hTB : IsMaxTorusIdeal k B J)

/-- **Very good characteristic descends along a root-datum correspondence of groups.**
If the root datum of `(H', T')` is obtained from that of `(H, T)` by a `RootDatumCorrespondence`
(a bijection of roots, and an injection `X(T') → X(T)` of character lattices carrying roots to
roots and compatible with coroots), then every very good prime of `(H, T)` is very good for
`(H', T')`. For `H' = H/Z(H)` the existence of such a correspondence requires the quotient map to
be separable; it is not derivable from the point-level `IsCentreQuotient`. -/
theorem isVeryGoodCharGroup_of_rootDatumCorrespondence
    (c : RootDatumCorrespondence (reductiveRootDatum I hred hT)
      (reductiveRootDatum J hredB hTB)) {p : ℕ}
    (h : IsVeryGoodCharGroup I hred hT p) : IsVeryGoodCharGroup J hredB hTB p := by
  letI := finite_rootSet_subtype I hT
  letI := isReduced_reductiveRootDatum I hred hT
  letI := finite_rootSet_subtype J hTB
  letI := isReduced_reductiveRootDatum J hredB hTB
  exact isVeryGoodCharRootDatum_of_correspondence c h

end GroupLevel

end GroupScheme
end AlgebraicGeometry
