import Papers.OnRelativeCompleteReducibility.Parabolics.JointWeights

/-!
# Splitting an allowed parabolic using two weights

Let P(c) ≤ P(d), with c and d commuting. Provided P(d) is larger than
its Levi, a positive integral combination mc − nd gives a strictly
larger parabolic whose intersection with P(d) is P(c). Only G needs to
be reductive. Connectedness is unnecessary for this step.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

/-- Choose the smallest ratio w/v with v positive. Clear denominators to
stay in the integral cocharacter lattice. -/
theorem exists_supporting_weights {α : Type*} (S : Finset α) (w v : α → ℤ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (h0 : ∀ x ∈ S, 0 < v x → 0 < w x)
    (hv : ∃ x ∈ S, 0 < v x) :
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ (∀ x ∈ S, n * v x ≤ m * w x) ∧
      ∃ x ∈ S, 0 < w x ∧ n * v x = m * w x := by
  let s := S.filter fun x => 0 < v x
  obtain ⟨x, hx, hp⟩ := hv
  obtain ⟨y, hy, hmin⟩ := s.exists_min_image (fun a => (w a : ℚ) / v a)
    ⟨x, Finset.mem_filter.mpr ⟨hx, hp⟩⟩
  obtain ⟨hys, hyv⟩ := Finset.mem_filter.mp hy
  have hyw := h0 y hys hyv
  refine ⟨v y, w y, hyv, hyw, ?_, y, hys, hyw, mul_comm _ _⟩
  intro z hz
  by_cases hvz : 0 < v z
  · have hm := (div_le_div_iff₀ (by exact_mod_cast hyv : (0 : ℚ) < v y)
      (by exact_mod_cast hvz : (0 : ℚ) < v z)).mp
      (hmin z (Finset.mem_filter.mpr ⟨hz, hvz⟩))
    rw [mul_comm (v y)]
    exact_mod_cast hm
  · exact (mul_nonpos_of_nonneg_of_nonpos hyw.le (le_of_not_gt hvz)).trans
      (mul_nonneg hyv.le (hw z hz))

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {c d : Cocharacter k (Spec[k] A)} {a : A} {i j : ℤ}

/-- A weight-zero function takes the same value at a point and at its
limit. Thus if it is nonzero somewhere on P(c), its weight for any d
centralising L(c) is also zero. -/
theorem IsConjugationWeight.zero_of_levi_le (hc : IsConjugationWeight c i a)
    (hd : IsConjugationWeight d j a) (hl : dynamicLevi k A c ≤ dynamicLevi k A d)
    {g : WithConv (A →ₐ[k] k)} (hg : Spec.mapMulEquiv g ∈ dynamicParabolic k A c)
    (ha : g.ofConv a ≠ 0) (hi : i = 0) : j = 0 := by
  subst i
  obtain ⟨x, hx, he⟩ := CommutingCocharacters.limitMap_mapMulEquiv k A c g
    ((mem_dynamicParabolic_mapMulEquiv_iff k A c g).mp hg)
  have hxl : Spec.mapMulEquiv x ∈ dynamicLevi k A d := by
    rw [← he]
    exact hl (limitMap_mem_dynamicLevi k A c _)
  rw [mem_dynamicLevi_mapMulEquiv_iff, mem_leviSubgroup_iff] at hxl
  by_contra hj
  have hh := hxl a j hj
  rw [show dynCoeff k d j a = a from hd, hx, show dynCoeff k c 0 a = a from hc] at hh
  exact ha hh

variable [IsAlgClosed k] {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- If a larger parabolic is strictly larger than its Levi, the smaller
parabolic cannot be contained in that Levi. -/
theorem dynamicParabolic_not_le_levi_of_le (hG : IsReductive k (Spec[k] A))
    (h : dynamicParabolic k A c ≤ dynamicParabolic k A d)
    (hd : ¬ dynamicParabolic k A d ≤ dynamicLevi k A d) :
    ¬ dynamicParabolic k A c ≤ dynamicLevi k A d := by
  intro hl
  apply hd
  exact (dynamicParabolic_le_iff d).mpr
    ⟨le_rfl, (BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ h).trans hl⟩

/-- On generators that are nonzero somewhere on P(c), all weights
for c and d are nonnegative. The minimum ratio gives a new nonnegative
weight that vanishes at a generator of strictly positive c-weight. -/
theorem exists_supporting_combination (hG : IsReductive k (Spec[k] A))
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d)
    (h : dynamicParabolic k A c ≤ dynamicParabolic k A d)
    (hne : ¬ dynamicParabolic k A d ≤ dynamicLevi k A d)
    {S : Finset A} (hS : Algebra.adjoin k (S : Set A) = ⊤)
    {w v : A → ℤ} (hcw : ∀ x ∈ S, IsConjugationWeight c (w x) x)
    (hdv : ∀ x ∈ S, IsConjugationWeight d (v x) x) :
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧
      (∀ g : WithConv (A →ₐ[k] k), Spec.mapMulEquiv g ∈ dynamicParabolic k A c →
        ∀ x ∈ S, g.ofConv x ≠ 0 → n * v x ≤ m * w x) ∧
      ∃ (g : WithConv (A →ₐ[k] k)) (x : A), Spec.mapMulEquiv g ∈ dynamicParabolic k A c ∧
        x ∈ S ∧ g.ofConv x ≠ 0 ∧ 0 < w x ∧ n * v x = m * w x := by
  classical
  let active (x : A) := ∃ g : WithConv (A →ₐ[k] k),
    Spec.mapMulEquiv g ∈ dynamicParabolic k A c ∧ g.ofConv x ≠ 0
  let T := S.filter active
  have hw (x : A) (hx : x ∈ T) : 0 ≤ w x := by
    obtain ⟨hs, g, hg, hn⟩ := Finset.mem_filter.mp hx
    exact (mem_dynamicParabolic_iff_weights hS hcw g).mp hg x hs hn
  have h0 (x : A) (hx : x ∈ T) (hv : 0 < v x) : 0 < w x := by
    refine (hw x hx).lt_of_ne ?_
    obtain ⟨hs, g, hg, hn⟩ := Finset.mem_filter.mp hx
    exact fun he => hv.ne' ((hcw x hs).zero_of_levi_le (hdv x hs)
      (dynamicLevi_le_of_dynamicParabolic_le hG hd h) hg hn he.symm)
  have hv : ∃ x ∈ T, 0 < v x := by
    by_contra! hn
    apply dynamicParabolic_not_le_levi_of_le hG h hne
    intro y hy
    obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective y
    apply (mem_dynamicLevi_iff_weights hS hdv g).mpr
    intro x hx ha
    exact le_antisymm (hn x (Finset.mem_filter.mpr ⟨hx, g, hy, ha⟩))
      ((mem_dynamicParabolic_iff_weights hS hdv g).mp (h hy) x hx ha)
  obtain ⟨m, n, hm, hn, hb, x, hx, hwx, he⟩ := exists_supporting_weights T w v hw h0 hv
  obtain ⟨hs, g, hg, ha⟩ := Finset.mem_filter.mp hx
  exact ⟨m, n, hm, hn, fun z hz a hs hua => hb a (Finset.mem_filter.mpr ⟨hs, z, hz, hua⟩),
    g, x, hg, hs, ha, hwx, he⟩

/-- Split P(b) using a positive integral combination mb − nf. The second
parabolic is always strictly larger than P(b). When P(f) > P(b),
both factors are strictly larger and proper. -/
theorem exists_relative_parabolic_split (hG : IsReductive k (Spec[k] A))
    (b f : Cocharacter k K.carrier)
    (hf : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k b)) (K.cocharacter k f))
    (h : dynamicParabolic k A (K.cocharacter k b) ≤ dynamicParabolic k A (K.cocharacter k f))
    (hne : ¬ dynamicParabolic k A (K.cocharacter k f) ≤ dynamicLevi k A (K.cocharacter k f)) :
    ∃ (u : Cocharacter k K.carrier) (m n : ℤ), 0 < m ∧ 0 < n ∧
      (∀ t : kˣ, cocharEval (k := k) (K.cocharacter k u) t =
         cocharEval (k := k) (K.cocharacter k b) (t ^ m) *
         cocharEval (k := k) (K.cocharacter k f) (t ^ (-n))) ∧
      dynamicParabolic k A (K.cocharacter k b) < dynamicParabolic k A (K.cocharacter k u) ∧
      dynamicParabolic k A (K.cocharacter k b) =
        dynamicParabolic k A (K.cocharacter k f) ⊓ dynamicParabolic k A (K.cocharacter k u) := by
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  obtain ⟨S, w, v, hS, hw, hv⟩ := exists_joint_generators hf
  obtain ⟨m, n, hm, hn, hb, g, x, hg, hx, ha, hwx, he⟩ :=
    exists_supporting_combination hG hf h hne hS hw hv
  obtain ⟨u, hu, heval⟩ := exists_relative_cocharacter_combination b f hf m (-n)
  let y (a : A) := m * w a + -n * v a
  have hy : ∀ a ∈ S, IsConjugationWeight (K.cocharacter k u) (y a) a :=
    fun a hs => (hw a hs).combine (hv a hs) heval
  have hle : dynamicParabolic k A (K.cocharacter k b) ≤
      dynamicParabolic k A (K.cocharacter k u) := by
    intro z hz
    obtain ⟨p, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective z
    apply (mem_dynamicParabolic_iff_weights hS hy p).mpr
    intro a hs hp
    dsimp only [y]
    rw [neg_mul, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (hb p hz a hs hp)
  refine ⟨u, m, n, hm, hn, heval, lt_of_le_not_ge hle ?_, le_antisymm (le_inf h hle) ?_⟩
  · intro hrev
    have hl := dynamicLevi_le_of_dynamicParabolic_le hG hu.levi_symm hrev
    have hz := (hy x hx).zero_of_levi_le (hw x hx) hl (hle hg) ha
    apply hwx.ne'
    apply hz
    dsimp only [y]
    rw [neg_mul, ← sub_eq_add_neg, he, sub_self]
  · rintro z ⟨hzf, hzu⟩
    obtain ⟨p, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective z
    apply (mem_dynamicParabolic_iff_weights hS hw p).mpr
    intro a hs hp
    have hva := (mem_dynamicParabolic_iff_weights hS hv p).mp hzf a hs hp
    have hya := (mem_dynamicParabolic_iff_weights hS hy p).mp hzu a hs hp
    dsimp only [y] at hya
    rw [neg_mul, ← sub_eq_add_neg] at hya
    exact nonneg_of_mul_nonneg_right
      ((mul_nonneg hn.le hva).trans (sub_nonneg.mp hya)) hm

/-- In a reductive group, a parabolic contained in its Levi is its
own opposite. -/
theorem dynamicParabolic_eq_neg_of_le_levi (hG : IsReductive k (Spec[k] A))
    (h : dynamicParabolic k A c ≤ dynamicLevi k A c) :
    dynamicParabolic k A c = dynamicParabolic k A c.neg := by
  have hn := ((le_dynamicLevi_iff _).mp h).2
  have hc : CocharFactorsThrough (dynamicLeviIdeal k A c) c.neg :=
    CocharFactorsThrough.neg _ (cocharFactorsThrough_dynamicLeviIdeal _)
  have hr := dynamicParabolic_neg_le hG hc hn
  rw [Cocharacter.neg_involutive] at hr
  exact le_antisymm hn hr

/-- A nonsymmetric overgroup can be used as one of the two factors.
This assertion is valid in disconnected reductive groups. -/
theorem IsRelativeRParabolic.exists_strict_inf_of_not_self_partner
    (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q)
    (h : P ≤ Q) (hne : ¬ IsRelativeParabolicPartner k A K Q Q) :
    ∃ S, IsRelativeRParabolic k A K S ∧ P < S ∧ P = Q ⊓ S := by
  have := finiteType_of_isReductive hG
  obtain ⟨b, rfl⟩ := hP
  obtain ⟨f, rfl, hf⟩ := hQ.exists_cocharacter_in_levi_of_le h
  have hnl : ¬ dynamicParabolic k A (K.cocharacter k f) ≤ dynamicLevi k A (K.cocharacter k f) := by
    intro hl
    exact hne ⟨f, rfl, dynamicParabolic_eq_neg_of_le_levi hG hl⟩
  obtain ⟨u, _, _, -, -, -, hs, he⟩ := exists_relative_parabolic_split hG b f hf h hnl
  exact ⟨_, ⟨u, rfl⟩, hs, he⟩

end AlgebraicGeometry.GroupScheme
