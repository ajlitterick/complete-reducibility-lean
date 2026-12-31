import AlgGroups.Structure.Kempf.QuadraticMin

/-! # The optimum subject to the existence of the tuple limit

The coordinate weights impose weak inequalities. The weights of the
orbit-boundary function have to be strictly positive. Add one weak
inequality at a time. When a maximizer violates the new inequality,
interpolate to its zero face and optimize on the smaller lattice.
-/

namespace AlgebraicGeometry.GroupScheme.RationalKempf

universe u

variable {Y : Type u} [AddCommGroup Y] {b : LinearMap.BilinForm ℤ Y}

/-- A lower bound on the boundary weights and nonnegative coordinate weights. -/
def Feasible (S C : Finset (Y →+ ℤ)) (x : Y) (m : ℤ) : Prop :=
  0 < m ∧ (∀ f ∈ S, m ≤ f x) ∧ ∀ f ∈ C, 0 ≤ f x

private theorem interpolate_norm (hs : ∀ x y, b x y = b y x)
    (hb : ∀ x, x ≠ 0 → 0 < b x x) {x y : Y} {m n a d : ℤ}
    (hm : 0 < m) (hn : 0 < n) (h : n ^ 2 * b x x ≤ m ^ 2 * b y y)
    (ha : 0 ≤ a) (hd : 0 ≤ d) :
    n ^ 2 * b (a • x + d • y) (a • x + d • y) ≤ (a * m + d * n) ^ 2 * b y y := by
  have hnn (v : Y) : 0 ≤ b v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (hb _ hv).le
  have h' := hnn (n • x - m • y)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hs y x] at h'
  have hxy : n * b x y ≤ m * b y y := by
    apply le_of_mul_le_mul_left _ hm
    linarith
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hs y x]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg a),
    mul_le_mul_of_nonneg_left hxy (show 0 ≤ a * d * n by positivity)]

private theorem interpolate_face (hs : ∀ x y, b x y = b y x)
    (hb : ∀ x, x ≠ 0 → 0 < b x x)
    {S C : Finset (Y →+ ℤ)} {x y : Y} {m n : ℤ} {f : Y →+ ℤ}
    (hx : Feasible S C x m) (hy : Feasible S C y n)
    (h : n ^ 2 * b x x ≤ m ^ 2 * b y y)
    (hfx : f x < 0) (hfy : 0 ≤ f y) :
    ∃ z p, Feasible S C z p ∧ f z = 0 ∧ n ^ 2 * b z z ≤ p ^ 2 * b y y := by
  let a := f y
  let d := - f x
  have hd : 0 < d := neg_pos.mpr hfx
  refine ⟨a • x + d • y, a * m + d * n, ⟨add_pos_of_nonneg_of_pos
    (mul_nonneg hfy hx.1.le) (mul_pos hd hy.1), ?_, ?_⟩, ?_,
    interpolate_norm hs hb hx.1 hy.1 h hfy hd.le⟩
  · intro g hg
    rw [map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 g hg) hfy)
      (mul_le_mul_of_nonneg_left (hy.2.1 g hg) hd.le)
  · intro g hg
    rw [map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg hfy (hx.2.2 g hg)) (mul_nonneg hd.le (hy.2.2 g hg))
  · rw [map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
    dsimp [a,d]
    ring

private theorem restrict_feasible (S C : Finset (Y →+ ℤ)) (W : Submodule ℤ Y)
    (x : W) (m : ℤ) [DecidableEq (W →+ ℤ)] :
    Feasible (S.image (fun f => f.comp W.subtype.toAddMonoidHom))
      (C.image (fun f => f.comp W.subtype.toAddMonoidHom)) x m ↔ Feasible S C x.val m := by
  simp only [Feasible, Finset.forall_mem_image]
  rfl

private theorem constrained_aux (r : ℕ) :
    ∀ {M : Type u} [AddCommGroup M] [Module.Finite ℤ M] [Module.Free ℤ M]
      {q : LinearMap.BilinForm ℤ M},
      (∀ x y, q x y = q y x) → (∀ x, x ≠ 0 → 0 < q x x) →
      ∀ S C : Finset (M →+ ℤ), C.card ≤ r → (∃ x m, Feasible S C x m) →
      ∃ x m, Feasible S C x m ∧ ∀ y n, Feasible S C y n → n ^ 2 * q x x ≤ m ^ 2 * q y y := by
  classical
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro M _ _ _ q hs hq S C hc hex
    obtain ⟨u,p,hu⟩ := hex
    by_cases hC : C = ∅
    · subst C
      obtain ⟨x,m,hm,hx,hmax⟩ := exists_max_ratio hs hq S
        ⟨u, fun f hf => hu.1.trans_le (hu.2.1 f hf)⟩
      exact ⟨x,m,⟨hm,hx,by simp⟩,fun y n hy => hmax y n hy.1 hy.2.1⟩
    obtain ⟨f,hf⟩ := Finset.ne_empty_iff_nonempty.mp hC
    let D := C.erase f
    have hD : D.card < r := lt_of_lt_of_le (Finset.card_erase_lt_of_mem hf) hc
    have drop (x : M) (m : ℤ) (h : Feasible S C x m) : Feasible S D x m :=
      ⟨h.1,h.2.1,fun g hg => h.2.2 g (Finset.mem_of_mem_erase hg)⟩
    have lift (x : M) (m : ℤ) (h : Feasible S D x m) (hfx : 0 ≤ f x) :
        Feasible S C x m := by
      refine ⟨h.1, h.2.1, fun g hg => ?_⟩
      by_cases he : g = f
      · exact he.symm ▸ hfx
      exact h.2.2 g (Finset.mem_erase.mpr ⟨he,hg⟩)
    obtain ⟨x,m,hx,hmax⟩ := ih _ hD hs hq S D le_rfl ⟨u,p,drop u p hu⟩
    by_cases hfx : 0 ≤ f x
    · exact ⟨x,m,lift x m hx hfx,fun y n hy => hmax y n (drop y n hy)⟩
    let W := LinearMap.ker f.toIntLinearMap
    let e := fun g : M →+ ℤ => g.comp W.subtype.toAddMonoidHom
    have hw : ∀ y n, Feasible S C y n → ∃ z : W, ∃ l,
        Feasible (S.image e) (D.image e) z l ∧ n ^ 2 * q z z ≤ l ^ 2 * q y y := by
      intro y n hy
      obtain ⟨z,l,hz,hfz,hle⟩ := interpolate_face hs hq hx (drop y n hy)
        (hmax y n (drop y n hy)) (lt_of_not_ge hfx) (hy.2.2 _ hf)
      exact ⟨⟨z,hfz⟩,l,(restrict_feasible S D W _ _).mpr hz,hle⟩
    obtain ⟨z,l,hz,_⟩ := hw u p hu
    obtain ⟨w,t,hw',hmax'⟩ := ih _ hD (q := q.restrict W) (fun _ _ => hs _ _)
      (fun v hv => hq v (fun he => hv (Subtype.ext he))) (S.image e) (D.image e)
      Finset.card_image_le ⟨z,l,hz⟩
    refine ⟨w,t,lift w t ((restrict_feasible S D W _ _).mp hw')
      (le_of_eq (show f w = 0 from w.2).symm), fun y n hy => ?_⟩
    obtain ⟨v,a,hv,hvy⟩ := hw y n hy
    have hmv : a ^ 2 * q w w ≤ t ^ 2 * q v v := hmax' v a hv
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv.1)
    linarith [mul_le_mul_of_nonneg_left hmv (sq_nonneg n),
      mul_le_mul_of_nonneg_left hvy (sq_nonneg t)]

/-- Maximize the squared weight-to-length ratio in the cone cut out by C. -/
theorem constrained_max [Module.Finite ℤ Y] [Module.Free ℤ Y]
    (hs : ∀ x y, b x y = b y x) (hb : ∀ x, x ≠ 0 → 0 < b x x)
    (S C : Finset (Y →+ ℤ)) (he : ∃ x m, Feasible S C x m) :
    ∃ x m, Feasible S C x m ∧
      ∀ y n, Feasible S C y n → n ^ 2 * b x x ≤ m ^ 2 * b y y :=
  constrained_aux C.card hs hb S C le_rfl he

end AlgebraicGeometry.GroupScheme.RationalKempf
