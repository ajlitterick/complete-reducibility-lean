import AlgGroups.Structure.Kempf.ConstrainedMinimum

/-! # Optimal parabolics in a family of rational cocharacter lattices

A finite list of forms restricts the possible systems of inequalities,
even though there can be infinitely many conjugates of a split torus.
To compare two maximizing cocharacters, align their representatives
in one such torus. Equal lower bounds and equal lengths then force
the same parabolic by strict convexity.
-/

namespace AlgebraicGeometry.GroupScheme.RationalKempf

universe u v w

variable {X J : Type*} {Y : Type u} [AddCommGroup Y]

/-- The systems of weight inequalities occurring in a family of tori. -/
def FiniteStates (e : J → Y → X) (test : X → ℤ → Prop) : Prop :=
  ∃ S₀ C₀ : Finset (Y →+ ℤ), ∀ i, ∃ S ⊆ S₀, ∃ C ⊆ C₀,
    ∀ x m, test (e i x) m ↔ Feasible S C x m

/-- Two admissible cocharacters can be put in one lattice preserving the
lower bound, length and parabolic of each. -/
def Aligns {P : Type*} (e : J → Y → X) (test : X → ℤ → Prop)
    (q : X → ℤ) (par : X → P) : Prop :=
  ∀ a b m, test a m → test b m → ∃ i x y,
    test (e i x) m ∧ test (e i y) m ∧ q (e i x) = q a ∧ q (e i y) = q b ∧
    par (e i x) = par a ∧ par (e i y) = par b

variable {e : J → Y → X} {test : X → ℤ → Prop} {q : X → ℤ}
    {b : LinearMap.BilinForm ℤ Y}

private theorem best_in_lattices [Module.Finite ℤ Y] [Module.Free ℤ Y]
    (hs : ∀ x y, b x y = b y x) (hb : ∀ x, x ≠ 0 → 0 < b x x)
    (he : ∀ i x, q (e i x) = b x x) (h : FiniteStates e test)
    (hex : ∃ i x m, test (e i x) m) :
    ∃ a m, test a m ∧ 0 < m ∧ ∀ i x n, test (e i x) n → n ^ 2 * q a ≤ m ^ 2 * q (e i x) := by
  classical
  obtain ⟨S₀,C₀,hf⟩ := h
  choose S hS C hC ht using hf
  let B := (S₀.powerset ×ˢ C₀.powerset).filter fun D =>
    ∃ i x m, S i = D.1 ∧ C i = D.2 ∧ test (e i x) m
  have hmem (i : J) (x : Y) (m : ℤ) (hx : test (e i x) m) : (S i,C i) ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (hS i), Finset.mem_powerset.mpr (hC i)⟩, i,x,m,rfl,rfl,hx⟩
  have hopt : ∀ D ∈ B, ∃ a m, test a m ∧ 0 < m ∧ ∀ x n, Feasible D.1 D.2 x n →
      n ^ 2 * q a ≤ m ^ 2 * b x x := by
    intro D hD
    obtain ⟨i,x,m,h₁,h₂,hx⟩ := (Finset.mem_filter.mp hD).2
    obtain ⟨z,t,hz,hmax⟩ := constrained_max hs hb (S i) (C i) ⟨x,m,(ht i x m).mp hx⟩
    refine ⟨e i z,t,(ht i z t).mpr hz,hz.1,?_⟩
    rw [he, ← h₁, ← h₂]
    exact hmax
  obtain ⟨i,x,m,hx⟩ := hex
  let j : B := ⟨_,hmem i x m hx⟩
  choose a n ha hn hmax using fun D : B => hopt D D.property
  obtain ⟨D,_,hmin⟩ := Finset.univ.exists_min_image (fun D : B =>
    (q (a D) : ℚ) / n D ^ 2) ⟨j, Finset.mem_univ j⟩
  refine ⟨a D,n D,ha D,hn D,fun i x m hx => ?_⟩
  let E : B := ⟨_,hmem i x m hx⟩
  have hrat := hmin E (Finset.mem_univ E)
  have hnD : (0 : ℚ) < n D := by exact_mod_cast hn D
  have hnE : (0 : ℚ) < n E := by exact_mod_cast hn E
  rw [div_le_div_iff₀ (sq_pos_of_pos hnD) (sq_pos_of_pos hnE)] at hrat
  have hle : q (a D) * n E ^ 2 ≤ q (a E) * n D ^ 2 := by exact_mod_cast hrat
  have hmx := hmax E x m ((ht i x m).mp hx)
  rw [he]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (hn E))
  linarith [mul_le_mul_of_nonneg_left hle (sq_nonneg m),
    mul_le_mul_of_nonneg_left hmx (sq_nonneg (n D))]

private theorem sum_test (h : FiniteStates e test) (i : J) {x y : Y} {m : ℤ}
    (hx : test (e i x) m) (hy : test (e i y) m) : test (e i (x + y)) (m + m) := by
  obtain ⟨_,_,hf⟩ := h
  obtain ⟨S,_,C,_,ht⟩ := hf i
  obtain ⟨hm,hS,hC⟩ := (ht _ _).mp hx
  obtain ⟨_,hS',hC'⟩ := (ht _ _).mp hy
  apply (ht _ _).mpr
  exact ⟨add_pos hm hm,fun g hg => by rw [map_add]; exact add_le_add (hS _ hg) (hS' _ hg),
    fun g hg => by rw [map_add]; exact add_nonneg (hC _ hg) (hC' _ hg)⟩

theorem optimal_parabolic [Module.Finite ℤ Y] [Module.Free ℤ Y]
    (hs : ∀ x y, b x y = b y x) (hb : ∀ x, x ≠ 0 → 0 < b x x)
    (he : ∀ i x, q (e i x) = b x x) (h : FiniteStates e test)
    {P : Type*} {par : X → P} (halign : Aligns e test q par)
    (hex : ∃ a m, test a m) :
    ∃ a m, test a m ∧ ∀ d, test d m → q d = q a → par d = par a := by
  obtain ⟨r,n,hr⟩ := hex
  obtain ⟨i,x,_,hx,_⟩ := halign _ _ _ hr hr
  obtain ⟨a,m,ha,hm,hmax⟩ := best_in_lattices hs hb he h ⟨i,x,n,hx⟩
  refine ⟨a,m,ha,fun d hd hq => ?_⟩
  obtain ⟨j,y,z,hy,hz,hyq,hzq,hyp,hzp⟩ := halign _ _ _ ha hd
  have heq : y = z := by
    by_contra hyz
    have hlt := hb _ (sub_ne_zero.mpr hyz)
    have hl := hmax _ _ _ (sum_test h j hy hz)
    rw [he] at hyq hzq hl
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hl hlt
    have : b y y + b y z + (b z y + b z z) < 4 * q a := by linarith
    linarith [mul_lt_mul_of_pos_left this (sq_pos_of_pos hm)]
  rw [← hzp, ← hyp, heq]

end AlgebraicGeometry.GroupScheme.RationalKempf
