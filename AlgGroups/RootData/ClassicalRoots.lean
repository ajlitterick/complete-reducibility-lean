import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Span.Basic
import AlgGroups.RootData.DynkinClassification

/-!
# Classical root systems `B_n`, `C_n`, `D_n` in `ℤ^n`

Concrete (combinatorial) root sets in `Fin n → ℤ`, with the standard basis `ε_i = eps i`:

* `D_n`: `±ε_i ± ε_j` (`i ≠ j`);
* `B_n`: `D_n` together with `±ε_i`;
* `C_n`: `D_n` together with `±2ε_i`.

The coroot of a root `v` is `v^∨ = (2/(v,v)) v` for the standard dot product (`coroot`), so that
`B_n` has coroots `α ↦ α` (long), `ε_i ↦ 2ε_i`; `C_n` has `α ↦ α`, `2ε_i ↦ ε_i`.  We prove that
the reflections `s_v x = x - ⟨x, v^∨⟩ v` preserve each root set (`reflect_mem_*`), that the roots
span `ℚ^n`, and that the standard simple roots have pairing matrix
`⟨α_i, α_j^∨⟩ = CartanMatrix.B n i j`, `CartanMatrix.C n i j`, `CartanMatrix.DBourbaki n i j`
(Mathlib's convention: entry `(i,j)` is `⟨α_i, α_j^∨⟩`).
-/

open Matrix Finset

namespace ClassicalRoots

variable {n : ℕ}

/-- The standard basis vector `ε_i` of `ℤ^n`. -/
def eps (i : Fin n) : Fin n → ℤ := Pi.single i 1

/-- A sign `±1`. -/
def IsSign (s : ℤ) : Prop := s = 1 ∨ s = -1

/-- Long root `±ε_i ± ε_j`, `i ≠ j`. -/
def IsLong (v : Fin n → ℤ) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ s t : ℤ, IsSign s ∧ IsSign t ∧ v = s • eps i + t • eps j

/-- Short root `±ε_i`. -/
def IsShort (v : Fin n → ℤ) : Prop := ∃ i, ∃ s : ℤ, IsSign s ∧ v = s • eps i

/-- Double root `±2ε_i`. -/
def IsDouble (v : Fin n → ℤ) : Prop := ∃ i, ∃ s : ℤ, IsSign s ∧ v = (2 * s) • eps i

/-- The root set of `D_n`, as a set. -/
def PhiDSet (n : ℕ) : Set (Fin n → ℤ) := {v | IsLong v}
/-- The root set of `B_n`, as a set. -/
def PhiBSet (n : ℕ) : Set (Fin n → ℤ) := {v | IsLong v ∨ IsShort v}
/-- The root set of `C_n`, as a set. -/
def PhiCSet (n : ℕ) : Set (Fin n → ℤ) := {v | IsLong v ∨ IsDouble v}

/-- The sign `±1` attached to a boolean. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

lemma isSign_sgn (b : Bool) : IsSign (sgn b) := by cases b <;> simp [sgn, IsSign]

lemma exists_sgn {s : ℤ} (h : IsSign s) : ∃ b, s = sgn b := by
  rcases h with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-- The long roots `±ε_i ± ε_j` as a finset. -/
def longRoots (n : ℕ) : Finset (Fin n → ℤ) :=
  ((univ : Finset (Fin n × Fin n × Bool × Bool)).filter (fun x => x.1 ≠ x.2.1)).image
    fun x => sgn x.2.2.1 • eps x.1 + sgn x.2.2.2 • eps x.2.1

/-- The short roots `±ε_i` as a finset. -/
def shortRoots (n : ℕ) : Finset (Fin n → ℤ) :=
  (univ : Finset (Fin n × Bool)).image fun x => sgn x.2 • eps x.1

/-- The double roots `±2ε_i` as a finset. -/
def doubleRoots (n : ℕ) : Finset (Fin n → ℤ) :=
  (univ : Finset (Fin n × Bool)).image fun x => (2 * sgn x.2) • eps x.1

/-- The roots of `D_n`. -/
def PhiD (n : ℕ) : Finset (Fin n → ℤ) := longRoots n
/-- The roots of `B_n`. -/
def PhiB (n : ℕ) : Finset (Fin n → ℤ) := longRoots n ∪ shortRoots n
/-- The roots of `C_n`. -/
def PhiC (n : ℕ) : Finset (Fin n → ℤ) := longRoots n ∪ doubleRoots n

lemma mem_longRoots {v : Fin n → ℤ} : v ∈ longRoots n ↔ IsLong v := by
  constructor
  · intro h
    simp only [longRoots, mem_image, mem_filter, mem_univ, true_and] at h
    obtain ⟨⟨i, j, b, c⟩, hij, rfl⟩ := h
    exact ⟨i, j, hij, _, _, isSign_sgn b, isSign_sgn c, rfl⟩
  · rintro ⟨i, j, hij, s, t, hs, ht, rfl⟩
    obtain ⟨b, rfl⟩ := exists_sgn hs
    obtain ⟨c, rfl⟩ := exists_sgn ht
    simp only [longRoots, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨⟨i, j, b, c⟩, hij, rfl⟩

lemma mem_shortRoots {v : Fin n → ℤ} : v ∈ shortRoots n ↔ IsShort v := by
  constructor
  · intro h
    simp only [shortRoots, mem_image, mem_univ, true_and] at h
    obtain ⟨⟨i, b⟩, rfl⟩ := h
    exact ⟨i, _, isSign_sgn b, rfl⟩
  · rintro ⟨i, s, hs, rfl⟩
    obtain ⟨b, rfl⟩ := exists_sgn hs
    simp only [shortRoots, mem_image, mem_univ, true_and]
    exact ⟨⟨i, b⟩, rfl⟩

lemma mem_doubleRoots {v : Fin n → ℤ} : v ∈ doubleRoots n ↔ IsDouble v := by
  constructor
  · intro h
    simp only [doubleRoots, mem_image, mem_univ, true_and] at h
    obtain ⟨⟨i, b⟩, rfl⟩ := h
    exact ⟨i, _, isSign_sgn b, rfl⟩
  · rintro ⟨i, s, hs, rfl⟩
    obtain ⟨b, rfl⟩ := exists_sgn hs
    simp only [doubleRoots, mem_image, mem_univ, true_and]
    exact ⟨⟨i, b⟩, rfl⟩

@[simp] lemma coe_PhiD : (PhiD n : Set (Fin n → ℤ)) = PhiDSet n := by
  ext v; simp [PhiD, PhiDSet, mem_longRoots]

@[simp] lemma coe_PhiB : (PhiB n : Set (Fin n → ℤ)) = PhiBSet n := by
  ext v; simp [PhiB, PhiBSet, mem_longRoots, mem_shortRoots]

@[simp] lemma coe_PhiC : (PhiC n : Set (Fin n → ℤ)) = PhiCSet n := by
  ext v; simp [PhiC, PhiCSet, mem_longRoots, mem_doubleRoots]

lemma mem_PhiD {v : Fin n → ℤ} : v ∈ PhiD n ↔ IsLong v := mem_longRoots
lemma mem_PhiB {v : Fin n → ℤ} : v ∈ PhiB n ↔ IsLong v ∨ IsShort v := by
  simp [PhiB, mem_longRoots, mem_shortRoots]
lemma mem_PhiC {v : Fin n → ℤ} : v ∈ PhiC n ↔ IsLong v ∨ IsDouble v := by
  simp [PhiC, mem_longRoots, mem_doubleRoots]

/-! ### Coroots and reflections -/

/-- The coroot `v^∨ = (2/(v,v)) v` of `v` (exact integer division for roots). -/
def coroot (v : Fin n → ℤ) : Fin n → ℤ := fun k => 2 * v k / (v ⬝ᵥ v)

/-- The pairing `⟨x, v^∨⟩`. -/
def pairing (x v : Fin n → ℤ) : ℤ := x ⬝ᵥ coroot v

/-- The reflection `s_v x = x - ⟨x, v^∨⟩ v`. -/
def reflect (v x : Fin n → ℤ) : Fin n → ℤ := x - pairing x v • v

lemma eps_dot_eps (i j : Fin n) : eps i ⬝ᵥ eps j = if i = j then 1 else 0 := by
  simp [eps, Pi.single_apply, eq_comm]

lemma dot_eps (x : Fin n → ℤ) (i : Fin n) : x ⬝ᵥ eps i = x i := by
  simp [eps]

lemma eps_dot (x : Fin n → ℤ) (i : Fin n) : eps i ⬝ᵥ x = x i := by
  simp [eps]

lemma sq_of_isSign {s : ℤ} (h : IsSign s) : s * s = 1 := by rcases h with rfl | rfl <;> rfl

lemma dot_long {i j : Fin n} (hij : i ≠ j) {s t : ℤ} (hs : IsSign s) (ht : IsSign t) :
    (s • eps i + t • eps j) ⬝ᵥ (s • eps i + t • eps j) = 2 := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, eps_dot_eps,
    hij, hij.symm, ite_true, ite_false, smul_eq_mul]
  have h1 := sq_of_isSign hs; have h2 := sq_of_isSign ht
  linear_combination h1 + h2

lemma dot_short (i : Fin n) {s : ℤ} (hs : IsSign s) :
    (s • eps i) ⬝ᵥ (s • eps i) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, eps_dot_eps]
  simp only [ite_true, smul_eq_mul]; have h1 := sq_of_isSign hs; linear_combination h1

lemma dot_double (i : Fin n) {s : ℤ} (hs : IsSign s) :
    ((2 * s) • eps i) ⬝ᵥ ((2 * s) • eps i) = 4 := by
  rw [smul_dotProduct, dotProduct_smul, eps_dot_eps]
  simp only [ite_true, smul_eq_mul]; have := sq_of_isSign hs; nlinarith

lemma coroot_long {i j : Fin n} (hij : i ≠ j) {s t : ℤ} (hs : IsSign s) (ht : IsSign t) :
    coroot (s • eps i + t • eps j) = s • eps i + t • eps j := by
  funext k; simp only [coroot, dot_long hij hs ht]
  rw [show 2 * (s • eps i + t • eps j) k = 2 * (s • eps i + t • eps j) k from rfl]; omega

lemma coroot_short (i : Fin n) {s : ℤ} (hs : IsSign s) :
    coroot (s • eps i) = (2 * s) • eps i := by
  funext k; simp only [coroot, dot_short i hs]
  simp only [Pi.smul_apply, smul_eq_mul]; ring_nf; simp

lemma coroot_double (i : Fin n) {s : ℤ} (hs : IsSign s) :
    coroot ((2 * s) • eps i) = s • eps i := by
  funext k; simp only [coroot, dot_double i hs]
  by_cases h : k = i
  · subst h; simp [eps]; omega
  · simp [eps, h]

/-! ### Signed permutations -/

/-- Signed permutation action `(c, σ) · x = (m ↦ c m * x (σ m))`. -/
def sp (c : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℤ) : Fin n → ℤ :=
  fun m => c m * x (σ m)

lemma sp_add (c σ) (x y : Fin n → ℤ) : sp c σ (x + y) = sp c σ x + sp c σ y := by
  funext m; simp [sp, mul_add]

lemma sp_smul (c σ) (a : ℤ) (x : Fin n → ℤ) : sp c σ (a • x) = a • sp c σ x := by
  funext m; simp [sp]; ring

lemma sp_eps (c : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    sp c σ (eps k) = c (σ.symm k) • eps (σ.symm k) := by
  funext m
  by_cases h : m = σ.symm k
  · subst h; simp [sp, eps]
  · have : σ m ≠ k := fun h' => h (by rw [← h']; simp)
    simp [sp, eps, h, this]

lemma sp_long {c : Fin n → ℤ} (hc : ∀ m, IsSign (c m)) (σ : Equiv.Perm (Fin n))
    {v : Fin n → ℤ} (hv : IsLong v) : IsLong (sp c σ v) := by
  obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := hv
  refine ⟨σ.symm i, σ.symm j, by simpa using hij, s * c (σ.symm i), t * c (σ.symm j), ?_, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> rcases hc (σ.symm i) with h | h <;> simp [IsSign, h]
  · rcases ht with rfl | rfl <;> rcases hc (σ.symm j) with h | h <;> simp [IsSign, h]
  · rw [sp_add, sp_smul, sp_smul, sp_eps, sp_eps, smul_smul, smul_smul]

lemma sp_short {c : Fin n → ℤ} (hc : ∀ m, IsSign (c m)) (σ : Equiv.Perm (Fin n))
    {v : Fin n → ℤ} (hv : IsShort v) : IsShort (sp c σ v) := by
  obtain ⟨i, s, hs, rfl⟩ := hv
  refine ⟨σ.symm i, s * c (σ.symm i), ?_, ?_⟩
  · rcases hs with rfl | rfl <;> rcases hc (σ.symm i) with h | h <;> simp [IsSign, h]
  · rw [sp_smul, sp_eps, smul_smul]

lemma sp_double {c : Fin n → ℤ} (hc : ∀ m, IsSign (c m)) (σ : Equiv.Perm (Fin n))
    {v : Fin n → ℤ} (hv : IsDouble v) : IsDouble (sp c σ v) := by
  obtain ⟨i, s, hs, rfl⟩ := hv
  refine ⟨σ.symm i, s * c (σ.symm i), ?_, ?_⟩
  · rcases hs with rfl | rfl <;> rcases hc (σ.symm i) with h | h <;> simp [IsSign, h]
  · rw [sp_smul, sp_eps, smul_smul]; congr 1; ring

/-- The reflection in a root is a signed permutation. -/
lemma reflect_eq_sp_of_isLong {v : Fin n → ℤ} (hv : IsLong v) :
    ∃ (c : Fin n → ℤ) (σ : Equiv.Perm (Fin n)), (∀ m, IsSign (c m)) ∧ reflect v = sp c σ := by
  obtain ⟨i, j, hij, s, t, hs, ht, rfl⟩ := hv
  have hst : IsSign (-(s * t)) := by
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [IsSign]
  refine ⟨fun m => if m = i ∨ m = j then -(s * t) else 1, Equiv.swap i j, ?_, ?_⟩
  · intro m; dsimp only; split_ifs
    · exact hst
    · exact Or.inl rfl
  · funext x m
    have hs2 := sq_of_isSign hs; have ht2 := sq_of_isSign ht
    simp only [reflect, pairing, coroot_long hij hs ht, sp]
    simp only [dotProduct_add, dotProduct_smul, dot_eps, smul_eq_mul, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, eps]
    by_cases hmi : m = i
    · subst hmi; simp [hij, Equiv.swap_apply_left]; linear_combination (-(x m)) * hs2
    · by_cases hmj : m = j
      · subst hmj; simp [hij.symm, Equiv.swap_apply_right]; linear_combination (-(x m)) * ht2
      · simp [hmi, hmj, Equiv.swap_apply_of_ne_of_ne hmi hmj]

lemma reflect_eq_sp_of_isShort {v : Fin n → ℤ} (hv : IsShort v ∨ IsDouble v) :
    ∃ (c : Fin n → ℤ) (σ : Equiv.Perm (Fin n)), (∀ m, IsSign (c m)) ∧ reflect v = sp c σ := by
  have key : ∀ (i : Fin n), ∀ x : Fin n → ℤ, ∀ a : ℤ,
      x - (a * x i) • (Pi.single i 1 : Fin n → ℤ) = sp (fun m => if m = i then 1 - a else 1) 1 x ∨ True := by
    intros; right; trivial
  clear key
  rcases hv with ⟨i, s, hs, rfl⟩ | ⟨i, s, hs, rfl⟩
  · refine ⟨fun m => if m = i then -1 else 1, 1, ?_, ?_⟩
    · intro m; dsimp only; split_ifs <;> simp [IsSign]
    · funext x m
      have hs2 := sq_of_isSign hs
      simp only [reflect, pairing, coroot_short i hs, sp]
      simp only [dotProduct_smul, dot_eps, smul_eq_mul, Pi.sub_apply, Pi.smul_apply, eps]
      by_cases hmi : m = i
      · subst hmi; simp; linear_combination (-2 * x m) * hs2
      · simp [hmi]
  · refine ⟨fun m => if m = i then -1 else 1, 1, ?_, ?_⟩
    · intro m; dsimp only; split_ifs <;> simp [IsSign]
    · funext x m
      have hs2 := sq_of_isSign hs
      simp only [reflect, pairing, coroot_double i hs, sp]
      simp only [dotProduct_smul, dot_eps, smul_eq_mul, Pi.sub_apply, Pi.smul_apply, eps]
      by_cases hmi : m = i
      · subst hmi; simp; linear_combination (-2 * x m) * hs2
      · simp [hmi]

/-! ### Reflections preserve the root sets -/

lemma reflect_eq_sp {v : Fin n → ℤ} (hv : IsLong v ∨ IsShort v ∨ IsDouble v) :
    ∃ (c : Fin n → ℤ) (σ : Equiv.Perm (Fin n)), (∀ m, IsSign (c m)) ∧ reflect v = sp c σ := by
  rcases hv with h | h | h
  · exact reflect_eq_sp_of_isLong h
  · exact reflect_eq_sp_of_isShort (Or.inl h)
  · exact reflect_eq_sp_of_isShort (Or.inr h)

/-- Reflections in roots of `D_n` preserve `Φ(D_n)`. -/
theorem reflect_mem_PhiD {v x : Fin n → ℤ} (hv : v ∈ PhiD n) (hx : x ∈ PhiD n) :
    reflect v x ∈ PhiD n := by
  rw [mem_PhiD] at hv hx
  obtain ⟨c, σ, hc, h⟩ := reflect_eq_sp (Or.inl hv)
  rw [h, mem_PhiD]; exact sp_long hc σ hx

/-- Reflections in roots of `B_n` preserve `Φ(B_n)`. -/
theorem reflect_mem_PhiB {v x : Fin n → ℤ} (hv : v ∈ PhiB n) (hx : x ∈ PhiB n) :
    reflect v x ∈ PhiB n := by
  rw [mem_PhiB] at hv hx
  obtain ⟨c, σ, hc, h⟩ := reflect_eq_sp (by tauto : IsLong v ∨ IsShort v ∨ IsDouble v)
  rw [h, mem_PhiB]
  exact hx.imp (sp_long hc σ) (sp_short hc σ)

/-- Reflections in roots of `C_n` preserve `Φ(C_n)`. -/
theorem reflect_mem_PhiC {v x : Fin n → ℤ} (hv : v ∈ PhiC n) (hx : x ∈ PhiC n) :
    reflect v x ∈ PhiC n := by
  rw [mem_PhiC] at hv hx
  obtain ⟨c, σ, hc, h⟩ := reflect_eq_sp (by tauto : IsLong v ∨ IsShort v ∨ IsDouble v)
  rw [h, mem_PhiC]
  exact hx.imp (sp_long hc σ) (sp_double hc σ)

/-! ### Spans -/

/-- The inclusion `ℤ^n → ℚ^n`. -/
def toRat (v : Fin n → ℤ) : Fin n → ℚ := fun k => (v k : ℚ)

lemma span_eq_top_of_eps {S : Set (Fin n → ℚ)} (h : ∀ i, (Pi.single i 1 : Fin n → ℚ) ∈ Submodule.span ℚ S) :
    Submodule.span ℚ S = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℚ (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  simpa using h i

lemma toRat_eps (i : Fin n) : toRat (eps i) = Pi.single i 1 := by
  funext k; by_cases h : k = i <;> simp [toRat, eps, h]

lemma toRat_mem_span {S : Finset (Fin n → ℤ)} {v : Fin n → ℤ} (hv : v ∈ S) :
    toRat v ∈ Submodule.span ℚ (toRat '' (S : Set (Fin n → ℤ))) :=
  Submodule.subset_span ⟨v, hv, rfl⟩

lemma toRat_smul (a : ℤ) (v : Fin n → ℤ) : toRat (a • v) = (a : ℚ) • toRat v := by
  funext k; simp [toRat]

lemma toRat_add (v w : Fin n → ℤ) : toRat (v + w) = toRat v + toRat w := by
  funext k; simp [toRat]

/-- The roots of `B_n` span `ℚ^n`. -/
theorem span_PhiB : Submodule.span ℚ (toRat '' (PhiB n : Set (Fin n → ℤ))) = ⊤ := by
  apply span_eq_top_of_eps; intro i
  have : toRat (1 • eps i) ∈ Submodule.span ℚ (toRat '' (PhiB n : Set (Fin n → ℤ))) :=
    toRat_mem_span (by rw [mem_PhiB]; exact Or.inr ⟨i, 1, Or.inl rfl, rfl⟩)
  simpa [toRat_eps] using this

/-- The roots of `C_n` span `ℚ^n`. -/
theorem span_PhiC : Submodule.span ℚ (toRat '' (PhiC n : Set (Fin n → ℤ))) = ⊤ := by
  apply span_eq_top_of_eps; intro i
  have : toRat ((2 * 1 : ℤ) • eps i) ∈ Submodule.span ℚ (toRat '' (PhiC n : Set (Fin n → ℤ))) :=
    toRat_mem_span (by rw [mem_PhiC]; exact Or.inr ⟨i, 1, Or.inl rfl, rfl⟩)
  rw [toRat_smul, toRat_eps] at this
  have := Submodule.smul_mem _ (1/2 : ℚ) this
  simpa [smul_smul] using this

/-- The roots of `D_n` span `ℚ^n` when `n ≥ 2`. -/
theorem span_PhiD (hn : 2 ≤ n) : Submodule.span ℚ (toRat '' (PhiD n : Set (Fin n → ℤ))) = ⊤ := by
  apply span_eq_top_of_eps; intro i
  obtain ⟨j, hij⟩ : ∃ j : Fin n, i ≠ j := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by simp [Fin.ext_iff] at h'; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h' => by simp [Fin.ext_iff] at h'; omega⟩
  have h1 : toRat ((1 : ℤ) • eps i + (1 : ℤ) • eps j) ∈
      Submodule.span ℚ (toRat '' (PhiD n : Set (Fin n → ℤ))) :=
    toRat_mem_span (by rw [mem_PhiD]; exact ⟨i, j, hij, 1, 1, Or.inl rfl, Or.inl rfl, rfl⟩)
  have h2 : toRat ((1 : ℤ) • eps i + (-1 : ℤ) • eps j) ∈
      Submodule.span ℚ (toRat '' (PhiD n : Set (Fin n → ℤ))) :=
    toRat_mem_span (by rw [mem_PhiD]; exact ⟨i, j, hij, 1, -1, Or.inl rfl, Or.inr rfl, rfl⟩)
  have := Submodule.smul_mem _ (1/2 : ℚ) (Submodule.add_mem _ h1 h2)
  convert this using 1
  simp only [toRat_add, toRat_smul, toRat_eps]
  funext k; by_cases hk : k = i <;> by_cases hk' : k = j <;> simp [hk, hk'] <;> grind

/-! ### Coroots of `C_n` span `ℤ^n` -/

/-- The coroots of `C_n` span `ℤ^n` (so the simply connected group of type `C_n` is `Sp_{2n}`). -/
theorem span_coroot_PhiC : Submodule.span ℤ (coroot '' (PhiC n : Set (Fin n → ℤ))) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℤ (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hmem : (2 * 1 : ℤ) • eps i ∈ PhiC n := by
    rw [mem_PhiC]; exact Or.inr ⟨i, 1, Or.inl rfl, rfl⟩
  have := Submodule.subset_span (R := ℤ) (Set.mem_image_of_mem coroot (Finset.mem_coe.2 hmem))
  rw [coroot_double i (Or.inl rfl)] at this
  rw [Pi.basisFun_apply]
  simpa [eps] using this

/-! ### Simple roots and Cartan matrices -/

/-- `ε_a` for a natural number index (zero if `a ≥ n`). -/
def epsN (n a : ℕ) : Fin n → ℤ := fun m => if m.val = a then 1 else 0

lemma epsN_dot (a b : ℕ) : epsN n a ⬝ᵥ epsN n b = if a = b ∧ a < n then 1 else 0 := by
  by_cases h : a < n
  · rw [dotProduct, Finset.sum_eq_single (⟨a, h⟩ : Fin n)]
    · by_cases hab : a = b
      · subst hab; simp [epsN, h]
      · simp [epsN, hab, h]
    · intro m _ hm
      have : m.val ≠ a := fun h' => hm (Fin.ext h')
      simp [epsN, this]
    · simp
  · simp only [dotProduct]
    rw [Finset.sum_eq_zero]
    · simp [h]
    · intro m _
      have : m.val ≠ a := by omega
      simp [epsN, this]

/-- Standard simple roots of `B_n`: `ε_i - ε_{i+1}`, and `ε_n` (short). -/
def simpleB (n : ℕ) (i : Fin n) : Fin n → ℤ :=
  if i.val + 1 < n then epsN n i - epsN n (i + 1) else epsN n i

/-- Standard simple roots of `C_n`: `ε_i - ε_{i+1}`, and `2ε_n` (long). -/
def simpleC (n : ℕ) (i : Fin n) : Fin n → ℤ :=
  if i.val + 1 < n then epsN n i - epsN n (i + 1) else (2 : ℤ) • epsN n i

/-- Standard simple roots of `D_n` (Bourbaki order): `ε_i - ε_{i+1}` for `i < n-1` and
`ε_{n-1} + ε_n` for the last node. -/
def simpleD (n : ℕ) (i : Fin n) : Fin n → ℤ :=
  if i.val + 1 < n then epsN n i - epsN n (i + 1) else epsN n (n - 2) + epsN n (n - 1)

/-- Explicit coroots of the standard simple roots. -/
def simpleCorootB (n : ℕ) (i : Fin n) : Fin n → ℤ :=
  if i.val + 1 < n then epsN n i - epsN n (i + 1) else (2 : ℤ) • epsN n i
/-- Explicit coroots of the standard simple roots of `C_n`. -/
def simpleCorootC (n : ℕ) (i : Fin n) : Fin n → ℤ :=
  if i.val + 1 < n then epsN n i - epsN n (i + 1) else epsN n i
/-- Explicit coroots of the standard simple roots of `D_n`. -/
def simpleCorootD (n : ℕ) (i : Fin n) : Fin n → ℤ := simpleD n i

lemma coroot_eq_of_dot {v w : Fin n → ℤ} {N : ℤ} (hN : v ⬝ᵥ v = N) (hN0 : 0 < N)
    (h : ∀ k, 2 * v k = N * w k) : coroot v = w := by
  funext k
  simp only [coroot, hN, h k]
  exact Int.mul_ediv_cancel_left _ hN0.ne'

lemma dot_epsN_sub {a b : ℕ} (hab : a ≠ b) (ha : a < n) (hb : b < n) :
    (epsN n a - epsN n b) ⬝ᵥ (epsN n a - epsN n b) = 2 := by
  simp only [sub_dotProduct, dotProduct_sub, epsN_dot]
  simp [hab, hab.symm, ha, hb]

lemma dot_epsN_add {a b : ℕ} (hab : a ≠ b) (ha : a < n) (hb : b < n) :
    (epsN n a + epsN n b) ⬝ᵥ (epsN n a + epsN n b) = 2 := by
  simp only [add_dotProduct, dotProduct_add, epsN_dot]
  simp [hab, hab.symm, ha, hb]

lemma dot_epsN (a : ℕ) (ha : a < n) : epsN n a ⬝ᵥ epsN n a = 1 := by
  simp [epsN_dot, ha]

lemma dot_two_epsN (a : ℕ) (ha : a < n) : ((2 : ℤ) • epsN n a) ⬝ᵥ ((2 : ℤ) • epsN n a) = 4 := by
  rw [smul_dotProduct, dotProduct_smul, dot_epsN a ha]; simp

lemma coroot_simpleB (i : Fin n) : coroot (simpleB n i) = simpleCorootB n i := by
  unfold simpleB simpleCorootB
  split_ifs with h
  · refine coroot_eq_of_dot (N := 2) (dot_epsN_sub (by omega) i.2 h) (by norm_num) fun k => ?_
    simp only [Pi.sub_apply, epsN] <;> split_ifs <;> (try simp_all) <;> (try omega)
  · refine coroot_eq_of_dot (N := 1) (dot_epsN _ i.2) (by norm_num) fun k => ?_
    simp [epsN]

lemma coroot_simpleC (i : Fin n) : coroot (simpleC n i) = simpleCorootC n i := by
  unfold simpleC simpleCorootC
  split_ifs with h
  · refine coroot_eq_of_dot (N := 2) (dot_epsN_sub (by omega) i.2 h) (by norm_num) fun k => ?_
    simp only [Pi.sub_apply, epsN] <;> split_ifs <;> (try simp_all) <;> (try omega)
  · refine coroot_eq_of_dot (N := 4) (dot_two_epsN _ i.2) (by norm_num) fun k => ?_
    simp [epsN] <;> split_ifs <;> simp

lemma coroot_simpleD (hn : 2 ≤ n) (i : Fin n) : coroot (simpleD n i) = simpleCorootD n i := by
  unfold simpleD simpleCorootD simpleD
  split_ifs with h
  · refine coroot_eq_of_dot (N := 2) (dot_epsN_sub (by omega) i.2 h) (by norm_num) fun k => ?_
    simp only [Pi.sub_apply, epsN] <;> split_ifs <;> (try simp_all) <;> (try omega)
  · refine coroot_eq_of_dot (N := 2) (dot_epsN_add (by omega) (by omega) (by omega))
      (by norm_num) fun k => ?_
    simp only [Pi.add_apply, epsN] <;> split_ifs <;> (try simp_all) <;> (try omega)

/-- The pairing matrix of the standard simple roots of `B_n` is Mathlib's `CartanMatrix.B n`. -/
theorem pairing_simpleB (i j : Fin n) :
    pairing (simpleB n i) (simpleB n j) = CartanMatrix.B n i j := by
  rw [pairing, coroot_simpleB]
  unfold simpleB simpleCorootB
  simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;>
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, epsN_dot, smul_eq_mul] <;>
    split_ifs <;> omega

/-- The pairing matrix of the standard simple roots of `C_n` is Mathlib's `CartanMatrix.C n`. -/
theorem pairing_simpleC (i j : Fin n) :
    pairing (simpleC n i) (simpleC n j) = CartanMatrix.C n i j := by
  rw [pairing, coroot_simpleC]
  unfold simpleC simpleCorootC
  simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;>
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, epsN_dot, smul_eq_mul] <;>
    split_ifs <;> omega

/-- The pairing matrix of the standard simple roots of `D_n` (`n ≥ 2`) is
`CartanMatrix.DBourbaki n`. -/
theorem pairing_simpleD (hn : 2 ≤ n) (i j : Fin n) :
    pairing (simpleD n i) (simpleD n j) = CartanMatrix.DBourbaki n i j := by
  rw [pairing, coroot_simpleD hn, simpleCorootD]
  unfold simpleD
  simp only [CartanMatrix.DBourbaki, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;>
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, epsN_dot] <;>
    split_ifs <;> first | omega | (simp only [true_and] at *; omega)

end ClassicalRoots
