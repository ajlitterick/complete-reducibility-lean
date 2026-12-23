import AlgGroups.Structure.Classical.OrthogonalMaxTorus
import AlgGroups.Structure.Classical.Types
import AlgGroups.Structure.RootSubgroups.SL2Triple
import CompleteReducibility.CitedClassical
import CompleteReducibility.SpecialLinearCR

/-!
# Complete reducibility in `Sp(V)` and `SO(V)`

Let `k` be algebraically closed of characteristic not `2` and let `V = k^n` have a nondegenerate alternating or quadratic form.

* `sp_iff`, `so_iff`: a closed subgroup of `Sp(V)`, or of `SO(V)`, is completely reducible there iff it is so in `GL(V)`;
* `isCRInClosed_spIdeal_iff`, `isCRInClosed_soIdeal_iff`: iff `V` is a semisimple module for it;
* `spGCRIffGLGCR`, `soGCRIffGLGCR`: the propositions of `CompleteReducibility.CitedClassical`.

Nothing is assumed. The usual reference is Bate, Martin and Röhrle, Invent. Math. 161 (2005), Example 3.23. The proof here is
elementary. Both groups are treated together, as closed subgroups `H` of `GL(V)` of isometries of a form `B`, containing every
cocharacter of `GL(V)` which consists of isometries.

* If `V` is semisimple and `X ≤ P_λ(H)`, then `X` is conjugated into the Levi subgroup of `λ` in `GL(V)` by some `v` in the
  unipotent radical. The isometry `(v v*)^{-1/2} v`, where `v*` is the adjoint, does so too (`exists_isometry_conj`).
* If `X` is `H`-cr and `N` is a submodule of `V`, then `R = N ∩ N^⊥` is totally isotropic and is the subspace of positive weight for a
  cocharacter of `H` (`exists_adapted`). Hence `R^⊥` has an `X`-stable complement, and so has `N` (`isCompl_of_radical`).
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry
namespace GroupScheme
namespace FormsCR

open Matrix
open _root_.Polynomial

/-! ### Truncated inverse square roots -/

theorem exists_invSqrt {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (N : ℕ) :
    ∃ f g : k[X], f = 1 + X * g ∧ (X : k[X]) ^ (N + 1) ∣ f ^ 2 * (1 + X) - 1 := by
  have hc : (2 : k[X]) * C (2⁻¹) = 1 := by
    rw [show (2 : k[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul, mul_inv_cancel₀ h2, C_1]
  induction N with
  | zero => exact ⟨1, 0, by simp, ⟨1, by ring⟩⟩
  | succ N ih =>
    obtain ⟨f, g, hf, c, hfc⟩ := ih
    refine ⟨f - X ^ (N + 1) * (C (2⁻¹) * c), g - X ^ N * (C (2⁻¹) * c), by rw [hf]; ring, ?_⟩
    refine ⟨-(c * (g + 1 + X * g)) + X ^ N * (C (2⁻¹) * c) ^ 2 * (1 + X), ?_⟩
    rw [hf] at hfc ⊢
    linear_combination hfc - (X ^ (N + 1) * c * (1 + X * g) * (1 + X)) * hc

section blocks
variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n] (ν : n → ℤ)

/-- Matrices supported in degrees `≥ r` for the grading `ν`. -/
def Deg (r : ℤ) (M : Matrix n n k) : Prop := ∀ i j, ν i < ν j + r → M i j = 0

/-- Block diagonal matrices. -/
def Blk (M : Matrix n n k) : Prop := ∀ i j, ν i ≠ ν j → M i j = 0

variable {ν}

omit [Fintype n] [DecidableEq n] in
theorem Deg.mono {r s : ℤ} {M : Matrix n n k} (h : Deg ν r M) (hs : s ≤ r) : Deg ν s M :=
  fun i j hij => h i j (by omega)

omit [DecidableEq n] in
theorem Deg.mul {r s : ℤ} {M N : Matrix n n k} (h : Deg ν r M) (h' : Deg ν s N) : Deg ν (r + s) (M * N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : ν i < ν a + r
  · rw [h i a ha, zero_mul]
  · rw [h' a j (by omega), mul_zero]

omit [Fintype n] [DecidableEq n] in
theorem Deg.add {r : ℤ} {M N : Matrix n n k} (h : Deg ν r M) (h' : Deg ν r N) : Deg ν r (M + N) :=
  fun i j hij => by rw [Matrix.add_apply, h i j hij, h' i j hij, add_zero]

omit [Fintype n] in
theorem deg_one : Deg ν 0 (1 : Matrix n n k) := fun i j hij =>
  Matrix.one_apply_ne (by rintro rfl; omega)

theorem Deg.pow {M : Matrix n n k} (h : Deg ν 1 M) (r : ℕ) : Deg ν r (M ^ r) := by
  induction r with
  | zero => simpa using deg_one
  | succ r ih => rw [pow_succ]; push_cast; exact ih.mul h

omit [DecidableEq n] in
theorem exists_deg_zero (ν : n → ℤ) : ∃ N : ℕ, ∀ M : Matrix n n k, Deg ν N M → M = 0 := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun p : n × n => ν p.1 - ν p.2).bddAbove
  refine ⟨(b + 1).toNat, fun M hM => ?_⟩
  ext i j
  have := hb ⟨(i, j), rfl⟩
  exact hM i j (by simp only at this; omega)

omit [Fintype n] [DecidableEq n] in
theorem Blk.deg {M : Matrix n n k} (h : Blk ν M) : Deg ν 0 M := fun i j hij => h i j (by omega)

omit [DecidableEq n] in
theorem Blk.mul {M N : Matrix n n k} (h : Blk ν M) (h' : Blk ν N) : Blk ν (M * N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : ν i = ν a
  · rw [h' a j (by omega), mul_zero]
  · rw [h i a ha, zero_mul]

theorem Deg.aeval {M : Matrix n n k} (h : Deg ν 1 M) (f : k[X]) : Deg ν 0 (aeval M f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial r a =>
    rw [aeval_monomial, ← Algebra.smul_def]
    intro i j hij
    rw [Matrix.smul_apply, h.pow r i j (by omega), smul_zero]

theorem commute_aeval {y M : Matrix n n k} (h : Commute y M) (f : k[X]) : Commute y (aeval M f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial r a => rw [aeval_monomial]; exact (Algebra.commute_algebraMap_right a y).mul_right (h.pow_right r)

end blocks

section core
variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]

/-- The adjoint of `M` for the form with matrix `J`, whose inverse is `Ji`. -/
def adj (J Ji M : Matrix n n k) : Matrix n n k := Ji * Mᵀ * J

variable {J Ji : Matrix n n k}

theorem adj_mul (h : J * Ji = 1) (M N : Matrix n n k) : adj J Ji (M * N) = adj J Ji N * adj J Ji M := by
  have : Ji * Nᵀ * J * (Ji * Mᵀ * J) = Ji * Nᵀ * (J * Ji) * Mᵀ * J := by simp only [Matrix.mul_assoc]
  rw [adj, adj, adj, this, h, Matrix.transpose_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

theorem adj_one (h : J * Ji = 1) : adj J Ji 1 = 1 := by
  rw [adj, Matrix.transpose_one, Matrix.mul_one, mul_eq_one_comm.1 h]

omit [DecidableEq n] in
theorem adj_add (M N : Matrix n n k) : adj J Ji (M + N) = adj J Ji M + adj J Ji N := by
  simp only [adj, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

theorem adj_adj (h : J * Ji = 1) {ε : k} (hε : Jᵀ = ε • J) (M : Matrix n n k) : adj J Ji (adj J Ji M) = M := by
  have h' := mul_eq_one_comm.1 h
  have e1 : Ji * Jᵀ = ε • (1 : Matrix n n k) := by rw [hε, Matrix.mul_smul, h']
  have e2 : ε • (Jiᵀ * J) = 1 := by
    rw [← Matrix.mul_smul, ← hε, ← Matrix.transpose_mul, h, Matrix.transpose_one]
  calc adj J Ji (adj J Ji M) = (Ji * Jᵀ) * M * (Jiᵀ * J) := by
        simp only [adj, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = M * (ε • (Jiᵀ * J)) := by rw [e1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul]
    _ = M := by rw [e2, Matrix.mul_one]

theorem adj_aeval (h : J * Ji = 1) (M : Matrix n n k) (f : k[X]) :
    adj J Ji (aeval M f) = aeval (adj J Ji M) f := by
  have hp : ∀ r : ℕ, adj J Ji (M ^ r) = adj J Ji M ^ r := fun r => by
    induction r with
    | zero => simpa using adj_one h
    | succ r ih => rw [pow_succ, adj_mul h, ih, pow_succ']
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, adj_add, hp, hq]
  | monomial r a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, ← hp]
    simp only [adj, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

variable {ν : n → ℤ}

theorem supp_inv (h : J * Ji = 1) (hs : ∀ i j, ν i + ν j ≠ 0 → J i j = 0) :
    ∀ i j, ν i + ν j ≠ 0 → Ji i j = 0 := by
  let T : Matrix n n k := Matrix.of fun i j => if ν i + ν j = 0 then Ji i j else 0
  have hT : J * T = 1 := by
    ext i j
    have h1 : (J * T) i j = if ν i = ν j then (J * Ji) i j else 0 := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      split_ifs with hij
      · refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : ν i + ν a = 0
        · simp [T, show ν a + ν j = 0 by omega]
        · rw [hs i a ha, zero_mul, zero_mul]
      · refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : ν i + ν a = 0
        · simp [T, show ¬ (ν a + ν j = 0) by omega]
        · rw [hs i a ha, zero_mul]
    rw [h1, h]
    split_ifs with hij
    · rfl
    · exact (Matrix.one_apply_ne (by rintro rfl; exact hij rfl)).symm
  have : Ji = T := by
    calc Ji = Ji * (J * T) := by rw [hT, Matrix.mul_one]
      _ = T := by rw [← Matrix.mul_assoc, mul_eq_one_comm.1 h, Matrix.one_mul]
  intro i j hij
  rw [this]
  simp [T, hij]

theorem adj_entry (h : J * Ji = 1) (hs : ∀ i j, ν i + ν j ≠ 0 → J i j = 0) {M : Matrix n n k} {i j : n}
    (hM : ∀ a b, ν a = - ν j → ν b = - ν i → M a b = 0) : adj J Ji M i j = 0 := by
  rw [adj, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : ν a + ν j = 0
  · rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
    intro b _
    by_cases hb : ν i + ν b = 0
    · rw [Matrix.transpose_apply, hM a b (by omega) (by omega), mul_zero]
    · rw [supp_inv h hs i b hb, zero_mul]
  · rw [hs a j ha, mul_zero]

theorem adj_deg (h : J * Ji = 1) (hs : ∀ i j, ν i + ν j ≠ 0 → J i j = 0) {M : Matrix n n k} {r : ℤ}
    (hM : Deg ν r M) : Deg ν r (adj J Ji M) :=
  fun _ _ hij => adj_entry h hs fun a b ha hb => hM a b (by omega)

theorem adj_blk (h : J * Ji = 1) (hs : ∀ i j, ν i + ν j ≠ 0 → J i j = 0) {M : Matrix n n k}
    (hM : Blk ν M) : Blk ν (adj J Ji M) :=
  fun _ _ hij => adj_entry h hs fun a b ha hb => hM a b (by omega)

/-- **The key step.** Let the form `J` be symmetric or alternating, and homogeneous for the grading `ν`. If isometries `y ∈ S`
are conjugated into block diagonal matrices by a block unitriangular matrix `v`, they are so by a block unitriangular isometry
`u = h v`, where `h = (v v*)^{-1/2}`. -/
theorem exists_isometry_conj (h2 : (2 : k) ≠ 0) (h : J * Ji = 1) {ε : k} (hε : Jᵀ = ε • J)
    (hs : ∀ i j, ν i + ν j ≠ 0 → J i j = 0) {v vi : Matrix n n k} (hv : vi * v = 1) (hvU : Deg ν 1 (v - 1))
    {S : Set (Matrix n n k)} (hS : ∀ y ∈ S, adj J Ji y * y = 1) (hL : ∀ y ∈ S, Blk ν (vi * y * v)) :
    ∃ u : Matrix n n k, adj J Ji u * u = 1 ∧ Deg ν 1 (u - 1) ∧ ∀ y ∈ S, Blk ν (adj J Ji u * y * u) := by
  have hv' := mul_eq_one_comm.1 hv
  set w := adj J Ji v with hw
  have hw1 : Deg ν 1 (w - 1) := by
    have h1 : w - 1 = adj J Ji (v - 1) := by
      have := adj_add (J := J) (Ji := Ji) (v - 1) 1
      rw [sub_add_cancel, adj_one h] at this
      rw [hw, this, add_sub_cancel_right]
    rw [h1]; exact adj_deg h hs hvU
  have hww : adj J Ji w = v := adj_adj h hε v
  have hwi : adj J Ji vi * w = 1 := by rw [hw, ← adj_mul h, hv', adj_one h]
  have key : ∀ a b : Matrix n n k, Deg ν 1 (a - 1) → Deg ν 1 (b - 1) → Deg ν 1 (a * b - 1) := fun a b ha hb => by
    have : a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) := by noncomm_ring
    rw [this]
    exact ((ha.mul hb).mono (by norm_num)).add (ha.add hb)
  -- `v v*` commutes with `S`
  have hcomm : ∀ y ∈ S, y * (v * w) = v * w * y := by
    intro y hy
    set d := vi * y * v with hd
    have hyv : y * v = v * d := by
      rw [hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hv', Matrix.one_mul]
    have hdd : Blk ν (adj J Ji d) := adj_blk h hs (hL y hy)
    have e1 : adj J Ji d * (w * v) * d = w * v := by
      have : adj J Ji d * w = w * adj J Ji y := by rw [hw, ← adj_mul h, ← adj_mul h, hyv]
      calc adj J Ji d * (w * v) * d = (adj J Ji d * w) * (v * d) := by simp only [Matrix.mul_assoc]
        _ = w * (adj J Ji y * y) * v := by rw [this, ← hyv]; simp only [Matrix.mul_assoc]
        _ = w * v := by rw [hS y hy, Matrix.mul_one]
    set m := w * v - 1 with hm
    have hmU : Deg ν 1 m := key w v hw1 hvU
    have hwv : w * v = 1 + m := by rw [hm]; abel
    have e2 : adj J Ji d * d - 1 = m - adj J Ji d * m * d := by
      rw [hwv] at e1
      have e3 : adj J Ji d * d + adj J Ji d * m * d = 1 + m := by
        rw [← e1]; noncomm_ring
      rw [sub_eq_sub_iff_add_eq_add, e3, add_comm]
    have e4 : adj J Ji d * d = 1 := by
      rw [← sub_eq_zero]
      ext i j
      by_cases hij : ν i = ν j
      · have h5 := (hdd.deg.mul hmU).mul (hL y hy).deg i j (by omega)
        rw [e2, Matrix.sub_apply, hmU i j (by omega), h5, sub_zero]; rfl
      · rw [Matrix.sub_apply, hdd.mul (hL y hy) i j hij, Matrix.one_apply_ne (by rintro rfl; exact hij rfl), sub_zero]; rfl
    have e5 : w * v * d = d * (w * v) := by
      calc w * v * d = d * adj J Ji d * (w * v * d) := by rw [mul_eq_one_comm.1 e4, Matrix.one_mul]
        _ = d * (adj J Ji d * (w * v) * d) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [e1]
    calc y * (v * w) = v * d * w := by rw [← Matrix.mul_assoc, hyv]
      _ = v * (d * (w * v)) * vi := by
        simp only [Matrix.mul_assoc]; rw [hv', Matrix.mul_one]
      _ = v * w * (v * d) * vi := by rw [← e5]; simp only [Matrix.mul_assoc]
      _ = v * w * y := by rw [← hyv]; simp only [Matrix.mul_assoc]; rw [hv', Matrix.mul_one]
  set m := v * w - 1 with hm
  have hmU : Deg ν 1 m := key v w hvU hw1
  have hvw : v * w = 1 + m := by rw [hm]; abel
  have hma : adj J Ji m = m := by
    have h1 : adj J Ji (v * w) = v * w := by rw [adj_mul h, hww]
    rw [hvw, adj_add, adj_one h] at h1
    exact add_left_cancel h1
  obtain ⟨N, hN⟩ := exists_deg_zero (k := k) ν
  obtain ⟨f, g, hfg, c, hc⟩ := exists_invSqrt h2 N
  set z := aeval m f with hz
  have hza : adj J Ji z = z := by rw [hz, adj_aeval h, hma]
  have hm0 : m ^ (N + 1) = 0 := hN _ ((hmU.pow (N + 1)).mono (by push_cast; omega))
  have hz2 : z * z * (v * w) = 1 := by
    have := congrArg (aeval m) hc
    simp only [map_sub, map_mul, map_pow, map_add, map_one, aeval_X, hm0, zero_mul] at this
    rw [hvw, ← pow_two, hz]
    exact sub_eq_zero.1 this
  have hz1 : Deg ν 1 (z - 1) := by
    have : z - 1 = m * aeval m g := by
      rw [hz, hfg, map_add, map_one, map_mul, aeval_X, add_sub_cancel_left]
    rw [this]
    simpa using hmU.mul (hmU.aeval g)
  have hzc : ∀ y ∈ S, y * z = z * y := fun y hy => by
    have h1 : Commute y m := by
      have : Commute y (v * w) := hcomm y hy
      exact this.sub_right (Commute.one_right y)
    exact commute_aeval h1 f
  have hu : adj J Ji (z * v) = w * z := by rw [adj_mul h, hza]
  have hwz : w * z * z * v = 1 := by
    have h1 : (z * z * v) * w = 1 := by rw [Matrix.mul_assoc]; exact hz2
    have := mul_eq_one_comm.1 h1
    simpa only [Matrix.mul_assoc] using this
  refine ⟨z * v, ?_, key z v hz1 hvU, fun y hy => ?_⟩
  · rw [hu, ← Matrix.mul_assoc]; exact hwz
  · have h1 : w * z * z = vi := by
      calc w * z * z = w * z * z * (v * vi) := by rw [hv', Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, hwz, Matrix.one_mul]
    have : adj J Ji (z * v) * y * (z * v) = vi * y * v := by
      rw [hu, ← h1]
      calc w * z * y * (z * v) = w * z * (y * z) * v := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hzc y hy]; simp only [Matrix.mul_assoc]
    rw [this]; exact hL y hy

end core
/-! ### Totally isotropic subspaces -/

section isotropic
variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {B : LinearMap.BilinForm k V} {ε : k}

omit [FiniteDimensional k V] in
theorem isRefl_of_eps (hε : ∀ v w, B v w = ε * B w v) : B.IsRefl := fun v w h => by rw [hε, h, mul_zero]

/-- If `W` is a complement of `R^⊥`, every functional on `W` is `B(r, ·)` for some `r ∈ R`, depending linearly on it. -/
theorem exists_pairing (hnd : B.Nondegenerate) (hε : ∀ v w, B v w = ε * B w v) {R W : Submodule k V}
    (hW : IsCompl W (B.orthogonal R)) :
    ∃ φ : V →ₗ[k] V, (∀ v, φ v ∈ R) ∧ ∀ v, ∀ w ∈ W, B (φ v) w = B v w := by
  let π : V →ₗ[k] V := W.projection _ hW
  refine ⟨(B.toDual hnd).symm.toLinearMap ∘ₗ (LinearMap.lcomp k k π) ∘ₗ B, fun v => ?_, fun v w hw => ?_⟩
  · rw [← LinearMap.BilinForm.orthogonal_orthogonal hnd (isRefl_of_eps hε) R, LinearMap.BilinForm.mem_orthogonal_iff]
    intro a ha
    refine isRefl_of_eps hε _ _ ?_
    refine (LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnd) _ a).trans ?_
    change B v (W.projection _ hW a) = 0
    rw [Submodule.projection_apply_of_mem_right hW ha, map_zero]
  · refine (LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnd) _ w).trans ?_
    change B v (W.projection _ hW w) = _
    rw [Submodule.projection_apply_of_mem_left hW hw]

/-- If `2 ≠ 0`, the orthogonal of a totally isotropic subspace has a totally isotropic complement. -/
theorem exists_isotropic_compl (h2 : (2 : k) ≠ 0) (hnd : B.Nondegenerate) (hε : ∀ v w, B v w = ε * B w v)
    {R : Submodule k V} (hR : R ≤ B.orthogonal R) :
    ∃ W : Submodule k V, W ≤ B.orthogonal W ∧ IsCompl W (B.orthogonal R) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (B.orthogonal R)
  obtain ⟨φ, hφ, hφW⟩ := exists_pairing hnd hε hW.symm
  have hc : (2 : k) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  refine ⟨W.map (LinearMap.id - (2⁻¹ : k) • φ), ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨w', hw', rfl⟩
    have e1 := hφW w' w hw
    have e2 : B w' (φ w) = B w' w := by rw [hε, hφW w w' hw', ← hε]
    have e3 : B (φ w') (φ w) = 0 := LinearMap.BilinForm.mem_orthogonal_iff.1 (hR (hφ w)) _ (hφ w')
    change B (w' - (2⁻¹ : k) • φ w') (w - (2⁻¹ : k) • φ w) = 0
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, e1, e2, e3]
    linear_combination (-B w' w) * hc
  · rw [Submodule.disjoint_def]
    rintro _ ⟨w, hw, rfl⟩ h
    have h1 : w ∈ B.orthogonal R := by
      have := Submodule.add_mem _ h (Submodule.smul_mem _ (2⁻¹ : k) (hR (hφ w)))
      simpa using this
    rw [Submodule.disjoint_def.1 hW.symm.disjoint w hw h1, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top ▸ Submodule.mem_top : x ∈ B.orthogonal R ⊔ W)
    refine Submodule.mem_sup.2 ⟨_, ⟨w, hw, rfl⟩, a + (2⁻¹ : k) • φ w, Submodule.add_mem _ ha
      (Submodule.smul_mem _ _ (hR (hφ w))), ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply]; abel

/-- **Complements from isotropic subspaces.** If `R = N ∩ N^⊥` and `V = R' ⊕ R^⊥`, then `(N^⊥ ∩ R'^⊥) + R'` is a complement
of `N`. -/
theorem isCompl_of_radical (hnd : B.Nondegenerate) (hε : ∀ v w, B v w = ε * B w v) {N R' : Submodule k V}
    (h : IsCompl R' (B.orthogonal (N ⊓ B.orthogonal N))) :
    IsCompl N ((B.orthogonal N ⊓ B.orthogonal R') ⊔ R') := by
  have hr := isRefl_of_eps hε
  set R := N ⊓ B.orthogonal N with hR
  have hoo := LinearMap.BilinForm.orthogonal_orthogonal hnd hr
  have hNR : N ≤ B.orthogonal R := fun x hx => LinearMap.BilinForm.mem_orthogonal_iff.2 fun r hr' =>
    hr _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 hr'.2 x hx)
  have hNR' : B.orthogonal N ≤ B.orthogonal R := fun x hx => LinearMap.BilinForm.mem_orthogonal_iff.2 fun r hr' =>
    LinearMap.BilinForm.mem_orthogonal_iff.1 hx r hr'.1
  have hz : ∀ x ∈ R, x ∈ B.orthogonal R' → x = 0 := fun x hx hx' => by
    refine hnd.1 x fun y => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top : y ∈ R' ⊔ B.orthogonal R)
    have h1 : B x a = 0 := hr _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 hx' a ha)
    have h2 : B x b = 0 := LinearMap.BilinForm.mem_orthogonal_iff.1 hb x hx
    rw [map_add, h1, h2, add_zero]
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨a, ha, r, hr', rfl⟩ := Submodule.mem_sup.1 hx'
    have h1 : r ∈ B.orthogonal R := by
      have := Submodule.sub_mem _ (hNR hx) (hNR' ha.1)
      rwa [add_sub_cancel_left] at this
    obtain rfl := Submodule.disjoint_def.1 h.disjoint r hr' h1
    rw [add_zero] at hx ⊢
    exact hz a ⟨hx, ha.1⟩ ha.2
  · rw [codisjoint_iff, ← hoo (N ⊔ _)]
    have : B.orthogonal (N ⊔ (B.orthogonal N ⊓ B.orthogonal R' ⊔ R')) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hx' : ∀ y ∈ N ⊔ (B.orthogonal N ⊓ B.orthogonal R' ⊔ R'), B y x = 0 := fun y hy =>
        LinearMap.BilinForm.mem_orthogonal_iff.1 hx y hy
      have h1 : x ∈ B.orthogonal N := LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy =>
        hx' y (Submodule.mem_sup_left hy)
      have h2 : x ∈ B.orthogonal R' := LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy =>
        hx' y (Submodule.mem_sup_right (Submodule.mem_sup_right hy))
      have h3 : x ∈ N ⊔ R' := by
        rw [← hoo (N ⊔ R')]
        refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy => ?_
        have hy' := LinearMap.BilinForm.mem_orthogonal_iff.1 hy
        exact hx' y (Submodule.mem_sup_right (Submodule.mem_sup_left
          ⟨LinearMap.BilinForm.mem_orthogonal_iff.2 fun a ha => hy' a (Submodule.mem_sup_left ha),
            LinearMap.BilinForm.mem_orthogonal_iff.2 fun a ha => hy' a (Submodule.mem_sup_right ha)⟩))
      obtain ⟨a, ha, r, hr', rfl⟩ := Submodule.mem_sup.1 h3
      have h4 : r ∈ B.orthogonal R := by
        have := Submodule.sub_mem _ (hNR' h1) (hNR ha)
        rwa [add_sub_cancel_left] at this
      obtain rfl := Submodule.disjoint_def.1 h.disjoint r hr' h4
      rw [add_zero] at h1 h2 ⊢
      exact hz a ⟨ha, h1⟩ h2
    rw [this]
    rw [eq_top_iff]
    intro x _
    exact LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy => by
      rw [(Submodule.mem_bot k).1 hy]; exact LinearMap.map_zero₂ B x

/-- **A basis adapted to a totally isotropic subspace** `R`, in matrix form: the columns of `P` have weights `1` (a basis of `R`),
`0` and `-1`, columns whose weights do not add up to zero are orthogonal, and `R`, `R^⊥` are the sums of the weight spaces of weight
`≥ 1`, `≥ 0`. -/
theorem exists_adapted {n : Type*} [Fintype n] [DecidableEq n] {B : LinearMap.BilinForm k (n → k)} (h2 : (2 : k) ≠ 0)
    (hnd : B.Nondegenerate) (hε : ∀ v w, B v w = ε * B w v) {R : Submodule k (n → k)} (hR : R ≤ B.orthogonal R) :
    ∃ (P Q : Matrix n n k) (ν : n → ℤ), Q * P = 1 ∧ (∀ i, ν i = 1 ∨ ν i = 0 ∨ ν i = -1) ∧
      (∀ i j, ν i + ν j ≠ 0 → B (P *ᵥ Pi.single i 1) (P *ᵥ Pi.single j 1) = 0) ∧
      (∀ x, x ∈ R ↔ ∀ i, ν i < 1 → (Q *ᵥ x) i = 0) ∧ (∀ x, x ∈ B.orthogonal R ↔ ∀ i, ν i < 0 → (Q *ᵥ x) i = 0) := by
  have hr := isRefl_of_eps hε
  have mo : ∀ {N : Submodule k (n → k)} {x}, x ∈ B.orthogonal N ↔ ∀ y ∈ N, B y x = 0 := LinearMap.BilinForm.mem_orthogonal_iff
  obtain ⟨W, hWi, hW⟩ := exists_isotropic_compl h2 hnd hε hR
  obtain ⟨φ, hφ, hφW⟩ := exists_pairing hnd hε hW
  let M := B.orthogonal (R ⊔ W)
  have hMR : ∀ m ∈ M, m ∈ B.orthogonal R := fun m hm => mo.2 fun y hy => mo.1 hm y (Submodule.mem_sup_left hy)
  have hMW : ∀ m ∈ M, ∀ w ∈ W, B w m = 0 := fun m hm w hw => mo.1 hm w (Submodule.mem_sup_right hw)
  let f : (R × W × M) →ₗ[k] (n → k) := R.subtype.coprod (W.subtype.coprod M.subtype)
  have hf : ∀ r w m, f (r, w, m) = r.1 + (w.1 + m.1) := fun _ _ _ => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨r, w, m⟩ h
    rw [hf] at h
    have hw : w.1 = 0 := by
      refine Submodule.disjoint_def.1 hW.disjoint _ w.2 ?_
      have : w.1 = -(r.1 + m.1) := by rw [eq_neg_iff_add_eq_zero, ← h]; abel
      rw [this]
      exact Submodule.neg_mem _ (Submodule.add_mem _ (hR r.2) (hMR _ m.2))
    rw [hw, zero_add] at h
    have hr0 : r.1 = 0 := by
      refine hnd.1 _ fun y => ?_
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top ▸ Submodule.mem_top : y ∈ W ⊔ B.orthogonal R)
      have h1 : B r.1 a = 0 := by
        rw [eq_neg_of_add_eq_zero_left h, map_neg, LinearMap.neg_apply, hr _ _ (hMW _ m.2 a ha), neg_zero]
      rw [map_add, h1, mo.1 hb _ r.2, add_zero]
    rw [hr0, zero_add] at h
    ext1
    · exact Subtype.ext hr0
    · ext1
      · exact Subtype.ext hw
      · exact Subtype.ext h
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨w, hw, a, ha, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top ▸ Submodule.mem_top : x ∈ W ⊔ B.orthogonal R)
    refine ⟨(⟨φ a, hφ a⟩, ⟨w, hw⟩, ⟨a - φ a, mo.2 fun y hy => ?_⟩), by rw [hf]; simp only; abel⟩
    obtain ⟨r, hr', w', hw', rfl⟩ := Submodule.mem_sup.1 hy
    have h1 : B r (a - φ a) = 0 := mo.1 (Submodule.sub_mem _ ha (hR (hφ a))) r hr'
    have h2 : B w' (a - φ a) = 0 := hr _ _ (by rw [map_sub, LinearMap.sub_apply, hφW a w' hw', sub_self])
    rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
  let e : (R × W × M) ≃ₗ[k] (n → k) := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  have he : ∀ r w m, e (r, w, m) = r.1 + (w.1 + m.1) := fun _ _ _ => rfl
  let b₀ := ((Module.finBasis k R).prod ((Module.finBasis k W).prod (Module.finBasis k M))).map e
  let σ := Fintype.equivOfCardEq ((Module.finrank_eq_card_basis b₀).symm.trans (Module.finrank_fintype_fun_eq_card k))
  let b := b₀.reindex σ
  let ν₀ : Fin (Module.finrank k R) ⊕ (Fin (Module.finrank k W) ⊕ Fin (Module.finrank k M)) → ℤ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) (fun _ => 0))
  have hR' : ∀ x, x ∈ R ↔ (e.symm x).2 = 0 := fun x => by
    obtain ⟨⟨r, w, m⟩, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    constructor
    · intro h
      have : e (r, w, m) = e (⟨_, h⟩, 0, 0) := by simp [he]
      rw [e.injective this]; rfl
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h
      rw [he]; simp
  have hRo : ∀ x, x ∈ B.orthogonal R ↔ (e.symm x).2.1 = 0 := fun x => by
    obtain ⟨⟨r, w, m⟩, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply, he]
    constructor
    · intro h
      refine Subtype.ext (Submodule.disjoint_def.1 hW.disjoint _ w.2 ?_)
      have := Submodule.sub_mem _ h (Submodule.add_mem _ (hR r.2) (hMR _ m.2))
      convert this using 1; abel
    · intro h
      change w = 0 at h
      rw [h]
      exact Submodule.add_mem _ (hR r.2) (Submodule.add_mem _ (Submodule.zero_mem _) (hMR _ m.2))
  have hrepr : ∀ x, (LinearMap.toMatrix' b.equivFun.toLinearMap) *ᵥ x = b.equivFun x := fun x => by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  have hcol : ∀ x, (LinearMap.toMatrix' b.equivFun.symm.toLinearMap) *ᵥ x = b.equivFun.symm x := fun x => by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  have hbi : ∀ i, b.equivFun.symm (Pi.single i 1) = b₀ (σ.symm i) := fun i => by
    rw [LinearEquiv.symm_apply_eq, ← b₀.reindex_apply σ i]
    ext j
    exact (b.equivFun_self i j).symm ▸ (by rw [Pi.single_apply]; exact if_congr eq_comm rfl rfl)
  have hco : ∀ x i, b.equivFun x (σ i) = b₀.repr x i := fun x i => by
    rw [Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply]
  refine ⟨LinearMap.toMatrix' b.equivFun.symm.toLinearMap, LinearMap.toMatrix' b.equivFun.toLinearMap, ν₀ ∘ σ.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · intro i
    rcases h : σ.symm i with j | j | j <;> simp [h, ν₀]
  · intro i j hij
    rw [hcol, hcol, hbi, hbi]
    simp only [Function.comp_apply] at hij
    generalize σ.symm i = i at hij
    generalize σ.symm j = j at hij
    have b1 : ∀ i, b₀ (Sum.inl i) ∈ R := fun i => by simp [b₀, he]
    have b2 : ∀ i, b₀ (Sum.inr (Sum.inl i)) ∈ W := fun i => by simp [b₀, he]
    have b3 : ∀ i, b₀ (Sum.inr (Sum.inr i)) ∈ M := fun i => by simp [b₀, he]
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [ν₀, Sum.elim_inl, Sum.elim_inr] at hij
    · exact mo.1 (hR (b1 j)) _ (b1 i)
    · exact absurd rfl hij
    · exact mo.1 (hMR _ (b3 j)) _ (b1 i)
    · exact absurd rfl hij
    · exact mo.1 (hWi (b2 j)) _ (b2 i)
    · exact hMW _ (b3 j) _ (b2 i)
    · exact hr _ _ (mo.1 (hMR _ (b3 i)) _ (b1 j))
    · exact hr _ _ (hMW _ (b3 i) _ (b2 j))
    · exact absurd rfl hij
  · intro x
    rw [hR', hrepr, ← σ.forall_congr_right]
    simp only [hco, Function.comp_apply, Equiv.symm_apply_apply]
    generalize hy : e.symm x = y
    obtain ⟨r, w, m⟩ := y
    constructor
    · intro h i hi
      obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h
      rcases i with i | i | i
      · exact absurd hi (lt_irrefl _)
      · simp [b₀, hy]
      · simp [b₀, hy]
    · intro h
      have h1 : w = 0 := (Module.finBasis k W).ext_elem fun i => by
        have := h (Sum.inr (Sum.inl i)) (by simp [ν₀])
        simpa [b₀, hy] using this
      have h2 : m = 0 := (Module.finBasis k M).ext_elem fun i => by
        have := h (Sum.inr (Sum.inr i)) (by simp [ν₀])
        simpa [b₀, hy] using this
      rw [h1, h2]; rfl
  · intro x
    rw [hRo, hrepr, ← σ.forall_congr_right]
    simp only [hco, Function.comp_apply, Equiv.symm_apply_apply]
    generalize hy : e.symm x = y
    obtain ⟨r, w, m⟩ := y
    constructor
    · intro h i hi
      change w = 0 at h
      rw [h] at hy
      rcases i with i | i | i
      · exact absurd hi (by simp [ν₀])
      · simp [b₀, hy]
      · exact absurd hi (by simp [ν₀])
    · intro h
      exact (Module.finBasis k W).ext_elem fun i => by
        have := h (Sum.inr (Sum.inl i)) (by simp [ν₀])
        simpa [b₀, hy] using this

end isotropic
/-! ### Isometries and cocharacters -/

section gram
variable {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of the form `B(P v, P w)`. -/
noncomputable def gram (B : LinearMap.BilinForm k (n → k)) (P : Matrix n n k) : Matrix n n k :=
  Matrix.of fun i j => B (P *ᵥ Pi.single i 1) (P *ᵥ Pi.single j 1)

theorem gram_apply (B : LinearMap.BilinForm k (n → k)) (P : Matrix n n k) (v w : n → k) :
    B (P *ᵥ v) (P *ᵥ w) = v ⬝ᵥ (gram B P *ᵥ w) := by
  have h : B.compl₁₂ (Matrix.toLin' P) (Matrix.toLin' P) = Matrix.toLinearMap₂' k (gram B P) := by
    refine (Matrix.toLinearMap₂'_toMatrix' (R := k) _).symm.trans (congrArg _ ?_)
    ext i j
    rw [LinearMap.toMatrix₂'_apply]; rfl
  have := LinearMap.congr_fun₂ h v w
  rwa [Matrix.toLinearMap₂'_apply'] at this

theorem gram_mul (B : LinearMap.BilinForm k (n → k)) (P M : Matrix n n k) : gram B (P * M) = Mᵀ * gram B P * M := by
  ext i j
  have : gram B (P * M) i j = B (P *ᵥ (M *ᵥ Pi.single i 1)) (P *ᵥ (M *ᵥ Pi.single j 1)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; rfl
  rw [this, gram_apply, Matrix.mul_assoc, Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, single_one_dotProduct, Matrix.mulVec_single_one]
  rfl

/-- `x` preserves `B`. -/
def Isom (B : LinearMap.BilinForm k (n → k)) (x : Matrix n n k) : Prop := ∀ v w, B (x *ᵥ v) (x *ᵥ w) = B v w

theorem Isom.gram {B : LinearMap.BilinForm k (n → k)} {x : Matrix n n k} (h : Isom B x) (P : Matrix n n k) :
    gram B (x * P) = gram B P := by
  ext i j
  change B ((x * P) *ᵥ _) ((x * P) *ᵥ _) = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]; rfl

theorem isom_of_gram {B : LinearMap.BilinForm k (n → k)} {x P Q : Matrix n n k} (hPQ : P * Q = 1)
    (h : gram B (x * P) = gram B P) : Isom B x := by
  have e : ∀ v, P *ᵥ (Q *ᵥ v) = v := fun v => by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
  intro v w
  have h1 := gram_apply B (x * P) (Q *ᵥ v) (Q *ᵥ w)
  rwa [h, ← gram_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e, e] at h1

theorem exists_gram_inv {B : LinearMap.BilinForm k (n → k)} (hnd : B.Nondegenerate) {P Q : Matrix n n k} (hPQ : P * Q = 1) :
    ∃ Ji, gram B P * Ji = 1 := by
  have hu : IsUnit (gram B P) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : P *ᵥ w = 0 := hnd.2 _ fun v => by
      have : v = P *ᵥ (Q *ᵥ v) := by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
      rw [this, gram_apply, hw0, dotProduct_zero]
    apply hw
    rw [← Matrix.one_mulVec w, ← mul_eq_one_comm.1 hPQ, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  obtain ⟨J, hJ⟩ := hu.exists_right_inv
  exact ⟨J, hJ⟩

theorem gram_transpose {B : LinearMap.BilinForm k (n → k)} {ε : k} (hε : ∀ v w, B v w = ε * B w v) (P : Matrix n n k) :
    (gram B P)ᵀ = ε • gram B P := by
  ext i j
  exact hε _ _

theorem gram_diagonal {B : LinearMap.BilinForm k (n → k)} (P : Matrix n n k) (d : n → k) (i j : n) :
    gram B (P * diagonal d) i j = d i * gram B P i j * d j := by
  rw [gram_mul, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- For a unit of infinite order. -/
theorem exists_zpow_ne_one (k : Type*) [Field k] [IsAlgClosed k] {m : ℤ} (hm : m ≠ 0) : ∃ t : kˣ, t ^ m ≠ 1 := by
  by_contra! h
  have h1 : ∀ t : kˣ, t ^ m.natAbs = 1 := fun t => by
    rcases Int.natAbs_eq m with h2 | h2
    · have := h t; rw [h2, zpow_natCast] at this; exact this
    · have := h t; rw [h2, _root_.zpow_neg, inv_eq_one, zpow_natCast] at this; exact this
  have hN : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  have : (X * (X ^ m.natAbs - 1) : k[X]) = 0 := by
    refine Polynomial.funext fun t => ?_
    by_cases ht : t = 0
    · simp [ht]
    · have := congrArg Units.val (h1 (Units.mk0 t ht))
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at this
      simp [this]
  rcases mul_eq_zero.1 this with h2 | h2
  · exact X_ne_zero h2
  · exact (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hN) (1 : k)) (by rwa [C_1])

end gram

section group
variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

open SpecialLinear

theorem pm_one : pointMatrix (1 : WithConv (GLHopf k n →ₐ[k] k)) = 1 := by
  rw [← pm_eq, map_one]; rfl

theorem pm_inv_mul (x : WithConv (GLHopf k n →ₐ[k] k)) : pointMatrix x⁻¹ * pointMatrix x = 1 := by
  rw [← pm_mul, inv_mul_cancel, pm_one]

theorem pm_mul_inv (x : WithConv (GLHopf k n →ₐ[k] k)) : pointMatrix x * pointMatrix x⁻¹ = 1 := by
  rw [← pm_mul, mul_inv_cancel, pm_one]

theorem exists_pm {P Q : Matrix n n k} (h : Q * P = 1) :
    ∃ g : WithConv (GLHopf k n →ₐ[k] k), pointMatrix g = P ∧ pointMatrix g⁻¹ = Q := by
  have hg : pointMatrix ((GLHopf.pointsEquiv k k n).symm ⟨P, Q, mul_eq_one_comm.1 h, h⟩) = P := by
    rw [← pm_eq, MulEquiv.apply_symm_apply]
  refine ⟨_, hg, ?_⟩
  have h1 := pm_mul_inv ((GLHopf.pointsEquiv k k n).symm ⟨P, Q, mul_eq_one_comm.1 h, h⟩)
  rw [hg] at h1
  calc _ = Q * (P * pointMatrix ((GLHopf.pointsEquiv k k n).symm ⟨P, Q, mul_eq_one_comm.1 h, h⟩)⁻¹) := by
        exact (Matrix.one_mul _).symm.trans ((congrArg (· * _) h.symm).trans (Matrix.mul_assoc _ _ _))
    _ = Q := by rw [h1, Matrix.mul_one]

variable [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem pm_cocharEval (ν : n → ℤ) (t : kˣ) :
    pointMatrix (cocharEval (GL.cocharOfWeights k ν) t) = diagonal fun i => (t : k) ^ ν i := by
  ext i j
  change (cocharEval (GL.cocharOfWeights k ν) t).ofConv (glX k n i j) = _
  rw [cocharEval_apply, cocharAlg_cocharOfWeights]
  change laurentEvalT (k := k) k t (GLHopf.cocharBialgHom k ν (glX k n i j)) = _
  rw [GLHopf.cocharBialgHom_glX]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, laurentEvalT_T, diagonal_apply_eq]
  · rw [ite_eq_right hij, map_zero, diagonal_apply_ne _ hij]

omit [IsAlgClosed k] in
theorem par_iff (g : WithConv (GLHopf k n →ₐ[k] k)) (ν : n → ℤ) (x : WithConv (GLHopf k n →ₐ[k] k)) :
    x ∈ parSubgroup k k (cocharConj g (GL.cocharOfWeights k ν)) ↔
      Deg ν 0 (pointMatrix g⁻¹ * pointMatrix x * pointMatrix g) := by
  rw [← killsIdeal_parabolic_iff, killsIdeal_dynamicParabolicIdeal_cocharConj_iff,
    killsIdeal_dynamicParabolicIdeal_cocharOfWeights_iff, ← pm_mul, ← pm_mul]
  simp only [Deg, add_zero]; rfl

omit [IsAlgClosed k] in
theorem levi_iff (g : WithConv (GLHopf k n →ₐ[k] k)) (ν : n → ℤ) (x : WithConv (GLHopf k n →ₐ[k] k)) :
    x ∈ leviSubgroup k k (cocharConj g (GL.cocharOfWeights k ν)) ↔
      Blk ν (pointMatrix g⁻¹ * pointMatrix x * pointMatrix g) := by
  rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_cocharConj_iff,
    killsIdeal_dynamicLeviIdeal_cocharOfWeights_iff, ← pm_mul, ← pm_mul]
  rfl

omit [IsAlgClosed k] in
theorem uni_iff (g : WithConv (GLHopf k n →ₐ[k] k)) (ν : n → ℤ) (x : WithConv (GLHopf k n →ₐ[k] k)) :
    x ∈ uniSubgroup k k (cocharConj g (GL.cocharOfWeights k ν)) ↔
      Deg ν 1 (pointMatrix g⁻¹ * pointMatrix x * pointMatrix g - 1) := by
  rw [← killsIdeal_unipotent_iff, conj_unip_iff,
    killsIdeal_dynamicUnipotentIdeal_cocharOfWeights_iff, ← pm_mul, ← pm_mul]
  change (∀ i j, ν i < ν j → pointMatrix (g⁻¹ * x * g) i j = 0) ∧
    (∀ i j, ν i = ν j → pointMatrix (g⁻¹ * x * g) i j = if i = j then 1 else 0) ↔ _
  constructor
  · rintro ⟨h1, h2⟩ i j hij
    rw [Matrix.sub_apply, Matrix.one_apply]
    by_cases h : ν i = ν j
    · rw [h2 i j h, sub_self]
    · rw [h1 i j (by omega), ite_eq_right (by rintro rfl; exact h rfl), sub_zero]
  · intro h
    have h' : ∀ i j, ν i ≤ ν j → pointMatrix (g⁻¹ * x * g) i j = if i = j then 1 else 0 := fun i j hij => by
      have := h i j (by omega)
      rw [Matrix.sub_apply, Matrix.one_apply, sub_eq_zero] at this
      exact this
    exact ⟨fun i j hij => by rw [h' i j hij.le, ite_eq_right (by rintro rfl; omega)], fun i j hij => h' i j hij.le⟩

/-- `cocharConj g (cocharOfWeights ν)` consists of isometries iff the form is homogeneous for the grading `ν` in the basis `g`. -/
theorem isom_cochar_iff (B : LinearMap.BilinForm k (n → k)) (g : WithConv (GLHopf k n →ₐ[k] k)) (ν : n → ℤ) :
    (∀ t, Isom B (pointMatrix (cocharEval (cocharConj g (GL.cocharOfWeights k ν)) t))) ↔
      ∀ i j, ν i + ν j ≠ 0 → gram B (pointMatrix g) i j = 0 := by
  have e : ∀ t, pointMatrix (cocharEval (cocharConj g (GL.cocharOfWeights k ν)) t) * pointMatrix g =
      pointMatrix g * diagonal fun i => (t : k) ^ ν i := fun t => by
    rw [cocharEval_cocharConj, ← pm_mul, inv_mul_cancel_right, pm_mul, pm_cocharEval]
  constructor
  · intro h i j hij
    obtain ⟨t, ht⟩ := exists_zpow_ne_one k hij
    have h1 := congrFun (congrFun ((h t).gram (pointMatrix g)) i) j
    rw [e, gram_diagonal] at h1
    have h2 : ((t : k) ^ (ν i + ν j) - 1) * gram B (pointMatrix g) i j = 0 := by
      rw [zpow_add₀ t.ne_zero]; linear_combination h1
    refine (mul_eq_zero.1 h2).resolve_left fun h3 => ht (Units.ext ?_)
    rw [Units.val_zpow_eq_zpow_val, Units.val_one]; exact sub_eq_zero.1 h3
  · intro h t
    refine isom_of_gram (pm_mul_inv g) ?_
    rw [e]
    ext i j
    rw [gram_diagonal]
    by_cases hij : ν i + ν j = 0
    · have : (t : k) ^ ν i * (t : k) ^ ν j = 1 := by rw [← zpow_add₀ t.ne_zero, hij, zpow_zero]
      linear_combination (gram B (pointMatrix g) i j) * this
    · rw [h i j hij, mul_zero, zero_mul]

end group

/-! ### The theorem for a group of isometries -/

section main
variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]

open SpecialLinear

variable (I : Ideal (GLHopf k n)) [I.IsHopfIdeal k] {B : LinearMap.BilinForm k (n → k)} {ε : k}

local notation "pull" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

omit [IsAlgClosed k] in
theorem kills_pull (y : WithConv ((GLHopf k n ⧸ I) →ₐ[k] k)) : KillsIdeal k (GLHopf k n) I (pull y) := fun a ha => by
  change y.ofConv (Ideal.Quotient.mk I a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]

/-- If `V` is semisimple for a group `K'` of isometries, then `K'` is completely reducible in `H = Spec (GLHopf k n ⧸ I)`. -/
theorem crInClosed_of_crInGL (h2 : (2 : k) ≠ 0) (hnd : B.Nondegenerate) (hε : ∀ v w, B v w = ε * B w v)
    (hiso : ∀ x, KillsIdeal k (GLHopf k n) I x → Isom B (pointMatrix x))
    (hco : ∀ c : Cocharacter k ((Spec ↧(GLHopf k n)).asOver (Spec ↧k)), (∀ t, Isom B (pointMatrix (cocharEval c t))) →
      CocharFactorsThrough I c)
    (K' : Ideal (GLHopf k n ⧸ I)) [K'.IsHopfIdeal k] (hcr : IsCRInGL k n I K') : IsCRInClosed k n I K' := by
  intro d hd
  obtain ⟨c, hc, rfl⟩ : ∃ c hc, cocharRestrict I c hc = d :=
    ⟨_, _, cocharRestrict_cocharOfQuotient I d (cocharFactorsThrough_cocharOfQuotient_self I d)⟩
  obtain ⟨g, ν, rfl⟩ := exists_diag c
  have hpar : ∀ (c : Cocharacter k ((Spec ↧(GLHopf k n)).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
      (y : WithConv ((GLHopf k n ⧸ I) →ₐ[k] k)),
      Spec.mapMulEquiv y ∈ dynamicParabolic k _ (cocharRestrict I c hc) ↔ pull y ∈ parSubgroup k k c := fun c hc y => by
    rw [mem_dynamicParabolic_mapMulEquiv_iff, ← killsIdeal_parabolic_iff, ← map_mk_dynamicParabolicIdeal, killsIdeal_map_mk_iff,
      killsIdeal_parabolic_iff]
  have hlev : ∀ (c : Cocharacter k ((Spec ↧(GLHopf k n)).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
      (y : WithConv ((GLHopf k n ⧸ I) →ₐ[k] k)),
      Spec.mapMulEquiv y ∈ dynamicLevi k _ (cocharRestrict I c hc) ↔ pull y ∈ leviSubgroup k k c := fun c hc y => by
    rw [mem_dynamicLevi_mapMulEquiv_iff, ← killsIdeal_levi_iff, ← map_mk_dynamicLeviIdeal, killsIdeal_map_mk_iff,
      killsIdeal_levi_iff]
  obtain ⟨v, hv, hvl⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible (isReductive_GLScheme k n)
    _ (Y := (killSubgroup K').map pull) (by
      rintro _ ⟨y, hy, rfl⟩
      exact (hpar _ hc y).1 (hd ⟨y, hy, rfl⟩)) hcr
  set P := pointMatrix g with hP
  set Q := pointMatrix g⁻¹ with hQ
  have hQP : Q * P = 1 := pm_inv_mul g
  have hPQ : P * Q = 1 := pm_mul_inv g
  have cPQ : ∀ M : Matrix n n k, P * (Q * M) = M := fun M => by rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have cQP : ∀ M : Matrix n n k, Q * (P * M) = M := fun M => by rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
  obtain ⟨Ji, hJ⟩ := exists_gram_inv hnd hPQ
  have hs : ∀ i j, ν i + ν j ≠ 0 → gram B P i j = 0 := (isom_cochar_iff B g ν).1 fun t =>
    hiso _ ((cocharFactorsThrough_iff_forall_cocharEval _ _).1 hc t)
  have hadj : ∀ M, adj (gram B P) Ji M * M = 1 ↔ Mᵀ * gram B P * M = gram B P := fun M => by
    constructor
    · intro h
      calc _ = gram B P * (adj (gram B P) Ji M * M) := by
            simp only [adj, ← Matrix.mul_assoc]; rw [hJ, Matrix.one_mul]
        _ = _ := by rw [h, Matrix.mul_one]
    · intro h
      calc _ = Ji * (Mᵀ * gram B P * M) := by simp only [adj, Matrix.mul_assoc]
        _ = 1 := by rw [h, mul_eq_one_comm.1 hJ]
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_isometry_conj h2 hJ (gram_transpose hε P) hs (v := Q * pointMatrix v * P)
    (vi := Q * pointMatrix v⁻¹ * P)
    (S := {y | ∃ x ∈ killSubgroup K', y = Q * pointMatrix (pull x) * P})
    (by
      calc _ = Q * (pointMatrix v⁻¹ * (P * (Q * (pointMatrix v * P)))) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [cPQ, ← Matrix.mul_assoc (pointMatrix v⁻¹), pm_inv_mul, Matrix.one_mul, hQP])
    ((uni_iff g ν v).1 hv)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hadj, ← gram_mul, ← (hiso _ (kills_pull I x)).gram P]
      congr 1
      simp only [Matrix.mul_assoc]; rw [cPQ])
    (by
      rintro _ ⟨x, hx, rfl⟩
      have := (levi_iff g ν _).1 (hvl _ ⟨x, hx, rfl⟩)
      rw [pm_mul, pm_mul] at this
      convert this using 1
      simp only [Matrix.mul_assoc, cPQ]
      rfl)
  set u' := adj (gram B P) Ji u with hu'
  have hu1' : u * u' = 1 := mul_eq_one_comm.1 hu1
  have hu0 : Deg ν 0 u := by
    have := (hu2.mono (by norm_num : (0 : ℤ) ≤ 1)).add deg_one
    rwa [sub_add_cancel] at this
  have hu0' : Deg ν 0 u' := adj_deg hJ hs hu0
  -- the new cocharacter
  obtain ⟨g', hg', hgi'⟩ := exists_pm (P := P * u) (Q := u' * Q) (by
    calc _ = u' * (Q * (P * u)) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [cQP, hu1])
  have hgr : gram B (P * u) = gram B P := by rw [gram_mul]; exact (hadj u).1 hu1
  have hc' : CocharFactorsThrough I (cocharConj g' (GL.cocharOfWeights k ν)) :=
    hco _ ((isom_cochar_iff B g' ν).2 (by rw [hg', hgr]; exact hs))
  have hconj : ∀ x : WithConv (GLHopf k n →ₐ[k] k), pointMatrix g'⁻¹ * pointMatrix x * pointMatrix g' =
      u' * (Q * pointMatrix x * P) * u := fun x => by rw [hg', hgi']; simp only [Matrix.mul_assoc]
  refine ⟨dynamicLevi k _ (cocharRestrict I _ hc'), ⟨_, ?_, rfl⟩, ?_⟩
  · ext z
    obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := GLHopf k n ⧸ I) (T := k)).surjective z
    rw [hpar, hpar, par_iff, par_iff, hconj]
    constructor
    · intro h
      simpa using (hu0'.mul h).mul hu0
    · intro h
      have h1 := (hu0.mul h).mul hu0'
      have : u * (u' * (Q * pointMatrix (pull y) * P) * u) * u' = Q * pointMatrix (pull y) * P := by
        calc _ = (u * u') * (Q * pointMatrix (pull y) * P) * (u * u') := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hu1', Matrix.one_mul, Matrix.mul_one]
      rw [this] at h1
      simpa using h1
  · rintro _ ⟨y, hy, rfl⟩
    refine (hlev _ hc' y).2 ((levi_iff g' ν _).2 ?_)
    rw [hconj]
    exact hu3 _ ⟨y, hy, rfl⟩

/-- If a group `K'` of isometries is completely reducible in `H = Spec (GLHopf k n ⧸ I)`, `H` reductive, then `V` is semisimple. -/
theorem crInGL_of_crInClosed (h2 : (2 : k) ≠ 0) (hnd : B.Nondegenerate) (hε : ∀ v w, B v w = ε * B w v)
    (hiso : ∀ x, KillsIdeal k (GLHopf k n) I x → Isom B (pointMatrix x))
    (hco : ∀ c : Cocharacter k ((Spec ↧(GLHopf k n)).asOver (Spec ↧k)), (∀ t, Isom B (pointMatrix (cocharEval c t))) →
      CocharFactorsThrough I c)
    (hred : IsReductive k ((Spec ↧(GLHopf k n ⧸ I)).asOver (Spec ↧k)))
    (K' : Ideal (GLHopf k n ⧸ I)) [K'.IsHopfIdeal k] (hcr : IsCRInClosed k n I K') : IsCRInGL k n I K' := by
  have mo : ∀ {N : Submodule k (n → k)} {x}, x ∈ B.orthogonal N ↔ ∀ y ∈ N, B y x = 0 := LinearMap.BilinForm.mem_orthogonal_iff
  let Stab : Submodule k (n → k) → Prop := fun N => ∀ y ∈ killSubgroup K', ∀ w ∈ N, pointMatrix (pull y) *ᵥ w ∈ N
  have hperp : ∀ N, Stab N → Stab (B.orthogonal N) := fun N hN y hy w hw => mo.2 fun a ha => by
    have h1 : pointMatrix (pull y) *ᵥ (pointMatrix (pull y⁻¹) *ᵥ a) = a := by
      rw [Matrix.mulVec_mulVec, ← pm_mul, ← map_mul, mul_inv_cancel, map_one, pm_one, Matrix.one_mulVec]
    rw [← h1, hiso _ (kills_pull I y)]
    exact mo.1 hw _ (hN _ (inv_mem hy) a ha)
  -- totally isotropic submodules
  have hstep : ∀ R : Submodule k (n → k), R ≤ B.orthogonal R → Stab R → ∃ R', Stab R' ∧ IsCompl R' (B.orthogonal R) := by
    intro R hR hRs
    obtain ⟨P, Q, ν, hQP, hν, hB, hRm, hRo⟩ := exists_adapted h2 hnd hε hR
    have hPQ := mul_eq_one_comm.1 hQP
    obtain ⟨g, hg, hgi⟩ := exists_pm hQP
    have hc : CocharFactorsThrough I (cocharConj g (GL.cocharOfWeights k ν)) :=
      hco _ ((isom_cochar_iff B g ν).2 (by rw [hg]; exact hB))
    have hcol : ∀ i j, (Q *ᵥ (P *ᵥ Pi.single j (1 : k))) i = if i = j then 1 else 0 := fun i j => by
      rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec, Pi.single_apply]
    have hent : ∀ (M : Matrix n n k) i j, (Q * M * P) i j = (Q *ᵥ (M *ᵥ (P *ᵥ Pi.single j (1 : k)))) i := fun M i j => by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mul_assoc]; rfl
    obtain ⟨v, hv, hvl⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred
      (cocharRestrict I _ hc) (Y := killSubgroup K') (by
        intro y hy
        rw [← killsIdeal_parabolic_iff, ← map_mk_dynamicParabolicIdeal, killsIdeal_map_mk_iff, killsIdeal_parabolic_iff,
          par_iff, hg, hgi]
        intro i j hij
        rw [hent]
        rcases hν j with hj | hj | hj
        · refine (hRm _).1 (hRs y hy _ ((hRm _).2 fun l hl => ?_)) i (by omega)
          rw [hcol, ite_eq_right (by rintro rfl; omega)]
        · refine (hRo _).1 (hperp R hRs y hy _ ((hRo _).2 fun l hl => ?_)) i (by omega)
          rw [hcol, ite_eq_right (by rintro rfl; omega)]
        · have := hν i; omega) hcr
    rw [← killsIdeal_unipotent_iff, ← map_mk_dynamicUnipotentIdeal, killsIdeal_map_mk_iff, killsIdeal_unipotent_iff] at hv
    -- `v` and `v⁻¹` preserve `R^⊥`
    have hpres : ∀ z ∈ uniSubgroup k k (cocharConj g (GL.cocharOfWeights k ν)), ∀ x ∈ B.orthogonal R,
        pointMatrix z *ᵥ x ∈ B.orthogonal R := fun z hz x hx => (hRo _).2 fun i hi => by
      have h1 := (uni_iff g ν z).1 hz
      rw [hg, hgi] at h1
      have h0 : Deg ν 0 (Q * pointMatrix z * P) := by
        have := (h1.mono (by norm_num : (0 : ℤ) ≤ 1)).add deg_one
        rwa [sub_add_cancel] at this
      have e : Q *ᵥ (pointMatrix z *ᵥ x) = (Q * pointMatrix z * P) *ᵥ (Q *ᵥ x) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc _ P Q, hPQ, Matrix.mul_one]
      rw [e]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : ν j < 0
      · rw [(hRo x).1 hx j hj, mul_zero]
      · exact mul_eq_zero_of_left (h0 i j (by omega)) _
    set Mv := pointMatrix (pull v) with hMv
    set Mi := pointMatrix (pull v)⁻¹ with hMi
    have hiv : ∀ x, Mi *ᵥ (Mv *ᵥ x) = x := fun x => by rw [Matrix.mulVec_mulVec, pm_inv_mul, Matrix.one_mulVec]
    have hvi : ∀ x, Mv *ᵥ (Mi *ᵥ x) = x := fun x => by rw [Matrix.mulVec_mulVec, pm_mul_inv, Matrix.one_mulVec]
    have hQP' : ∀ x, Q *ᵥ (P *ᵥ x) = x := fun x => by rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
    have hPQ' : ∀ x, P *ᵥ (Q *ᵥ x) = x := fun x => by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    let W : Submodule k (n → k) :=
      { carrier := {x | ∀ i, ν i ≠ -1 → (Q *ᵥ x) i = 0}
        add_mem' := fun {a b} ha hb i hi => by rw [Matrix.mulVec_add, Pi.add_apply, ha i hi, hb i hi, add_zero]
        zero_mem' := fun i _ => by rw [Matrix.mulVec_zero]; rfl
        smul_mem' := fun r a ha i hi => by rw [Matrix.mulVec_smul, Pi.smul_apply, ha i hi, smul_zero] }
    refine ⟨W.comap Mi.mulVecLin, ?_, ?_, ?_⟩
    · intro y hy x hx i hi
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply] at hx
      change (Q *ᵥ (Mi *ᵥ (pointMatrix (pull y) *ᵥ x))) i = 0
      have h1 := hvl y hy
      rw [← killsIdeal_levi_iff, ← map_mk_dynamicLeviIdeal, killsIdeal_map_mk_iff, killsIdeal_levi_iff, levi_iff, hg, hgi,
        map_mul, map_mul, map_inv, pm_mul, pm_mul] at h1
      have e : Q *ᵥ (Mi *ᵥ (pointMatrix (pull y) *ᵥ x)) =
          (Q * (Mi * pointMatrix (pull y) * Mv) * P) *ᵥ (Q *ᵥ (Mi *ᵥ x)) := by
        simp only [← Matrix.mulVec_mulVec]
        rw [hPQ', hvi]
      rw [e]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : ν j = -1
      · exact mul_eq_zero_of_left (h1 i j (by omega)) _
      · rw [hx j hj, mul_zero]
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      have h1 := (hRo _).1 (hpres _ (inv_mem hv) x hx')
      have h3 : Q *ᵥ (Mi *ᵥ x) = 0 := by
        ext i
        by_cases hi : ν i = -1
        · exact h1 i (by omega)
        · exact hx i hi
      rw [← hvi x, ← hPQ' (Mi *ᵥ x), h3, Matrix.mulVec_zero, Matrix.mulVec_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      let a : n → k := fun i => if ν i = -1 then (Q *ᵥ (Mi *ᵥ x)) i else 0
      refine Submodule.mem_sup.2 ⟨Mv *ᵥ (P *ᵥ a), ?_, Mv *ᵥ (P *ᵥ (Q *ᵥ (Mi *ᵥ x) - a)), ?_, ?_⟩
      · intro i hi
        change (Q *ᵥ (Mi *ᵥ (Mv *ᵥ (P *ᵥ a)))) i = 0
        rw [hiv, hQP']; exact ite_eq_right hi
      · refine hpres _ hv _ ((hRo _).2 fun i hi => ?_)
        have := hν i
        rw [hQP', Pi.sub_apply, sub_eq_zero]
        exact (ite_eq_left (by omega)).symm
      · rw [← Matrix.mulVec_add, ← Matrix.mulVec_add, add_sub_cancel, hPQ', hvi]
  rw [isCRInGL_iff_isSemisimpleRepresentation, ← GL.isLinearlyCompletelyReducible_iff_isSemisimpleRepresentation]
  intro N hN
  have hNs : Stab N := fun y hy w hw => hN ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩ w hw
  have hos := hperp N hNs
  obtain ⟨R', hR's, hR'⟩ := hstep (N ⊓ B.orthogonal N)
    (fun x hx => mo.2 fun y hy => mo.1 hx.2 y hy.1)
    (fun y hy w hw => ⟨hNs y hy w hw.1, hos y hy w hw.2⟩)
  refine ⟨_, ?_, isCompl_of_radical hnd hε hR'⟩
  rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩ w hw
  obtain ⟨a, ha, r, hr, rfl⟩ := Submodule.mem_sup.1 hw
  change pointMatrix (pull y) *ᵥ (a + r) ∈ _
  rw [Matrix.mulVec_add]
  exact Submodule.add_mem_sup ⟨hos y hy a ha.1, hperp R' hR's y hy a ha.2⟩ (hR's y hy r hr)

end main

/-! ### `Sp(V)` and `SO(V)` -/

section classical
variable {k : Type u} [Field k] [IsAlgClosed k] {n : Type} [Fintype n] [DecidableEq n]

open SpecialLinear

omit [IsAlgClosed k] in
/-- The points of the closure of the isometry group of a bilinear form are isometries. -/
theorem isom_of_kills_spIdeal (ω : LinearMap.BilinForm k (n → k)) (x : WithConv (GLHopf k n →ₐ[k] k))
    (hx : KillsIdeal k (GLHopf k n) (spIdeal k n ω) x) : Isom ω (pointMatrix x) := by
  let J := gram ω 1
  have hJ : ∀ a b, ω a b = ∑ i, ∑ j, a i * J i j * b j := fun a b => by
    have := gram_apply ω 1 a b
    rw [Matrix.one_mulVec, Matrix.one_mulVec] at this
    rw [this]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]; rfl
  intro v w
  let p : GLHopf k n := ∑ i, ∑ j, Orth.linForm k i v * algebraMap k _ (J i j) * Orth.linForm k j w - algebraMap k _ (ω v w)
  have hp : ∀ h : Matrix.GeneralLinearGroup n k, (GLHopf.glPoint h).ofConv p =
      ω ((h : Matrix n n k) *ᵥ v) ((h : Matrix n n k) *ᵥ w) - ω v w := fun h => by
    simp only [p, map_sub, map_sum, map_mul, Orth.ofConv_linForm, AlgHom.commutes]
    rw [hJ (_ *ᵥ v)]; rfl
  have hmem : p ∈ spIdeal k n ω := by
    change p ∈ vanishingIdeal k _ _
    rw [mem_vanishingIdeal_iff]
    rintro _ ⟨h, hh, rfl⟩
    refine (hp h).trans (sub_eq_zero.2 ?_)
    exact hh ![v, w]
  have h1 := hx p hmem
  rw [← glPoint_pointsEquiv x, hp, sub_eq_zero, pm_eq] at h1
  exact h1

/-- A cocharacter with values in `S ≤ GL_n(k)` factors through the closure of `S`. -/
theorem factors_of_mem {S : Subgroup (Matrix.GeneralLinearGroup n k)} (c : Cocharacter k ((Spec ↧(GLHopf k n)).asOver (Spec ↧k)))
    (h : ∀ t, GLHopf.pointsEquiv k k n (cocharEval c t) ∈ S) : CocharFactorsThrough (matrixGroupIdeal k n S) c := by
  rw [cocharFactorsThrough_iff_forall_cocharEval]
  intro t
  rw [← glPoint_pointsEquiv (cocharEval c t)]
  exact killsIdeal_matrixGroupIdeal_of_mem (h t)

/-- **Complete reducibility in `Sp(V)`.** Let `k` be algebraically closed of characteristic not `2` and let `ω` be a nondegenerate
alternating form on `V = k^n`. A closed subgroup of `Sp(V)` is `Sp(V)`-completely reducible iff it is `GL(V)`-completely reducible. -/
theorem sp_iff (h2 : (2 : k) ≠ 0) (ω : LinearMap.BilinForm k (n → k)) (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (K' : Ideal (GLHopf k n ⧸ spIdeal k n ω)) [K'.IsHopfIdeal k] :
    IsCRInClosed k n (spIdeal k n ω) K' ↔ IsCRInGL k n (spIdeal k n ω) K' := by
  have hε : ∀ v w, ω v w = (-1) * ω w v := fun v w => by rw [neg_one_mul, hω.neg_eq]
  have hco : ∀ c : Cocharacter k ((Spec ↧(GLHopf k n)).asOver (Spec ↧k)), (∀ t, Isom ω (pointMatrix (cocharEval c t))) →
      CocharFactorsThrough (spIdeal k n ω) c := fun c hc => factors_of_mem c fun t vs => by
    have := hc t (vs 0) (vs 1)
    rw [← pm_eq] at this; exact this
  exact ⟨crInGL_of_crInClosed _ h2 hnd hε (isom_of_kills_spIdeal ω) hco (isReductive_sp hω hnd) K',
    crInClosed_of_crInGL _ h2 hnd hε (isom_of_kills_spIdeal ω) hco K'⟩

/-- The points of `SO(q)` preserve the polar form. -/
theorem isom_of_kills_soIdeal (q : QuadraticForm k (n → k)) (x : WithConv (GLHopf k n →ₐ[k] k))
    (hx : KillsIdeal k (GLHopf k n) (soIdeal k n q) x) : Isom q.polarBilin (pointMatrix x) := by
  refine isom_of_kills_spIdeal q.polarBilin x fun a ha => ?_
  have h1 : KillsIdeal k (GLHopf k n) (oIdeal k n q) x := by
    have := Orth.killsIdeal_oIdeal_of_soIdeal k q (GLHopf.pointsEquiv k k n x) (by rwa [glPoint_pointsEquiv])
    rwa [glPoint_pointsEquiv] at this
  refine h1 a ?_
  change a ∈ vanishingIdeal k _ _ at ha ⊢
  rw [mem_vanishingIdeal_iff] at ha ⊢
  rintro _ ⟨h, hh, rfl⟩
  refine ha _ ⟨h, fun vs => ?_, rfl⟩
  have hq := (Orth.mem_oGroup_iff q h).1 hh
  change QuadraticMap.polar q (h.1 *ᵥ vs 0) (h.1 *ᵥ vs 1) = QuadraticMap.polar q (vs 0) (vs 1)
  rw [QuadraticMap.polar, ← Matrix.mulVec_add, hq, hq, hq]; rfl

/-- A cocharacter of `O(q)` is one of `SO(q)`. -/
theorem factors_so (q : QuadraticForm k (n → k)) (c : Cocharacter k ((Spec ↧(GLHopf k n)).asOver (Spec ↧k)))
    (h : CocharFactorsThrough (oIdeal k n q) c) : CocharFactorsThrough (soIdeal k n q) c := by
  have e : ∀ a, (cocharBialgHom c).toAlgHom a = cocharAlg k c a := fun a => AlgHom.congr_fun (cocharBialgHom_toAlgHom c) a
  have h1 := matrixIdentityIdeal_le_ker_of_bialgHom (oGroup k n q) (cocharBialgHom c) fun a ha => (e a).trans (h a ha)
  exact fun a ha => (e a).symm.trans (h1 ha)

/-- **Complete reducibility in `SO(V)`.** Let `k` be algebraically closed of characteristic not `2` and let `q` be a nondegenerate
quadratic form on `V = k^n`. A closed subgroup of `SO(V)` is `SO(V)`-completely reducible iff it is `GL(V)`-completely reducible. -/
theorem so_iff (h2 : (2 : k) ≠ 0) (q : QuadraticForm k (n → k)) (hnd : q.polarBilin.Nondegenerate)
    (K' : Ideal (GLHopf k n ⧸ soIdeal k n q)) [K'.IsHopfIdeal k] :
    IsCRInClosed k n (soIdeal k n q) K' ↔ IsCRInGL k n (soIdeal k n q) K' := by
  have hε : ∀ v w, q.polarBilin v w = 1 * q.polarBilin w v := fun v w => by
    rw [one_mul]; exact QuadraticMap.polar_comm q v w
  have hco : ∀ c : Cocharacter k ((Spec ↧(GLHopf k n)).asOver (Spec ↧k)),
      (∀ t, Isom q.polarBilin (pointMatrix (cocharEval c t))) → CocharFactorsThrough (soIdeal k n q) c := fun c hc => by
    refine factors_so q c (factors_of_mem c fun t => (Orth.mem_oGroup_iff q _).2 fun v => ?_)
    have h1 := hc t v v
    rw [← pm_eq] at h1
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat] at h1
    exact mul_left_cancel₀ h2 h1
  exact ⟨crInGL_of_crInClosed _ h2 hnd hε (isom_of_kills_soIdeal q) hco
      (isReductive_so (isNonsingular_of_polarBilin_nondegenerate hnd)) K',
    crInClosed_of_crInGL _ h2 hnd hε (isom_of_kills_soIdeal q) hco K'⟩

omit [IsAlgClosed k] in
theorem two_ne_zero_of_ringChar (h : ringChar k ≠ 2) : (2 : k) ≠ 0 := Ring.two_ne_zero h

/-- A closed subgroup of `Sp(V)`, `char k ≠ 2`, is `Sp(V)`-completely reducible iff `V` is a semisimple module for it. -/
theorem isCRInClosed_spIdeal_iff (h2 : (2 : k) ≠ 0) (ω : LinearMap.BilinForm k (n → k)) (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (K' : Ideal (GLHopf k n ⧸ spIdeal k n ω)) [K'.IsHopfIdeal k] :
    IsCRInClosed k n (spIdeal k n ω) K' ↔
      (GL.representation k (pullMatrixGroup k n (spIdeal k n ω) K')).IsSemisimpleRepresentation :=
  (sp_iff h2 ω hω hnd K').trans (isCRInGL_iff_isSemisimpleRepresentation ..)

/-- A closed subgroup of `SO(V)`, `char k ≠ 2`, is `SO(V)`-completely reducible iff `V` is a semisimple module for it. -/
theorem isCRInClosed_soIdeal_iff (h2 : (2 : k) ≠ 0) (q : QuadraticForm k (n → k)) (hnd : q.polarBilin.Nondegenerate)
    (K' : Ideal (GLHopf k n ⧸ soIdeal k n q)) [K'.IsHopfIdeal k] :
    IsCRInClosed k n (soIdeal k n q) K' ↔
      (GL.representation k (pullMatrixGroup k n (soIdeal k n q) K')).IsSemisimpleRepresentation :=
  (so_iff h2 q hnd K').trans (isCRInGL_iff_isSemisimpleRepresentation ..)

/-- `SpGCRIffGLGCR` holds over every algebraically closed field. -/
theorem spGCRIffGLGCR (k : Type u) [Field k] [IsAlgClosed k] : SpGCRIffGLGCR k :=
  fun h _ _ _ ω hω hnd K' _ => sp_iff (two_ne_zero_of_ringChar h) ω hω hnd K'

/-- `SOGCRIffGLGCR` holds over every algebraically closed field. -/
theorem soGCRIffGLGCR (k : Type u) [Field k] [IsAlgClosed k] : SOGCRIffGLGCR k :=
  fun h _ _ _ q hnd K' _ => so_iff (two_ne_zero_of_ringChar h) q hnd K'

end classical

end FormsCR
end GroupScheme
end AlgebraicGeometry
