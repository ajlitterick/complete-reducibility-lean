import ReductiveReps.Weights.Symplectic
import ReductiveReps.Weights.PlaneWeights

/-!
# Modules for groups of type `B_2` in characteristic `5`

The weights of a rational module for a semisimple group of type `B_2` in characteristic `5` form a `PlaneSet` (`planeSet`). We deduce:

* `simple_dim`: a simple module whose weights have odd coordinates has dimension at least `12`, or it has dimension `4` and the weights `(±a, ±a)`, where
  `a` is a power of `5`.
* `natural_weights`: a simple module of dimension `5` has the weights `(0, 0)`, `(±2d, 0)` and `(0, ±2d)`, where `d` is a power of `5`.
* `lexCochar`: a cocharacter which orders given weights lexicographically.
-/

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct LatticeIntervals RootPairing.TypeB ClassicalRoots PlaneWeights Matrix

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
  {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}
  {c : (reductiveRootDatum I hred hT).Base} {α : Fin (1 + 1) → rootSet I hT.isTorus}
  (h : IsTypeB (WeylGroup k I) (reductiveRootDatum I hred hT) c α)

/-- The coordinates of a weight. -/
noncomputable def cd (α : Fin (1 + 1) → rootSet I hT.isTorus) (i : Fin 2) : CharLattice k I →+ ℤ :=
  (Pi.evalAddMonoidHom _ i).comp (coord (reductiveRootDatum I hred hT) α)

/-- The coordinates of the weights. -/
def PWt (ρ : Representation k (WithConv (A →ₐ[k] k)) V) (α : Fin (1 + 1) → rootSet I hT.isTorus) (a b : ℤ) : Prop :=
  ∃ μ, wt I ρ μ ≠ ⊥ ∧ cd hred hT α 0 μ = a ∧ cd hred hT α 1 μ = b

include h in
theorem cd_ext {μ ν : CharLattice k I} (h0 : cd hred hT α 0 μ = cd hred hT α 0 ν) (h1 : cd hred hT α 1 μ = cd hred hT α 1 ν) : μ = ν := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  refine coord_injective h (funext fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1

include h in
theorem PWt.sp {a b : ℤ} (hab : PWt hred hT ρ α a b) {s : Fin 2 → ℤ} (hs : ∀ i, IsSign (s i)) (σ : Equiv.Perm (Fin 2)) :
    PWt hred hT ρ α (ClassicalRoots.sp s σ ![a, b] 0) (ClassicalRoots.sp s σ ![a, b] 1) := by
  obtain ⟨μ, hμ, rfl, rfl⟩ := hab
  obtain ⟨w, h1, h2⟩ := exists_wt_sp hred hT h hμ hs σ
  have h3 : coord (reductiveRootDatum I hred hT) α μ = ![cd hred hT α 0 μ, cd hred hT α 1 μ] := by
    funext i; fin_cases i <;> rfl
  rw [h3] at h2
  exact ⟨_, h1, congrFun h2 0, congrFun h2 1⟩

include h in
/-- The weights of a module are closed under strings. -/
theorem planeSet [CharP k 5] (hρ : IsRational ρ) : PlaneSet (PWt hred hT ρ α) := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  have hchar : ∀ n : ℕ, ¬ 5 ∣ n → (n : k) ≠ 0 := fun n hn h0 => hn ((CharP.cast_eq_zero_iff k 5 n).1 h0)
  refine ⟨fun {a b} hab => ?_, fun {a b} hab => ?_, fun {a b} hab hmax j hj => ?_, fun {a b t} hab ht hmax j hj => ?_⟩
  · have := PWt.sp hred hT h hab (s := ![-1, 1]) (fun i => by fin_cases i <;> simp [IsSign]) 1
    simpa [ClassicalRoots.sp] using this
  · have := PWt.sp hred hT h hab (s := ![1, 1]) (fun i => by fin_cases i <;> simp [IsSign]) (Equiv.swap 0 1)
    simpa [ClassicalRoots.sp] using this
  · obtain ⟨μ, hμ, h0, h1⟩ := hab
    obtain ⟨β, hβ⟩ := exists_root_eps hred hT h 0
    have e0 : cd hred hT α 0 β.1 = 2 := (congrFun hβ 0).trans (by simp [eps])
    have e1 : cd hred hT α 1 β.1 = 0 := (congrFun hβ 1).trans (by simp [eps])
    obtain ⟨v, hv, h2, h3⟩ := coord_root h β
    obtain rfl : v = eps 0 := by
      rw [hβ] at h2
      funext i; have := congrFun h2 i; simp only [Pi.smul_apply, smul_eq_mul] at this; omega
    have h4 := h3 μ
    have h5 : (reductiveRootDatum I hred hT).coroot β μ = a := by
      rw [dot_eps, dot_eps, show (eps 0 : Fin (1 + 1) → ℤ) 0 = 1 by simp [eps], one_mul] at h4
      exact h4.trans h0
    refine ⟨μ - j • β.1, wt_sub_smul_ne_bot hred hT hρ β.2 hμ (fun n hn => ?_) (m := a) h5 (hchar _ hj), ?_, ?_⟩
    · by_contra h6
      exact hmax n hn ⟨_, h6, by rw [map_add, map_nsmul, h0, e0, nsmul_eq_mul]; ring, by rw [map_add, map_nsmul, h1, e1, smul_zero, add_zero]⟩
    · rw [map_sub, map_nsmul, h0, e0, nsmul_eq_mul]; ring
    · rw [map_sub, map_nsmul, h1, e1, smul_zero, sub_zero]
  · obtain ⟨μ, hμ, h0, h1⟩ := hab
    obtain ⟨β, hβ⟩ := exists_root_coord hred hT h (c := fun _ => 1) (fun _ => .inl rfl) 1 0
    have hs : ClassicalRoots.sp (fun _ => 1) 1 (sB 1 0) = eps 0 - eps 1 := by
      have := sB_castSucc (n := 1) 0
      funext i; simp only [ClassicalRoots.sp, one_mul, Equiv.Perm.one_apply]; exact congrFun this i
    rw [hs] at hβ
    have e0 : cd hred hT α 0 β.1 = 2 := (congrFun hβ 0).trans (by simp [eps])
    have e1 : cd hred hT α 1 β.1 = -2 := (congrFun hβ 1).trans (by simp [eps])
    obtain ⟨v, hv, h2, h3⟩ := coord_root h β
    obtain rfl : v = eps 0 - eps 1 := by
      rw [hβ] at h2
      funext i; have := congrFun h2 i; simp only [Pi.smul_apply, smul_eq_mul] at this; omega
    have h4 := h3 μ
    have h5 : (reductiveRootDatum I hred hT).coroot β μ = t := by
      rw [dot_eps_sub, dot_eps_sub, show (eps 0 - eps 1 : Fin (1 + 1) → ℤ) 0 - (eps 0 - eps 1 : Fin (1 + 1) → ℤ) 1 = 2 by simp [eps]] at h4
      have h6 : coord (reductiveRootDatum I hred hT) α μ 0 - coord (reductiveRootDatum I hred hT) α μ 1 = a - b := by rw [← h0, ← h1]; rfl
      omega
    refine ⟨μ - j • β.1, wt_sub_smul_ne_bot hred hT hρ β.2 hμ (fun n hn => ?_) (m := t) h5 (hchar _ hj), ?_, ?_⟩
    · by_contra h6
      exact hmax n hn ⟨_, h6, by rw [map_add, map_nsmul, h0, e0, nsmul_eq_mul]; ring, by rw [map_add, map_nsmul, h1, e1, nsmul_eq_mul]; ring⟩
    · rw [map_sub, map_nsmul, h0, e0, nsmul_eq_mul]; ring
    · rw [map_sub, map_nsmul, h1, e1, nsmul_eq_mul]; ring

include h in
theorem card_plane_le (S : Finset (ℤ × ℤ)) (hS : ∀ x ∈ S, PWt hred hT ρ α x.1 x.2) : S.card ≤ Module.finrank k V := by
  classical
  have h1 : Function.Injective fun x : ℤ × ℤ => (![x.1, x.2] : Fin (1 + 1) → ℤ) := fun x y hxy =>
    Prod.ext (congrFun hxy 0) (congrFun hxy 1)
  rw [← Finset.card_image_of_injective S h1]
  refine card_coord_le hred hT h (ρ := ρ) _ fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨μ, hμ, h2, h3⟩ := hS x hx
  exact ⟨μ, hμ, by funext i; fin_cases i <;> [exact h2; exact h3]⟩

include h in
theorem cd_parity (μ : CharLattice k I) : (2 : ℤ) ∣ cd hred hT α 0 μ - cd hred hT α 1 μ := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  exact coord_parity (P := reductiveRootDatum I hred hT) (α := α) μ 0 1

include h in
/-- The coordinates of a root. -/
theorem cd_root {β : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus) :
    (cd hred hT α 0 β = 0 ∧ |cd hred hT α 1 β| = 2) ∨ (|cd hred hT α 0 β| = 2 ∧ cd hred hT α 1 β = 0) ∨ (|cd hred hT α 0 β| = 2 ∧ |cd hred hT α 1 β| = 2) := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  obtain ⟨v, hv, h1, -⟩ := coord_root h ⟨β, hβ⟩
  have e0 : cd hred hT α 0 β = 2 * v 0 := congrFun h1 0
  have e1 : cd hred hT α 1 β = 2 * v 1 := congrFun h1 1
  rw [e0, e1]
  rcases mem_PhiB.1 hv with ⟨i, j, hij, s, t, hs, ht, rfl⟩ | ⟨i, s, hs, rfl⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [eps])
  · fin_cases i <;> rcases hs with rfl | rfl <;> simp [eps]

/-! ### An ordering -/

/-- The cocharacter `N x_0 + x_1`. -/
noncomputable def lexCochar (α : Fin (1 + 1) → rootSet I hT.isTorus) (N : ℕ) : CocharLattice k I := N • cd hred hT α 0 + cd hred hT α 1

theorem lexCochar_apply (N : ℕ) (μ : CharLattice k I) : lexCochar hred hT α N μ = N * cd hred hT α 0 μ + cd hred hT α 1 μ := by
  change N • cd hred hT α 0 μ + cd hred hT α 1 μ = _
  rw [nsmul_eq_mul]

include h in
theorem isRegular_lexCochar {N : ℕ} (hN : 2 ≤ N) : IsRegularCochar I hT.isTorus (lexCochar hred hT α N) := fun β hβ => by
  rw [lexCochar_apply]
  have hN' : (2 : ℤ) ≤ N := by exact_mod_cast hN
  rcases cd_root hred hT h hβ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_eq (by norm_num)] at h2; rw [h1]; omega
  · rw [abs_eq (by norm_num)] at h1; rw [h2]; rcases h1 with h1 | h1 <;> rw [h1] <;> omega
  · rw [abs_eq (by norm_num)] at h1 h2; rcases h1 with h1 | h1 <;> rw [h1] <;> omega

include h in
/-- For large `N` the cocharacter `N x_0 + x_1` orders the weights of `ρ` lexicographically. -/
theorem exists_lex (ρ : Representation k (WithConv (A →ₐ[k] k)) V) : ∃ N : ℕ, 2 ≤ N ∧ Separates hT ρ (lexCochar hred hT α N) ∧
    ∀ μ ν, wt I ρ μ ≠ ⊥ → wt I ρ ν ≠ ⊥ → lexCochar hred hT α N μ ≤ lexCochar hred hT α N ν →
      cd hred hT α 0 μ < cd hred hT α 0 ν ∨ (cd hred hT α 0 μ = cd hred hT α 0 ν ∧ cd hred hT α 1 μ ≤ cd hred hT α 1 ν) := by
  obtain ⟨M, hM⟩ := ((finite_weights hT ρ).image fun μ => (cd hred hT α 1 μ).natAbs).bddAbove
  have hM' : ∀ μ, wt I ρ μ ≠ ⊥ → |cd hred hT α 1 μ| ≤ M := fun μ hμ => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hM ⟨μ, hμ, rfl⟩
  have key : ∀ μ ν, wt I ρ μ ≠ ⊥ → wt I ρ ν ≠ ⊥ → lexCochar hred hT α (2 * M + 2) μ ≤ lexCochar hred hT α (2 * M + 2) ν →
      cd hred hT α 0 μ < cd hred hT α 0 ν ∨ (cd hred hT α 0 μ = cd hred hT α 0 ν ∧ cd hred hT α 1 μ ≤ cd hred hT α 1 ν) := fun μ ν hμ hν hle => by
    rw [lexCochar_apply, lexCochar_apply] at hle
    have h1 := abs_le.1 (hM' μ hμ)
    have h2 := abs_le.1 (hM' ν hν)
    push_cast at hle
    have hM0 : (0 : ℤ) ≤ M := by positivity
    rcases lt_trichotomy (cd hred hT α 0 μ) (cd hred hT α 0 ν) with h3 | h3 | h3
    · exact .inl h3
    · refine .inr ⟨h3, ?_⟩
      rw [h3] at hle; linarith
    · exfalso
      nlinarith
  refine ⟨2 * M + 2, by omega, ⟨isRegular_lexCochar hred hT h (by omega), fun μ ν hμ hν hy => ?_⟩, key⟩
  have h1 := key μ ν hμ hν hy.le
  have h2 := key ν μ hν hμ hy.ge
  exact cd_ext hred hT h (by omega) (by omega)

/-! ### Simple modules -/

section Simple

variable (hρ : IsRational ρ) (hs : ∀ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) → N = ⊥ ∨ N = ⊤)
include hred hT hρ hs

omit hs in
/-- A set `S` of weights gives a submodule if it contains all `μ + n β` with `μ ∈ S` and `β` a root for which `μ + j β` is a weight whenever `C(n, j)` is
not zero in `k`. -/
theorem stable_of_chain (S : Set (CharLattice k I)) (hS : ∀ μ ∈ S, ∀ β ∈ rootSet I hT.isTorus, ∀ n : ℕ, (∀ j, j ≤ n → (n.choose j : k) ≠ 0 → wt I ρ (μ + j • β) ≠ ⊥) →
    μ + n • β ∈ S) (g : WithConv (A →ₐ[k] k)) : ∀ u ∈ ⨆ μ ∈ S, wt I ρ μ, ρ g u ∈ ⨆ μ ∈ S, wt I ρ μ := by
  have key : ∀ g : WithConv (A →ₐ[k] k), (∀ μ ∈ S, ∀ u ∈ wt I ρ μ, ρ g u ∈ ⨆ μ ∈ S, wt I ρ μ) →
      ∀ u ∈ ⨆ μ ∈ S, wt I ρ μ, ρ g u ∈ ⨆ μ ∈ S, wt I ρ μ := fun g h => by
    have : ⨆ μ ∈ S, wt I ρ μ ≤ (⨆ μ ∈ S, wt I ρ μ).comap (ρ g) := iSup₂_le fun μ hμ u hu => h μ hμ u hu
    exact this
  refine stable_of_torus_of_root hred hT (fun t ht => key t fun μ hμ u hu => ?_) (fun β hβ a => key _ fun μ hμ u hu => ?_) g
  · rw [hu t ((mem_killSubgroup_iff I t).1 ht)]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hu))
  · obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hβ
    rw [hX.rep_apply]
    refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
    by_cases h0 : X n u = 0
    · rw [h0]; exact zero_mem _
    · refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (hS μ hμ β hβ n fun j hj hnj hbot => ?_) (hX.mem_wt hu n))
      have h1 := hX.mem_wt hu j
      rw [hbot, Submodule.mem_bot] at h1
      have h2 := hX.mul (n - j) j u
      rw [h1, map_zero, Nat.sub_add_cancel hj, Nat.choose_symm hj] at h2
      exact h0 ((smul_eq_zero.1 h2.symm).resolve_left hnj)

/-- A set of weights which is closed under adding multiples of roots contains all weights of a simple module. -/
theorem forall_wt_mem (S : Set (CharLattice k I)) (hS : ∀ μ ∈ S, wt I ρ μ ≠ ⊥ → ∀ β ∈ rootSet I hT.isTorus, ∀ n : ℕ,
    (∀ j, j ≤ n → (n.choose j : k) ≠ 0 → wt I ρ (μ + j • β) ≠ ⊥) → μ + n • β ∈ S)
    {μ : CharLattice k I} (hμ : μ ∈ S) (hμ0 : wt I ρ μ ≠ ⊥) {ν : CharLattice k I} (hν : wt I ρ ν ≠ ⊥) : ν ∈ S := by
  let S' : Set (CharLattice k I) := {μ | μ ∈ S ∧ wt I ρ μ ≠ ⊥}
  have h1 := stable_of_chain hred hT hρ S' fun μ hμ β hβ n h => ⟨hS μ hμ.1 hμ.2 β hβ n h, h n le_rfl (by rw [Nat.choose_self, Nat.cast_one]; exact one_ne_zero)⟩
  have h2 : ⨆ μ ∈ S', wt I ρ μ = ⊤ := (hs _ h1).resolve_left fun h0 => hμ0 (le_bot_iff.1 (h0 ▸ le_iSup₂_of_le (f := fun μ (_ : μ ∈ S') => wt I ρ μ) μ ⟨hμ, hμ0⟩ le_rfl))
  by_contra hνS
  have h3 := (iSupIndep_wt hT.isTorus (ρ := ρ)).disjoint_biSup_biSup (s := S') (t := {ν}) (Set.disjoint_left.2 fun x hx hx' => by
    rw [Set.mem_singleton_iff] at hx'; subst hx'; exact hνS hx.1)
  rw [h2, top_disjoint] at h3
  exact hν (le_bot_iff.1 (h3 ▸ le_iSup₂_of_le (f := fun μ (_ : μ ∈ ({ν} : Set (CharLattice k I))) => wt I ρ μ) ν rfl le_rfl))

include h in
/-- The highest weight with respect to the lexicographical ordering. -/
theorem exists_lex_top [Nontrivial V] [CharP k 5] : ∃ μ, wt I ρ μ ≠ ⊥ ∧ Module.finrank k (wt I ρ μ) = 1 ∧ (∀ x y, PWt hred hT ρ α x y → x ≤ cd hred hT α 0 μ) ∧
    ∀ y, PWt hred hT ρ α (cd hred hT α 0 μ) y → y ≤ cd hred hT α 1 μ := by
  obtain ⟨N, -, hN, hlex⟩ := exists_lex hred hT h ρ
  obtain ⟨μ, hμ⟩ := exists_isTop hT hρ hN
  have key : ∀ ν, wt I ρ ν ≠ ⊥ → cd hred hT α 0 ν < cd hred hT α 0 μ ∨ (cd hred hT α 0 ν = cd hred hT α 0 μ ∧ cd hred hT α 1 ν ≤ cd hred hT α 1 μ) := fun ν hν => by
    by_cases hne : ν = μ
    · subst hne; exact .inr ⟨rfl, le_rfl⟩
    · exact hlex ν μ hν hμ.ne_bot (hμ.lt ν hν hne).le
  refine ⟨μ, hμ.ne_bot, finrank_wt_eq_one_of_isTop hred hT hρ hs hN.1 hμ, ?_, ?_⟩
  · rintro _ _ ⟨ν, hν, rfl, rfl⟩
    rcases key ν hν with h1 | h1 <;> omega
  · rintro _ ⟨ν, hν, h0, rfl⟩
    rcases key ν hν with h1 | h1 <;> omega

/-- The weights of a simple module have the same parity. -/
theorem parity_of_simple (i : Fin 2) {μ ν : CharLattice k I} (hμ : wt I ρ μ ≠ ⊥) (hν : wt I ρ ν ≠ ⊥)
    (h : IsTypeB (WeylGroup k I) (reductiveRootDatum I hred hT) c α) : (2 : ℤ) ∣ cd hred hT α i ν - cd hred hT α i μ := by
  refine forall_wt_mem hred hT hρ hs {ν | (2 : ℤ) ∣ cd hred hT α i ν - cd hred hT α i μ} (fun ν hν _ β hβ n _ => ?_) (μ := μ) (by simp) hμ hν
  have h2 : (2 : ℤ) ∣ cd hred hT α i β := by
    fin_cases i <;> rcases cd_root hred hT h hβ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [abs_eq (by norm_num : (0 : ℤ) ≤ 2)] at h1 h2 <;>
      simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  obtain ⟨x, hx⟩ := h2
  obtain ⟨y, hy⟩ := hν
  refine ⟨y + n * x, ?_⟩
  rw [map_add, map_nsmul, nsmul_eq_mul, hx]
  linear_combination hy

end Simple

/-! ### Modules of small dimension -/

include h in
theorem eq_wt_of_cd {a b : ℤ} (hab : PWt hred hT ρ α a b) {μ : CharLattice k I} (h0 : cd hred hT α 0 μ = a) (h1 : cd hred hT α 1 μ = b) : wt I ρ μ ≠ ⊥ := by
  obtain ⟨ν, hν, h2, h3⟩ := hab
  rwa [cd_ext hred hT h (h0.trans h2.symm) (h1.trans h3.symm)]

include hred hT in
/-- The dimension is at most the number of weights if all weight spaces have dimension at most one. -/
theorem finrank_le_card (hρ : IsRational ρ) (S : Finset (CharLattice k I)) (hS : ∀ μ, wt I ρ μ ≠ ⊥ → μ ∈ S) (h1 : ∀ μ, Module.finrank k (wt I ρ μ) ≤ 1) :
    Module.finrank k V ≤ S.card := by
  have h2 : (⊤ : Submodule k V) ≤ S.sup fun μ => wt I ρ μ := by
    rw [← iSup_wt_eq_top hT.isTorus hρ]
    refine iSup_le fun μ => ?_
    by_cases h0 : wt I ρ μ = ⊥
    · rw [h0]; exact bot_le
    · exact Finset.le_sup (f := fun μ => wt I ρ μ) (hS μ h0)
  have h3 : ∀ T : Finset (CharLattice k I), Module.finrank k ↥(T.sup fun μ => wt I ρ μ) ≤ T.card := fun T => by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
      have := Submodule.finrank_add_le_finrank_add_finrank (wt I ρ a) (T.sup fun μ => wt I ρ μ)
      have := h1 a
      omega
  have h4 := Submodule.finrank_mono h2
  rw [finrank_top] at h4
  exact h4.trans (h3 S)

/-- The images of `(a, b)` under sign changes and the swap. -/
theorem orbit_mem {Λ : ℤ → ℤ → Prop} (hΛ : PlaneSet Λ) {a b : ℤ} (hab : Λ a b) :
    ∀ x ∈ ({(a, b), (a, -b), (-a, b), (-a, -b)} ∪ {(b, a), (b, -a), (-b, a), (-b, -a)} : Finset (ℤ × ℤ)), Λ x.1 x.2 := by
  intro x hx
  have h1 := hΛ.swap hab
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · exact hab
  · exact hΛ.neg' hab
  · exact hΛ.neg hab
  · exact hΛ.neg (hΛ.neg' hab)
  · exact h1
  · exact hΛ.neg' h1
  · exact hΛ.neg h1
  · exact hΛ.neg (hΛ.neg' h1)

theorem card_four {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : ({(a, b), (a, -b), (-a, b), (-a, -b)} : Finset (ℤ × ℤ)).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ne_eq]; omega

theorem mem_four {a b x y : ℤ} (hx : |x| = |a|) (hy : |y| = |b|) : (x, y) ∈ ({(a, b), (a, -b), (-a, b), (-a, -b)} : Finset (ℤ × ℤ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases abs_eq_abs.1 hx with rfl | rfl <;> rcases abs_eq_abs.1 hy with rfl | rfl <;> simp

theorem abs_of_mem_four {a b : ℤ} {x : ℤ × ℤ} (hx : x ∈ ({(a, b), (a, -b), (-a, b), (-a, -b)} : Finset (ℤ × ℤ))) : |x.1| = |a| ∧ |x.2| = |b| := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp

theorem card_eight {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : |a| ≠ |b|) :
    ({(a, b), (a, -b), (-a, b), (-a, -b)} ∪ {(b, a), (b, -a), (-b, a), (-b, -a)} : Finset (ℤ × ℤ)).card = 8 := by
  rw [Finset.card_union_of_disjoint, card_four ha hb, card_four hb ha]
  exact Finset.disjoint_left.2 fun x h1 h2 => hab ((abs_of_mem_four h1).1.symm.trans (abs_of_mem_four h2).1)

include h in
/-- A module with a weight that has nonzero coordinates has dimension at least four. -/
theorem four_le [CharP k 5] (hρ : IsRational ρ) {a b : ℤ} (hab : PWt hred hT ρ α a b) (ha : a ≠ 0) (hb : b ≠ 0) : 4 ≤ Module.finrank k V := by
  rw [← card_four ha hb]
  exact card_plane_le hred hT h _ fun x hx => orbit_mem (planeSet hred hT h hρ) hab x (Finset.mem_union_left _ hx)

include h in
/-- **Simple modules whose weights have odd coordinates.** -/
theorem simple_dim [CharP k 5] [Nontrivial V] (hρ : IsRational ρ) (hs : ∀ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) → N = ⊥ ∨ N = ⊤)
    (hodd : ∀ μ, wt I ρ μ ≠ ⊥ → ∀ i, ¬ (2 : ℤ) ∣ cd hred hT α i μ) :
    12 ≤ Module.finrank k V ∨ Module.finrank k V = 4 ∧ ∃ i : ℕ, ∀ x y, PWt hred hT ρ α x y ↔ |x| = 5 ^ i ∧ |y| = 5 ^ i := by
  classical
  have hΛ := planeSet hred hT h hρ
  have hodd' : ∀ a b, PWt hred hT ρ α a b → ¬ (2 : ℤ) ∣ a ∧ ¬ (2 : ℤ) ∣ b := by
    rintro _ _ ⟨μ, hμ, rfl, rfl⟩; exact ⟨hodd μ hμ 0, hodd μ hμ 1⟩
  have hne : ∀ a : ℤ, ¬ (2 : ℤ) ∣ a → a ≠ 0 := by rintro _ h0 rfl; exact h0 (dvd_zero _)
  by_cases hd : ∀ a b, PWt hred hT ρ α a b → |a| = |b|
  · right
    obtain ⟨μ, hμ, hμ1, -, -⟩ := exists_lex_top hred hT h hρ hs
    have hμ' : PWt hred hT ρ α (cd hred hT α 0 μ) (cd hred hT α 1 μ) := ⟨μ, hμ, rfl, rfl⟩
    obtain ⟨i, hi⟩ := hΛ.eq_pow_of_diag hd hμ' (hne _ (hodd μ hμ 0))
    -- all weights have the same absolute value
    have hall : ∀ ν, wt I ρ ν ≠ ⊥ → |cd hred hT α 0 ν| = 5 ^ i := fun ν hν => by
      have hne0 : ∀ ν, wt I ρ ν ≠ ⊥ → cd hred hT α 0 ν ≠ 0 := fun ν hν => hne _ (hodd ν hν 0)
      refine forall_wt_mem hred hT hρ hs {ν | |cd hred hT α 0 ν| = 5 ^ i} (fun ν hν hνw β hβ n hch => ?_) hi hμ hν
      change |cd hred hT α 0 (ν + n • β)| = 5 ^ i
      have hch' : ∀ j, ¬ 5 ∣ n.choose j → ∃ r : ℕ, |cd hred hT α 0 (ν + j • β)| = 5 ^ r := fun j hj => by
        have hjn : j ≤ n := by
          by_contra h0; rw [Nat.choose_eq_zero_of_lt (by omega)] at hj; exact hj (dvd_zero _)
        have h2 := hch j hjn fun h0 => hj ((CharP.cast_eq_zero_iff k 5 _).1 h0)
        exact hΛ.eq_pow_of_diag hd ⟨_, h2, rfl, rfl⟩ (hne0 _ h2)
      have hc : ∀ j : ℕ, cd hred hT α 0 (ν + j • β) = cd hred hT α 0 ν + j * cd hred hT α 0 β := fun j => by rw [map_add, map_nsmul, nsmul_eq_mul]
      simp only [hc] at hch' ⊢
      have hν' : |cd hred hT α 0 ν| = 5 ^ i := hν
      have hβ' : cd hred hT α 0 β = 0 ∨ cd hred hT α 0 β = 2 ∨ cd hred hT α 0 β = -2 := by
        rcases cd_root hred hT h hβ with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
        · exact .inl h1
        · exact .inr ((abs_eq (by norm_num)).1 h1)
        · exact .inr ((abs_eq (by norm_num)).1 h1)
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simpa using hν'
      rw [abs_eq (by positivity)] at hν'
      -- away from zero, or towards zero
      have hin : (∀ j, ¬ 5 ∣ n.choose j → ∃ r : ℕ, |-(5 : ℤ) ^ i + 2 * j| = 5 ^ r) → |-(5 : ℤ) ^ i + 2 * n| = 5 ^ i := fun h1 => by
        rw [eq_pow_of_chain hn0 h1]; push_cast
        rw [show -(5 : ℤ) ^ i + 2 * 5 ^ i = 5 ^ i by ring, abs_of_nonneg (by positivity)]
      rcases hβ' with h2 | h2 | h2 <;> rw [h2] at hch' ⊢ <;> rcases hν' with h3 | h3 <;> rw [h3] at hch' ⊢
      · rw [mul_zero, add_zero, abs_of_nonneg (by positivity)]
      · rw [mul_zero, add_zero, abs_neg, abs_of_nonneg (by positivity)]
      · exact (not_chain_pos hn0 fun j hj => by obtain ⟨r, hr⟩ := hch' j hj; exact ⟨r, by rw [← hr, mul_comm]⟩).elim
      · rw [mul_comm]; exact hin fun j hj => by obtain ⟨r, hr⟩ := hch' j hj; exact ⟨r, by rw [← hr, mul_comm]⟩
      · have e : ∀ j : ℕ, |(5 : ℤ) ^ i + j * -2| = |-(5 : ℤ) ^ i + 2 * j| := fun j => by rw [← abs_neg]; congr 1; ring
        rw [e]; exact hin fun j hj => by obtain ⟨r, hr⟩ := hch' j hj; exact ⟨r, by rw [← hr, e]⟩
      · have e : ∀ j : ℕ, |-(5 : ℤ) ^ i + j * -2| = |(5 : ℤ) ^ i + 2 * j| := fun j => by rw [← abs_neg]; congr 1; ring
        exact (not_chain_pos hn0 fun j hj => by obtain ⟨r, hr⟩ := hch' j hj; exact ⟨r, by rw [← hr, e]⟩).elim
    have hiff : ∀ x y, PWt hred hT ρ α x y ↔ |x| = 5 ^ i ∧ |y| = 5 ^ i := fun x y => by
      constructor
      · rintro ⟨ν, hν, rfl, rfl⟩
        exact ⟨hall ν hν, (hd _ _ ⟨ν, hν, rfl, rfl⟩).symm.trans (hall ν hν)⟩
      · rintro ⟨h1, h2⟩
        exact orbit_mem hΛ hμ' _ (Finset.mem_union_left _ (mem_four (h1.trans hi.symm) (h2.trans (hi.symm.trans (hd _ _ hμ')))))
    refine ⟨le_antisymm ?_ (four_le hred hT h hρ hμ' (hne _ (hodd μ hμ 0)) (hne _ (hodd μ hμ 1))), i, hiff⟩
    -- the weight spaces are conjugate
    have h1 : ∀ ν, wt I ρ ν ≠ ⊥ → ∃ w : WeylGroup k I, w • μ = ν := fun ν hν => by
      let := isReduced_reductiveRootDatum I hred hT
      let := finite_rootSet_subtype I hT
      have h2 := (hiff _ _).1 ⟨ν, hν, rfl, rfl⟩
      have h3 := (hiff _ _).1 hμ'
      obtain ⟨s, hs1, hs2⟩ := exists_sp_eq (x := coord (reductiveRootDatum I hred hT) α μ) (y := coord (reductiveRootDatum I hred hT) α ν) (c := 5 ^ i)
        (fun j => by fin_cases j <;> [exact h3.1; exact h3.2]) (fun j => by fin_cases j <;> [exact h2.1; exact h2.2])
      obtain ⟨w, hw⟩ := exists_smul_coord h hs1 1
      exact ⟨w, coord_injective h ((hw μ).trans hs2)⟩
    let F := (finite_weights hT ρ).toFinset
    refine (finrank_le_card hred hT hρ F (fun ν hν => (Set.Finite.mem_toFinset _).2 hν) fun ν => ?_).trans ?_
    · by_cases h0 : wt I ρ ν = ⊥
      · rw [h0, finrank_bot]; omega
      · obtain ⟨w, rfl⟩ := h1 ν h0
        rw [finrank_wt_smul, hμ1]
    · rw [← card_four (hne _ (hodd μ hμ 0)) (hne _ (hodd μ hμ 1)), ← Finset.card_image_of_injective F
        (f := fun ν => (cd hred hT α 0 ν, cd hred hT α 1 ν)) fun x y hxy => cd_ext hred hT h (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hx
      have h2 := (hiff _ _).1 ⟨ν, (Set.Finite.mem_toFinset _).1 hν, rfl, rfl⟩
      have h3 := (hiff _ _).1 hμ'
      exact mem_four (h2.1.trans h3.1.symm) (h2.2.trans h3.2.symm)
  · left
    push Not at hd
    obtain ⟨a, b, hab, hne'⟩ := hd
    obtain ⟨ha, hb⟩ := hodd' a b hab
    obtain ⟨x, y, hxy, hn⟩ : ∃ x y, PWt hred hT ρ α x y ∧ ¬ ((|x| = |a| ∧ |y| = |b|) ∨ (|x| = |b| ∧ |y| = |a|)) := by
      by_contra! hall
      exact hΛ.not_single_orbit hab hne' ha hb fun x y hxy => by
        by_contra h0
        have h1 := hall x y hxy
        rw [not_or] at h0
        rcases h1 with h1 | h1
        · exact h0.1 h1
        · exact h0.2 h1
    obtain ⟨hx, hy⟩ := hodd' x y hxy
    have h1 := card_plane_le hred hT h (ρ := ρ) (({(a, b), (a, -b), (-a, b), (-a, -b)} ∪ {(b, a), (b, -a), (-b, a), (-b, -a)}) ∪
      {(x, y), (x, -y), (-x, y), (-x, -y)}) fun z hz => by
        rcases Finset.mem_union.1 hz with hz | hz
        · exact orbit_mem hΛ hab z hz
        · exact orbit_mem hΛ hxy z (Finset.mem_union_left _ hz)
    rwa [Finset.card_union_of_disjoint, card_eight (hne _ ha) (hne _ hb) hne', card_four (hne _ hx) (hne _ hy)] at h1
    refine Finset.disjoint_left.2 fun z hz1 hz2 => hn ?_
    have h3 := abs_of_mem_four hz2
    rcases Finset.mem_union.1 hz1 with hz | hz
    · have h2 := abs_of_mem_four hz; exact .inl ⟨h3.1.symm.trans h2.1, h3.2.symm.trans h2.2⟩
    · have h2 := abs_of_mem_four hz; exact .inr ⟨h3.1.symm.trans h2.1, h3.2.symm.trans h2.2⟩

include h in
/-- **Simple modules of dimension five.** -/
theorem natural_weights [CharP k 5] (hρ : IsRational ρ) (hs : ∀ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) → N = ⊥ ∨ N = ⊤) (hd : Module.finrank k V = 5) :
    ∃ s : ℕ, ∀ x y, PWt hred hT ρ α x y ↔ (x = 0 ∧ y = 0) ∨ (|x| = 2 * 5 ^ s ∧ y = 0) ∨ (x = 0 ∧ |y| = 2 * 5 ^ s) := by
  classical
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  have hΛ := planeSet hred hT h hρ
  have hle := card_plane_le hred hT h (ρ := ρ)
  rw [hd] at hle
  obtain ⟨μ, hμ, hμ1, hA, hB⟩ := exists_lex_top hred hT h hρ hs
  have hμ' : PWt hred hT ρ α (cd hred hT α 0 μ) (cd hred hT α 1 μ) := ⟨μ, hμ, rfl, rfl⟩
  have hsp : ∀ s : Fin 2 → ℤ, (∀ i, IsSign (s i)) → ∀ σ : Equiv.Perm (Fin 2), ∀ ν, cd hred hT α 0 ν = ClassicalRoots.sp s σ ![cd hred hT α 0 μ, cd hred hT α 1 μ] 0 →
      cd hred hT α 1 ν = ClassicalRoots.sp s σ ![cd hred hT α 0 μ, cd hred hT α 1 μ] 1 → Module.finrank k (wt I ρ ν) = 1 := fun s hs' σ ν h0 h1 => by
    let := isReduced_reductiveRootDatum I hred hT
    let := finite_rootSet_subtype I hT
    obtain ⟨w, hw⟩ := exists_smul_coord h hs' σ
    have h3 : coord (reductiveRootDatum I hred hT) α μ = ![cd hred hT α 0 μ, cd hred hT α 1 μ] := by
      funext i; fin_cases i <;> rfl
    have h2 := hw μ
    rw [h3] at h2
    have h4 : w • μ = ν := cd_ext hred hT h ((congrFun h2 0).trans h0.symm) ((congrFun h2 1).trans h1.symm)
    rw [← h4, finrank_wt_smul, hμ1]
  generalize hAe : cd hred hT α 0 μ = a at *
  generalize hBe : cd hred hT α 1 μ = b at *
  have ha0 : 0 ≤ a := by have := hA _ _ (hΛ.neg hμ'); omega
  have hb0 : 0 ≤ b := by have := hB _ (hΛ.neg' hμ'); omega
  have hba : b ≤ a := hA _ _ (hΛ.swap hμ')
  -- an orbit `O` of four weights, or only the weight zero
  have hO : ∀ O : Finset (ℤ × ℤ), O.card ≤ 4 → (∀ x ∈ O, PWt hred hT ρ α x.1 x.2) → (∀ ν, (cd hred hT α 0 ν, cd hred hT α 1 ν) ∈ O → Module.finrank k (wt I ρ ν) ≤ 1) →
      ∃ x y, PWt hred hT ρ α x y ∧ (x, y) ∉ O := fun O hO4 hO1 hO2 => by
    by_contra! hall
    let F := (finite_weights hT ρ).toFinset
    have h1 := finrank_le_card hred hT hρ F (fun ν hν => (Set.Finite.mem_toFinset _).2 hν) fun ν => by
      by_cases h0 : wt I ρ ν = ⊥
      · rw [h0, finrank_bot]; omega
      · exact hO2 ν (hall _ _ ⟨ν, h0, rfl, rfl⟩)
    have h2 : F.card ≤ O.card := by
      rw [← Finset.card_image_of_injective F (f := fun ν => (cd hred hT α 0 ν, cd hred hT α 1 ν)) fun x y hxy =>
        cd_ext hred hT h (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hx
      exact hall _ _ ⟨ν, (Set.Finite.mem_toFinset _).1 hν, rfl, rfl⟩
    omega
  have hapos : 0 < a := by
    by_contra h0
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    obtain ⟨x, y, hxy, hn⟩ := hO {(0, 0)} (by simp) (by simpa using hμ') fun ν hν => by
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hν
      exact (hsp (fun _ => 1) (fun _ => .inl rfl) 1 ν (by rw [hν.1]; simp [ClassicalRoots.sp]) (by rw [hν.2]; simp [ClassicalRoots.sp])).le
    refine hn ?_
    have h1 := hA _ _ hxy
    have h2 := hA _ _ (hΛ.neg hxy)
    have h3 := hA _ _ (hΛ.swap hxy)
    have h4 := hA _ _ (hΛ.neg (hΛ.swap hxy))
    rw [Finset.mem_singleton, Prod.mk.injEq]; omega
  -- a second orbit has only one element
  have hzero : ∀ O : Finset (ℤ × ℤ), 4 ≤ O.card → (∀ x ∈ O, PWt hred hT ρ α x.1 x.2) → (∀ x y, (x, y) ∈ O → (-x, y) ∈ O ∧ (y, x) ∈ O) →
      ∀ x y, PWt hred hT ρ α x y → (x, y) ∉ O → x = 0 ∧ y = 0 := fun O hO4 hO1 hO2 x y hxy hn => by
    by_contra h0
    have h1 : ∀ T : Finset (ℤ × ℤ), 2 ≤ T.card → (∀ z ∈ T, PWt hred hT ρ α z.1 z.2 ∧ z ∉ O) → False := fun T hT2 hT1 => by
      have := hle (O ∪ T) fun z hz => (Finset.mem_union.1 hz).elim (hO1 z) fun hz => (hT1 z hz).1
      rw [Finset.card_union_of_disjoint (Finset.disjoint_right.2 fun z hz => (hT1 z hz).2)] at this
      omega
    have hn2 : (y, x) ∉ O := fun h2 => hn (hO2 _ _ h2).2
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => h0 ⟨hx, hy⟩
      refine h1 {(y, x), (-y, x)} (by rw [Finset.card_pair]; simp only [ne_eq, Prod.mk.injEq]; omega) fun z hz => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨hΛ.swap hxy, hn2⟩
      · exact ⟨hΛ.neg (hΛ.swap hxy), fun h2 => hn2 (by simpa using (hO2 _ _ h2).1)⟩
    · refine h1 {(x, y), (-x, y)} (by rw [Finset.card_pair]; simp only [ne_eq, Prod.mk.injEq]; omega) fun z hz => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨hxy, hn⟩
      · exact ⟨hΛ.neg hxy, fun h2 => hn (by simpa using (hO2 _ _ h2).1)⟩
  have hpar : PWt hred hT ρ α 0 0 → (2 : ℤ) ∣ a := by
    rintro ⟨ν, hν, h0, -⟩
    have := parity_of_simple hred hT hρ hs 0 hν hμ h
    rwa [h0, hAe, sub_zero] at this
  rcases eq_or_lt_of_le hb0 with hb | hb
  · -- the highest weight is `(a, 0)`
    subst hb
    let O : Finset (ℤ × ℤ) := {(a, 0), (-a, 0), (0, a), (0, -a)}
    have hOm : ∀ x y, (x, y) ∈ O ↔ (|x| = a ∧ y = 0) ∨ (x = 0 ∧ |y| = a) := fun x y => by
      simp only [O, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, abs_eq ha0]; tauto
    have hO4 : O.card = 4 := by
      simp only [O]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ne_eq]; omega
    have hO1 : ∀ x ∈ O, PWt hred hT ρ α x.1 x.2 := fun x hx => by
      simp only [O, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hμ'
      · exact hΛ.neg hμ'
      · exact hΛ.swap hμ'
      · exact hΛ.swap (hΛ.neg hμ')
    obtain ⟨x, y, hxy, hn⟩ := hO O hO4.le hO1 fun ν hν => by
      simp only [O, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hν
      rcases hν with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hsp (fun _ => 1) (fun _ => .inl rfl) 1 ν (by rw [h1]; simp [ClassicalRoots.sp]) (by rw [h2]; simp [ClassicalRoots.sp])).le
      · exact (hsp (fun _ => -1) (fun _ => .inr rfl) 1 ν (by rw [h1]; simp [ClassicalRoots.sp]) (by rw [h2]; simp [ClassicalRoots.sp])).le
      · exact (hsp (fun _ => 1) (fun _ => .inl rfl) (Equiv.swap 0 1) ν (by rw [h1]; simp [ClassicalRoots.sp]) (by rw [h2]; simp [ClassicalRoots.sp])).le
      · exact (hsp (fun _ => -1) (fun _ => .inr rfl) (Equiv.swap 0 1) ν (by rw [h1]; simp [ClassicalRoots.sp]) (by rw [h2]; simp [ClassicalRoots.sp])).le
    have hz := hzero O hO4.ge hO1 fun x y hxy => by
      rw [hOm] at hxy; rw [hOm, hOm, abs_neg, neg_eq_zero]; tauto
    obtain ⟨rfl, rfl⟩ := hz x y hxy hn
    obtain ⟨t, ht⟩ := hpar hxy
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ t)
    have hmem : ∀ x y, PWt hred hT ρ α x y → (x = 0 ∧ y = 0) ∨ (|x| = a ∧ y = 0) ∨ (x = 0 ∧ |y| = a) := fun x y h1 => by
      by_cases h2 : (x, y) ∈ O
      · exact .inr ((hOm x y).1 h2)
      · exact .inl (hz x y h1 h2)
    obtain ⟨s, hs'⟩ := eq_pow_of_choose (by omega : 0 < m) fun j hj hjm => by
      by_contra h2
      have h3 := hmem _ _ (hΛ.long (t := m) hμ' (by rw [ht]; ring) (fun n hn h4 => by have := hA _ _ h4; omega) j h2)
      rcases h3 with h3 | h3 | h3 <;> omega
    refine ⟨s, fun x y => ?_⟩
    have h5 : (2 : ℤ) * 5 ^ s = a := by rw [ht, hs']; push_cast; ring
    rw [h5]
    refine ⟨hmem x y, ?_⟩
    rintro (⟨rfl, rfl⟩ | h1 | h1)
    · exact hxy
    · exact hO1 _ ((hOm x y).2 (.inl h1))
    · exact hO1 _ ((hOm x y).2 (.inr h1))
  · exfalso
    have hab : a = b := by
      by_contra hne
      have := hle _ (orbit_mem hΛ hμ')
      rw [card_eight hapos.ne' hb.ne' (by rwa [abs_of_pos hapos, abs_of_pos hb])] at this
      omega
    subst hab
    let O : Finset (ℤ × ℤ) := {(a, a), (a, -a), (-a, a), (-a, -a)}
    have hOm : ∀ x y, (x, y) ∈ O ↔ |x| = a ∧ |y| = a := fun x y => by
      constructor
      · intro h1; have := abs_of_mem_four h1; rwa [abs_of_pos hapos] at this
      · intro h1; exact mem_four (h1.1.trans (abs_of_pos hapos).symm) (h1.2.trans (abs_of_pos hapos).symm)
    have hO4 : O.card = 4 := card_four hapos.ne' hapos.ne'
    have hO1 : ∀ x ∈ O, PWt hred hT ρ α x.1 x.2 := fun x hx => orbit_mem hΛ hμ' x (Finset.mem_union_left _ hx)
    obtain ⟨x, y, hxy, hn⟩ := hO O hO4.le hO1 fun ν hν => by
      simp only [O, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hν
      rcases hν with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hsp ![1, 1] (fun i => by fin_cases i <;> simp [IsSign]) 1 ν (by rw [h1]; simp [ClassicalRoots.sp]) (by rw [h2]; simp [ClassicalRoots.sp])).le
      · exact (hsp ![1, -1] (fun i => by fin_cases i <;> simp [IsSign]) 1 ν (by rw [h1]; simp [ClassicalRoots.sp]) (by rw [h2]; simp [ClassicalRoots.sp])).le
      · exact (hsp ![-1, 1] (fun i => by fin_cases i <;> simp [IsSign]) 1 ν (by rw [h1]; simp [ClassicalRoots.sp]) (by rw [h2]; simp [ClassicalRoots.sp])).le
      · exact (hsp ![-1, -1] (fun i => by fin_cases i <;> simp [IsSign]) 1 ν (by rw [h1]; simp [ClassicalRoots.sp]) (by rw [h2]; simp [ClassicalRoots.sp])).le
    have hz := hzero O hO4.ge hO1 fun x y hxy => by
      rw [hOm] at hxy; rw [hOm, hOm, abs_neg]; tauto
    obtain ⟨rfl, rfl⟩ := hz x y hxy hn
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
    obtain ⟨s, hs'⟩ := eq_pow_of_choose (by omega : 0 < m) fun j hj hjm => by
      by_contra h2
      have h3 := hΛ.short hμ' (fun n hn h4 => by have := hA _ _ h4; omega) j h2
      by_cases h4 : (((m : ℤ) - 2 * j), (m : ℤ)) ∈ O
      · have := ((hOm _ _).1 h4).1
        rw [abs_eq (by omega)] at this; omega
      · have := hz _ _ h3 h4; omega
    have h6 := hpar hxy
    have h7 : m % 2 = 1 := by rw [hs']; exact Nat.odd_iff.1 (Odd.pow (by decide))
    omega

end GroupScheme
end AlgebraicGeometry
