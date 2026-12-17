import CompleteReducibility.Structure.Herpel
import CompleteReducibility.Structure.CentralizerE

/-!
# The scheme-theoretic centre and derived subgroup of a connected reductive group

Let `k` be an algebraically closed field, `H = Spec A` a connected reductive group over `k`
(`A` a commutative Hopf domain of finite type over `k`), and `T = Spec (A ⧸ I)` a maximal torus
of `H` with character lattice `X(T) = CharLattice k I` and root system `Φ = rootSet I hT.isTorus`.

## Main results

1. **Finite abelian group duals** (`card_monoidHom_units_dvd`, `card_monoidHom_units_eq`):
   For any finite abelian group `G` and any field `k`, `G →* kˣ` is finite and
   `Nat.card (G →* kˣ) ∣ Nat.card G`. When `k` is algebraically closed and `(Nat.card G : k) ≠ 0`,
   equality holds: `Nat.card (G →* kˣ) = Nat.card G`.

2. **Scheme-theoretic centre `Z(H) ≅ D_k(X(T) / ℤΦ)`** (`centerBialgEquiv`, `centerPointsEquiv`,
   `finrank_center_eq_card`, `card_centerPoints_dvd`, `radicalBialgEquiv`,
   `radicalIdeal_eq_ker_counit_iff_finite`, `card_centerModRadical_dvd_torsion`):
   * `centerIdeal k A` is the kernel of `kerCharHom I hT.isTorus (QuotientAddGroup.mk' ℤΦ)`, so
     `(A ⧸ centerIdeal k A) ≃ₐc[k] k[X(T) ⧸ ℤΦ]` scheme-theoretically in any characteristic.
   * The radical `R(H)` corresponds to `(X(T) ⧸ ℤΦ) ⧸ Tors`, so `R(H) = 1 ↔ Finite (X(T) ⧸ ℤΦ)`
     and `|Z(H)(k) / R(H)(k)| ∣ |Tors(X(T) ⧸ ℤΦ)|`.

3. **The derived subgroup `[H, H]` and divisibility of `|Z([H, H])|`**
   (`isReductive_derivedSubgroup`, `radicalIdeal_derivedSubgroup_eq_ker_counit`,
   `exists_maxTorus_derived_le`, `card_centerDerived_dvd_derivedRootQuot`,
   `finrank_centerDerived_eq_derivedRootQuot`, `card_centerDerived_dvd_det`,
   `card_centerDerived_dvd_rootQuot_of_finite`, `not_dvd_centerDerived_of_isVeryGood`):
   * `[H, H]` is connected, reduced, normal in `H`, reductive, and semisimple (`R([H, H]) = 1`).
   * `[H, H]` has a maximal torus `T' ≤ T` with `Φ([H, H], T') ≃ Φ(H, T)` preserving all Cartan
     pairings, `X(T') ⧸ ℤΦ'` finite, and a surjection `X(T) ⧸ ℤΦ ↠ X(T') ⧸ ℤΦ'`.
   * For any connected reductive `H`: `Z([H, H])(k)` is finite,
     `|Z([H, H])(k)| ∣ |X(T') ⧸ ℤΦ'| ∣ |det C_Φ| = |P(Φ) ⧸ ℤΦ|`,
     and `dim_k k[Z([H, H])] = |X(T') ⧸ ℤΦ'| ∣ |det C_Φ|`.
   * When `X(T) ⧸ ℤΦ` is finite (i.e. `H` is semisimple):
     `|Z([H, H])(k)| ∣ |X(T) ⧸ ℤΦ|` and `dim_k k[Z([H, H])] ∣ |X(T) ⧸ ℤΦ|`.
   * If `p` is very good for `(H, T)`, then `p ∤ |Z([H, H])(k)|` and `p ∤ dim_k k[Z([H, H])]`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj commutatorElement

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### Section 1: Finite abelian group duals and diagonalisable group schemes -/

section FiniteAbelianDuals

variable {k : Type u} [Field k]

/-- The subgroup of `q`-th roots of unity in `kˣ` is finite of cardinality at most `q` (for `q > 0`). -/
private lemma finite_and_card_rootsOfUnity_le {q : ℕ} (hq : 0 < q) :
    let U : Subgroup kˣ :=
      { carrier := {u : kˣ | u ^ q = 1}
        mul_mem' := fun ha hb => by simp only [Set.mem_setOf_eq, mul_pow] at ha hb ⊢; rw [ha, hb, one_mul]
        one_mem' := by simp
        inv_mem' := fun ha => by simp only [Set.mem_setOf_eq, inv_pow] at ha ⊢; rw [ha, inv_one] }
    Finite U ∧ Nat.card U ≤ q := by
  classical
  intro U
  let P : Polynomial k := Polynomial.X ^ q - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc : P.coeff q = 0 := by rw [h0]; simp
    have hc1 : P.coeff q = 1 := by
      simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one, hq.ne']
    exact one_ne_zero (hc1.symm.trans hc)
  have hdeg : P.natDegree ≤ q := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp [Polynomial.natDegree_X_pow]
  let f : U → P.roots.toFinset := fun u =>
    ⟨(u.1 : k), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (by
      simp only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      have hu : (u.1 : k) ^ q = 1 := by
        have h1 : (u.1 ^ q : kˣ) = 1 := u.2
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
      rw [hu, sub_self]))⟩
  have hf_inj : Function.Injective f := fun a b hab => by
    apply Subtype.ext; apply Units.ext
    exact congrArg Subtype.val hab
  have hfin : Finite U := Finite.of_injective f hf_inj
  refine ⟨hfin, ?_⟩
  calc Nat.card U
      ≤ Nat.card P.roots.toFinset := Nat.card_le_card_of_injective f hf_inj
    _ = P.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ q := hdeg

/-- When `k` is algebraically closed and `(q : k) ≠ 0`, there are exactly `q` elements of `kˣ`
satisfying `u ^ q = 1`. -/
private lemma card_rootsOfUnity_eq [IsAlgClosed k] {q : ℕ} (hq : 0 < q) (hqk : (q : k) ≠ 0) :
    let U : Subgroup kˣ :=
      { carrier := {u : kˣ | u ^ q = 1}
        mul_mem' := fun ha hb => by simp only [Set.mem_setOf_eq, mul_pow] at ha hb ⊢; rw [ha, hb, one_mul]
        one_mem' := by simp
        inv_mem' := fun ha => by simp only [Set.mem_setOf_eq, inv_pow] at ha ⊢; rw [ha, inv_one] }
    Nat.card U = q := by
  classical
  intro U
  let P : Polynomial k := Polynomial.X ^ q - Polynomial.C (1 : k)
  have hsep : P.Separable := Polynomial.separable_X_pow_sub_C (1 : k) hqk one_ne_zero
  have hP_ne : P ≠ 0 := hsep.ne_zero
  have hdeg : P.natDegree = q := Polynomial.natDegree_X_pow_sub_C (1 : k)
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hroots_card : P.roots.card = q := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit, hdeg]
  have hnodup : P.roots.Nodup := Polynomial.nodup_roots hsep
  have hfin_card : P.roots.toFinset.card = q := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hroots_card]
  have hmem_ne : ∀ r ∈ P.roots.toFinset, r ≠ 0 := by
    intro r hr rfl
    have h0 := (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hr)
    simp only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, zero_pow hq.ne', zero_sub, neg_eq_zero] at h0
    exact one_ne_zero h0
  let e : U ≃ P.roots.toFinset :=
    { toFun := fun u => ⟨(u.1 : k), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (by
        simp only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
        have hu : (u.1 : k) ^ q = 1 := by
          have h1 : (u.1 ^ q : kˣ) = 1 := u.2
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
        rw [hu, sub_self]))⟩
      invFun := fun r => ⟨Units.mk0 r.1 (hmem_ne r.1 r.2), by
        apply Units.ext
        have h0 := (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp r.2)
        simp only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h0
        simpa using h0⟩
      left_inv := fun u => Subtype.ext (Units.ext rfl)
      right_inv := fun r => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hfin_card]

/-- For a cyclic group `H = ⟨x⟩` of prime order `q`, `H →* kˣ` is finite and its cardinality
divides `q`. -/
private lemma finite_and_card_hom_zpowers_prime_dvd {G : Type*} [CommGroup G]
    (x : G) {q : ℕ} (hq : q.Prime) (hx : orderOf x = q) :
    Finite (Subgroup.zpowers x →* kˣ) ∧ Nat.card (Subgroup.zpowers x →* kˣ) ∣ q := by
  let H := Subgroup.zpowers x
  let U : Subgroup kˣ :=
    { carrier := {u : kˣ | u ^ q = 1}
      mul_mem' := fun ha hb => by simp only [Set.mem_setOf_eq, mul_pow] at ha hb ⊢; rw [ha, hb, one_mul]
      one_mem' := by simp
      inv_mem' := fun ha => by simp only [Set.mem_setOf_eq, inv_pow] at ha ⊢; rw [ha, inv_one] }
  have ⟨hU_fin, hU_le⟩ := finite_and_card_rootsOfUnity_le (k := k) hq.pos
  have hxpow : (⟨x, Subgroup.mem_zpowers x⟩ : H) ^ q = 1 := by
    apply Subtype.ext
    simp only [Subgroup.coe_pow, Subgroup.coe_one]
    rw [← hx, pow_orderOf_eq_one]
  let ev : (H →* kˣ) →* U :=
    { toFun := fun φ => ⟨φ ⟨x, Subgroup.mem_zpowers x⟩, by
        change (φ ⟨x, Subgroup.mem_zpowers x⟩) ^ q = 1
        rw [← map_pow, hxpow, map_one]⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun φ ψ => Subtype.ext rfl }
  have hev_inj : Function.Injective ev := by
    intro φ ψ h
    ext ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    have h1 : φ ⟨x, Subgroup.mem_zpowers x⟩ = ψ ⟨x, Subgroup.mem_zpowers x⟩ :=
      congrArg Subtype.val h
    have hz : (⟨x ^ n, ⟨n, rfl⟩⟩ : H) = (⟨x, Subgroup.mem_zpowers x⟩ : H) ^ n := by
      apply Subtype.ext; simp
    rw [hz, map_zpow, map_zpow, h1]
  have hfin : Finite (H →* kˣ) := Finite.of_injective ev hev_inj
  refine ⟨hfin, ?_⟩
  have hle : Nat.card (H →* kˣ) ≤ q :=
    (Nat.card_le_card_of_injective ev hev_inj).trans hU_le
  by_cases h1 : Nat.card (H →* kˣ) ≤ 1
  · have hpos : 0 < Nat.card (H →* kˣ) := Nat.card_pos
    have : Nat.card (H →* kˣ) = 1 := by omega
    rw [this]; exact one_dvd q
  · obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card (H →* kˣ) ≠ 1)
    have : Fact r.Prime := ⟨hr_prime⟩
    let : Fintype (H →* kˣ) := Fintype.ofFinite (H →* kˣ)
    obtain ⟨φ, hφ_ord⟩ := exists_prime_orderOf_dvd_card r (Nat.card_eq_fintype_card (α := H →* kˣ) ▸ hr_dvd)
    have hφ_pow : φ ^ q = 1 := by
      apply MonoidHom.ext; rintro ⟨y, hy⟩
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      have hz : (⟨x ^ n, ⟨n, rfl⟩⟩ : H) = (⟨x, Subgroup.mem_zpowers x⟩ : H) ^ n := by
        apply Subtype.ext; simp
      change (φ ⟨x ^ n, ⟨n, rfl⟩⟩) ^ q = 1
      rw [hz, map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← map_pow,
        hxpow, map_one, one_zpow]
    have hr_dvd_q : r ∣ q := hφ_ord ▸ orderOf_dvd_of_pow_eq_one hφ_pow
    have hrq : r = q := (hq.eq_one_or_self_of_dvd r hr_dvd_q).resolve_left hr_prime.ne_one
    rw [hrq] at hr_dvd
    have heq : Nat.card (H →* kˣ) = q := Nat.le_antisymm hle (Nat.le_of_dvd Nat.card_pos hr_dvd)
    rw [heq]

/-- For a cyclic group `H = ⟨x⟩` of prime order `q` with `(q : k) ≠ 0` over `k = k̄`,
`Nat.card (H →* kˣ) = q`. -/
private lemma card_hom_zpowers_prime_eq [IsAlgClosed k] {G : Type*} [CommGroup G]
    (x : G) {q : ℕ} (hq : q.Prime) (hqk : (q : k) ≠ 0) (hx : orderOf x = q) :
    Nat.card (Subgroup.zpowers x →* kˣ) = q := by
  let H := Subgroup.zpowers x
  let U : Subgroup kˣ :=
    { carrier := {u : kˣ | u ^ q = 1}
      mul_mem' := fun ha hb => by simp only [Set.mem_setOf_eq, mul_pow] at ha hb ⊢; rw [ha, hb, one_mul]
      one_mem' := by simp
      inv_mem' := fun ha => by simp only [Set.mem_setOf_eq, inv_pow] at ha ⊢; rw [ha, inv_one] }
  have hxpow : (⟨x, Subgroup.mem_zpowers x⟩ : H) ^ q = 1 := by
    apply Subtype.ext
    simp only [Subgroup.coe_pow, Subgroup.coe_one]
    rw [← hx, pow_orderOf_eq_one]
  let ev : (H →* kˣ) →* U :=
    { toFun := fun φ => ⟨φ ⟨x, Subgroup.mem_zpowers x⟩, by
        change (φ ⟨x, Subgroup.mem_zpowers x⟩) ^ q = 1
        rw [← map_pow, hxpow, map_one]⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun φ ψ => Subtype.ext rfl }
  have hev_inj : Function.Injective ev := by
    intro φ ψ h
    ext ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    have h1 : φ ⟨x, Subgroup.mem_zpowers x⟩ = ψ ⟨x, Subgroup.mem_zpowers x⟩ :=
      congrArg Subtype.val h
    have hz : (⟨x ^ n, ⟨n, rfl⟩⟩ : H) = (⟨x, Subgroup.mem_zpowers x⟩ : H) ^ n := by
      apply Subtype.ext; simp
    rw [hz, map_zpow, map_zpow, h1]
  have hev_surj : Function.Surjective ev := by
    intro ⟨u, hu⟩
    have hmod : ∀ n m : ℤ, x ^ n = x ^ m → u ^ n = u ^ m := by
      intro n m hnm
      have hdvd : (q : ℤ) ∣ n - m := by
        rw [← hx, orderOf_dvd_iff_zpow_eq_one, zpow_sub, hnm, mul_inv_cancel]
      obtain ⟨t, ht⟩ := hdvd
      have h1 : u ^ (n - m) = 1 := by
        rw [ht, zpow_mul, zpow_natCast, hu, one_zpow]
      rwa [zpow_sub, mul_inv_eq_one] at h1
    let φ : H →* kˣ :=
      { toFun := fun y => u ^ (Subgroup.mem_zpowers_iff.mp y.2).choose
        map_one' := by
          have h1 : x ^ (Subgroup.mem_zpowers_iff.mp (1 : H).2).choose = x ^ (0 : ℤ) := by
            rw [zpow_zero]; exact (Subgroup.mem_zpowers_iff.mp (1 : H).2).choose_spec
          rw [hmod _ 0 h1, zpow_zero]
        map_mul' := fun y₁ y₂ => by
          let n₁ := (Subgroup.mem_zpowers_iff.mp y₁.2).choose
          let n₂ := (Subgroup.mem_zpowers_iff.mp y₂.2).choose
          let n₁₂ := (Subgroup.mem_zpowers_iff.mp (y₁ * y₂).2).choose
          have hn₁ : x ^ n₁ = y₁.1 := (Subgroup.mem_zpowers_iff.mp y₁.2).choose_spec
          have hn₂ : x ^ n₂ = y₂.1 := (Subgroup.mem_zpowers_iff.mp y₂.2).choose_spec
          have hn₁₂ : x ^ n₁₂ = y₁.1 * y₂.1 := (Subgroup.mem_zpowers_iff.mp (y₁ * y₂).2).choose_spec
          have heq : x ^ n₁₂ = x ^ (n₁ + n₂) := by rw [hn₁₂, zpow_add, hn₁, hn₂]
          rw [hmod _ _ heq, zpow_add] }
    refine ⟨φ, Subtype.ext ?_⟩
    change u ^ (Subgroup.mem_zpowers_iff.mp (Subgroup.mem_zpowers x)).choose = u
    have h1 : x ^ (Subgroup.mem_zpowers_iff.mp (Subgroup.mem_zpowers x)).choose = x ^ (1 : ℤ) := by
      rw [zpow_one]; exact (Subgroup.mem_zpowers_iff.mp (Subgroup.mem_zpowers x)).choose_spec
    rw [hmod _ 1 h1, zpow_one]
  rw [Nat.card_congr (Equiv.ofBijective ev ⟨hev_inj, hev_surj⟩)]
  exact card_rootsOfUnity_eq hq.pos hqk

/-- **Cardinality bound for the dual of a finite abelian group**: for any finite commutative
group `G` and any field `k`, `G →* kˣ` is finite and `|G →* kˣ| ∣ |G|`. -/
theorem finite_and_card_monoidHom_units_dvd.{v} (G : Type v) [CommGroup G] [Finite G] :
    Finite (G →* kˣ) ∧ Nat.card (G →* kˣ) ∣ Nat.card G := by
  suffices h : ∀ n : ℕ, ∀ (G : Type v) [CommGroup G] [Finite G], Nat.card G = n →
      Finite (G →* kˣ) ∧ Nat.card (G →* kˣ) ∣ n by
    exact h (Nat.card G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard
    by_cases hn1 : n ≤ 1
    · have hpos : 0 < n := hcard ▸ Nat.card_pos
      have hn : n = 1 := by omega
      have : Subsingleton G := (Nat.card_eq_one_iff_exists.mp (hcard.trans hn)).elim fun x hx =>
        ⟨fun a b => (hx a).trans (hx b).symm⟩
      have : Subsingleton (G →* kˣ) := ⟨fun f g => by ext x; rw [Subsingleton.elim x 1, map_one, map_one]⟩
      refine ⟨Finite.of_subsingleton, ?_⟩
      rw [Nat.card_unique, hn]
    · obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have : Fact q.Prime := ⟨hq_prime⟩
      let : Fintype G := Fintype.ofFinite G
      obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card q
        (Nat.card_eq_fintype_card (α := G) ▸ (hcard.symm ▸ hq_dvd))
      let H := Subgroup.zpowers x
      have hH_card : Nat.card H = q := by rw [Nat.card_zpowers, hx_ord]
      have hQ_mul : Nat.card (G ⧸ H) * q = n := by
        rw [← hH_card, ← hcard, mul_comm, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
      have hQ_lt : Nat.card (G ⧸ H) < n := by
        have h1 : 1 < q := hq_prime.one_lt
        have hpos : 0 < Nat.card (G ⧸ H) := Nat.card_pos
        nlinarith
      obtain ⟨hQ_fin, hQ_dvd⟩ := ih (Nat.card (G ⧸ H)) hQ_lt (G ⧸ H) rfl
      obtain ⟨hH_fin, hH_dvd⟩ := finite_and_card_hom_zpowers_prime_dvd (k := k) x hq_prime hx_ord
      let res : (G →* kˣ) →* (H →* kˣ) :=
        { toFun := fun φ => φ.comp H.subtype
          map_one' := by ext y; rfl
          map_mul' := fun φ ψ => by ext y; rfl }
      -- `res.ker ≃* ((G ⧸ H) →* kˣ)`
      let eKer : res.ker ≃ ((G ⧸ H) →* kˣ) :=
        { toFun := fun φ => QuotientGroup.lift H φ.1 fun y hy => by
            have := congrArg (fun f : H →* kˣ => f ⟨y, hy⟩) φ.2
            exact this
          invFun := fun ψ => ⟨ψ.comp (QuotientGroup.mk' H), by
            apply MonoidHom.ext; rintro ⟨y, hy⟩
            change ψ (QuotientGroup.mk y) = 1
            rw [(QuotientGroup.eq_one_iff y).mpr hy, map_one]⟩
          left_inv := fun φ => by ext g; rfl
          right_inv := fun ψ => by
            apply MonoidHom.ext; intro z
            induction z using QuotientGroup.induction_on with | _ g => rfl }
      haveI : Finite res.ker := Finite.of_equiv _ eKer.symm
      haveI : Finite res.range := inferInstance
      have hker_card : Nat.card res.ker = Nat.card ((G ⧸ H) →* kˣ) := Nat.card_congr eKer
      have hrange_dvd : Nat.card res.range ∣ Nat.card (H →* kˣ) := Subgroup.card_subgroup_dvd_card res.range
      have hquot_equiv : ((G →* kˣ) ⧸ res.ker) ≃ res.range :=
        (QuotientGroup.quotientKerEquivRange res).toEquiv
      haveI : Finite ((G →* kˣ) ⧸ res.ker) := Finite.of_equiv _ hquot_equiv.symm
      have hfin_G : Finite (G →* kˣ) := by
        let sec : ((G →* kˣ) ⧸ res.ker) → (G →* kˣ) :=
          fun c => (QuotientGroup.mk_surjective c).choose
        have hsec : ∀ c, QuotientGroup.mk (sec c) = c :=
          fun c => (QuotientGroup.mk_surjective c).choose_spec
        let emb : (G →* kˣ) → ((G →* kˣ) ⧸ res.ker) × res.ker :=
          fun φ => (QuotientGroup.mk φ, ⟨(sec (QuotientGroup.mk φ))⁻¹ * φ, by
            rw [← QuotientGroup.eq, hsec]⟩)
        refine Finite.of_injective emb fun φ₁ φ₂ h => ?_
        have hc : QuotientGroup.mk (s := res.ker) φ₁ = QuotientGroup.mk φ₂ := congrArg Prod.fst h
        have hk : (sec (QuotientGroup.mk φ₁))⁻¹ * φ₁ = (sec (QuotientGroup.mk φ₂))⁻¹ * φ₂ :=
          congrArg (fun p => p.2.1) h
        rw [hc] at hk
        exact mul_left_cancel hk
      refine ⟨hfin_G, ?_⟩
      have hmul : Nat.card (G →* kˣ) = Nat.card res.ker * Nat.card res.range := by
        rw [← Nat.card_congr hquot_equiv, ← Subgroup.card_mul_index res.ker]
        rfl
      rw [hmul, hker_card, ← hQ_mul]
      exact mul_dvd_mul hQ_dvd (hrange_dvd.trans hH_dvd)

theorem finite_monoidHom_units (G : Type*) [CommGroup G] [Finite G] :
    Finite (G →* kˣ) :=
  (finite_and_card_monoidHom_units_dvd (k := k) G).1

theorem card_monoidHom_units_dvd (G : Type*) [CommGroup G] [Finite G] :
    Nat.card (G →* kˣ) ∣ Nat.card G :=
  (finite_and_card_monoidHom_units_dvd (k := k) G).2

/-- **Exact duality for finite abelian groups of order prime to `char k`** over `k = k̄`:
`Nat.card (G →* kˣ) = Nat.card G`. -/
theorem card_monoidHom_units_eq [IsAlgClosed k] (G : Type u) [CommGroup G] [Finite G]
    (hG : (Nat.card G : k) ≠ 0) : Nat.card (G →* kˣ) = Nat.card G := by
  suffices h : ∀ n : ℕ, ∀ (G : Type u) [CommGroup G] [Finite G], Nat.card G = n →
      (n : k) ≠ 0 → Nat.card (G →* kˣ) = n by
    exact h (Nat.card G) G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard hnk
    by_cases hn1 : n ≤ 1
    · have hpos : 0 < n := hcard ▸ Nat.card_pos
      have hn : n = 1 := by omega
      have : Subsingleton G := (Nat.card_eq_one_iff_exists.mp (hcard.trans hn)).elim fun x hx =>
        ⟨fun a b => (hx a).trans (hx b).symm⟩
      have : Subsingleton (G →* kˣ) := ⟨fun f g => by ext x; rw [Subsingleton.elim x 1, map_one, map_one]⟩
      rw [Nat.card_unique, hn]
    · obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have : Fact q.Prime := ⟨hq_prime⟩
      let : Fintype G := Fintype.ofFinite G
      obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card q
        (Nat.card_eq_fintype_card (α := G) ▸ (hcard.symm ▸ hq_dvd))
      let H := Subgroup.zpowers x
      have hH_card : Nat.card H = q := by rw [Nat.card_zpowers, hx_ord]
      have hQ_mul : Nat.card (G ⧸ H) * q = n := by
        rw [← hH_card, ← hcard, mul_comm, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
      have hQ_lt : Nat.card (G ⧸ H) < n := by
        have h1 : 1 < q := hq_prime.one_lt
        have hpos : 0 < Nat.card (G ⧸ H) := Nat.card_pos
        nlinarith
      have hQk : (Nat.card (G ⧸ H) : k) ≠ 0 := by
        intro h0; apply hnk; rw [← hQ_mul, Nat.cast_mul, h0, zero_mul]
      have hqk : (q : k) ≠ 0 := by
        intro h0; apply hnk; rw [← hQ_mul, Nat.cast_mul, h0, mul_zero]
      have hQ_eq := ih (Nat.card (G ⧸ H)) hQ_lt (G ⧸ H) rfl hQk
      have hH_eq := card_hom_zpowers_prime_eq (k := k) x hq_prime hqk hx_ord
      let res : (G →* kˣ) →* (H →* kˣ) :=
        { toFun := fun φ => φ.comp H.subtype
          map_one' := by ext y; rfl
          map_mul' := fun φ ψ => by ext y; rfl }
      -- `res` is surjective because `Additive kˣ` is divisible!
      have hres_surj : Function.Surjective res := by
        intro ψ
        let M_add : AddSubgroup (Additive G) :=
          { carrier := {a : Additive G | Additive.toMul a ∈ H}
            zero_mem' := H.one_mem
            add_mem' := fun ha hb => H.mul_mem ha hb
            neg_mem' := fun ha => H.inv_mem ha }
        let ψ_add : M_add →+ Additive kˣ :=
          { toFun := fun a => Additive.ofMul (ψ ⟨Additive.toMul a.1, a.2⟩)
            map_zero' := by change Additive.ofMul (ψ 1) = 0; rw [map_one]; rfl
            map_add' := fun a b => by
              change Additive.ofMul (ψ (⟨Additive.toMul a.1, a.2⟩ * ⟨Additive.toMul b.1, b.2⟩)) = _
              rw [map_mul]; rfl }
        obtain ⟨F, hF⟩ := exists_addHom_extend M_add ψ_add
        refine ⟨{ toFun := fun g => Additive.toMul (F (Additive.ofMul g))
                  map_one' := by change Additive.toMul (F 0) = 1; rw [map_zero]; rfl
                  map_mul' := fun g₁ g₂ => by
                    change Additive.toMul (F (Additive.ofMul g₁ + Additive.ofMul g₂)) = _
                    rw [map_add]; rfl }, ?_⟩
        apply MonoidHom.ext; rintro ⟨y, hy⟩
        exact congrArg Additive.toMul (hF ⟨Additive.ofMul y, hy⟩)
      let eKer : res.ker ≃ ((G ⧸ H) →* kˣ) :=
        { toFun := fun φ => QuotientGroup.lift H φ.1 fun y hy =>
            congrArg (fun f : H →* kˣ => f ⟨y, hy⟩) φ.2
          invFun := fun ψ => ⟨ψ.comp (QuotientGroup.mk' H), by
            apply MonoidHom.ext; rintro ⟨y, hy⟩
            change ψ (QuotientGroup.mk y) = 1
            rw [(QuotientGroup.eq_one_iff y).mpr hy, map_one]⟩
          left_inv := fun φ => by ext g; rfl
          right_inv := fun ψ => by
            apply MonoidHom.ext; intro z
            induction z using QuotientGroup.induction_on with | _ g => rfl }
      haveI : Finite (G →* kˣ) := finite_monoidHom_units (k := k) G
      have hrange_eq : res.range = ⊤ := MonoidHom.range_eq_top.mpr hres_surj
      have hmul : Nat.card (G →* kˣ) = Nat.card res.ker * Nat.card (H →* kˣ) := by
        rw [← Subgroup.card_mul_index res.ker]
        congr 1
        have h1 : Nat.card ((G →* kˣ) ⧸ res.ker) = Nat.card res.range :=
          Nat.card_congr (QuotientGroup.quotientKerEquivRange res).toEquiv
        rw [Subgroup.index_eq_card, h1, hrange_eq, Nat.card_congr Subgroup.topEquiv.toEquiv]
      rw [hmul, Nat.card_congr eKer, hQ_eq, hH_eq, hQ_mul]

/-- The `k`-points of `D_k(M) = Spec k[M]` are canonically isomorphic to `Multiplicative M →* kˣ`. -/
noncomputable def kPointsDiagEquiv (M : Type u) [AddCommGroup M] :
    WithConv (AddMonoidAlgebra k M →ₐ[k] k) ≃* (Multiplicative M →* kˣ) where
  toFun φ :=
    { toFun := fun m => Units.mk0 (φ.ofConv (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1)) (by
        intro h0
        have h1 : φ.ofConv (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1 *
            AddMonoidAlgebra.single (-Multiplicative.toAdd m) 1) = 1 := by
          rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
          exact map_one φ.ofConv
        rw [map_mul, h0, zero_mul] at h1
        exact zero_ne_one h1)
      map_one' := Units.ext (by change φ.ofConv (AddMonoidAlgebra.single 0 1) = 1; exact map_one φ.ofConv)
      map_mul' := fun m₁ m₂ => Units.ext (by
        change φ.ofConv (AddMonoidAlgebra.single (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) 1) =
          φ.ofConv (AddMonoidAlgebra.single (Multiplicative.toAdd m₁) 1) *
          φ.ofConv (AddMonoidAlgebra.single (Multiplicative.toAdd m₂) 1)
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]) }
  invFun f := WithConv.toConv (AddMonoidAlgebra.liftNCAlgHom (AlgHom.id k k)
    ((Units.coeHom k).comp f) (fun _ _ => Commute.all _ _))
  left_inv φ := by
    apply WithConv.ofConv_injective
    apply AddMonoidAlgebra.algHom_ext
    · intro m; simp
    · exact Subsingleton.elim _ _
  right_inv f := by
    ext m; simp
  map_mul' φ ψ := by
    ext m
    change (φ * ψ).ofConv (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1) =
      φ.ofConv (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1) *
      ψ.ofConv (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1)
    rw [AlgHom.convMul_def]
    change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map φ.ofConv ψ.ofConv)
      (Coalgebra.comul (R := k) (AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : k)))) = _
    rw [AddMonoidAlgebra.comul_single]
    simp

private lemma finsupp_sum_apply {α M R : Type*} [AddCommMonoid R]
    (s : Finset α) (f : α → M →₀ R) (n : M) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- Every element of `AddMonoidAlgebra R M` is the finite sum of its singletons. -/
private lemma addMonoidAlgebra_as_sum {R : Type*} {M : Type*} [Semiring R]
    (p : AddMonoidAlgebra R M) :
    p = ∑ m ∈ p.coeff.support, AddMonoidAlgebra.single m (p.coeff m) := by
  classical
  ext n
  rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  by_cases hn : n ∈ p.coeff.support
  · rw [Finset.sum_eq_single n]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro m _ hmn; simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hmn]
    · intro hnot; exact absurd hn hnot
  · rw [Finsupp.notMem_support_iff.mp hn]
    exact (Finset.sum_eq_zero fun m hm => by
      have hmn : m ≠ n := fun h => hn (h ▸ hm)
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hmn]).symm

private lemma mapDomainAlgHom_comp_apply {R : Type*} {M N P : Type*} [CommSemiring R]
    [AddMonoid M] [AddMonoid N] [AddMonoid P]
    (f : M →+ N) (g : N →+ P) (x : AddMonoidAlgebra R M) :
    AddMonoidAlgebra.mapDomainAlgHom R R g (AddMonoidAlgebra.mapDomainAlgHom R R f x) =
      AddMonoidAlgebra.mapDomainAlgHom R R (g.comp f) x := by
  have h : (AddMonoidAlgebra.mapDomainAlgHom R R g).comp (AddMonoidAlgebra.mapDomainAlgHom R R f) =
      AddMonoidAlgebra.mapDomainAlgHom R R (g.comp f) := by
    apply AddMonoidAlgebra.algHom_ext
    · intro m; simp
    · exact Subsingleton.elim _ _
  exact AlgHom.congr_fun h x

/-- For a finite abelian group `M`, `dim_k k[M] = |M|`. -/
lemma finrank_addMonoidAlgebra (M : Type u) [AddCommGroup M] [Finite M] :
    Module.finrank k (AddMonoidAlgebra k M) = Nat.card M := by
  classical
  let : Fintype M := Fintype.ofFinite M
  let e : AddMonoidAlgebra k M ≃ₗ[k] (M →₀ k) :=
    { toFun := AddMonoidAlgebra.coeff
      invFun := fun f => ∑ m ∈ f.support, AddMonoidAlgebra.single m (f m)
      left_inv := fun p => (addMonoidAlgebra_as_sum p).symm
      right_inv := fun f => by
        ext n
        rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
        by_cases hn : n ∈ f.support
        · rw [Finset.sum_eq_single n]
          · simp [AddMonoidAlgebra.coeff_single]
          · intro m _ hmn; simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hmn]
          · intro hnot; exact absurd hn hnot
        · rw [Finsupp.notMem_support_iff.mp hn]
          exact Finset.sum_eq_zero fun m hm => by
            have hmn : m ≠ n := fun h => hn (h ▸ hm)
            simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hmn]
      map_add' := fun p q => AddMonoidAlgebra.coeff_add p q
      map_smul' := fun c p => AddMonoidAlgebra.coeff_smul c p }
  rw [e.finrank_eq, Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

end FiniteAbelianDuals

/-! ### Section 2: Scheme-theoretic centre `Z(G) ≅ D_k(X(T) / ℤΦ)` -/

section CenterScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- The root lattice `ℤΦ ≤ X(T)` as an additive subgroup of `CharLattice k I`. -/
noncomputable def rootSpanSubgroup (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    AddSubgroup (CharLattice k I) :=
  AddSubgroup.closure (rootSet I hT)

lemma rootSpanSubgroup_eq_rootDatum_rootSpan
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I) :
    rootSpanSubgroup I hT.isTorus = ((reductiveRootDatum I hred hT).rootSpan ℤ).toAddSubgroup := by
  have hrange : Set.range (reductiveRootDatum I hred hT).root = rootSet I hT.isTorus := by
    ext α
    constructor
    · rintro ⟨⟨β, hβ⟩, rfl⟩; exact hβ
    · intro hα; exact ⟨⟨α, hα⟩, rfl⟩
  apply le_antisymm
  · rw [rootSpanSubgroup, AddSubgroup.closure_le]
    intro α hα; exact Submodule.subset_span (hrange.symm ▸ hα)
  · intro x hx
    change x ∈ Submodule.span ℤ (Set.range (reductiveRootDatum I hred hT).root) at hx
    refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb)
      (fun r _ _ ha => zsmul_mem ha r) hx
    intro α hα; exact AddSubgroup.subset_closure (hrange ▸ hα)

/-- For a cocharacter `c` factoring through the torus `T = Spec (A ⧸ I)`, the dynamic Levi ideal
`dynamicLeviIdeal k A c` is contained in `centralizerIdeal k A I`. -/
lemma dynamicLeviIdeal_le_centralizerIdeal
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) :
    dynamicLeviIdeal k A c ≤ centralizerIdeal k A I := by
  classical
  rw [centralizerIdeal_eq_diagCentralizerIdeal_torusChar I hT, dynamicLeviIdeal, Ideal.span_le]
  rintro x ⟨a, n, hn, rfl⟩
  rw [SetLike.mem_coe, dynCoeff_eq_diagConjCoeff]
  have hsum : a = ∑ m ∈ (diagUnivOrbit (M := CharLattice k I) (torusChar I hT) a).coeff.support,
      diagConjCoeff (M := CharLattice k I) (torusChar I hT) m a :=
    (diagConjCoeff_sum (M := CharLattice k I) (torusChar I hT) a).symm
  have h2 := congrArg (diagConjCoeff (M := ULift.{u} ℤ) (cocharULift c) (ULift.up n)) hsum
  rw [h2, map_sum]
  refine Ideal.sum_mem _ fun m _ => ?_
  rw [diagConjCoeff_mapDomain_diagConjCoeff (M := CharLattice k I) (N := ULift.{u} ℤ)
    (torusChar I hT) (cocharLatticeULift I c hc)
    (cocharULift c) (cocharULift_eq_mapDomain I hT c hc)]
  split_ifs with hm
  · have hm0 : m ≠ 0 := by
      rintro rfl
      rw [map_zero] at hm
      exact hn (congrArg ULift.down hm.symm)
    exact Ideal.subset_span ⟨a, m, hm0, rfl⟩
  · exact Ideal.zero_mem _

/-- Every maximal torus `T = Spec (A ⧸ I)` of a connected reductive group `G = Spec A` contains
the scheme-theoretic centre `Z(G)` (`I ≤ centerIdeal k A`). -/
theorem maxTorus_le_centerIdeal
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I) :
    I ≤ centerIdeal k A := by
  obtain ⟨y, hy_reg⟩ := exists_isRegularCochar I hT.isTorus
  obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  have hlevi : dynamicLeviIdeal k A c = I :=
    dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc (hcy ▸ hy_reg)
  have h1 : I ≤ centralizerIdeal k A I :=
    hlevi ▸ dynamicLeviIdeal_le_centralizerIdeal I hT.isTorus c hc
  have h2 : centralizerIdeal k A I ≤ centerIdeal k A := by
    have hkill : KillsIdeal k A (centralizerIdeal k A I)
        (WithConv.toConv (Ideal.Quotient.mkₐ k (centerIdeal k A))) := by
      rw [killsIdeal_centralizerIdeal_iff]
      intro T' _ _ ψ h _
      have hzkill : KillsIdeal k A (centerIdeal k A)
          (WithConv.toConv (Ideal.Quotient.mkₐ k (centerIdeal k A))) := fun a ha => by
        change Ideal.Quotient.mk (centerIdeal k A) a = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
      exact (killsIdeal_centralizerIdeal_iff k A ⊥ _).mp hzkill T' ψ h (fun a ha => by
        rw [Ideal.mem_bot.mp ha, map_zero])
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hkill a ha)
  exact h1.trans h2

/-- Surjectivity of `kerCharHom I hT π` when `π : X(T) →+ M` is surjective. -/
lemma kerCharHom_surjective {M : Type u} [AddCommGroup M]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (π : CharLattice k I →+ M) (hπ : Function.Surjective π) :
    Function.Surjective (kerCharHom I hT π) := by
  classical
  intro z
  have hmap_surj : Function.Surjective (AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I) k k π) := by
    intro w
    rw [addMonoidAlgebra_as_sum w]
    have h1 : ∀ m : M, ∃ x : CharLattice k I, π x = m := hπ
    refine ⟨∑ m ∈ w.coeff.support, AddMonoidAlgebra.single (h1 m).choose (w.coeff m), ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single, (h1 m).choose_spec]
  obtain ⟨y, rfl⟩ := hmap_surj z
  obtain ⟨q, hq⟩ := (torusCharEquiv I hT).surjective y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨a, by rw [kerCharHom_apply, torusChar_apply]; exact congrArg _ hq⟩

/-- **Scheme-theoretic centre ideal = kernel of `A → k[X(T) ⧸ ℤΦ]`** for any connected reductive
group `G = Spec A` and maximal torus `T = Spec (A ⧸ I)`, in any characteristic. -/
theorem ker_kerCharHom_rootSpan_eq_centerIdeal
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I) :
    let π := QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus)
    RingHom.ker (kerCharHom I hT.isTorus π).toAlgHom.toRingHom = centerIdeal k A := by
  classical
  intro π
  let φZ := kerCharHom I hT.isTorus π
  let K : Ideal A := RingHom.ker φZ.toAlgHom.toRingHom
  have hK_hopf : K.IsHopfIdeal k := isHopfIdeal_ker_bialgHom φZ
  have hφZ_surj : Function.Surjective φZ :=
    kerCharHom_surjective I hT.isTorus π (QuotientAddGroup.mk'_surjective _)
  apply le_antisymm
  · -- `K ≤ centerIdeal k A`: universal point of `Z(G)` kills `single α 1 - 1` for every root `α`.
    let Z := centerIdeal k A
    let R := A ⧸ Z
    have hIZ : I ≤ Z := maxTorus_le_centerIdeal I hred hT
    -- Factor `mk Z : A →ₐ[k] R` through `torusChar I hT : A →ₐ[k] k[X(T)]`
    let zbar : AddMonoidAlgebra k (CharLattice k I) →ₐ[k] R :=
      (Ideal.Quotient.factorₐ k hIZ).comp (torusCharEquiv I hT.isTorus).symm.toAlgEquiv.toAlgHom
    have hzbar_comp : ∀ a : A, zbar (torusChar I hT.isTorus a) = Ideal.Quotient.mk Z a := fun a => by
      dsimp only [zbar, AlgHom.comp_apply, torusChar_apply]
      change Ideal.Quotient.factorₐ k hIZ
        ((torusCharEquiv I hT.isTorus).symm (torusCharEquiv I hT.isTorus (Ideal.Quotient.mk I a))) = _
      rw [BialgEquiv.symm_apply_apply]
      rfl
    -- Claim: `zbar (single α 1) = 1` for every root `α ∈ rootSet I hT.isTorus`!
    have hzbar_root : ∀ α ∈ rootSet I hT.isTorus,
        zbar (AddMonoidAlgebra.single α (1 : k)) = 1 := by
      intro α hα
      obtain ⟨D, hD, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
      have hD' := (mem_pdWeightSpace_iff I hT.isTorus α D).mp hD
      obtain ⟨a, ha⟩ : ∃ a : A, D a ≠ 0 := by
        by_contra h; push_neg at h
        exact hD0 (PointDerivation.ext fun a => by rw [h a]; rfl)
      rw [← hD', torusWeightProj_apply] at ha
      set b : A := diagConjCoeff (M := CharLattice k I) (torusChar I hT.isTorus) α a
      have hb_ne : b ≠ 0 := fun h0 => ha (by rw [h0, map_zero])
      -- Universal centrality of `mk Z : A → R` on `T' = A ⊗[k] R`:
      let ι₁ : A →ₐ[k] (A ⊗[k] R) := Algebra.TensorProduct.includeLeft
      let ι₂ : R →ₐ[k] (A ⊗[k] R) := Algebra.TensorProduct.includeRight
      have hzkill : KillsIdeal k A Z (WithConv.toConv (Ideal.Quotient.mkₐ k Z)) := fun x hx => by
        change Ideal.Quotient.mk Z x = 0; exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      have hcent := (killsIdeal_centralizerIdeal_iff k A ⊥ _).mp hzkill (A ⊗[k] R) ι₂
        (WithConv.toConv ι₁) (fun x hx => by rw [Ideal.mem_bot.mp hx, map_zero])
      -- Push `diagOrbitHom A (torusChar I hT) id` forward along `tilde_z : A[X(T)] → A ⊗[k] R`
      let mulHom : Multiplicative (CharLattice k I) →* (A ⊗[k] R) :=
        { toFun := fun m => ι₂ (zbar (AddMonoidAlgebra.single (Multiplicative.toAdd m) 1))
          map_one' := by
            change ι₂ (zbar (AddMonoidAlgebra.single 0 1)) = 1
            have h1 : (AddMonoidAlgebra.single (0 : CharLattice k I) (1 : k)) = 1 := rfl
            rw [h1, map_one, map_one]
          map_mul' := fun m₁ m₂ => by
            change ι₂ (zbar (AddMonoidAlgebra.single (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) 1)) = _
            rw [← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one] }
      let tilde_z : AddMonoidAlgebra A (CharLattice k I) →ₐ[k] (A ⊗[k] R) :=
        AddMonoidAlgebra.liftNCAlgHom ι₁ mulHom (fun _ _ => Commute.all _ _)
      have hchar_eq : convPost k A tilde_z
          (diagCharT (M := CharLattice k I) A (torusChar I hT.isTorus)) =
          WithConv.toConv (ι₂.comp (Ideal.Quotient.mkₐ k Z)) := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply]
        change tilde_z (AddMonoidAlgebra.mapAlgHom (CharLattice k I) (Algebra.ofId k A)
          (torusChar I hT.isTorus x)) = ι₂ (Ideal.Quotient.mk Z x)
        rw [← hzbar_comp x]
        have hcomp : tilde_z.comp (AddMonoidAlgebra.mapAlgHom (CharLattice k I) (Algebra.ofId k A)) =
            ι₂.comp zbar := by
          apply AddMonoidAlgebra.algHom_ext
          · intro m
            simp [tilde_z, mulHom, AddMonoidAlgebra.mapAlgHom_single]
          · exact Subsingleton.elim _ _
        exact AlgHom.congr_fun hcomp (torusChar I hT.isTorus x)
      have hconst_eq : convPost k A tilde_z
          (convPost k A (AddMonoidAlgebra.singleZeroAlgHom (M := CharLattice k I))
            (WithConv.toConv (AlgHom.id k A))) =
          WithConv.toConv ι₁ := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
        rw [convPost_ofConv_apply, convPost_ofConv_apply]
        change tilde_z (AddMonoidAlgebra.single (0 : CharLattice k I) x) = ι₁ x
        have h1 : zbar (AddMonoidAlgebra.single (0 : CharLattice k I) (1 : k)) = 1 := map_one zbar
        simp [tilde_z, mulHom, h1]
      have horb_eq : convPost k A tilde_z
          (diagOrbitHom (M := CharLattice k I) A (torusChar I hT.isTorus) (WithConv.toConv (AlgHom.id k A))) =
          WithConv.toConv ι₁ := by
        dsimp only [diagOrbitHom, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [map_mul, map_mul, map_inv, hchar_eq, hconst_eq]
        exact hcent
      have heval := AlgHom.congr_fun (congrArg WithConv.ofConv horb_eq) b
      rw [convPost_ofConv_apply] at heval
      change tilde_z (diagUnivOrbit (M := CharLattice k I) (torusChar I hT.isTorus) b) = b ⊗ₜ[k] (1 : R) at heval
      rw [diagUnivOrbit_diagConjCoeff (M := CharLattice k I)] at heval
      have hlhs : tilde_z (AddMonoidAlgebra.single α b) = b ⊗ₜ[k] zbar (AddMonoidAlgebra.single α 1) := by
        simp [tilde_z, ι₁, ι₂, mulHom]
      rw [hlhs] at heval
      -- Cancel the nonzero vector `b ∈ A` via a `k`-linear functional `ℓ : A →ₗ[k] k` with `ℓ b ≠ 0`!
      obtain ⟨ℓ, hℓb, _⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
        (show b ∉ (⊥ : Submodule k A) from hb_ne) inferInstance
      have hℓeq := congrArg (fun t => (TensorProduct.lid k R) (ℓ.rTensor R t)) heval
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at hℓeq
      -- `ℓ b • zbar (single α 1) = ℓ b • 1`
      have hinv := congrArg (fun r : R => (ℓ b)⁻¹ • r) hℓeq
      rwa [smul_smul, smul_smul, inv_mul_cancel₀ hℓb, one_smul, one_smul] at hinv
    -- Extend `zbar (single x 1) = 1` from `rootSet` to all `x ∈ rootSpanSubgroup`!
    let S : AddSubgroup (CharLattice k I) :=
      { carrier := {x | zbar (AddMonoidAlgebra.single x (1 : k)) = 1}
        zero_mem' := by change zbar (AddMonoidAlgebra.single 0 1) = 1; exact map_one zbar
        add_mem' := fun {x y} hx hy => by
          change zbar (AddMonoidAlgebra.single x 1) = 1 at hx
          change zbar (AddMonoidAlgebra.single y 1) = 1 at hy
          change zbar (AddMonoidAlgebra.single (x + y) 1) = 1
          have hmul : AddMonoidAlgebra.single (x + y) (1 : k) =
              AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single y 1 := by
            rw [AddMonoidAlgebra.single_mul_single, mul_one]
          rw [hmul, map_mul, hx, hy, mul_one]
        neg_mem' := fun {x} hx => by
          change zbar (AddMonoidAlgebra.single x 1) = 1 at hx
          change zbar (AddMonoidAlgebra.single (-x) 1) = 1
          have h1 : zbar (AddMonoidAlgebra.single x 1) * zbar (AddMonoidAlgebra.single (-x) 1) = 1 := by
            rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
            exact map_one zbar
          rw [hx, one_mul] at h1; exact h1 }
    have hspan_le : rootSpanSubgroup I hT.isTorus ≤ S := by
      rw [rootSpanSubgroup, AddSubgroup.closure_le]; exact hzbar_root
    -- Therefore `zbar` factors through `mapDomainAlgHom k k π`!
    let mulQ : Multiplicative (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus) →* R :=
      { toFun := fun q => Quotient.liftOn' (Multiplicative.toAdd q)
          (fun x => zbar (AddMonoidAlgebra.single x 1)) (by
            intro x y hxy
            have hdiff : -x + y ∈ rootSpanSubgroup I hT.isTorus :=
              QuotientAddGroup.leftRel_apply.mp hxy
            have h1 : zbar (AddMonoidAlgebra.single (-x + y) 1) = 1 := hspan_le hdiff
            have h2 : AddMonoidAlgebra.single y (1 : k) =
                AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single (-x + y) 1 := by
              rw [AddMonoidAlgebra.single_mul_single, mul_one, add_neg_cancel_left]
            rw [h2, map_mul, h1, mul_one])
        map_one' := by change zbar (AddMonoidAlgebra.single 0 1) = 1; exact map_one zbar
        map_mul' := fun q₁ q₂ => by
          induction q₁ using QuotientAddGroup.induction_on with | _ x₁ =>
          induction q₂ using QuotientAddGroup.induction_on with | _ x₂ =>
          change zbar (AddMonoidAlgebra.single (x₁ + x₂) 1) =
            zbar (AddMonoidAlgebra.single x₁ 1) * zbar (AddMonoidAlgebra.single x₂ 1)
          rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one] }
    let zbarQ : AddMonoidAlgebra k (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus) →ₐ[k] R :=
      AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId k R) mulQ (fun _ _ => Commute.all _ _)
    have hzbar_factor : zbarQ.comp (AddMonoidAlgebra.mapDomainAlgHom k k π) = zbar := by
      apply AddMonoidAlgebra.algHom_ext
      · intro x; simp [zbarQ, mulQ, π]
      · exact Subsingleton.elim _ _
    intro a ha
    have h0 : φZ a = 0 := ha
    have hmk : Ideal.Quotient.mk Z a = 0 := by
      rw [← hzbar_comp a, ← hzbar_factor, AlgHom.comp_apply]
      change zbarQ (φZ a) = 0
      rw [h0, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  · -- `centerIdeal k A ≤ K`: by `diagConjCoeff_kerCharHom_mem`, `Spec (A ⧸ K)` is central in `G`!
    have hdiag_bot : diagCentralizerIdeal k A φZ = ⊥ := by
      haveI : (⊥ : Ideal A).IsHopfIdeal k :=
        { counit_eq_zero := fun a ha => by rw [Ideal.mem_bot.mp ha, map_zero]
          map_mkQ_comul_eq_zero := fun a ha => by rw [Ideal.mem_bot.mp ha, map_zero, map_zero]
          antipode_mem := fun a ha => by rw [Ideal.mem_bot.mp ha, map_zero]; exact zero_mem _ }
      haveI : IsDomain (A ⧸ (⊥ : Ideal A)) :=
        Function.Injective.isDomain (RingEquiv.quotientBot A).toRingHom (RingEquiv.quotientBot A).injective
      rw [eq_bot_iff, diagCentralizerIdeal, Ideal.span_le]
      rintro x ⟨a, ψ, hψ, rfl⟩
      refine diagConjCoeff_kerCharHom_mem I hT.isTorus π ⊥ bot_le ?_ hψ a
      intro D _ χ hχ
      have hχ0 : χ ≠ 0 := fun h0 => hχ (by rw [h0, map_zero])
      have hχ_notRoot : χ ∉ rootSet I hT.isTorus :=
        fun hα => hχ ((QuotientAddGroup.eq_zero_iff χ).mpr (AddSubgroup.subset_closure hα))
      have hbot : pdWeightSpace I hT.isTorus χ = ⊥ := by
        by_contra hne; exact hχ_notRoot ⟨hχ0, hne⟩
      exact (Submodule.mem_bot k).mp (hbot ▸ torusWeightProj_mem_pdWeightSpace I hT.isTorus χ D)
    let eK : (A ⧸ K) ≃ₐc[k] AddMonoidAlgebra k (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus) :=
      quotBialgEquivOfKerEq φZ hφZ_surj K rfl
    have hcent_bot : centralizerIdeal k A K = ⊥ := by
      have h := centralizerIdeal_eq_diagCentralizerIdeal K eK
      have hcomp : eK.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom (R := k) K) = φZ := by
        apply BialgHom.ext; intro a; rfl
      rw [hcomp] at h
      exact h.trans hdiag_bot
    exact centerIdeal_le_of_centralizerIdeal_eq_bot K hcent_bot

/-- **Scheme-theoretic isomorphism `Z(G) ≅ D_k(X(T) ⧸ ℤΦ)`** for any connected reductive group
`G = Spec A` with maximal torus `T = Spec (A ⧸ I)`. -/
noncomputable def centerBialgEquiv
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I) :
    (A ⧸ centerIdeal k A) ≃ₐc[k]
      AddMonoidAlgebra k (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus) :=
  quotBialgEquivOfKerEq
    (kerCharHom I hT.isTorus (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus)))
    (kerCharHom_surjective I hT.isTorus _ (QuotientAddGroup.mk'_surjective _))
    (centerIdeal k A)
    (ker_kerCharHom_rootSpan_eq_centerIdeal I hred hT)

/-- The `k`-points of `Z(G)` are isomorphic to `Multiplicative (X(T) ⧸ ℤΦ) →* kˣ`. -/
noncomputable def centerPointsEquiv
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I) :
    WithConv ((A ⧸ centerIdeal k A) →ₐ[k] k) ≃*
      (Multiplicative (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus) →* kˣ) :=
  let e := centerBialgEquiv I hred hT
  let pullE : WithConv ((A ⧸ centerIdeal k A) →ₐ[k] k) ≃*
      WithConv (AddMonoidAlgebra k (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus) →ₐ[k] k) :=
    { toFun := kPointsPullHom (k := k) e.symm.toBialgHom
      invFun := kPointsPullHom (k := k) e.toBialgHom
      left_inv := fun g => by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
        change g.ofConv (e.symm (e x)) = g.ofConv x; rw [e.symm_apply_apply]
      right_inv := fun g => by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
        change g.ofConv (e (e.symm x)) = g.ofConv x; rw [e.apply_symm_apply]
      map_mul' := map_mul _ }
  pullE.trans (kPointsDiagEquiv _)

/-- When `X(T) ⧸ ℤΦ` is finite, the scheme rank `dim_k k[Z(G)]` equals `|X(T) ⧸ ℤΦ|`. -/
theorem finrank_center_eq_card
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    [Finite (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus)] :
    Module.finrank k (A ⧸ centerIdeal k A) =
      Nat.card (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus) := by
  rw [(centerBialgEquiv I hred hT).toAlgEquiv.toLinearEquiv.finrank_eq]
  exact finrank_addMonoidAlgebra _

/-- When `X(T) ⧸ ℤΦ` is finite, `Z(G)(k)` is finite and `|Z(G)(k)| ∣ |X(T) ⧸ ℤΦ|`. -/
theorem finite_centerPoints
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    [Finite (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus)] :
    Finite (WithConv ((A ⧸ centerIdeal k A) →ₐ[k] k)) :=
  haveI : Finite (Multiplicative (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus)) :=
    Finite.of_equiv _ Multiplicative.ofAdd
  Finite.of_equiv _ (centerPointsEquiv I hred hT).toEquiv.symm

theorem card_centerPoints_dvd
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    [Finite (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus)] :
    Nat.card (WithConv ((A ⧸ centerIdeal k A) →ₐ[k] k)) ∣
      Nat.card (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus) := by
  haveI : Finite (Multiplicative (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus)) :=
    Finite.of_equiv _ Multiplicative.ofAdd
  rw [Nat.card_congr (centerPointsEquiv I hred hT).toEquiv]
  simpa [Nat.card_congr Multiplicative.toAdd] using
    card_monoidHom_units_dvd (k := k) (Multiplicative (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus))

/-! #### The radical `R(G)` and the component group `Z(G)(k) / R(G)(k)` -/

/-- A finitely generated torsion-free abelian group is free of finite rank, so its group algebra
over `k` is a torus. -/
private lemma isTorus_addMonoidAlgebra_of_fg_torsionFree {M : Type u} [AddCommGroup M]
    [Module.Finite ℤ M] [Module.IsTorsionFree ℤ M] :
    IsTorus k ((Spec ↧(AddMonoidAlgebra k M)).asOver (Spec ↧k)) := by
  have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  let r := Module.finrank ℤ M
  let b : Module.Basis (Fin r) ℤ M := Module.finBasis ℤ M
  let eM : M ≃+ DiagM.{u} r :=
    { toFun := fun m => ULift.up (fun i => b.repr m i)
      invFun := fun f => ∑ i : Fin r, f.down i • b i
      left_inv := fun m => by simpa using b.sum_repr m
      right_inv := fun f => by
        apply ULift.ext; ext i
        change (b.repr (∑ j : Fin r, f.down j • b j) i) = f.down i
        simp [Finsupp.single_apply]
      map_add' := fun m₁ m₂ => by apply ULift.ext; ext i; simp }
  let f1 : AddMonoidAlgebra k M →ₐc[k] DiagHopf k (DiagM.{u} r) :=
    AddMonoidAlgebra.mapDomainBialgHom k eM.toAddMonoidHom
  let f2 : DiagHopf k (DiagM.{u} r) →ₐc[k] AddMonoidAlgebra k M :=
    AddMonoidAlgebra.mapDomainBialgHom k eM.symm.toAddMonoidHom
  have h12 : ∀ z, f2 (f1 z) = z := fun z => by
    dsimp only [f1, f2]
    rw [AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
    have : eM.symm.toAddMonoidHom.comp eM.toAddMonoidHom = AddMonoidHom.id M :=
      AddMonoidHom.ext fun x => eM.symm_apply_apply x
    rw [this, AddMonoidAlgebra.mapDomainBialgHom_id]; rfl
  have h21 : ∀ z, f1 (f2 z) = z := fun z => by
    dsimp only [f1, f2]
    rw [AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
    have : eM.toAddMonoidHom.comp eM.symm.toAddMonoidHom = AddMonoidHom.id (DiagM.{u} r) :=
      AddMonoidHom.ext fun x => eM.apply_symm_apply x
    rw [this, AddMonoidAlgebra.mapDomainBialgHom_id]; rfl
  let e : AddMonoidAlgebra k M ≃ₐc[k] DiagHopf k (DiagM.{u} r) :=
    BialgEquiv.ofBijective f1 (Function.bijective_iff_has_inverse.mpr ⟨f2, h12, h21⟩)
  exact (isTorus_iff_isSplitTorus_of_isAlgClosed _).mpr (isSplitTorus_of_bialgEquiv_diagM e)

/-- The radical `R(G)` is `D_k((X(T) ⧸ ℤΦ) ⧸ Tors)`: the kernel of
`A → k[(X(T) ⧸ ℤΦ) ⧸ Tors]` is `radicalIdeal k A`. -/
theorem ker_kerCharHom_modTors_eq_radicalIdeal
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I) :
    let Q := CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus
    let πQ : CharLattice k I →+ Q ⧸ AddCommGroup.torsion Q :=
      (QuotientAddGroup.mk' (AddCommGroup.torsion Q)).comp
        (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus))
    RingHom.ker (kerCharHom I hT.isTorus πQ).toAlgHom.toRingHom = radicalIdeal k A := by
  classical
  intro Q πQ
  let φR := kerCharHom I hT.isTorus πQ
  let K : Ideal A := RingHom.ker φR.toAlgHom.toRingHom
  have hK_hopf : K.IsHopfIdeal k := isHopfIdeal_ker_bialgHom φR
  have hπQ_surj : Function.Surjective πQ :=
    (QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _)
  have hφR_surj : Function.Surjective φR := kerCharHom_surjective I hT.isTorus πQ hπQ_surj
  let eK : (A ⧸ K) ≃ₐc[k] AddMonoidAlgebra k (Q ⧸ AddCommGroup.torsion Q) :=
    quotBialgEquivOfKerEq φR hφR_surj K rfl
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  have : Module.Finite ℤ Q :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus)).toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
  have : Module.Finite ℤ (Q ⧸ AddCommGroup.torsion Q) :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' (AddCommGroup.torsion Q)).toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
  haveI : Module.IsTorsionFree ℤ (Q ⧸ AddCommGroup.torsion Q) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c x hcx
    by_contra h
    push Not at h
    rcases h with ⟨hc0, hx0⟩
    induction x using QuotientAddGroup.induction_on with | _ q =>
    have hq_tor : c • q ∈ AddCommGroup.torsion Q :=
      (QuotientAddGroup.eq_zero_iff (c • q)).mp hcx
    obtain ⟨n, hn_pos, hn_eq⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hq_tor
    have hq_fin : q ∈ AddCommGroup.torsion Q := by
      rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
      refine ⟨n * c.natAbs, Nat.mul_pos hn_pos (Int.natAbs_pos.mpr hc0), ?_⟩
      rw [mul_comm, mul_nsmul]
      rcases Int.natAbs_eq c with h | h
      · have h1 : c.natAbs • q = c • q := by
          rw [← natCast_zsmul, ← h]
        rw [h1, hn_eq]
      · have h1 : c.natAbs • q = -(c • q) := by
          rw [← natCast_zsmul]; conv_rhs => rw [h, neg_zsmul, neg_neg]
        rw [h1, smul_neg, hn_eq, neg_zero]
    exact hx0 ((QuotientAddGroup.eq_zero_iff q).mpr hq_fin)
  have hT_mod : IsTorus k ((Spec ↧(AddMonoidAlgebra k (Q ⧸ AddCommGroup.torsion Q))).asOver (Spec ↧k)) :=
    isTorus_addMonoidAlgebra_of_fg_torsionFree
  have hK_tor : IsTorus k ((Spec ↧(A ⧸ K)).asOver (Spec ↧k)) :=
    isTorus_of_bialgEquiv eK hT_mod
  obtain ⟨rK, ⟨eDK⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hK_tor
  haveI : IsDomain (A ⧸ K) :=
    Function.Injective.isDomain eDK.toAlgEquiv.toRingEquiv.toRingHom eDK.injective
  apply le_antisymm
  · -- `K ≤ radicalIdeal k A`: `A ⧸ radicalIdeal k A` is a torus quotient of `A ⧸ centerIdeal k A ≃ k[Q]`,
    -- so its group-like elements are torsion-free, hence every torsion element of `Q` maps to `1`!
    have hZR : centerIdeal k A ≤ radicalIdeal k A := centerIdeal_le_radicalIdeal hred
    let eZ := centerBialgEquiv I hred hT
    have hRTor : IsTorus k ((Spec ↧(A ⧸ radicalIdeal k A)).asOver (Spec ↧k)) :=
      isTorus_radical_of_isReductive hred
    let factorZR : (A ⧸ centerIdeal k A) →ₐc[k] (A ⧸ radicalIdeal k A) :=
      quotLiftBialgHom (centerIdeal k A) (Bialgebra.Quotient.mkBialgHom (R := k) (radicalIdeal k A))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hZR ha))
    let ψR : AddMonoidAlgebra k Q →ₐc[k] (A ⧸ radicalIdeal k A) := factorZR.comp eZ.symm.toBialgHom
    have hψR_comp : ∀ a : A,
        ψR (kerCharHom I hT.isTorus (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus)) a) =
          Ideal.Quotient.mk (radicalIdeal k A) a := fun a => by
      change factorZR (eZ.symm (eZ (Ideal.Quotient.mk (centerIdeal k A) a))) = _
      rw [eZ.symm_apply_apply]; rfl
    -- Every torsion element `q ∈ AddCommGroup.torsion Q` maps to `1` under `ψR`!
    have hψR_tor : ∀ q ∈ AddCommGroup.torsion Q, ψR (AddMonoidAlgebra.single q 1) = 1 := by
      intro q hq
      obtain ⟨n, hn_pos, hn_eq⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hq
      obtain ⟨rR, ⟨eDR⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hRTor
      let gl_q : GroupLike k (AddMonoidAlgebra k Q) :=
        ⟨AddMonoidAlgebra.single q 1, ⟨by simp, by rw [AddMonoidAlgebra.comul_single]; simp⟩⟩
      let u : Multiplicative (DiagM.{u} rR) :=
        groupLikeAddMonoidAlgebraEquiv k (DiagM.{u} rR) (groupLikeMap (eDR.toBialgHom.comp ψR) gl_q)
      have hu_pow : u ^ n = 1 := by
        rw [← map_pow, ← map_pow]
        have hgl_pow : gl_q ^ n = 1 := by
          apply GroupLike.val_injective
          change (AddMonoidAlgebra.single q (1 : k)) ^ n = AddMonoidAlgebra.single (0 : Q) 1
          rw [AddMonoidAlgebra.single_pow, one_pow, hn_eq]
        rw [hgl_pow, map_one, map_one]
      have hu_one : u = 1 := by
        have hadd : n • Multiplicative.toAdd u = 0 := by
          change Multiplicative.toAdd (u ^ n) = 0; rw [hu_pow]; rfl
        have h0 : Multiplicative.toAdd u = 0 := by
          apply ULift.ext; ext i
          have hi : (n : ℤ) * (Multiplicative.toAdd u).down i = 0 := by
            have := congrArg (fun f : DiagM.{u} rR => f.down i) hadd
            simpa [nsmul_eq_mul] using this
          exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hn_pos.ne')
        exact Multiplicative.toAdd.injective h0
      have hval : eDR (ψR (AddMonoidAlgebra.single q 1)) = 1 := by
        have h1 := congrArg (fun x => ((groupLikeAddMonoidAlgebraEquiv k (DiagM.{u} rR)).symm x).val) hu_one
        rw [MulEquiv.symm_apply_apply] at h1
        exact h1
      exact eDR.injective (hval.trans (map_one eDR).symm)
    -- Therefore `ψR` factors through `AddMonoidAlgebra.mapDomainAlgHom k k (mk' torsion)`!
    let mulT : Multiplicative (Q ⧸ AddCommGroup.torsion Q) →* (A ⧸ radicalIdeal k A) :=
      { toFun := fun t => Quotient.liftOn' (Multiplicative.toAdd t)
          (fun q => ψR (AddMonoidAlgebra.single q 1)) (by
            intro q₁ q₂ h12
            have hdiff : -q₁ + q₂ ∈ AddCommGroup.torsion Q := QuotientAddGroup.leftRel_apply.mp h12
            have h1 := hψR_tor (-q₁ + q₂) hdiff
            have h2 : AddMonoidAlgebra.single q₂ (1 : k) =
                AddMonoidAlgebra.single q₁ 1 * AddMonoidAlgebra.single (-q₁ + q₂) 1 := by
              rw [AddMonoidAlgebra.single_mul_single, mul_one, add_neg_cancel_left]
            rw [h2, map_mul, h1, mul_one])
        map_one' := by change ψR (AddMonoidAlgebra.single 0 1) = 1; exact map_one ψR
        map_mul' := fun t₁ t₂ => by
          induction t₁ using QuotientAddGroup.induction_on with | _ q₁ =>
          induction t₂ using QuotientAddGroup.induction_on with | _ q₂ =>
          change ψR (AddMonoidAlgebra.single (q₁ + q₂) 1) =
            ψR (AddMonoidAlgebra.single q₁ 1) * ψR (AddMonoidAlgebra.single q₂ 1)
          rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one] }
    let ψQ : AddMonoidAlgebra k (Q ⧸ AddCommGroup.torsion Q) →ₐ[k] (A ⧸ radicalIdeal k A) :=
      AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId k _) mulT (fun _ _ => Commute.all _ _)
    have hfactor : ψQ.comp (AddMonoidAlgebra.mapDomainAlgHom k k
        (QuotientAddGroup.mk' (AddCommGroup.torsion Q))) = ψR.toAlgHom := by
      apply AddMonoidAlgebra.algHom_ext
      · intro q; simp [ψQ, mulT]
      · exact Subsingleton.elim _ _
    intro a ha
    have h0 : φR a = 0 := ha
    have hmk : Ideal.Quotient.mk (radicalIdeal k A) a = 0 := by
      rw [← hψR_comp a]
      change ψR.toAlgHom _ = 0
      rw [← hfactor, AlgHom.comp_apply]
      have hφR_eq : AddMonoidAlgebra.mapDomainAlgHom k k (QuotientAddGroup.mk' (AddCommGroup.torsion Q))
          (kerCharHom I hT.isTorus (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus)) a) = φR a := by
        simp only [φR, kerCharHom_apply, πQ]
        exact mapDomainAlgHom_comp_apply _ _ _
      rw [hφR_eq, h0, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  · -- `radicalIdeal k A ≤ K`: `Spec (A ⧸ K)` is a torus contained in `Z(G)`!
    have hZK : centerIdeal k A ≤ K := by
      rw [← ker_kerCharHom_rootSpan_eq_centerIdeal I hred hT]
      intro a ha
      have h0 : kerCharHom I hT.isTorus (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus)) a = 0 := ha
      change φR a = 0
      have hφR_eq : φR a = AddMonoidAlgebra.mapDomainAlgHom k k
          (QuotientAddGroup.mk' (AddCommGroup.torsion Q))
          (kerCharHom I hT.isTorus (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus)) a) := by
        simp only [φR, kerCharHom_apply, πQ]
        exact (mapDomainAlgHom_comp_apply _ _ _).symm
      rw [hφR_eq, h0, map_zero]
    exact radicalIdeal_le_of_centerIdeal_le_of_isTorus K hK_tor hZK

/-- **Characterization of semisimplicity (`R(G) = 1`)**: for a connected reductive group `G` with
maximal torus `T`, `R(G) = 1` if and only if `X(T) ⧸ ℤΦ` is finite. -/
theorem radicalIdeal_eq_ker_counit_iff_finite
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I) :
    radicalIdeal k A = RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom ↔
      Finite (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus) := by
  let Q := CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus
  let πQ : CharLattice k I →+ Q ⧸ AddCommGroup.torsion Q :=
    (QuotientAddGroup.mk' (AddCommGroup.torsion Q)).comp
      (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus))
  have hker := ker_kerCharHom_modTors_eq_radicalIdeal I hred hT
  have hsurj := kerCharHom_surjective I hT.isTorus πQ
    ((QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _))
  let eR : (A ⧸ radicalIdeal k A) ≃ₐc[k] AddMonoidAlgebra k (Q ⧸ AddCommGroup.torsion Q) :=
    quotBialgEquivOfKerEq (kerCharHom I hT.isTorus πQ) hsurj (radicalIdeal k A) hker
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  have : Module.Finite ℤ Q :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus)).toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
  constructor
  · intro htriv
    -- `A ⧸ radicalIdeal k A ≃ k`, so `Q ⧸ torsion Q` is trivial, hence `Q = torsion Q` is finite!
    have hsub : Subsingleton (Q ⧸ AddCommGroup.torsion Q) := by
      refine ⟨fun x y => ?_⟩
      suffices h0 : ∀ z : Q ⧸ AddCommGroup.torsion Q, z = 0 by rw [h0 x, h0 y]
      intro z
      obtain ⟨a, ha⟩ := hsurj (AddMonoidAlgebra.single z (1 : k))
      have hdiff : a - algebraMap k A (Bialgebra.counitAlgHom k A a) ∈ radicalIdeal k A := by
        rw [htriv, RingHom.mem_ker, map_sub]
        change Bialgebra.counitAlgHom k A a -
          Bialgebra.counitAlgHom k A (algebraMap k A (Bialgebra.counitAlgHom k A a)) = 0
        rw [AlgHom.commutes]; simp
      have hkill : kerCharHom I hT.isTorus πQ (a - algebraMap k A (Bialgebra.counitAlgHom k A a)) = 0 := by
        rw [← hker] at hdiff; exact hdiff
      rw [map_sub, ha] at hkill
      change AddMonoidAlgebra.single z (1 : k) -
        (kerCharHom I hT.isTorus πQ).toAlgHom (algebraMap k A (Bialgebra.counitAlgHom k A a)) = 0 at hkill
      rw [AlgHom.commutes] at hkill
      have hsingle : AddMonoidAlgebra.single z (1 : k) =
          AddMonoidAlgebra.single (0 : Q ⧸ AddCommGroup.torsion Q) (Bialgebra.counitAlgHom k A a) := by
        exact sub_eq_zero.mp hkill
      by_contra hz
      have hc := congrArg (fun f : AddMonoidAlgebra k _ => f.coeff z) hsingle
      classical
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, Finsupp.single_apply, if_neg (Ne.symm hz)] at hc
      exact one_ne_zero hc
    have htor_top : AddCommGroup.torsion Q = ⊤ := by
      rw [eq_top_iff]; intro q _
      exact (QuotientAddGroup.eq_zero_iff q).mp (Subsingleton.elim _ _)
    -- A finitely generated abelian group in which every element has finite order is finite!
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := Q)
    have hord : ∀ s ∈ S, ∃ n : ℕ, 0 < n ∧ n • s = 0 := fun s _ => by
      have hs : s ∈ AddCommGroup.torsion Q := by rw [htor_top]; trivial
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mp hs
    choose ord hord_pos hord_eq using hord
    let f : (∀ s : S, ZMod (ord s.1 s.2)) → Q := fun c => ∑ s : S, (c s).val • s.1
    have hf_surj : Function.Surjective f := by
      intro q
      have hq : q ∈ Submodule.span ℤ (S : Set Q) := hS.symm ▸ trivial
      rw [Submodule.mem_span_finset] at hq
      obtain ⟨g, _, rfl⟩ := hq
      refine ⟨fun s => (g s.1 : ZMod (ord s.1 s.2)), ?_⟩
      dsimp only [f]
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun s _ => ?_
      haveI : NeZero (ord s.1 s.2) := ⟨(hord_pos s.1 s.2).ne'⟩
      have hmod : ((g s.1 : ZMod (ord s.1 s.2)).val : ℤ) ≡ g s.1 [ZMOD (ord s.1 s.2 : ℤ)] := by
        rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
      have hsub : g s.1 - ((g s.1 : ZMod (ord s.1 s.2)).val : ℤ) = (ord s.1 s.2 : ℤ) * t := ht
      have h1 : (g s.1 - ((g s.1 : ZMod (ord s.1 s.2)).val : ℤ)) • s.1 = 0 := by
        rw [hsub, mul_comm, mul_zsmul, natCast_zsmul, hord_eq s.1 s.2, zsmul_zero]
      rw [sub_zsmul, ← sub_eq_add_neg] at h1
      have h2 := eq_of_sub_eq_zero h1
      rw [natCast_zsmul] at h2
      exact h2.symm
    haveI : ∀ s : S, Finite (ZMod (ord s.1 s.2)) := fun s =>
      haveI : NeZero (ord s.1 s.2) := ⟨(hord_pos s.1 s.2).ne'⟩
      inferInstance
    exact Finite.of_surjective f hf_surj
  · intro hfin
    have htor_top : AddCommGroup.torsion Q = ⊤ := by
      rw [eq_top_iff]; intro q _
      exact isOfFinAddOrder_of_finite q
    have hsub : Subsingleton (Q ⧸ AddCommGroup.torsion Q) :=
      ⟨fun x y => by
        induction x using QuotientAddGroup.induction_on with | _ a =>
        induction y using QuotientAddGroup.induction_on with | _ b =>
        rw [(QuotientAddGroup.eq_zero_iff a).mpr (htor_top ▸ trivial),
          (QuotientAddGroup.eq_zero_iff b).mpr (htor_top ▸ trivial)]⟩
    apply le_antisymm
    · intro a ha
      exact killsIdeal_one (k := k) (radicalIdeal k A) a ha
    · intro a ha
      rw [← hker, RingHom.mem_ker]
      have hsingle : ∀ z : AddMonoidAlgebra k (Q ⧸ AddCommGroup.torsion Q),
          z = AddMonoidAlgebra.single (0 : Q ⧸ AddCommGroup.torsion Q) (Coalgebra.counit (R := k) z) := by
        intro z
        ext m
        have hm : m = 0 := Subsingleton.elim m 0
        subst hm
        classical
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        change z.coeff 0 = (Bialgebra.counitAlgHom k _ z)
        conv_rhs => rw [addMonoidAlgebra_as_sum z]
        rw [map_sum]
        by_cases h0 : (0 : Q ⧸ AddCommGroup.torsion Q) ∈ z.coeff.support
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro x _ hx; exact absurd (Subsingleton.elim x 0) hx
          · intro hn; exact absurd h0 hn
        · rw [Finsupp.notMem_support_iff.mp h0]
          exact (Finset.sum_eq_zero fun x hx => absurd (Subsingleton.elim x 0) (fun h => h0 (h ▸ hx))).symm
      change kerCharHom I hT.isTorus πQ a = 0
      rw [hsingle (kerCharHom I hT.isTorus πQ a)]
      have hc : Coalgebra.counit (R := k) (kerCharHom I hT.isTorus πQ a) =
          Coalgebra.counit (R := k) a := LinearMap.congr_fun (kerCharHom I hT.isTorus πQ).counit_comp a
      rw [hc, show Coalgebra.counit (R := k) a = 0 from ha, AddMonoidAlgebra.single_zero]

/-- **Component group of the centre**: for any connected reductive group `G` with maximal torus `T`,
the quotient of `Z(G)(k)` by `R(G)(k)` is isomorphic to `Multiplicative (Tors(X(T) ⧸ ℤΦ)) →* kˣ`,
and its order divides `|Tors(X(T) ⧸ ℤΦ)|`. -/
theorem card_centerModRadical_dvd_torsion
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I) :
    let Q := CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus
    let Zpts := killSubgroup (k := k) (centerIdeal k A)
    let Rpts : Subgroup Zpts :=
      (killSubgroup (k := k) (radicalIdeal k A)).subgroupOf Zpts
    haveI : Rpts.Normal := ⟨fun x hx y => by
      have hc : y * x = x * y := Subtype.ext
        (comm_of_killsIdeal_centerIdeal ((mem_killSubgroup_iff _ _).mp x.2) y.1)
      rw [hc, mul_inv_cancel_right]; exact hx⟩
    Finite (Zpts ⧸ Rpts) ∧ Nat.card (Zpts ⧸ Rpts) ∣ Nat.card (AddCommGroup.torsion Q) := by
  intro Q Zpts Rpts
  have hZ_comm : ∀ x y : Zpts, x * y = y * x := fun x y => by
    apply Subtype.ext
    exact (comm_of_killsIdeal_centerIdeal ((mem_killSubgroup_iff _ _).mp x.2) y.1).symm
  have : Rpts.Normal := ⟨fun x hx y => by rw [hZ_comm y x, mul_inv_cancel_right]; exact hx⟩
  -- `AddCommGroup.torsion Q` is finite because `Q` is finitely generated!
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  have : Module.Finite ℤ Q :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus)).toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
  have : _root_.IsNoetherian ℤ Q := inferInstance
  have : Module.Finite ℤ (AddCommGroup.torsion Q).toIntSubmodule :=
    Module.Finite.of_injective (AddCommGroup.torsion Q).toIntSubmodule.subtype Subtype.val_injective
  have hfin_tor : Finite (AddCommGroup.torsion Q) := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := (AddCommGroup.torsion Q).toIntSubmodule)
    have hord : ∀ s ∈ S, ∃ n : ℕ, 0 < n ∧ n • s = 0 := fun s _ => by
      obtain ⟨n, hn, heq⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp s.2
      exact ⟨n, hn, Subtype.ext heq⟩
    choose ord hord_pos hord_eq using hord
    let f : (∀ s : S, ZMod (ord s.1 s.2)) → AddCommGroup.torsion Q :=
      fun c => ∑ s : S, (c s).val • s.1
    have hf_surj : Function.Surjective f := by
      intro q
      let q' : (AddCommGroup.torsion Q).toIntSubmodule := q
      have hq : q' ∈ Submodule.span ℤ (S : Set (AddCommGroup.torsion Q).toIntSubmodule) := by
        rw [hS]; trivial
      obtain ⟨g, _, hg⟩ := Submodule.mem_span_finset.mp hq
      refine ⟨fun s => (g s.1 : ZMod (ord s.1 s.2)), ?_⟩
      change (∑ s : S, (g s.1 : ZMod (ord s.1 s.2)).val • s.1 : (AddCommGroup.torsion Q).toIntSubmodule) = q'
      rw [← hg, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun s _ => ?_
      haveI : NeZero (ord s.1 s.2) := ⟨(hord_pos s.1 s.2).ne'⟩
      have hmod : ((g s.1 : ZMod (ord s.1 s.2)).val : ℤ) ≡ g s.1 [ZMOD (ord s.1 s.2 : ℤ)] := by
        rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
      have h1 : (g s.1 - ((g s.1 : ZMod (ord s.1 s.2)).val : ℤ)) • s.1 = 0 := by
        rw [ht, mul_comm, mul_zsmul, natCast_zsmul, hord_eq s.1 s.2, zsmul_zero]
      rw [sub_zsmul, ← sub_eq_add_neg] at h1
      have h2 := eq_of_sub_eq_zero h1
      rw [natCast_zsmul] at h2
      exact h2.symm
    haveI : ∀ s : S, Finite (ZMod (ord s.1 s.2)) := fun s =>
      haveI : NeZero (ord s.1 s.2) := ⟨(hord_pos s.1 s.2).ne'⟩
      inferInstance
    exact Finite.of_surjective f hf_surj
  -- Map `Zpts ≃* (Multiplicative Q →* kˣ) →* (Multiplicative (torsion Q) →* kˣ)` with kernel `Rpts`!
  let eZ_pts : Zpts ≃* WithConv ((A ⧸ centerIdeal k A) →ₐ[k] k) :=
    { toFun := fun g => kPointLift (centerIdeal k A) g.1 ((mem_killSubgroup_iff (centerIdeal k A) g.1).mp g.2)
      invFun := fun x => ⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (centerIdeal k A)) x,
        (mem_killSubgroup_iff (centerIdeal k A) _).mpr (killsIdeal_kPointsPullHom_mk (centerIdeal k A) x)⟩
      left_inv := fun g => Subtype.ext (kPointsPullHom_kPointLift (centerIdeal k A) g.1 _)
      right_inv := fun x => kPointsPullHom_mk_injective (centerIdeal k A)
        (kPointsPullHom_kPointLift (centerIdeal k A) _ _)
      map_mul' := fun g₁ g₂ => by
        apply kPointsPullHom_mk_injective (centerIdeal k A)
        rw [map_mul, kPointsPullHom_kPointLift, kPointsPullHom_kPointLift, kPointsPullHom_kPointLift]
        rfl }
  let eQM : Zpts ≃* (Multiplicative Q →* kˣ) := eZ_pts.trans (centerPointsEquiv I hred hT)
  let resTor : Zpts →* (Multiplicative (AddCommGroup.torsion Q) →* kˣ) :=
    { toFun := fun g => (eQM g).comp
        { toFun := fun t => Multiplicative.ofAdd (Multiplicative.toAdd t).1
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      map_one' := by ext t; simp
      map_mul' := fun g₁ g₂ => by ext t; simp }
  -- Check `resTor.ker = Rpts`!
  have hker_eq : resTor.ker = Rpts := by
    ext ⟨g, hg⟩
    rw [MonoidHom.mem_ker, MonoidHom.ext_iff, Subgroup.mem_subgroupOf, mem_killSubgroup_iff]
    change (∀ t : Multiplicative (AddCommGroup.torsion Q),
      eQM ⟨g, hg⟩ (Multiplicative.ofAdd (Multiplicative.toAdd t).1) = 1) ↔
      KillsIdeal k A (radicalIdeal k A) g
    have hZ_eval : ∀ q : Q, (eQM ⟨g, hg⟩ (Multiplicative.ofAdd q) : k) =
        (kPointLift (centerIdeal k A) g ((mem_killSubgroup_iff _ _).mp hg)).ofConv
          ((centerBialgEquiv I hred hT).symm (AddMonoidAlgebra.single q 1)) := fun q => rfl
    have hkerR := ker_kerCharHom_modTors_eq_radicalIdeal I hred hT
    let πQ : CharLattice k I →+ Q ⧸ AddCommGroup.torsion Q :=
      (QuotientAddGroup.mk' (AddCommGroup.torsion Q)).comp
        (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus))
    rw [← hkerR]
    constructor
    · intro htriv a ha
      -- `g` kills `centerIdeal k A`, so `g` factors through `k[Q]` as `eQM ⟨g, hg⟩`!
      have hg_eq : g.ofConv a = (kPointLift (centerIdeal k A) g ((mem_killSubgroup_iff _ _).mp hg)).ofConv
          (Ideal.Quotient.mk (centerIdeal k A) a) := rfl
      rw [hg_eq]
      let gQ : AddMonoidAlgebra k Q →ₐ[k] k :=
        (kPointLift (centerIdeal k A) g ((mem_killSubgroup_iff _ _).mp hg)).ofConv.comp
          (centerBialgEquiv I hred hT).symm.toAlgEquiv.toAlgHom
      have ha_eq : (kPointLift (centerIdeal k A) g ((mem_killSubgroup_iff _ _).mp hg)).ofConv
          (Ideal.Quotient.mk (centerIdeal k A) a) =
          gQ (kerCharHom I hT.isTorus (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus)) a) := by
        change _ = (kPointLift (centerIdeal k A) g ((mem_killSubgroup_iff _ _).mp hg)).ofConv
          ((centerBialgEquiv I hred hT).symm
            (centerBialgEquiv I hred hT (Ideal.Quotient.mk (centerIdeal k A) a)))
        rw [BialgEquiv.symm_apply_apply]
      rw [ha_eq]
      -- `gQ` factors through `mapDomainAlgHom k k (mk' torsion)` because `htriv` says `gQ (single t 1) = 1`!
      let mulQ : Multiplicative (Q ⧸ AddCommGroup.torsion Q) →* k :=
        { toFun := fun u => Quotient.liftOn' (Multiplicative.toAdd u)
            (fun q => gQ (AddMonoidAlgebra.single q 1)) (by
              intro q₁ q₂ h12
              have hdiff : -q₁ + q₂ ∈ AddCommGroup.torsion Q := QuotientAddGroup.leftRel_apply.mp h12
              have h1 : gQ (AddMonoidAlgebra.single (-q₁ + q₂) 1) = 1 := by
                have := congrArg Units.val (htriv (Multiplicative.ofAdd ⟨-q₁ + q₂, hdiff⟩))
                exact this
              have h2 : AddMonoidAlgebra.single q₂ (1 : k) =
                  AddMonoidAlgebra.single q₁ 1 * AddMonoidAlgebra.single (-q₁ + q₂) 1 := by
                rw [AddMonoidAlgebra.single_mul_single, mul_one, add_neg_cancel_left]
              rw [h2, map_mul, h1, mul_one])
          map_one' := by change gQ (AddMonoidAlgebra.single 0 1) = 1; exact map_one gQ
          map_mul' := fun u₁ u₂ => by
            induction u₁ using QuotientAddGroup.induction_on with | _ q₁ =>
            induction u₂ using QuotientAddGroup.induction_on with | _ q₂ =>
            change gQ (AddMonoidAlgebra.single (q₁ + q₂) 1) =
              gQ (AddMonoidAlgebra.single q₁ 1) * gQ (AddMonoidAlgebra.single q₂ 1)
            rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one] }
      let gQT : AddMonoidAlgebra k (Q ⧸ AddCommGroup.torsion Q) →ₐ[k] k :=
        AddMonoidAlgebra.liftNCAlgHom (AlgHom.id k k) mulQ (fun _ _ => Commute.all _ _)
      have hfac : gQT.comp (AddMonoidAlgebra.mapDomainAlgHom k k
          (QuotientAddGroup.mk' (AddCommGroup.torsion Q))) = gQ := by
        apply AddMonoidAlgebra.algHom_ext
        · intro q; simp [gQT, mulQ]
        · exact Subsingleton.elim _ _
      rw [← hfac, AlgHom.comp_apply]
      have h0 : AddMonoidAlgebra.mapDomainAlgHom k k (QuotientAddGroup.mk' (AddCommGroup.torsion Q))
          (kerCharHom I hT.isTorus (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus)) a) = 0 := by
        have hcomp : AddMonoidAlgebra.mapDomainAlgHom k k (QuotientAddGroup.mk' (AddCommGroup.torsion Q))
            (kerCharHom I hT.isTorus (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus)) a) =
            kerCharHom I hT.isTorus πQ a := by
          simp only [kerCharHom_apply, πQ]
          exact mapDomainAlgHom_comp_apply _ _ _
        rw [hcomp]; exact ha
      rw [h0, map_zero]
    · intro hkill t
      apply Units.ext
      rw [hZ_eval (Multiplicative.toAdd t).1, Units.val_one]
      obtain ⟨a, ha⟩ := (kerCharHom_surjective I hT.isTorus
        (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus)) (QuotientAddGroup.mk'_surjective _))
        (AddMonoidAlgebra.single (Multiplicative.toAdd t).1 (1 : k))
      have ha_mk : Ideal.Quotient.mk (centerIdeal k A) a =
          (centerBialgEquiv I hred hT).symm (AddMonoidAlgebra.single (Multiplicative.toAdd t).1 1) := by
        rw [← ha]; exact ((centerBialgEquiv I hred hT).symm_apply_apply _).symm
      rw [← ha_mk]
      change g.ofConv a = 1
      have hmem : a - 1 ∈ RingHom.ker (kerCharHom I hT.isTorus πQ).toAlgHom.toRingHom := by
        rw [RingHom.mem_ker, map_sub, map_one]
        change kerCharHom I hT.isTorus πQ a - 1 = 0
        have hcomp : kerCharHom I hT.isTorus πQ a =
            AddMonoidAlgebra.mapDomainAlgHom k k (QuotientAddGroup.mk' (AddCommGroup.torsion Q))
              (kerCharHom I hT.isTorus (QuotientAddGroup.mk' (rootSpanSubgroup I hT.isTorus)) a) := by
          simp only [kerCharHom_apply, πQ]
          exact (mapDomainAlgHom_comp_apply _ _ _).symm
        rw [hcomp, ha, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
        have ht0 : QuotientAddGroup.mk' (AddCommGroup.torsion Q) (Multiplicative.toAdd t).1 = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr (Multiplicative.toAdd t).2
        rw [ht0]
        change AddMonoidAlgebra.single 0 (1 : k) - AddMonoidAlgebra.single 0 (1 : k) = 0
        exact sub_self _
      have h0 := hkill (a - 1) hmem
      rw [map_sub, map_one, sub_eq_zero] at h0
      exact h0
  haveI : Finite (Multiplicative (AddCommGroup.torsion Q)) :=
    Finite.of_equiv _ Multiplicative.ofAdd
  haveI : Finite (Multiplicative (AddCommGroup.torsion Q) →* kˣ) :=
    finite_monoidHom_units (k := k) _
  let eQuot : (Zpts ⧸ Rpts) ≃ resTor.range :=
    (QuotientGroup.quotientMulEquivOfEq hker_eq.symm).toEquiv.trans
      (QuotientGroup.quotientKerEquivRange resTor).toEquiv
  refine ⟨Finite.of_equiv _ eQuot.symm, ?_⟩
  rw [Nat.card_congr eQuot]
  have hdvd1 : Nat.card resTor.range ∣ Nat.card (Multiplicative (AddCommGroup.torsion Q) →* kˣ) :=
    Subgroup.card_subgroup_dvd_card resTor.range
  have hdvd2 := card_monoidHom_units_dvd (k := k) (Multiplicative (AddCommGroup.torsion Q))
  rw [Nat.card_congr Multiplicative.toAdd] at hdvd2
  exact hdvd1.trans hdvd2

end CenterScheme

/-! ### Section 3: The derived subgroup `[H, H]` and divisibility of `|Z([H, H])|` -/

section DerivedSubgroup

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- The commutator subgroup `[G(k), G(k)]` of the `k`-points of `G = Spec A`. -/
noncomputable def derivedPoints (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] :
    Subgroup (WithConv (A →ₐ[k] k)) :=
  ⁅(⊤ : Subgroup (WithConv (A →ₐ[k] k))), ⊤⁆

instance normal_derivedPoints : (derivedPoints k A).Normal :=
  Subgroup.commutator_normal ⊤ ⊤

/-- The Hopf ideal of the derived subgroup `[G, G]` of `G = Spec A`. -/
noncomputable def derivedIdeal (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A]
    [HopfAlgebra k A] : Ideal A :=
  vanishingIdeal k A (derivedPoints k A)

instance isHopfIdeal_derivedIdeal : (derivedIdeal k A).IsHopfIdeal k :=
  isHopfIdeal_vanishingIdeal k A (derivedPoints k A)

instance isReduced_quotient_derivedIdeal : _root_.IsReduced (A ⧸ derivedIdeal k A) :=
  isReduced_quotient_vanishingIdeal k A (derivedPoints k A)

instance isDomain_quotient_derivedIdeal : IsDomain (A ⧸ derivedIdeal k A) :=
  (derivedSubgroup_connected_closed (k := k) (A := A)).1

/-- The derived subgroup `[G, G]` as a closed subgroup scheme of `G = Spec A`. -/
noncomputable def derivedSubgroup (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A]
    [HopfAlgebra k A] : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
  ClosedSubgroupScheme.ofHopfIdeal k A (derivedIdeal k A)

/-- The `k`-points of `[G, G]` are exactly `[G(k), G(k)]`. -/
theorem killsIdeal_derivedIdeal_iff (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (derivedIdeal k A) g ↔ g ∈ derivedPoints k A :=
  (derivedSubgroup_connected_closed (k := k) (A := A)).2 g

/-- `[G, G]` is normal in `G`. -/
theorem isNormal_derivedSubgroup : (derivedSubgroup k A).IsNormal := by
  apply isNormal_ofHopfIdeal_of_conj
  intro g x hx
  rw [killsIdeal_derivedIdeal_iff] at hx ⊢
  exact (normal_derivedPoints (k := k) (A := A)).conj_mem x hx g

/-- Conjugation by `g ∈ G(k)` preserves `derivedIdeal k A`. -/
lemma conjAlgEquiv_mem_derivedIdeal (g : WithConv (A →ₐ[k] k)) {a : A}
    (ha : a ∈ derivedIdeal k A) : conjAlgEquiv g a ∈ derivedIdeal k A := by
  intro x hx
  have h1 := AlgHom.congr_fun (comp_conjAlgEquiv x g) a
  change x.ofConv (conjAlgEquiv g a) = (g * x * g⁻¹).ofConv a at h1
  rw [h1]
  exact ha (g * x * g⁻¹) ((normal_derivedPoints (k := k) (A := A)).conj_mem x hx g)

/-- Conjugation by `g ∈ G(k)` descends to a bialgebra automorphism of `A ⧸ derivedIdeal k A`. -/
noncomputable def derivedConjEquiv (g : WithConv (A →ₐ[k] k)) :
    (A ⧸ derivedIdeal k A) ≃ₐc[k] (A ⧸ derivedIdeal k A) := by
  let f : (A ⧸ derivedIdeal k A) →ₐc[k] (A ⧸ derivedIdeal k A) :=
    quotLiftBialgHom (derivedIdeal k A)
      ((Bialgebra.Quotient.mkBialgHom (R := k) (derivedIdeal k A)).comp (conjBialgEquiv g).toBialgHom)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (conjAlgEquiv_mem_derivedIdeal g ha))
  let fInv : (A ⧸ derivedIdeal k A) →ₐc[k] (A ⧸ derivedIdeal k A) :=
    quotLiftBialgHom (derivedIdeal k A)
      ((Bialgebra.Quotient.mkBialgHom (R := k) (derivedIdeal k A)).comp (conjBialgEquiv g⁻¹).toBialgHom)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (conjAlgEquiv_mem_derivedIdeal g⁻¹ ha))
  refine BialgEquiv.ofBijective f (Function.bijective_iff_has_inverse.mpr ⟨fInv, ?_, ?_⟩)
  · intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk (derivedIdeal k A) (conjAlgEquiv g⁻¹ (conjAlgEquiv g a)) = _
    rw [conjAlgEquiv_inv_apply]
  · intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk (derivedIdeal k A) (conjAlgEquiv g (conjAlgEquiv g⁻¹ a)) = _
    rw [conjAlgEquiv_apply_inv]

/-- **The derived subgroup `[H, H]` of a connected reductive group `H` is connected reductive.** -/
theorem isReductive_derivedSubgroup
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) :
    IsReductive k ((Spec ↧(A ⧸ derivedIdeal k A)).asOver (Spec ↧k)) := by
  let D := derivedIdeal k A
  have : Algebra.FiniteType k (A ⧸ D) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k D) Ideal.Quotient.mk_surjective
  let Iu : Ideal (A ⧸ D) := unipotentRadicalIdeal k (A ⧸ D)
  obtain ⟨hIu_dom, _, hIu_unip, -⟩ := unipotentRadical_spec (k := k) (A := A ⧸ D)
  let J : Ideal A := Ideal.comap (Ideal.Quotient.mk D) Iu
  have : J.IsHopfIdeal k := isHopfIdeal_comap_mk D Iu
  let eJ : (A ⧸ J) ≃ₐc[k] ((A ⧸ D) ⧸ Iu) := quotComapBialgEquiv D Iu
  have hJ_dom : IsDomain (A ⧸ J) :=
    Function.Injective.isDomain eJ.toAlgEquiv.toRingEquiv.toRingHom eJ.injective
  have hJ_unip : IsUnipotent k (ClosedSubgroupScheme.ofHopfIdeal k A J).carrier := by
    have hV : IsUnipotent k ((Spec ↧((A ⧸ D) ⧸ Iu)).asOver (Spec ↧k)) := hIu_unip
    have : IsClosedImmersion (ofBialgHom eJ.symm.toBialgHom).left :=
      isClosedImmersion_ofBialgHom_of_surjective _ eJ.symm.surjective
    have hW : IsUnipotent k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) :=
      isUnipotent_of_closedImmersion (ofBialgHom eJ.symm.toBialgHom) hV
    exact hW
  -- Show `J` is normal in `G = Spec A` using `unipotentRadicalIdeal_le_comap_symm` on `derivedConjEquiv g`!
  have hJ_normal : (ClosedSubgroupScheme.ofHopfIdeal k A J).IsNormal := by
    apply isNormal_ofHopfIdeal_of_conj
    intro g x hx
    have hxD : KillsIdeal k A D x := fun a ha => hx a (by
      change Ideal.Quotient.mk D a ∈ Iu
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact Iu.zero_mem)
    obtain ⟨xB, hxB⟩ := exists_kPointsPullHom_mk_eq D hxD
    have hxB_Iu : KillsIdeal k (A ⧸ D) Iu xB := fun z hz => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      have := hx a hz
      rw [← hxB] at this; exact this
    intro a ha
    have hconj_mem : derivedConjEquiv g (Ideal.Quotient.mk D a) ∈ Iu := by
      have hle := unipotentRadicalIdeal_le_comap_symm (derivedConjEquiv g).symm
      exact hle ha
    have h1 := AlgHom.congr_fun (comp_conjAlgEquiv x g) a
    change x.ofConv (conjAlgEquiv g a) = (g * x * g⁻¹).ofConv a at h1
    rw [← h1, ← hxB]
    exact hxB_Iu _ hconj_mem
  have hle := (unipotentRadical_spec (k := k) (A := A)).2.2.2 J hJ_dom hJ_normal hJ_unip
  dsimp only [unipotentRadical] at hle
  rw [ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff,
    isReductive_iff_unipotentRadical_trivial.mp hred] at hle
  rw [isReductive_iff_unipotentRadical_trivial]
  apply le_antisymm
  · intro z hz; exact killsIdeal_one (k := k) Iu z hz
  · intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ha : a ∈ RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom := by
      change Coalgebra.counit (R := k) a = 0
      rw [← Bialgebra.Quotient.counit_mk (R := k) D a]
      exact hz
    exact hle ha

/-- Helper: a bialgebra automorphism `ε : B ≃ₐc[k] B` maps `radicalIdeal k B` into itself. -/
private lemma radicalIdeal_le_comap_symm {C D : Type u} [CommRing C] [HopfAlgebra k C]
    [Algebra.FiniteType k C] [IsDomain C] [CommRing D] [HopfAlgebra k D]
    [Algebra.FiniteType k D] [IsDomain D] (ε : C ≃ₐc[k] D) :
    radicalIdeal k D ≤ Ideal.comap ε.symm (radicalIdeal k C) := by
  obtain ⟨hdom, hnorm, hsolv, -⟩ := radical_spec (k := k) (A := C)
  obtain ⟨-, -, -, hmax⟩ := radical_spec (k := k) (A := D)
  let φ : D →ₐc[k] (C ⧸ radicalIdeal k C) :=
    (Bialgebra.Quotient.mkBialgHom (radicalIdeal k C)).comp ε.symm.toBialgHom
  have hker : RingHom.ker φ.toAlgHom.toRingHom =
      Ideal.comap ε.symm (radicalIdeal k C) := by
    ext a; exact Ideal.Quotient.eq_zero_iff_mem
  haveI : (Ideal.comap ε.symm (radicalIdeal k C)).IsHopfIdeal k :=
    hker ▸ isHopfIdeal_ker_bialgHom φ
  let eq : (D ⧸ Ideal.comap ε.symm (radicalIdeal k C)) ≃ₐc[k]
      (C ⧸ radicalIdeal k C) :=
    quotBialgEquivOfKerEq φ (Ideal.Quotient.mk_surjective.comp ε.symm.surjective) _ hker
  have hdomJ : IsDomain (D ⧸ Ideal.comap ε.symm (radicalIdeal k C)) :=
    Function.Injective.isDomain eq.toAlgEquiv.toRingEquiv.toRingHom eq.injective
  have hnormJ : (ClosedSubgroupScheme.ofHopfIdeal k D
      (Ideal.comap ε.symm (radicalIdeal k C))).IsNormal := by
    apply isNormal_ofHopfIdeal_of_conj
    intro g x hx
    have hx' : KillsIdeal k C (radicalIdeal k C) (pullPts (ε : C →ₐc[k] D) k x) := fun c hc => by
      refine hx (ε c) ?_
      change ε.symm (ε c) ∈ radicalIdeal k C
      rwa [ε.symm_apply_apply]
    have h := killsIdeal_conj_of_isNormal (radicalIdeal k C) hnorm
      (pullPts (ε : C →ₐc[k] D) k g) hx'
    rw [← map_inv, ← map_mul, ← map_mul] at h
    intro d hd
    have h2 : (g * x * g⁻¹).ofConv (ε (ε.symm d)) = 0 := h (ε.symm d) hd
    rwa [ε.apply_symm_apply] at h2
  have hsolvJ : Group.IsSolvable
      (WithConv ((D ⧸ Ideal.comap ε.symm (radicalIdeal k C)) →ₐ[k] k)) :=
    isSolvable_of_bialgEquiv eq hsolv
  exact hmax (Ideal.comap ε.symm (radicalIdeal k C)) hdomJ hnormJ hsolvJ

/-- **The derived subgroup `[H, H]` of a connected reductive group `H` is semisimple**:
`R([H, H]) = 1`. -/
theorem radicalIdeal_derivedSubgroup_eq_ker_counit
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) :
    radicalIdeal k (A ⧸ derivedIdeal k A) =
      RingHom.ker (Bialgebra.counitAlgHom k (A ⧸ derivedIdeal k A)).toRingHom := by
  classical
  let D := derivedIdeal k A
  let B := A ⧸ D
  haveI : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k D) Ideal.Quotient.mk_surjective
  have hredB : IsReductive k ((Spec ↧B).asOver (Spec ↧k)) := isReductive_derivedSubgroup hred
  let R' : Ideal B := radicalIdeal k B
  have hR'_tor : IsTorus k ((Spec ↧(B ⧸ R')).asOver (Spec ↧k)) :=
    isTorus_radical_of_isReductive hredB
  obtain ⟨-, -, hR'_solv, -⟩ := radical_spec (k := k) (A := B)
  -- Pull `R'` back to `J : Ideal A`: `Spec (A ⧸ J)` is a torus contained in `R(H) ∩ [H, H]`!
  let J : Ideal A := Ideal.comap (Ideal.Quotient.mk D) R'
  haveI : J.IsHopfIdeal k := isHopfIdeal_comap_mk D R'
  let eJ : (A ⧸ J) ≃ₐc[k] (B ⧸ R') := quotComapBialgEquiv D R'
  haveI : IsDomain (A ⧸ J) :=
    Function.Injective.isDomain eJ.toAlgEquiv.toRingEquiv.toRingHom eJ.injective
  have hJ_tor : IsTorus k ((Spec ↧(A ⧸ J)).asOver (Spec ↧k)) :=
    isTorus_of_bialgEquiv eJ hR'_tor
  have hDJ : D ≤ J := fun a ha => by
    change Ideal.Quotient.mk D a ∈ R'
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact R'.zero_mem
  have hJ_normal : (ClosedSubgroupScheme.ofHopfIdeal k A J).IsNormal := by
    apply isNormal_ofHopfIdeal_of_conj
    intro g x hx
    have hxD : KillsIdeal k A D x := fun a ha => hx a (hDJ ha)
    obtain ⟨xB, hxB⟩ := exists_kPointsPullHom_mk_eq D hxD
    have hxB_R' : KillsIdeal k B R' xB := fun z hz => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      have := hx a hz; rw [← hxB] at this; exact this
    intro a ha
    have hconj_mem : derivedConjEquiv g (Ideal.Quotient.mk D a) ∈ R' :=
      radicalIdeal_le_comap_symm (derivedConjEquiv g).symm ha
    have h1 := AlgHom.congr_fun (comp_conjAlgEquiv x g) a
    change x.ofConv (conjAlgEquiv g a) = (g * x * g⁻¹).ofConv a at h1
    rw [← h1, ← hxB]
    exact hxB_R' _ hconj_mem
  have hR_le_J : radicalIdeal k A ≤ J :=
    radical_spec.2.2.2 J inferInstance hJ_normal (isSolvable_of_bialgEquiv eJ hR'_solv)
  -- Every `r ∈ Spec (A ⧸ J)(k)` lies in BOTH `R(H)(k)` (hence central in `H(k)`) AND `[H(k), H(k)]`!
  have hJ_central : ∀ (g r : WithConv (A →ₐ[k] k)), KillsIdeal k A J r → g * r = r * g :=
    fun g r hr => radicalPoints_central hred g
      ((killsIdeal_radicalIdeal_iff r).mp fun a ha => hr a (hR_le_J ha))
  have hJ_der : ∀ r : WithConv (A →ₐ[k] k), KillsIdeal k A J r → r ∈ derivedPoints k A :=
    fun r hr => (killsIdeal_derivedIdeal_iff r).mp fun a ha => hr a (hDJ ha)
  -- Now take a faithful finite-dimensional representation `ρ : Comodule k A (Fin n → k)`!
  obtain ⟨n, ρ, hfaith⟩ := exists_faithful_fin_comodule (k := k) (A := A)
  let V := Fin n → k
  let M := CharLattice k J
  let φJ : A →ₐc[k] AddMonoidAlgebra k M := torusChar J hJ_tor
  -- Pushforward comodule `ρM : Comodule k k[M] V`
  let ρM : Comodule k (AddMonoidAlgebra k M) V :=
    { coact := φJ.toLinearMap.lTensor V ∘ₗ ρ.coact
      counit := by
        apply LinearMap.ext; intro v
        have h1 : (TensorProduct.rid k V).toLinearMap ∘ₗ
            ((Coalgebra.counit (R := k) (A := AddMonoidAlgebra k M)).lTensor V ∘ₗ
              φJ.toLinearMap.lTensor V) =
            (TensorProduct.rid k V).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := A)).lTensor V := by
          rw [← LinearMap.lTensor_comp, φJ.counit_comp]
        change ((TensorProduct.rid k V).toLinearMap ∘ₗ
            ((Coalgebra.counit (R := k)).lTensor V ∘ₗ φJ.toLinearMap.lTensor V)) (ρ.coact v) = v
        rw [h1]
        exact LinearMap.congr_fun ρ.counit v
      coassoc := by
        apply LinearMap.ext; intro v
        have h1 : (Coalgebra.comul (R := k) (A := AddMonoidAlgebra k M)).lTensor V ∘ₗ
            φJ.toLinearMap.lTensor V =
            (TensorProduct.map φJ.toLinearMap φJ.toLinearMap).lTensor V ∘ₗ
              (Coalgebra.comul (R := k) (A := A)).lTensor V := by
          rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, φJ.map_comp_comul]
        have hnat : (TensorProduct.assoc k V _ _).toLinearMap ∘ₗ
            ((φJ.toLinearMap.lTensor V ∘ₗ ρ.coact).rTensor (AddMonoidAlgebra k M)) ∘ₗ
            φJ.toLinearMap.lTensor V =
            (TensorProduct.map φJ.toLinearMap φJ.toLinearMap).lTensor V ∘ₗ
              (TensorProduct.assoc k V A A).toLinearMap ∘ₗ ρ.coact.rTensor A := by
          apply TensorProduct.ext'; intro w a
          simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
            TensorProduct.assoc_tmul]
          generalize ρ.coact w = z
          induction z using TensorProduct.inductionOn with
          | tmul u b => simp
          | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
        change (TensorProduct.assoc k V _ _).toLinearMap
            (((φJ.toLinearMap.lTensor V ∘ₗ ρ.coact).rTensor (AddMonoidAlgebra k M))
              (φJ.toLinearMap.lTensor V (ρ.coact v))) =
          ((Coalgebra.comul (R := k)).lTensor V ∘ₗ φJ.toLinearMap.lTensor V) (ρ.coact v)
        have h2 := LinearMap.congr_fun hnat (ρ.coact v)
        simp only [LinearMap.comp_apply] at h2
        rw [h2, h1]
        have h3 := LinearMap.congr_fun ρ.coassoc v
        simp only [LinearMap.comp_apply] at h3
        exact congrArg ((TensorProduct.map φJ.toLinearMap φJ.toLinearMap).lTensor V) h3 }
  -- Evaluation of `ρ.toAutHom r` for `r` killing `J` on `v ∈ weightSpace ρM m`!
  have hpoint_eval : ∀ (r : WithConv (A →ₐ[k] k)) (hr : KillsIdeal k A J r) (m : M)
      (v : V) (hv : v ∈ weightSpace ρM m),
      ρ.toAutHom r v =
        ((kPointsDiagEquiv M (kPointsPullHom (k := k) (torusCharEquiv J hJ_tor).symm.toBialgHom
          (kPointLift J r hr))) (Multiplicative.ofAdd m) : k) • v := by
    intro r hr m v hv
    let rM : WithConv (AddMonoidAlgebra k M →ₐ[k] k) :=
      kPointsPullHom (k := k) (torusCharEquiv J hJ_tor).symm.toBialgHom (kPointLift J r hr)
    have hcomp : rM.ofConv.toLinearMap ∘ₗ φJ.toLinearMap = r.ofConv.toLinearMap := by
      ext a
      change (kPointLift J r hr).ofConv ((torusCharEquiv J hJ_tor).symm
        (torusCharEquiv J hJ_tor (Ideal.Quotient.mk J a))) = r.ofConv a
      rw [BialgEquiv.symm_apply_apply]; rfl
    change (TensorProduct.rid k V) (r.ofConv.toLinearMap.lTensor V (ρ.coact v)) = _
    rw [← hcomp, LinearMap.lTensor_comp]
    have hco : (φJ.toLinearMap.lTensor V) (ρ.coact v) = v ⊗ₜ[k] AddMonoidAlgebra.single m 1 := hv
    change (TensorProduct.rid k V) (rM.ofConv.toLinearMap.lTensor V (φJ.toLinearMap.lTensor V (ρ.coact v))) = _
    rw [hco, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    rfl
  -- Two distinct characters `m ≠ m'` of the torus `Spec (A ⧸ J)` take different values on `k`-points!
  have hsep_char : ∀ m₁ m₂ : M, m₁ ≠ m₂ →
      ∃ (r : WithConv (A →ₐ[k] k)) (hr : KillsIdeal k A J r),
        (kPointsDiagEquiv M (kPointsPullHom (k := k) (torusCharEquiv J hJ_tor).symm.toBialgHom
          (kPointLift J r hr)) (Multiplicative.ofAdd m₁) : k) ≠
        (kPointsDiagEquiv M (kPointsPullHom (k := k) (torusCharEquiv J hJ_tor).symm.toBialgHom
          (kPointLift J r hr)) (Multiplicative.ofAdd m₂) : k) := by
    intro m₁ m₂ hne
    -- Use `M ≃+ DiagM rJ`: find a coordinate where `m₁ - m₂` is nonzero, and pick a unit `u : kˣ`!
    obtain ⟨rJ, ⟨eDJ⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hJ_tor
    let F : M ≃+ DiagM.{u} rJ :=
      MulEquiv.toAdditiveLeft ((groupLikeMulEquiv eDJ).trans (groupLikeAddMonoidAlgebraEquiv k _))
    have hFne : F (m₁ - m₂) ≠ 0 := fun h0 => hne (sub_eq_zero.mp (F.injective (h0.trans (map_zero F).symm)))
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin rJ, (F (m₁ - m₂)).down i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hFne (ULift.ext (funext hall))
    let d : ℕ := ((F (m₁ - m₂)).down i₀).natAbs
    have hd_pos : 0 < d := Int.natAbs_pos.mpr hi₀
    -- Since `k` is infinite (`IsAlgClosed`), there is `t : kˣ` with `t ^ d ≠ 1`!
    have hinf : Infinite k := IsAlgClosed.instInfinite
    have hex_u : ∃ u : kˣ, (u : k) ^ (F (m₁ - m₂)).down i₀ ≠ 1 := by
      let P : Polynomial k := Polynomial.X ^ d - 1
      have hP_ne : P ≠ 0 := by
        intro h0
        have hc : P.coeff d = 0 := by rw [h0]; simp
        have hc1 : P.coeff d = 1 := by simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one, hd_pos.ne']
        exact one_ne_zero (hc1.symm.trans hc)
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert (0 : k) P.roots.toFinset)
      simp only [Finset.mem_insert, Multiset.mem_toFinset, not_or] at hc
      refine ⟨Units.mk0 c hc.1, fun h1 => hc.2 ((Polynomial.mem_roots hP_ne).mpr ?_)⟩
      simp only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
      have h2 : (Units.mk0 c hc.1) ^ (F (m₁ - m₂)).down i₀ = 1 := Units.ext (by simpa using h1)
      rcases Int.natAbs_eq ((F (m₁ - m₂)).down i₀) with h | h
      · have h3 : (Units.mk0 c hc.1) ^ d = 1 := by
          have : (F (m₁ - m₂)).down i₀ = (d : ℤ) := h
          rw [this, zpow_natCast] at h2; exact h2
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h3
      · have h3 : (Units.mk0 c hc.1) ^ d = 1 := by
          have : (F (m₁ - m₂)).down i₀ = -(d : ℤ) := h
          rw [this, zpow_neg, zpow_natCast, inv_eq_one] at h2; exact h2
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h3
    obtain ⟨u, hu⟩ := hex_u
    let χ : Multiplicative M →* kˣ :=
      { toFun := fun x => u ^ (F (Multiplicative.toAdd x)).down i₀
        map_one' := by simp
        map_mul' := fun x y => by
          change u ^ (F (Multiplicative.toAdd x + Multiplicative.toAdd y)).down i₀ = _
          rw [map_add]; exact zpow_add u _ _ }
    let rM : WithConv (AddMonoidAlgebra k M →ₐ[k] k) := (kPointsDiagEquiv M).symm χ
    let rJ_pt : WithConv ((A ⧸ J) →ₐ[k] k) :=
      kPointsPullHom (k := k) (torusCharEquiv J hJ_tor).toBialgHom rM
    let r : WithConv (A →ₐ[k] k) :=
      kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J) rJ_pt
    have hr : KillsIdeal k A J r := killsIdeal_kPointsPullHom_mk J rJ_pt
    refine ⟨r, hr, ?_⟩
    have hback : kPointsDiagEquiv M (kPointsPullHom (k := k) (torusCharEquiv J hJ_tor).symm.toBialgHom
        (kPointLift J r hr)) = χ := by
      have h1 : kPointLift J r hr = rJ_pt :=
        kPointsPullHom_mk_injective J (kPointsPullHom_kPointLift J r hr)
      rw [h1]
      have h2 : kPointsPullHom (k := k) (torusCharEquiv J hJ_tor).symm.toBialgHom rJ_pt = rM := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        change rM.ofConv (torusCharEquiv J hJ_tor ((torusCharEquiv J hJ_tor).symm z)) = rM.ofConv z
        rw [BialgEquiv.apply_symm_apply]
      rw [h2]
      exact (kPointsDiagEquiv M).apply_symm_apply χ
    rw [hback]
    intro heq
    have hdiv : χ (Multiplicative.ofAdd (m₁ - m₂)) = 1 := by
      rw [sub_eq_add_neg]
      change χ (Multiplicative.ofAdd m₁ * (Multiplicative.ofAdd m₂)⁻¹) = 1
      rw [map_mul, map_inv, mul_inv_eq_one]
      exact Units.ext heq
    exact hu (by simpa [χ] using congrArg Units.val hdiv)
  -- Claim: every weight space `weightSpace ρM m` with `m ≠ 0` is `⊥`!
  have hwt_bot : ∀ m : M, m ≠ 0 → weightSpace ρM m = ⊥ := by
    intro m hm0
    by_contra hne
    let W : Submodule k V := weightSpace ρM m
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
    have hW_pos : 0 < Module.finrank k W := Module.finrank_pos
    -- `W` is `H(k)`-invariant because `Spec (A ⧸ J)` is central in `H`!
    have hW_inv : ∀ (g : WithConv (A →ₐ[k] k)) (v : V), v ∈ W → ρ.toAutHom g v ∈ W := by
      intro g v hv
      -- Decompose `ρ.toAutHom g v` in `⨁ m', weightSpace ρM m'`!
      have hInt : DirectSum.IsInternal (weightSpace ρM) := weightSpace_isInternal ρM
      have hcomp_zero : ∀ m' : M, m' ≠ m → weightProj ρM m' (ρ.toAutHom g v) = 0 := by
        intro m' hm'
        obtain ⟨r, hr, hsep⟩ := hsep_char m' m hm'
        let cVal : M → k := fun l =>
          (kPointsDiagEquiv M (kPointsPullHom (k := k) (torusCharEquiv J hJ_tor).symm.toBialgHom
            (kPointLift J r hr)) (Multiplicative.ofAdd l) : k)
        -- `ρ r (ρ g v) = ρ g (ρ r v) = cVal m • (ρ g v)`
        have hcomm : ρ.toAutHom r (ρ.toAutHom g v) = cVal m • ρ.toAutHom g v := by
          have h1 : ρ.toAutHom r (ρ.toAutHom g v) = ρ.toAutHom g (ρ.toAutHom r v) := by
            change (ρ.toAutHom r * ρ.toAutHom g) v = (ρ.toAutHom g * ρ.toAutHom r) v
            rw [← map_mul, ← map_mul, hJ_central g r hr]
          rw [h1, hpoint_eval r hr m v hv, map_smul]
        -- Also `ρ r` commutes with `weightProj ρM m'`!
        have hproj_act : ∀ u : V, weightProj ρM m' (ρ.toAutHom r u) = cVal m' • weightProj ρM m' u := by
          intro u
          obtain ⟨x, hx⟩ := hInt.2 u
          rw [← hx]
          change weightProj ρM m' (ρ.toAutHom r ((DirectSum.coeLinearMap (weightSpace ρM)) x)) =
            cVal m' • weightProj ρM m' ((DirectSum.coeLinearMap (weightSpace ρM)) x)
          rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum, map_sum, map_sum, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hpoint_eval r hr l (x l : V) (x l).2, map_smul]
          by_cases hl : l = m'
          · subst hl; rfl
          · have h0 : weightProj ρM m' (x l : V) = 0 := by
              change (TensorProduct.rid k V) ((coeffLM k m').lTensor V (ρM.coact (x l : V))) = 0
              have hx' : ρM.coact (x l : V) = (x l : V) ⊗ₜ[k] AddMonoidAlgebra.single l 1 := (x l).2
              rw [hx', LinearMap.lTensor_tmul, coeffLM_single_of_ne hl, TensorProduct.tmul_zero, map_zero]
            rw [h0, smul_zero, smul_zero]
        have heq1 := congrArg (weightProj ρM m') hcomm
        rw [hproj_act, map_smul] at heq1
        have hsub : (cVal m' - cVal m) • weightProj ρM m' (ρ.toAutHom g v) = 0 := by
          rw [sub_smul, heq1, sub_self]
        exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hsep)
      -- Now `ρ.toAutHom g v = weightProj ρM m (ρ.toAutHom g v) ∈ weightSpace ρM m`!
      have hsum_eq : ρ.toAutHom g v = weightProj ρM m (ρ.toAutHom g v) := by
        have hv_mem : ρ.toAutHom g v ∈ (⨆ l : M, weightSpace ρM l) := by
          rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hInt
          rw [hInt.2]; trivial
        obtain ⟨x, hx⟩ := hInt.2 (ρ.toAutHom g v)
        rw [← hx]
        change (DirectSum.coeLinearMap (weightSpace ρM)) x =
          weightProj ρM m ((DirectSum.coeLinearMap (weightSpace ρM)) x)
        rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hlm : l = m
        · subst hlm
          exact (weightProj_eq_self_of_mem ρM (x l).2).symm
        · have hxl0 : (x l : V) = 0 := by
            have h1 := hcomp_zero l hlm
            change DirectSum.coeLinearMap (weightSpace ρM) x = ρ.toAutHom g v at hx
            rw [← hx, DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum, map_sum] at h1
            have h2 : ∑ j ∈ x.support, weightProj ρM l (x j : V) = (x l : V) := by
              by_cases hl_supp : l ∈ x.support
              · rw [Finset.sum_eq_single l]
                · exact weightProj_eq_self_of_mem ρM (x l).2
                · intro j _ hjl
                  change (TensorProduct.rid k V) ((coeffLM k l).lTensor V (ρM.coact (x j : V))) = 0
                  have hxj : ρM.coact (x j : V) = (x j : V) ⊗ₜ[k] AddMonoidAlgebra.single j 1 := (x j).2
                  rw [hxj, LinearMap.lTensor_tmul, coeffLM_single_of_ne hjl, TensorProduct.tmul_zero, map_zero]
                · intro hnot; exact absurd hl_supp hnot
              · have hx0 : x l = 0 := DFinsupp.notMem_support_iff.mp hl_supp
                rw [hx0, Submodule.coe_zero]
                refine Finset.sum_eq_zero fun j hj => ?_
                have hjl : j ≠ l := fun h => hl_supp (h ▸ hj)
                change (TensorProduct.rid k V) ((coeffLM k l).lTensor V (ρM.coact (x j : V))) = 0
                have hxj : ρM.coact (x j : V) = (x j : V) ⊗ₜ[k] AddMonoidAlgebra.single j 1 := (x j).2
                rw [hxj, LinearMap.lTensor_tmul, coeffLM_single_of_ne hjl, TensorProduct.tmul_zero, map_zero]
            rw [h2] at h1; exact h1
          rw [hxl0, map_zero]
      rw [hsum_eq]
      exact weightProj_mem_weightSpace ρM m (ρ.toAutHom g v)
    -- Restrict `ρ.toAutHom` to `W` and take determinant `H(k) →* kˣ`!
    let ρW : WithConv (A →ₐ[k] k) →* (W ≃ₗ[k] W) :=
      { toFun := fun g => LinearEquiv.ofLinear
          ((ρ.toAutHom g).toLinearMap.restrict (fun v hv => hW_inv g v hv))
          ((ρ.toAutHom g⁻¹).toLinearMap.restrict (fun v hv => hW_inv g⁻¹ v hv))
          (by
            apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
            change (ρ.toAutHom g * ρ.toAutHom g⁻¹) v = v
            rw [← map_mul, mul_inv_cancel, map_one]; rfl)
          (by
            apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
            change (ρ.toAutHom g⁻¹ * ρ.toAutHom g) v = v
            rw [← map_mul, inv_mul_cancel, map_one]; rfl)
        map_one' := by
          apply LinearEquiv.ext; rintro ⟨v, hv⟩; apply Subtype.ext
          change ρ.toAutHom 1 v = v; rw [map_one]; rfl
        map_mul' := fun g₁ g₂ => by
          apply LinearEquiv.ext; rintro ⟨v, hv⟩; apply Subtype.ext
          change ρ.toAutHom (g₁ * g₂) v = ρ.toAutHom g₁ (ρ.toAutHom g₂ v)
          rw [map_mul]; rfl }
    let detW : WithConv (A →ₐ[k] k) →* kˣ := LinearEquiv.det.comp ρW
    -- `detW` vanishes on `derivedPoints k A = ⁅⊤, ⊤⁆` since `kˣ` is commutative!
    have hdet_one : ∀ r : WithConv (A →ₐ[k] k), KillsIdeal k A J r → detW r = 1 := by
      intro r hr
      have hmem : r ∈ derivedPoints k A := hJ_der r hr
      have hle_ker : derivedPoints k A ≤ detW.ker := by
        rw [derivedPoints, Subgroup.commutator_le]
        intro x _ y _
        rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
          mul_comm (detW x) (detW y)]
        group
      exact hle_ker hmem
    -- Compute `detW r = χ_m(r) ^ (finrank k W)`!
    let d := Module.finrank k W
    have hpow_one : ∀ (r : WithConv (A →ₐ[k] k)) (hr : KillsIdeal k A J r),
        ((kPointsDiagEquiv M (kPointsPullHom (k := k) (torusCharEquiv J hJ_tor).symm.toBialgHom
          (kPointLift J r hr)) (Multiplicative.ofAdd m) : k)) ^ d = 1 := by
      intro r hr
      let c : k := (kPointsDiagEquiv M (kPointsPullHom (k := k) (torusCharEquiv J hJ_tor).symm.toBialgHom
        (kPointLift J r hr)) (Multiplicative.ofAdd m) : k)
      have hlin : (ρW r).toLinearMap = c • LinearMap.id := by
        apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
        exact hpoint_eval r hr m v hv
      have h1 : ((detW r : kˣ) : k) = c ^ d := by
        change ((LinearEquiv.det (ρW r) : kˣ) : k) = c ^ d
        rw [LinearEquiv.coe_det, hlin, LinearMap.det_smul, LinearMap.det_id, mul_one]
      rw [hdet_one r hr, Units.val_one] at h1
      exact h1.symm
    -- So `d • m` takes value `1` on ALL `k`-points of `Spec (A ⧸ J)`, contradicting `hsep_char`!
    have hdm_ne : d • m ≠ 0 := by
      obtain ⟨rJ, ⟨eDJ⟩⟩ := exists_bialgEquiv_diagHopf_of_isTorus hJ_tor
      let F : M ≃+ DiagM.{u} rJ :=
        MulEquiv.toAdditiveLeft ((groupLikeMulEquiv eDJ).trans (groupLikeAddMonoidAlgebraEquiv k _))
      intro h0
      apply hm0
      apply F.injective
      rw [map_zero]
      have hF0 : d • F m = 0 := by rw [← map_nsmul, h0, map_zero]
      apply ULift.ext; ext i
      have hi : (d : ℤ) * (F m).down i = 0 := by
        have := congrArg (fun f : DiagM.{u} rJ => f.down i) hF0
        simpa [nsmul_eq_mul] using this
      exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hW_pos.ne')
    obtain ⟨r, hr, hsep⟩ := hsep_char (d • m) 0 hdm_ne
    apply hsep
    have h1 := hpow_one r hr
    have hdm_val : (kPointsDiagEquiv M (kPointsPullHom (k := k) (torusCharEquiv J hJ_tor).symm.toBialgHom
        (kPointLift J r hr)) (Multiplicative.ofAdd (d • m)) : k) =
        ((kPointsDiagEquiv M (kPointsPullHom (k := k) (torusCharEquiv J hJ_tor).symm.toBialgHom
          (kPointLift J r hr)) (Multiplicative.ofAdd m) : k)) ^ d := by
      have : Multiplicative.ofAdd (d • m) = (Multiplicative.ofAdd m) ^ d := by simp
      rw [this, map_pow, Units.val_pow_eq_pow_val]
    rw [hdm_val, h1]
    change (1 : k) = ((kPointsDiagEquiv M _ (1 : Multiplicative M) : kˣ) : k)
    rw [map_one, Units.val_one]
  -- Hence every `r` killing `J` acts as the identity on `V`, so `r = 1` by faithfulness!
  have hJ_triv : ∀ r : WithConv (A →ₐ[k] k), KillsIdeal k A J r → r = 1 := by
    intro r hr
    apply hfaith
    rw [map_one]
    apply LinearEquiv.ext; intro v
    have hInt : DirectSum.IsInternal (weightSpace ρM) := weightSpace_isInternal ρM
    have htop : weightSpace ρM 0 = ⊤ := by
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hInt
      refine eq_top_iff.mpr ?_
      rw [← hInt.2]
      refine iSup_le fun m => ?_
      by_cases hm : m = 0
      · subst hm; exact le_rfl
      · rw [hwt_bot m hm]; exact bot_le
    have hv0 : v ∈ weightSpace ρM 0 := htop ▸ trivial
    rw [hpoint_eval r hr 0 v hv0,
      show Multiplicative.ofAdd (0 : M) = 1 from rfl, map_one, Units.val_one, one_smul]
    rfl
  -- Conclude `R' = ker (counitAlgHom k B)`!
  apply le_antisymm
  · intro z hz; exact killsIdeal_one (k := k) R' z hz
  · intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine mem_of_forall_killsIdeal (k := k) R' fun x hx => ?_
    let g := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) D) x
    have hgJ : KillsIdeal k A J g := fun b hb => hx _ hb
    have hg1 : g = 1 := hJ_triv g hgJ
    have hx1 : x = 1 := kPointsPullHom_mk_injective D (hg1.trans (map_one _).symm)
    rw [hx1]
    exact hz

/-! #### Root spaces lie in `Lie [H, H]` -/

/-- Every root space `pdWeightSpace I hT α` (`α ∈ rootSet I hT`) vanishes on `derivedIdeal k A`,
i.e. `Lie(H)_α ⊆ Lie([H, H])`. -/
theorem pdWeightSpace_le_pointDerivationKill_derivedIdeal
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {α : CharLattice k I} (hα : α ∈ rootSet I hT) :
    pdWeightSpace I hT α ≤ pointDerivationKill (derivedIdeal k A) := by
  classical
  -- Pick a cocharacter `c` through `T` with `⟨α, c⟩ ≠ 0`!
  obtain ⟨y, hy⟩ := exists_cocharLattice_forall_ne_zero I hT {α} (by simp [hα.1])
  have hyα : y α ≠ 0 := hy α (Finset.mem_singleton_self α)
  obtain ⟨c, hc, hcy⟩ := exists_cocharLatticeOf_eq I hT y
  -- Pick `λ : kˣ` with `λ ^ (y α) ≠ 1` (since `k = k̄` is infinite)!
  let d : ℕ := (y α).natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr hyα
  have hinf : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨lam, hlam⟩ : ∃ lam : kˣ, (lam : k) ^ (y α) ≠ 1 := by
    let P : Polynomial k := Polynomial.X ^ d - 1
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc0 : P.coeff d = 0 := by rw [h0]; simp
      have hc1 : P.coeff d = 1 := by simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one, hd_pos.ne']
      exact one_ne_zero (hc1.symm.trans hc0)
    obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (insert (0 : k) P.roots.toFinset)
    simp only [Finset.mem_insert, Multiset.mem_toFinset, not_or] at hu
    refine ⟨Units.mk0 u hu.1, fun h1 => hu.2 ((Polynomial.mem_roots hP_ne).mpr ?_)⟩
    simp only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
    have h2 : (Units.mk0 u hu.1) ^ (y α) = 1 := Units.ext (by simpa using h1)
    rcases Int.natAbs_eq (y α) with h | h
    · have : (Units.mk0 u hu.1) ^ d = 1 := by
        rw [show y α = (d : ℤ) from h, zpow_natCast] at h2; exact h2
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val this
    · have : (Units.mk0 u hu.1) ^ d = 1 := by
        rw [show y α = -(d : ℤ) from h, zpow_neg, zpow_natCast, inv_eq_one] at h2; exact h2
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val this
  let t : WithConv (A →ₐ[k] k) := cocharEval (k := k) c lam
  -- `conjAlgEquiv t` commutes with `HopfAlgebra.antipode k`!
  have hant : ∀ x : A, conjAlgEquiv t (HopfAlgebra.antipode k x) =
      HopfAlgebra.antipode k (conjAlgEquiv t x) := by
    intro x
    have hnil : IsNilpotent (conjAlgEquiv t (HopfAlgebra.antipode k x) -
        HopfAlgebra.antipode k (conjAlgEquiv t x)) :=
      isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => by
        rw [map_sub, sub_eq_zero]
        let g0 := WithConv.toConv φ
        have h1 := AlgHom.congr_fun (comp_conjAlgEquiv g0 t) (HopfAlgebra.antipode k x)
        have h2 := AlgHom.congr_fun (comp_conjAlgEquiv g0⁻¹ t) x
        change g0.ofConv (conjAlgEquiv t (HopfAlgebra.antipode k x)) =
          (t * g0 * t⁻¹).ofConv (HopfAlgebra.antipode k x) at h1
        have h3 : (t * g0 * t⁻¹).ofConv (HopfAlgebra.antipode k x) =
            (t * g0 * t⁻¹)⁻¹.ofConv x := rfl
        have h4 : g0.ofConv (HopfAlgebra.antipode k (conjAlgEquiv t x)) =
            g0⁻¹.ofConv (conjAlgEquiv t x) := rfl
        have h5 : (t * g0 * t⁻¹)⁻¹ = t * g0⁻¹ * t⁻¹ := by group
        rw [h1, h3, h5, h4]
        exact h2.symm
    exact sub_eq_zero.mp hnil.eq_zero
  -- Define commutator comorphism `ψ : A →ₐ[k] A` inducing `g ↦ g * (t * g⁻¹ * t⁻¹) = ⁅g, t⁆`!
  let ψ : A →ₐ[k] A :=
    (Algebra.TensorProduct.lmul' k).comp
      ((Algebra.TensorProduct.map (AlgHom.id k A)
        ((conjAlgEquiv t).toAlgHom.comp (HopfAlgebra.antipodeAlgHom k A))).comp
        (Bialgebra.comulAlgHom k A))
  have hψ_eval : ∀ g : WithConv (A →ₐ[k] k), WithConv.toConv (g.ofConv.comp ψ) = ⁅g, t⁆ := by
    intro g
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    rw [commutatorElement_def]
    have h1 : g * t * g⁻¹ * t⁻¹ = g * (t * g⁻¹ * t⁻¹) := by group
    rw [h1, AlgHom.convMul_def]
    change g.ofConv ((Algebra.TensorProduct.lmul' k)
      ((Algebra.TensorProduct.map (AlgHom.id k A)
        ((conjAlgEquiv t).toAlgHom.comp (HopfAlgebra.antipodeAlgHom k A)))
        (Coalgebra.comul (R := k) a))) = _
    have hcomp : g.ofConv.comp ((Algebra.TensorProduct.lmul' k).comp
        (Algebra.TensorProduct.map (AlgHom.id k A)
          ((conjAlgEquiv t).toAlgHom.comp (HopfAlgebra.antipodeAlgHom k A)))) =
        (Algebra.TensorProduct.lmul' k).comp
          (Algebra.TensorProduct.map g.ofConv (t * g⁻¹ * t⁻¹).ofConv) := by
      apply Algebra.TensorProduct.ext'; intro a₁ a₂
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.lmul'_apply_tmul, AlgHom.id_apply, map_mul]
      congr 1
      have hc1 := AlgHom.congr_fun (comp_conjAlgEquiv g⁻¹ t) a₂
      have hc2 : g.ofConv (HopfAlgebra.antipode k (conjAlgEquiv t a₂)) =
          g⁻¹.ofConv (conjAlgEquiv t a₂) := rfl
      change g.ofConv (conjAlgEquiv t (HopfAlgebra.antipode k a₂)) = (t * g⁻¹ * t⁻¹).ofConv a₂
      rw [hant a₂, hc2]
      exact hc1
    exact AlgHom.congr_fun hcomp (Coalgebra.comul (R := k) a)
  -- Since `A` is reduced, `ψ` maps `derivedIdeal k A` to `0`!
  have hψ_zero : ∀ a ∈ derivedIdeal k A, ψ a = 0 := by
    intro a ha
    have hnil : IsNilpotent (ψ a) := isNilpotent_of_forall_algHom_eq_zero (k := k) fun φ => by
      have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hψ_eval (WithConv.toConv φ))) a
      change φ (ψ a) = ⁅WithConv.toConv φ, t⁆.ofConv a at h1
      rw [h1]
      exact ha _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    exact hnil.eq_zero
  -- Compute `D (ψ a) = D a - D (conjAlgEquiv t a)` for ANY `D : PointDerivation k A`!
  have hD_psi : ∀ (D : PointDerivation k A) (a : A),
      D (ψ a) = D a - D (conjAlgEquiv t a) := by
    intro D a
    -- First, `D (HopfAlgebra.antipode k x) = -D x` for all `x : A`!
    have hD_ant : ∀ x : A, D (HopfAlgebra.antipode k x) = -D x := by
      intro x
      -- From `lmul' ((id ⊗ S) (comul x)) = algebraMap (counit x)`:
      have hmul : (Algebra.TensorProduct.lmul' k)
          (((HopfAlgebra.antipode k).lTensor A) (Coalgebra.comul (R := k) x)) =
          algebraMap k A (Coalgebra.counit (R := k) x) :=
        LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := A)) x
      have hD1 : D 1 = 0 := D.apply_one
      have hD0 : D (algebraMap k A (Coalgebra.counit (R := k) x)) = 0 := by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hD1, smul_zero]
      rw [← hmul] at hD0
      -- Apply Leibniz rule to `lmul' ((id ⊗ S) (comul x))`!
      have hleib : ∀ z : A ⊗[k] A,
          D ((Algebra.TensorProduct.lmul' k) z) =
            (TensorProduct.lid k k) (TensorProduct.map (Coalgebra.counit (R := k)) D.toLinearMap z) +
            (TensorProduct.lid k k) (TensorProduct.map D.toLinearMap (Coalgebra.counit (R := k)) z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul x₁ x₂ =>
          simp only [Algebra.TensorProduct.lmul'_apply_tmul, D.apply_mul, TensorProduct.map_tmul,
            TensorProduct.lid_tmul, smul_eq_mul]
          change _ = _ * D x₂ + D x₁ * _
          ring
        | add u v hu hv =>
          simp only [map_add, hu, hv]; ring
      have h1 := hleib (((HopfAlgebra.antipode k).lTensor A) (Coalgebra.comul (R := k) x))
      rw [hD0] at h1
      -- First term: `((ε ⊗ (D ∘ S)) (comul x)) = D (S x)`!
      have ht1 : (TensorProduct.lid k k)
          (TensorProduct.map (Coalgebra.counit (R := k)) D.toLinearMap
            (((HopfAlgebra.antipode k).lTensor A) (Coalgebra.comul (R := k) x))) =
          D (HopfAlgebra.antipode k x) := by
        have hcomp : (TensorProduct.lid k k).toLinearMap ∘ₗ
            TensorProduct.map (Coalgebra.counit (R := k)) D.toLinearMap ∘ₗ
            (HopfAlgebra.antipode k).lTensor A =
            D.toLinearMap ∘ₗ HopfAlgebra.antipode k ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ
              (Coalgebra.counit (R := k)).rTensor A := by
          apply TensorProduct.ext'; intro a₁ a₂
          simp [TensorProduct.lid_tmul, map_smul, smul_eq_mul]
        have := LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) x)
        simp only [LinearMap.comp_apply] at this
        change (TensorProduct.lid k k).toLinearMap _ = _
        rw [this]
        have hco : (TensorProduct.lid k A).toLinearMap ((Coalgebra.counit (R := k)).rTensor A (Coalgebra.comul (R := k) x)) = x := by
          have hc := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := A)) x
          simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at hc
          rw [hc]; simp
        rw [hco]; rfl
      -- Second term: `((D ⊗ (ε ∘ S)) (comul x)) = D x`!
      have ht2 : (TensorProduct.lid k k)
          (TensorProduct.map D.toLinearMap (Coalgebra.counit (R := k))
            (((HopfAlgebra.antipode k).lTensor A) (Coalgebra.comul (R := k) x))) = D x := by
        have hcomp : (TensorProduct.lid k k).toLinearMap ∘ₗ
            TensorProduct.map D.toLinearMap (Coalgebra.counit (R := k)) ∘ₗ
            (HopfAlgebra.antipode k (A := A)).lTensor A =
            D.toLinearMap ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ
              (Coalgebra.counit (R := k)).lTensor A := by
          apply TensorProduct.ext'; intro a₁ a₂
          have hεS : Coalgebra.counit (R := k) (HopfAlgebra.antipode k a₂) = Coalgebra.counit (R := k) a₂ :=
            LinearMap.congr_fun (HopfAlgebra.counit_comp_antipode (R := k) (A := A)) a₂
          simp [TensorProduct.lid_tmul, TensorProduct.rid_tmul, hεS, mul_comm]
        have := LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) x)
        simp only [LinearMap.comp_apply] at this
        change (TensorProduct.lid k k).toLinearMap _ = _
        rw [this]
        have hco : (TensorProduct.rid k A).toLinearMap ((Coalgebra.counit (R := k)).lTensor A (Coalgebra.comul (R := k) x)) = x := by
          have hc := LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := k) (A := A)) x
          simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at hc
          rw [hc]; simp
        rw [hco]; rfl
      rw [ht1, ht2] at h1
      exact eq_neg_of_add_eq_zero_left h1.symm
    -- Now apply the same Leibniz expansion to `ψ a`!
    have hleib : ∀ z : A ⊗[k] A,
        D ((Algebra.TensorProduct.lmul' k) z) =
          (TensorProduct.lid k k) (TensorProduct.map (Coalgebra.counit (R := k)) D.toLinearMap z) +
          (TensorProduct.lid k k) (TensorProduct.map D.toLinearMap (Coalgebra.counit (R := k)) z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul x₁ x₂ =>
        simp only [Algebra.TensorProduct.lmul'_apply_tmul, D.apply_mul, TensorProduct.map_tmul,
          TensorProduct.lid_tmul, smul_eq_mul]
        change _ = _ * D x₂ + D x₁ * _
        ring
      | add u v hu hv => simp only [map_add, hu, hv]; ring
    change D ((Algebra.TensorProduct.lmul' k)
      ((Algebra.TensorProduct.map (AlgHom.id k A)
        ((conjAlgEquiv t).toAlgHom.comp (HopfAlgebra.antipodeAlgHom k A)))
        (Coalgebra.comul (R := k) a))) = _
    rw [hleib]
    have hε_conj : ∀ x : A, Coalgebra.counit (R := k) (conjAlgEquiv t x) = Coalgebra.counit (R := k) x :=
      fun x => AlgHom.congr_fun (counit_comp_conjAlgEquiv t) x
    have ht1 : (TensorProduct.lid k k)
        (TensorProduct.map (Coalgebra.counit (R := k)) D.toLinearMap
          ((Algebra.TensorProduct.map (AlgHom.id k A)
            ((conjAlgEquiv t).toAlgHom.comp (HopfAlgebra.antipodeAlgHom k A)))
            (Coalgebra.comul (R := k) a))) = -D (conjAlgEquiv t a) := by
      have hcomp : (TensorProduct.lid k k).toLinearMap ∘ₗ
          TensorProduct.map (Coalgebra.counit (R := k)) D.toLinearMap ∘ₗ
          (Algebra.TensorProduct.map (AlgHom.id k A)
            ((conjAlgEquiv t).toAlgHom.comp (HopfAlgebra.antipodeAlgHom k A))).toLinearMap =
          (D.toLinearMap ∘ₗ (conjAlgEquiv t).toLinearMap ∘ₗ HopfAlgebra.antipode k) ∘ₗ
            (TensorProduct.lid k A).toLinearMap ∘ₗ (Coalgebra.counit (R := k)).rTensor A := by
        apply TensorProduct.ext'; intro a₁ a₂
        simp [TensorProduct.lid_tmul, map_smul, smul_eq_mul]
      have := LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) a)
      simp only [LinearMap.comp_apply] at this
      change (TensorProduct.lid k k).toLinearMap (TensorProduct.map (Coalgebra.counit (R := k)) D.toLinearMap
        ((Algebra.TensorProduct.map (AlgHom.id k A)
          ((conjAlgEquiv t).toAlgHom.comp (HopfAlgebra.antipodeAlgHom k A))).toLinearMap
          (Coalgebra.comul (R := k) a))) = _
      rw [this]
      have hco : (TensorProduct.lid k A).toLinearMap ((Coalgebra.counit (R := k)).rTensor A (Coalgebra.comul (R := k) a)) = a := by
        have hc := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := A)) a
        simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at hc
        rw [hc]; simp
      rw [hco]
      change D (conjAlgEquiv t (HopfAlgebra.antipode k a)) = -D (conjAlgEquiv t a)
      rw [hant a, hD_ant]
    have ht2 : (TensorProduct.lid k k)
        (TensorProduct.map D.toLinearMap (Coalgebra.counit (R := k))
          ((Algebra.TensorProduct.map (AlgHom.id k A)
            ((conjAlgEquiv t).toAlgHom.comp (HopfAlgebra.antipodeAlgHom k A)))
            (Coalgebra.comul (R := k) a))) = D a := by
      have hcomp : (TensorProduct.lid k k).toLinearMap ∘ₗ
          TensorProduct.map D.toLinearMap (Coalgebra.counit (R := k)) ∘ₗ
          (Algebra.TensorProduct.map (AlgHom.id k A)
            ((conjAlgEquiv t).toAlgHom.comp (HopfAlgebra.antipodeAlgHom k A))).toLinearMap =
          D.toLinearMap ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ
            (Coalgebra.counit (R := k)).lTensor A := by
        apply TensorProduct.ext'; intro a₁ a₂
        have hεS : Coalgebra.counit (R := k) (HopfAlgebra.antipode k a₂) = Coalgebra.counit (R := k) a₂ :=
          LinearMap.congr_fun (HopfAlgebra.counit_comp_antipode (R := k) (A := A)) a₂
        simp [TensorProduct.lid_tmul, TensorProduct.rid_tmul, hε_conj, hεS, mul_comm]
      have := LinearMap.congr_fun hcomp (Coalgebra.comul (R := k) a)
      simp only [LinearMap.comp_apply] at this
      change (TensorProduct.lid k k).toLinearMap (TensorProduct.map D.toLinearMap (Coalgebra.counit (R := k))
        ((Algebra.TensorProduct.map (AlgHom.id k A)
          ((conjAlgEquiv t).toAlgHom.comp (HopfAlgebra.antipodeAlgHom k A))).toLinearMap
          (Coalgebra.comul (R := k) a))) = _
      rw [this]
      have hco : (TensorProduct.rid k A).toLinearMap ((Coalgebra.counit (R := k)).lTensor A (Coalgebra.comul (R := k) a)) = a := by
        have hc := LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := k) (A := A)) a
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at hc
        rw [hc]; simp
      rw [hco]; rfl
    rw [ht1, ht2, neg_add_eq_sub]
  -- Now for any `D ∈ pdWeightSpace I hT α`: `D` has weight `y α` under `c`, so `D (conjAlgEquiv t a) = lam^(y α) * D a`!
  intro D hD a ha
  have hD_self : torusWeightProj I hT α D = D := (mem_pdWeightSpace_iff I hT α D).mp hD
  have hother : ∀ m : ℤ, m ≠ y α → pdWeightProj c m D = 0 := by
    intro m hm
    obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT
    rw [← torusWeightProj_sum I hT hS (pdWeightProj c m D)]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [torusWeightProj_pdWeightProj I hT c hc β m D]
    split_ifs with hβ
    · have hβα : β ≠ α := fun h => hm (by rw [← hβ, h, hcy])
      rw [← hD_self, torusWeightProj_comp, if_neg hβα]
    · rfl
  have hD_conj : D (conjAlgEquiv t a) = (lam : k) ^ (y α) * D a := by
    have hsum_a : a = ∑ m ∈ (diagUnivOrbit (M := ULift.{u} ℤ) (cocharULift c) a).coeff.support,
        dynCoeff k c m.down a := by
      have h := (diagConjCoeff_sum (M := ULift.{u} ℤ) (cocharULift c) a).symm
      refine h.trans (Finset.sum_congr rfl fun m _ => ?_)
      exact (dynCoeff_eq_diagConjCoeff (k := k) c m.down a).symm
    conv_lhs => rw [hsum_a]
    rw [map_sum, map_sum]
    have hterm : ∀ m ∈ (diagUnivOrbit (M := ULift.{u} ℤ) (cocharULift c) a).coeff.support,
        D (conjAlgEquiv t (dynCoeff k c m.down a)) =
        (lam : k) ^ (y α) * D (dynCoeff k c m.down a) := by
      intro m _
      rw [conjAlgEquiv_cocharEval_dynCoeff, map_smul, smul_eq_mul]
      by_cases hm : m.down = y α
      · rw [hm]
      · have h0 : D (dynCoeff k c m.down a) = 0 := by
          have := congrArg (fun F : PointDerivation k A => F a) (hother m.down hm)
          rw [pdWeightProj_apply] at this
          exact this
        rw [h0, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum, ← hsum_a]
  have h0 : D (ψ a) = 0 := by rw [hψ_zero a ha, map_zero]
  rw [hD_psi D a, hD_conj] at h0
  have hfac : (1 - (lam : k) ^ (y α)) * D a = 0 := by linear_combination h0
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hlam.symm)

/-! #### Maximal torus `T' ≤ T` of `[H, H]` and comparison of root data -/

/-- For a connected reductive group `H = Spec A` with maximal torus `T = Spec (A ⧸ I)`, there exists
a maximal torus `T' = Spec ((A ⧸ derivedIdeal k A) ⧸ I')` of `[H, H]` contained in `T`
(i.e. `I ≤ Ideal.comap (Ideal.Quotient.mk (derivedIdeal k A)) I'`). -/
theorem exists_maxTorus_derived_le (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsMaxTorusIdeal k A I) :
    ∃ (I' : Ideal (A ⧸ derivedIdeal k A)),
      IsMaxTorusIdeal k (A ⧸ derivedIdeal k A) I' ∧
      I ≤ Ideal.comap (Ideal.Quotient.mk (derivedIdeal k A)) I' := by
  let D := derivedIdeal k A
  let B := A ⧸ D
  haveI : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k D) Ideal.Quotient.mk_surjective
  obtain ⟨I₁, hI₁⟩ := exists_isMaxTorusIdeal (k := k) B
  haveI := hI₁.isHopfIdeal
  haveI := hI₁.isDomain
  let J₁ : Ideal A := Ideal.comap (Ideal.Quotient.mk D) I₁
  haveI : J₁.IsHopfIdeal k := isHopfIdeal_comap_mk D I₁
  let e₁ : (A ⧸ J₁) ≃ₐc[k] (B ⧸ I₁) := quotComapBialgEquiv D I₁
  haveI : IsDomain (A ⧸ J₁) :=
    Function.Injective.isDomain e₁.toAlgEquiv.toRingEquiv.toRingHom e₁.injective
  have hJ₁_tor : IsTorus k ((Spec ↧(A ⧸ J₁)).asOver (Spec ↧k)) :=
    isTorus_of_bialgEquiv e₁ hI₁.isTorus
  -- Enlarge `J₁` to a maximal torus `I₂` of `H`, then conjugate `I₂` to `I`!
  obtain ⟨I₂, hI₂_hopf, hI₂_dom, hI₂_tor, hI₂_le, hI₂_max⟩ := exists_maximalTorus_le J₁ hJ₁_tor
  obtain ⟨g, hg⟩ := maximalTori_conjugate I hT.isTorus hT.forall_eq I₂ hI₂_tor hI₂_max
  -- Conjugate `I₁` by `derivedConjEquiv g`!
  let I' : Ideal B := Ideal.comap (derivedConjEquiv g).toAlgEquiv.toRingEquiv.toRingHom I₁
  have hI'_eq : Ideal.comap (Ideal.Quotient.mk D) I' = Ideal.comap (conjAlgEquiv g).toRingHom J₁ := by
    ext a; rfl
  let φ' : B →ₐc[k] (B ⧸ I₁) :=
    (Bialgebra.Quotient.mkBialgHom (R := k) I₁).comp (derivedConjEquiv g).toBialgHom
  have hker' : RingHom.ker φ'.toAlgHom.toRingHom = I' := by ext z; exact Ideal.Quotient.eq_zero_iff_mem
  haveI : I'.IsHopfIdeal k := hker' ▸ isHopfIdeal_ker_bialgHom φ'
  let e' : (B ⧸ I') ≃ₐc[k] (B ⧸ I₁) :=
    quotBialgEquivOfKerEq φ' (Ideal.Quotient.mk_surjective.comp (derivedConjEquiv g).surjective) I' hker'
  haveI : IsDomain (B ⧸ I') :=
    Function.Injective.isDomain e'.toAlgEquiv.toRingEquiv.toRingHom e'.injective
  have hI'_tor : IsTorus k ((Spec ↧(B ⧸ I')).asOver (Spec ↧k)) :=
    isTorus_of_bialgEquiv e' hI₁.isTorus
  have hI'_max : IsMaxTorusIdeal k B I' := by
    refine (isMaxTorusIdeal_iff I').mpr ⟨hI'_tor, fun K _ _ hK_tor hKI' => ?_⟩
    -- Pull `K` back via `(derivedConjEquiv g).symm` to get a torus `K₁ ≤ I₁`!
    let K₁ : Ideal B := Ideal.comap (derivedConjEquiv g).symm.toAlgEquiv.toRingEquiv.toRingHom K
    let ψ : B →ₐc[k] (B ⧸ K) :=
      (Bialgebra.Quotient.mkBialgHom (R := k) K).comp (derivedConjEquiv g).symm.toBialgHom
    have hkerK : RingHom.ker ψ.toAlgHom.toRingHom = K₁ := by ext z; exact Ideal.Quotient.eq_zero_iff_mem
    haveI : K₁.IsHopfIdeal k := hkerK ▸ isHopfIdeal_ker_bialgHom ψ
    let eK₁ : (B ⧸ K₁) ≃ₐc[k] (B ⧸ K) :=
      quotBialgEquivOfKerEq ψ (Ideal.Quotient.mk_surjective.comp (derivedConjEquiv g).symm.surjective) K₁ hkerK
    haveI : IsDomain (B ⧸ K₁) :=
      Function.Injective.isDomain eK₁.toAlgEquiv.toRingEquiv.toRingHom eK₁.injective
    have hK₁_le : K₁ ≤ I₁ := fun z hz => by
      have := hKI' hz
      change (derivedConjEquiv g) ((derivedConjEquiv g).symm z) ∈ I₁ at this
      rwa [BialgEquiv.apply_symm_apply] at this
    have hK₁_eq : K₁ = I₁ := hI₁.forall_eq K₁ (isTorus_of_bialgEquiv eK₁ hK_tor) hK₁_le
    apply le_antisymm hKI'
    intro z hz
    have h1 : (derivedConjEquiv g) z ∈ K₁ := hK₁_eq ▸ hz
    change (derivedConjEquiv g).symm ((derivedConjEquiv g) z) ∈ K at h1
    rwa [BialgEquiv.symm_apply_apply] at h1
  refine ⟨I', hI'_max, ?_⟩
  intro a ha
  have ha2 : a ∈ Ideal.comap (conjAlgEquiv g).toRingHom I₂ := by
    rw [hg]; exact ha
  exact hI₂_le ha2

/-- Restriction of characters `X(T) →+ X(T')` for a maximal torus `T' = Spec ((A ⧸ D) ⧸ I')` of
`[H, H]` contained in `T = Spec (A ⧸ I)`. -/
noncomputable def derivedCharRes (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (I' : Ideal (A ⧸ derivedIdeal k A)) [I'.IsHopfIdeal k] [IsDomain ((A ⧸ derivedIdeal k A) ⧸ I')]
    (hle : I ≤ Ideal.comap (Ideal.Quotient.mk (derivedIdeal k A)) I') :
    CharLattice k I →+ CharLattice k I' :=
  let D := derivedIdeal k A
  let φ : (A ⧸ I) →ₐc[k] ((A ⧸ D) ⧸ I') :=
    quotLiftBialgHom I ((Bialgebra.Quotient.mkBialgHom (R := k) I').comp
      (Bialgebra.Quotient.mkBialgHom (R := k) D))
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))
  { toFun := fun x => Additive.ofMul (groupLikeMap φ (Additive.toMul x))
    map_zero' := congrArg Additive.ofMul (map_one (groupLikeMap φ))
    map_add' := fun x y => congrArg Additive.ofMul (map_mul (groupLikeMap φ) _ _) }

lemma derivedCharRes_surjective (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (I' : Ideal (A ⧸ derivedIdeal k A)) [I'.IsHopfIdeal k] [IsDomain ((A ⧸ derivedIdeal k A) ⧸ I')]
    (hT' : IsTorus k ((Spec ↧((A ⧸ derivedIdeal k A) ⧸ I')).asOver (Spec ↧k)))
    (hle : I ≤ Ideal.comap (Ideal.Quotient.mk (derivedIdeal k A)) I') :
    Function.Surjective (derivedCharRes I I' hle) := by
  classical
  let D := derivedIdeal k A
  let φ : (A ⧸ I) →ₐc[k] ((A ⧸ D) ⧸ I') :=
    quotLiftBialgHom I ((Bialgebra.Quotient.mkBialgHom (R := k) I').comp
      (Bialgebra.Quotient.mkBialgHom (R := k) D))
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))
  have hφ_surj : Function.Surjective φ := fun z => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨Ideal.Quotient.mk I a, rfl⟩
  -- Compare `torusCharEquiv I' hT' ∘ φ` with `mapDomain (derivedCharRes) ∘ torusCharEquiv I hT`!
  have hcomp : (torusCharEquiv I' hT').toAlgEquiv.toAlgHom.comp φ.toAlgHom =
      (AddMonoidAlgebra.mapDomainAlgHom k k (derivedCharRes I I' hle)).comp
        (torusCharEquiv I hT).toAlgEquiv.toAlgHom := by
    apply algHom_ext_groupLike (M := CharLattice k I) (torusCharEquiv I hT)
    intro x
    change torusCharEquiv I' hT' (φ x.val) =
      AddMonoidAlgebra.mapDomainAlgHom k k (derivedCharRes I I' hle) (torusCharEquiv I hT x.val)
    rw [← groupLikeMap_val φ x, torusCharEquiv_groupLike, torusCharEquiv_groupLike,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  intro y
  obtain ⟨u, hu⟩ := ((torusCharEquiv I' hT').surjective.comp hφ_surj) (AddMonoidAlgebra.single y (1 : k))
  change torusCharEquiv I' hT' (φ u) = AddMonoidAlgebra.single y (1 : k) at hu
  have h1 := AlgHom.congr_fun hcomp u
  change torusCharEquiv I' hT' (φ u) =
    AddMonoidAlgebra.mapDomainAlgHom k k (derivedCharRes I I' hle) (torusCharEquiv I hT u) at h1
  rw [hu] at h1
  set w := torusCharEquiv I hT u
  rw [addMonoidAlgebra_as_sum w, map_sum] at h1
  have hc := congrArg (fun f : AddMonoidAlgebra k (CharLattice k I') => f.coeff y) h1
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_sum,
    finsupp_sum_apply] at hc
  by_contra hnone
  push_neg at hnone
  have h0 : ∑ x ∈ w.coeff.support,
      (AddMonoidAlgebra.mapDomainAlgHom k k (derivedCharRes I I' hle)
        (AddMonoidAlgebra.single x (w.coeff x))).coeff y = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm (hnone x))]
  exact one_ne_zero (hc.trans h0)

/-- Compatibility of `torusChar I' hT'` (composed with `mk D`) with `derivedCharRes`. -/
lemma torusChar_derived_comp_mk (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (I' : Ideal (A ⧸ derivedIdeal k A)) [I'.IsHopfIdeal k] [IsDomain ((A ⧸ derivedIdeal k A) ⧸ I')]
    (hT' : IsTorus k ((Spec ↧((A ⧸ derivedIdeal k A) ⧸ I')).asOver (Spec ↧k)))
    (hle : I ≤ Ideal.comap (Ideal.Quotient.mk (derivedIdeal k A)) I') (a : A) :
    torusChar I' hT' (Ideal.Quotient.mk (derivedIdeal k A) a) =
      AddMonoidAlgebra.mapDomainAlgHom k k (derivedCharRes I I' hle) (torusChar I hT a) := by
  let D := derivedIdeal k A
  let φ : (A ⧸ I) →ₐc[k] ((A ⧸ D) ⧸ I') :=
    quotLiftBialgHom I ((Bialgebra.Quotient.mkBialgHom (R := k) I').comp
      (Bialgebra.Quotient.mkBialgHom (R := k) D))
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hle hx))
  have hcomp : (torusCharEquiv I' hT').toAlgEquiv.toAlgHom.comp φ.toAlgHom =
      (AddMonoidAlgebra.mapDomainAlgHom k k (derivedCharRes I I' hle)).comp
        (torusCharEquiv I hT).toAlgEquiv.toAlgHom := by
    apply algHom_ext_groupLike (M := CharLattice k I) (torusCharEquiv I hT)
    intro x
    change torusCharEquiv I' hT' (φ x.val) =
      AddMonoidAlgebra.mapDomainAlgHom k k (derivedCharRes I I' hle) (torusCharEquiv I hT x.val)
    rw [← groupLikeMap_val φ x, torusCharEquiv_groupLike, torusCharEquiv_groupLike,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  exact AlgHom.congr_fun hcomp (Ideal.Quotient.mk I a)

/-- **Miracles A & B**: `derivedCharRes` maps `rootSet I hT` **bijectively** onto `rootSet I' hT'`. -/
theorem derivedCharRes_bijOn_rootSet (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (I' : Ideal (A ⧸ derivedIdeal k A)) [I'.IsHopfIdeal k] [IsDomain ((A ⧸ derivedIdeal k A) ⧸ I')]
    (hT' : IsMaxTorusIdeal k (A ⧸ derivedIdeal k A) I')
    (hle : I ≤ Ideal.comap (Ideal.Quotient.mk (derivedIdeal k A)) I') :
    Set.BijOn (derivedCharRes I I' hle) (rootSet I hT.isTorus) (rootSet I' hT'.isTorus) := by
  classical
  let D := derivedIdeal k A
  let B := A ⧸ D
  haveI : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k D) Ideal.Quotient.mk_surjective
  have hredB : IsReductive k ((Spec ↧B).asOver (Spec ↧k)) := isReductive_derivedSubgroup hred
  let res := derivedCharRes I I' hle
  let φ' : A →ₐc[k] AddMonoidAlgebra k (CharLattice k I') :=
    (torusChar I' hT'.isTorus).comp (Bialgebra.Quotient.mkBialgHom (R := k) D)
  have hφ'_eq : ∀ a : A, φ' a = AddMonoidAlgebra.mapDomainAlgHom k k res (torusChar I hT.isTorus a) :=
    torusChar_derived_comp_mk I hT.isTorus I' hT'.isTorus hle
  -- Compatibility of `pdRestrict D` with `torusWeightProj`!
  have hpd_comp : ∀ (β : CharLattice k I') (E : PointDerivation k (A ⧸ D)),
      pdRestrict D (torusWeightProj I' hT'.isTorus β E) =
        pdDiagWeightProj (M := CharLattice k I') φ' β (pdRestrict D E) := by
    intro β E; ext a
    change E (diagConjCoeff (M := CharLattice k I') (torusChar I' hT'.isTorus) β
      (Bialgebra.Quotient.mkBialgHom (R := k) D a)) =
      E (Bialgebra.Quotient.mkBialgHom (R := k) D (diagConjCoeff (M := CharLattice k I') φ' β a))
    rw [← map_diagConjCoeff_comp (M := CharLattice k I') (Bialgebra.Quotient.mkBialgHom (R := k) D)
      (torusChar I' hT'.isTorus) β a]
  have hpd_zero : pdRestrict (k := k) D 0 = 0 := PointDerivation.ext fun _ => rfl
  have hpd_smul : ∀ (c : k) (E : PointDerivation k (A ⧸ D)), pdRestrict D (c • E) = c • pdRestrict D E :=
    fun _ _ => PointDerivation.ext fun _ => rfl
  have hpd_inj : Function.Injective (pdRestrict (k := k) D) := by
    intro E₁ E₂ h; ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg (fun F : PointDerivation k A => F a) h
  -- For any `D_v = pdRestrict D E ∈ pdWeightSpace I hT α`, `E ∈ pdWeightSpace I' hT' (res α)`!
  have hlift_wt : ∀ (α : CharLattice k I) (E : PointDerivation k (A ⧸ D)),
      pdRestrict D E ∈ pdWeightSpace I hT.isTorus α →
      E ∈ pdWeightSpace I' hT'.isTorus (res α) := by
    intro α E hE
    have hE_self : torusWeightProj I hT.isTorus α (pdRestrict D E) = pdRestrict D E :=
      (mem_pdWeightSpace_iff I hT.isTorus α _).mp hE
    rw [mem_pdWeightSpace_iff]
    obtain ⟨S', hS'⟩ := exists_finset_torusWeightProj_eq_zero I' hT'.isTorus
    have hother : ∀ β : CharLattice k I', β ≠ res α → torusWeightProj I' hT'.isTorus β E = 0 := by
      intro β hβ
      apply hpd_inj; rw [hpd_zero, hpd_comp]
      obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT.isTorus
      rw [← torusWeightProj_sum I hT.isTorus hS (pdDiagWeightProj (M := CharLattice k I') φ' β (pdRestrict D E))]
      refine Finset.sum_eq_zero fun ν _ => ?_
      change pdDiagWeightProj (M := CharLattice k I) (torusChar I hT.isTorus) ν
        (pdDiagWeightProj (M := CharLattice k I') φ' β (pdRestrict D E)) = 0
      rw [pdDiagWeightProj_mapDomain_comp (M := CharLattice k I) (N := CharLattice k I')
        (torusChar I hT.isTorus) res φ' hφ'_eq ν β (pdRestrict D E)]
      split_ifs with hν
      · have hνα : ν ≠ α := fun h => hβ (by rw [← hν, h])
        change torusWeightProj I hT.isTorus ν (pdRestrict D E) = 0
        rw [← hE_self, torusWeightProj_comp, if_neg hνα]
      · rfl
    have hsum := torusWeightProj_sum I' hT'.isTorus hS' E
    conv_rhs => rw [← hsum]
    by_cases hrS : res α ∈ S'
    · rw [Finset.sum_eq_single (res α) (fun β _ hβ => hother β hβ) (fun h => absurd hrS h)]
    · rw [hS' E (res α) hrS]
      exact (Finset.sum_eq_zero fun β hβ => hother β (fun h => hrS (h ▸ hβ))).symm
  -- Step 1: `MapsTo`: for every `α ∈ rootSet I hT`, `res α ∈ rootSet I' hT'`!
  have hmaps : Set.MapsTo res (rootSet I hT.isTorus) (rootSet I' hT'.isTorus) := by
    intro α hα
    obtain ⟨Dv, hDv, hDv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
    have hkillD : Dv ∈ pointDerivationKill D :=
      pdWeightSpace_le_pointDerivationKill_derivedIdeal I hT.isTorus hα hDv
    -- Lift `Dv` to `E : PointDerivation k (A ⧸ D)` with `pdRestrict D E = Dv`!
    let E : PointDerivation k (A ⧸ D) :=
      { toLinearMap := Submodule.liftQ (D.restrictScalars k) Dv.toLinearMap hkillD
        leibniz := fun z₁ z₂ => by
          obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
          obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
          change Dv (a₁ * a₂) = Coalgebra.counit (R := k) (Ideal.Quotient.mk D a₁) * Dv a₂ +
            Dv a₁ * Coalgebra.counit (R := k) (Ideal.Quotient.mk D a₂)
          rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
          exact Dv.apply_mul a₁ a₂ }
    have hE_eq : pdRestrict D E = Dv := PointDerivation.ext fun a => rfl
    have hE_ne : E ≠ 0 := fun h0 => hDv0 (by rw [← hE_eq, h0, hpd_zero])
    have hE_wt : E ∈ pdWeightSpace I' hT'.isTorus (res α) := hlift_wt α E (hE_eq.symm ▸ hDv)
    refine ⟨?_, fun hbot => hE_ne ((Submodule.mem_bot k).mp (hbot ▸ hE_wt))⟩
    -- Prove `res α ≠ 0`!
    intro hres0
    rw [hres0, pdWeightSpace_zero_of_isReductive I' hredB hT'] at hE_wt
    -- So `E` kills `I'`, hence `Dv = pdRestrict D E` kills `I` (since `I ≤ comap (mk D) I'`)!
    have hDv_zero : Dv ∈ pdWeightSpace I hT.isTorus 0 := by
      rw [pdWeightSpace_zero_of_isReductive I hred hT]
      intro a ha
      exact hE_wt (Ideal.Quotient.mk D a) (hle ha)
    have hdisj := (iSupIndep_pdWeightSpace I hT.isTorus).pairwiseDisjoint hα.1
    exact hDv0 ((Submodule.mem_bot k).mp (hdisj.le_bot ⟨hDv, hDv_zero⟩))
  -- Step 2: `SurjOn`: every `β ∈ rootSet I' hT'` is `res α` for some `α ∈ rootSet I hT`!
  have hsurj : Set.SurjOn res (rootSet I hT.isTorus) (rootSet I' hT'.isTorus) := by
    intro β hβ
    obtain ⟨E, hE, hE0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ.2
    have hE_self : torusWeightProj I' hT'.isTorus β E = E :=
      (mem_pdWeightSpace_iff I' hT'.isTorus β E).mp hE
    obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT.isTorus
    have hsum := torusWeightProj_sum I hT.isTorus hS (pdRestrict D E)
    have hex : ∃ α ∈ S, torusWeightProj I hT.isTorus α (pdRestrict D E) ≠ 0 := by
      by_contra hall; push_neg at hall
      have h0 : pdRestrict D E = 0 := by rw [← hsum]; exact Finset.sum_eq_zero hall
      exact hE0 (hpd_inj (h0.trans hpd_zero.symm))
    obtain ⟨α, _, hα_ne⟩ := hex
    have hres_eq : res α = β := by
      by_contra hne
      apply hα_ne
      rw [← hE_self, hpd_comp]
      change pdDiagWeightProj (M := CharLattice k I) (torusChar I hT.isTorus) α
        (pdDiagWeightProj (M := CharLattice k I') φ' β (pdRestrict D E)) = 0
      rw [pdDiagWeightProj_mapDomain_comp (M := CharLattice k I) (N := CharLattice k I')
        (torusChar I hT.isTorus) res φ' hφ'_eq α β (pdRestrict D E), if_neg hne]
    have hα_ne0 : α ≠ 0 := fun h0 => hβ.1 (by rw [← hres_eq, h0, map_zero])
    refine ⟨α, ⟨hα_ne0, fun hbot => hα_ne ((Submodule.mem_bot k).mp
      (hbot ▸ torusWeightProj_mem_pdWeightSpace I hT.isTorus α (pdRestrict D E)))⟩, hres_eq⟩
  -- Step 3: `InjOn`: by 1-dimensionality of root spaces!
  have hinj : Set.InjOn res (rootSet I hT.isTorus) := by
    intro α₁ hα₁ α₂ hα₂ hres_eq
    by_contra hne
    obtain ⟨D₁, hD₁, hD₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα₁.2
    obtain ⟨D₂, hD₂, hD₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα₂.2
    have hk₁ : D₁ ∈ pointDerivationKill D :=
      pdWeightSpace_le_pointDerivationKill_derivedIdeal I hT.isTorus hα₁ hD₁
    have hk₂ : D₂ ∈ pointDerivationKill D :=
      pdWeightSpace_le_pointDerivationKill_derivedIdeal I hT.isTorus hα₂ hD₂
    let mkE : (Dv : PointDerivation k A) → Dv ∈ pointDerivationKill D → PointDerivation k B :=
      fun Dv hDv =>
        { toLinearMap := Submodule.liftQ (D.restrictScalars k) Dv.toLinearMap hDv
          leibniz := fun z₁ z₂ => by
            obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
            obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
            change Dv (a₁ * a₂) = Coalgebra.counit (R := k) (Ideal.Quotient.mk D a₁) * Dv a₂ +
              Dv a₁ * Coalgebra.counit (R := k) (Ideal.Quotient.mk D a₂)
            rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
            exact Dv.apply_mul a₁ a₂ }
    let E₁ := mkE D₁ hk₁
    let E₂ := mkE D₂ hk₂
    have hE₁_eq : pdRestrict D E₁ = D₁ := PointDerivation.ext fun _ => rfl
    have hE₂_eq : pdRestrict D E₂ = D₂ := PointDerivation.ext fun _ => rfl
    have hE₁_mem : E₁ ∈ pdWeightSpace I' hT'.isTorus (res α₁) := hlift_wt α₁ E₁ (hE₁_eq.symm ▸ hD₁)
    have hE₂_mem : E₂ ∈ pdWeightSpace I' hT'.isTorus (res α₁) :=
      hres_eq ▸ hlift_wt α₂ E₂ (hE₂_eq.symm ▸ hD₂)
    have hdim1 : Module.finrank k (pdWeightSpace I' hT'.isTorus (res α₁)) = 1 :=
      finrank_pdWeightSpace_eq_one_of_mem_rootSet I' hredB hT' (res α₁) (hmaps hα₁)
    haveI : FiniteDimensional k (pdWeightSpace I' hT'.isTorus (res α₁)) :=
      Module.finite_of_finrank_pos (by omega)
    have hE₁_ne : (⟨E₁, hE₁_mem⟩ : pdWeightSpace I' hT'.isTorus (res α₁)) ≠ 0 :=
      fun h0 => hD₁0 (by
        have hE10 : E₁ = 0 := congrArg Subtype.val h0
        rw [← hE₁_eq, hE10, hpd_zero])
    -- In a 1-dimensional space, `E₂ = c • E₁` for some `c : k`!
    have hspan_top : Submodule.span k {(⟨E₁, hE₁_mem⟩ : pdWeightSpace I' hT'.isTorus (res α₁))} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_singleton hE₁_ne, hdim1])
    have hmem_span : (⟨E₂, hE₂_mem⟩ : pdWeightSpace I' hT'.isTorus (res α₁)) ∈
        Submodule.span k {⟨E₁, hE₁_mem⟩} := hspan_top ▸ trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
    have hD2_eq : D₂ = c • D₁ := by
      have hE2_eq_c : E₂ = c • E₁ := (congrArg Subtype.val hc).symm
      rw [← hE₂_eq, ← hE₁_eq, hE2_eq_c, hpd_smul]
    have hdisj := (iSupIndep_pdWeightSpace I hT.isTorus).pairwiseDisjoint (Ne.symm hne)
    have hD2_in1 : D₂ ∈ pdWeightSpace I hT.isTorus α₁ := hD2_eq ▸ Submodule.smul_mem _ c hD₁
    exact hD₂0 ((Submodule.mem_bot k).mp (hdisj.le_bot ⟨hD₂, hD2_in1⟩))
  exact ⟨hmaps, hinj, hsurj⟩

/-- **Centralizer of `T'` in `H` is `T`**: `centralizerIdeal k A (comap (mk D) I') = I`. -/
lemma centralizerIdeal_derivedMaxTorus_eq (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (I' : Ideal (A ⧸ derivedIdeal k A)) [I'.IsHopfIdeal k] [IsDomain ((A ⧸ derivedIdeal k A) ⧸ I')]
    (hT' : IsMaxTorusIdeal k (A ⧸ derivedIdeal k A) I')
    (hle : I ≤ Ideal.comap (Ideal.Quotient.mk (derivedIdeal k A)) I') :
    centralizerIdeal k A (Ideal.comap (Ideal.Quotient.mk (derivedIdeal k A)) I') = I := by
  classical
  let D := derivedIdeal k A
  let J' : Ideal A := Ideal.comap (Ideal.Quotient.mk D) I'
  haveI : J'.IsHopfIdeal k := isHopfIdeal_comap_mk D I'
  let eJ' : (A ⧸ J') ≃ₐc[k] ((A ⧸ D) ⧸ I') := quotComapBialgEquiv D I'
  haveI : IsDomain (A ⧸ J') :=
    Function.Injective.isDomain eJ'.toAlgEquiv.toRingEquiv.toRingHom eJ'.injective
  have hJ'_tor : IsTorus k ((Spec ↧(A ⧸ J')).asOver (Spec ↧k)) :=
    isTorus_of_bialgEquiv eJ' hT'.isTorus
  let C : Ideal A := centralizerIdeal k A J'
  have hC_dom_red := isReductive_centralizer_of_isTorus hred J' hJ'_tor
  haveI : IsDomain (A ⧸ C) := hC_dom_red.1
  haveI : Algebra.FiniteType k (A ⧸ C) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k C) Ideal.Quotient.mk_surjective
  have hC_red : IsReductive k ((Spec ↧(A ⧸ C)).asOver (Spec ↧k)) := hC_dom_red.2
  -- First, `C ≤ I` (since `T` is commutative and `T' ≤ T`, every `R`-point of `T` centralizes `T'`)!
  have hCI : C ≤ I := by
    have hkill : KillsIdeal k A C (WithConv.toConv (Ideal.Quotient.mkₐ k I)) := by
      rw [killsIdeal_centralizerIdeal_iff]
      intro T' _ _ ψ h hh
      -- Both `ψ ∘ mk I` and `h` factor through `A ⧸ I` (`T` is commutative, since `A ⧸ I ≃ k[X(T)]`)!
      have hcomm : ∀ x y : WithConv ((A ⧸ I) →ₐ[k] T'), x * y = y * x := by
        intro x y
        let eI := torusCharEquiv I hT.isTorus
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
        obtain ⟨w, rfl⟩ := eI.symm.surjective z
        have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv
          (mul_comm (pointsPullHom eI.symm.toBialgHom T' x)
            (pointsPullHom eI.symm.toBialgHom T' y))) w
        rw [← map_mul, ← map_mul] at h1
        exact h1
      have hhI : KillsIdeal k A I h := fun a ha => hh a (hle ha)
      let xI : WithConv ((A ⧸ I) →ₐ[k] T') := WithConv.toConv (ψ.comp (AlgHom.id k (A ⧸ I)))
      let hI : WithConv ((A ⧸ I) →ₐ[k] T') := WithConv.toConv (Ideal.Quotient.liftₐ I h.ofConv hhI)
      have hx_eq : WithConv.toConv (ψ.comp (Ideal.Quotient.mkₐ k I)) =
          pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) I) T' xI := rfl
      have hh_eq : h = pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) I) T' hI := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
      rw [hx_eq, hh_eq, ← map_inv, ← map_mul, ← map_mul, hcomm xI hI, mul_inv_cancel_right]
    intro a ha; exact Ideal.Quotient.eq_zero_iff_mem.mp (hkill a ha)
  -- Let `I_C := Ideal.map (Ideal.Quotient.mk C) I` be the maximal torus `T` inside `C_H(T')`!
  obtain ⟨hIC_hopf, eIC, heIC⟩ := map_mk_hopfIdeal_properties (k := k) C I hCI
  let I_C : Ideal (A ⧸ C) := Ideal.map (Ideal.Quotient.mk C) I
  haveI : I_C.IsHopfIdeal k := hIC_hopf
  haveI : IsDomain ((A ⧸ C) ⧸ I_C) :=
    Function.Injective.isDomain eIC.toAlgEquiv.toRingEquiv.toRingHom eIC.injective
  have hIC_max : IsMaxTorusIdeal k (A ⧸ C) I_C := IsMaxTorusIdeal.map_mk C hT hCI
  -- Show `rootSet I_C hIC_max.isTorus = ∅`!
  have hno_roots : rootSet I_C hIC_max.isTorus = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro ν hν
    obtain ⟨E, hE, hE0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν.2
    -- Under `eIC : (A ⧸ C) ⧸ I_C ≃ A ⧸ I`, `ν` corresponds to a nonzero `α : CharLattice k I`
    -- and `pdRestrict C E ∈ pdWeightSpace I hT α`!
    let eChar : CharLattice k I_C ≃+ CharLattice k I :=
      MulEquiv.toAdditive (groupLikeMulEquiv eIC)
    have hcomp_char : ∀ a : A,
        torusChar I_C hIC_max.isTorus (Ideal.Quotient.mk C a) =
        AddMonoidAlgebra.mapDomainAlgHom k k eChar.symm.toAddMonoidHom (torusChar I hT.isTorus a) := by
      intro a
      have h1 : (torusCharEquiv I_C hIC_max.isTorus).toAlgEquiv.toAlgHom.comp eIC.symm.toAlgEquiv.toAlgHom =
          (AddMonoidAlgebra.mapDomainAlgHom k k eChar.symm.toAddMonoidHom).comp
            (torusCharEquiv I hT.isTorus).toAlgEquiv.toAlgHom := by
        apply algHom_ext_groupLike (M := CharLattice k I) (torusCharEquiv I hT.isTorus)
        intro x
        change torusCharEquiv I_C hIC_max.isTorus (eIC.symm.toBialgHom x.val) =
          AddMonoidAlgebra.mapDomainAlgHom k k eChar.symm.toAddMonoidHom (torusCharEquiv I hT.isTorus x.val)
        rw [← groupLikeMap_val eIC.symm.toBialgHom x, torusCharEquiv_groupLike, torusCharEquiv_groupLike,
          AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
        rfl
      have h2 := AlgHom.congr_fun h1 (Ideal.Quotient.mk I a)
      change torusCharEquiv I_C hIC_max.isTorus (eIC.symm (Ideal.Quotient.mk I a)) =
        AddMonoidAlgebra.mapDomainAlgHom k k eChar.symm.toAddMonoidHom (torusChar I hT.isTorus a) at h2
      rw [← heIC a, eIC.symm_apply_apply] at h2
      exact h2
    let α := eChar ν
    have hα_ne0 : α ≠ 0 := fun h0 => hν.1 (eChar.injective (h0.trans (map_zero eChar).symm))
    have hDE_wt : pdRestrict C E ∈ pdWeightSpace I hT.isTorus α := by
      rw [mem_pdWeightSpace_iff]
      have hE_self : torusWeightProj I_C hIC_max.isTorus ν E = E :=
        (mem_pdWeightSpace_iff I_C hIC_max.isTorus ν E).mp hE
      have hpd_comp : pdRestrict C (torusWeightProj I_C hIC_max.isTorus ν E) =
          pdDiagWeightProj (M := CharLattice k I_C)
            ((torusChar I_C hIC_max.isTorus).comp (Bialgebra.Quotient.mkBialgHom (R := k) C))
            ν (pdRestrict C E) := by
        ext a
        change E (diagConjCoeff (M := CharLattice k I_C) (torusChar I_C hIC_max.isTorus) ν
          (Bialgebra.Quotient.mkBialgHom (R := k) C a)) =
          E (Bialgebra.Quotient.mkBialgHom (R := k) C (diagConjCoeff (M := CharLattice k I_C) _ ν a))
        rw [← map_diagConjCoeff_comp (M := CharLattice k I_C) (Bialgebra.Quotient.mkBialgHom (R := k) C)
          (torusChar I_C hIC_max.isTorus) ν a]
      obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT.isTorus
      have hother : ∀ α' : CharLattice k I, α' ≠ α →
          torusWeightProj I hT.isTorus α' (pdRestrict C E) = 0 := by
        intro α' hα'
        have h2 := pdDiagWeightProj_mapDomain_comp (M := CharLattice k I) (N := CharLattice k I_C)
          (torusChar I hT.isTorus) eChar.symm.toAddMonoidHom
          ((torusChar I_C hIC_max.isTorus).comp (Bialgebra.Quotient.mkBialgHom (R := k) C))
          hcomp_char α' ν (pdRestrict C E)
        have hne : eChar.symm.toAddMonoidHom α' ≠ ν := fun h => hα' (by
          change α' = eChar ν; rw [← h]; exact (eChar.apply_symm_apply α').symm)
        rw [if_neg hne, ← hpd_comp, hE_self] at h2
        exact h2
      have hsum := torusWeightProj_sum I hT.isTorus hS (pdRestrict C E)
      conv_rhs => rw [← hsum]
      by_cases hαS : α ∈ S
      · rw [Finset.sum_eq_single α (fun α' _ hα' => hother α' hα') (fun h => absurd hαS h)]
      · rw [hS (pdRestrict C E) α hαS]
        exact (Finset.sum_eq_zero fun α' hα' => hother α' (fun h => hαS (h ▸ hα'))).symm
    have hDE_ne0 : pdRestrict C E ≠ 0 := by
      intro h0; apply hE0; ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact congrArg (fun F : PointDerivation k A => F a) h0
    have hα_root : α ∈ rootSet I hT.isTorus :=
      ⟨hα_ne0, fun hbot => hDE_ne0 ((Submodule.mem_bot k).mp (hbot ▸ hDE_wt))⟩
    -- But `pdRestrict C E ∈ pointDerivationKill C = pdWeightSpace J' hJ'_tor 0`!
    have hDE_zero_J' : pdRestrict C E ∈ pdWeightSpace J' hJ'_tor 0 := by
      rw [pdWeightSpace_zero J' hJ'_tor]
      exact pdRestrict_mem C E
    -- Yet `res α ≠ 0` (by `derivedCharRes_bijOn_rootSet`), so `pdRestrict C E` has nonzero `J'`-weight!
    have hres_ne0 : derivedCharRes I I' hle α ≠ 0 :=
      ((derivedCharRes_bijOn_rootSet I hred hT I' hT' hle).mapsTo hα_root).1
    let eJ'_char : CharLattice k J' ≃+ CharLattice k I' := MulEquiv.toAdditive (groupLikeMulEquiv eJ')
    have hcomp_J' : ∀ a : A,
        torusChar J' hJ'_tor a =
        AddMonoidAlgebra.mapDomainAlgHom k k (eJ'_char.symm.toAddMonoidHom.comp (derivedCharRes I I' hle))
          (torusChar I hT.isTorus a) := by
      intro a
      have h1 : (torusCharEquiv J' hJ'_tor).toAlgEquiv.toAlgHom =
          (AddMonoidAlgebra.mapDomainAlgHom k k eJ'_char.symm.toAddMonoidHom).comp
            ((torusCharEquiv I' hT'.isTorus).toAlgEquiv.toAlgHom.comp eJ'.toAlgEquiv.toAlgHom) := by
        apply algHom_ext_groupLike (M := CharLattice k J') (torusCharEquiv J' hJ'_tor)
        intro x
        change torusCharEquiv J' hJ'_tor x.val =
          AddMonoidAlgebra.mapDomainAlgHom k k eJ'_char.symm.toAddMonoidHom
            (torusCharEquiv I' hT'.isTorus (eJ'.toBialgHom x.val))
        rw [← groupLikeMap_val eJ'.toBialgHom x, torusCharEquiv_groupLike, torusCharEquiv_groupLike,
          AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
        exact congrArg (fun z => AddMonoidAlgebra.single z (1 : k)) (eJ'_char.symm_apply_apply _).symm
      have h2 := AlgHom.congr_fun h1 (Ideal.Quotient.mk J' a)
      change torusChar J' hJ'_tor a =
        AddMonoidAlgebra.mapDomainAlgHom k k eJ'_char.symm.toAddMonoidHom
          (torusChar I' hT'.isTorus (Ideal.Quotient.mk D a)) at h2
      rw [h2, torusChar_derived_comp_mk I hT.isTorus I' hT'.isTorus hle a,
        mapDomainAlgHom_comp_apply]
    have hproj := pdDiagWeightProj_mapDomain_comp (M := CharLattice k I) (N := CharLattice k J')
      (torusChar I hT.isTorus)
      (eJ'_char.symm.toAddMonoidHom.comp (derivedCharRes I I' hle)) (torusChar J' hJ'_tor)
      hcomp_J' α 0 (pdRestrict C E)
    have hne0 : (eJ'_char.symm.toAddMonoidHom.comp (derivedCharRes I I' hle)) α ≠ 0 :=
      fun h0 => hres_ne0 (eJ'_char.symm.injective (h0.trans (map_zero eJ'_char.symm).symm))
    rw [if_neg hne0] at hproj
    have hself0 : pdDiagWeightProj (M := CharLattice k J') (torusChar J' hJ'_tor) 0 (pdRestrict C E) =
        pdRestrict C E :=
      (mem_pdWeightSpace_iff J' hJ'_tor 0 _).mp hDE_zero_J'
    rw [hself0] at hproj
    exact hDE_ne0 (((mem_pdWeightSpace_iff I hT.isTorus α _).mp hDE_wt).symm.trans hproj)
  -- Since `C_H(T')` is connected reductive with maximal torus `T` and NO roots, `0` is regular, so `C_H(T') = T`!
  have hreg0 : IsRegularCochar I_C hIC_max.isTorus 0 := fun ν hν => by rw [hno_roots] at hν; exact hν.elim
  obtain ⟨c0, hc0, hc0_eq⟩ := exists_cocharLatticeOf_eq I_C hIC_max.isTorus 0
  have hlevi0 : dynamicLeviIdeal k (A ⧸ C) c0 = I_C :=
    dynamicLeviIdeal_eq_of_isRegularCochar I_C hC_red hIC_max c0 hc0 (hc0_eq ▸ hreg0)
  have hc0_triv : dynamicLeviIdeal k (A ⧸ C) c0 = ⊥ := by
    rw [eq_bot_iff, dynamicLeviIdeal, Ideal.span_le]
    rintro _ ⟨z, n, hn, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_bot, dynCoeff_eq_diagConjCoeff]
    -- `cocharULift c0 = mapDomain 0 (torusChar I_C)` concentrates all weights at `0`!
    have hsum : z = ∑ m ∈ (diagUnivOrbit (M := CharLattice k I_C) (torusChar I_C hIC_max.isTorus) z).coeff.support,
        diagConjCoeff (M := CharLattice k I_C) (torusChar I_C hIC_max.isTorus) m z :=
      (diagConjCoeff_sum (M := CharLattice k I_C) (torusChar I_C hIC_max.isTorus) z).symm
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [diagConjCoeff_mapDomain_diagConjCoeff (M := CharLattice k I_C) (N := ULift.{u} ℤ)
      (torusChar I_C hIC_max.isTorus)
      (cocharLatticeULift I_C c0 hc0) (cocharULift c0) (cocharULift_eq_mapDomain I_C hIC_max.isTorus c0 hc0)]
    have hzero : cocharLatticeULift I_C c0 hc0 m = ULift.up 0 := by
      simp [cocharLatticeULift, hc0_eq]; rfl
    rw [hzero, if_neg (fun h => hn (congrArg ULift.down h.symm))]
  have hIC_bot : I_C = ⊥ := hlevi0.symm.trans hc0_triv
  apply le_antisymm hCI
  intro a ha
  have h0 : Ideal.Quotient.mk C a ∈ I_C := Ideal.mem_map_of_mem _ ha
  rw [hIC_bot, Ideal.mem_bot] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0

/-- **Miracle D**: `derivedCharRes` preserves all Cartan pairings `⟨χ, β^∨⟩ = ⟨res χ, (res β)^∨⟩`! -/
theorem derivedCharRes_coroot_eq (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (I' : Ideal (A ⧸ derivedIdeal k A)) [I'.IsHopfIdeal k] [IsDomain ((A ⧸ derivedIdeal k A) ⧸ I')]
    (hT' : IsMaxTorusIdeal k (A ⧸ derivedIdeal k A) I')
    (hle : I ≤ Ideal.comap (Ideal.Quotient.mk (derivedIdeal k A)) I')
    {β : CharLattice k I} (hβ : β ∈ rootSet I hT.isTorus) (χ : CharLattice k I) :
    let hredB : IsReductive k ((Spec ↧(A ⧸ derivedIdeal k A)).asOver (Spec ↧k)) :=
      isReductive_derivedSubgroup hred
    (weylRootDatum I' hredB hT').coroot (derivedCharRes I I' hle β) (derivedCharRes I I' hle χ) =
      (weylRootDatum I hred hT).coroot β χ := by
  let D := derivedIdeal k A
  let B := A ⧸ D
  haveI : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k D) Ideal.Quotient.mk_surjective
  have hredB : IsReductive k ((Spec ↧B).asOver (Spec ↧k)) := isReductive_derivedSubgroup hred
  let res := derivedCharRes I I' hle
  let pullD := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) D)
  let J' : Ideal A := Ideal.comap (Ideal.Quotient.mk D) I'
  haveI : J'.IsHopfIdeal k := isHopfIdeal_comap_mk D I'
  have hCJ' : centralizerIdeal k A J' = I := centralizerIdeal_derivedMaxTorus_eq I hred hT I' hT' hle
  -- `J'` is reduced (`A ⧸ J' ≃ B ⧸ I'` is a domain)
  let eJ' : (A ⧸ J') ≃ₐc[k] (B ⧸ I') := quotComapBialgEquiv D I'
  haveI : IsDomain (A ⧸ J') :=
    Function.Injective.isDomain eJ'.toAlgEquiv.toRingEquiv.toRingHom eJ'.injective
  -- Step 1: `pullD` maps `N_{H'}(T')(k)` into `N_H(T)(k)` and `C_{H'}(T')(k)` into `C_H(T)(k)`!
  have hnorm_map : ∀ n' : normalizerPoints k I', pullD n'.1 ∈ normalizerPoints k I := by
    intro n'
    -- `pullD n'.1` normalizes `J'`, hence normalizes `C_H(J')(k) = T(k)`!
    have hkill_J'_iff : ∀ x : WithConv (A →ₐ[k] k),
        KillsIdeal k A J' x ↔ ∃ xB : WithConv (B →ₐ[k] k), KillsIdeal k B I' xB ∧ pullD xB = x := by
      intro x
      constructor
      · intro hx
        have hxD : KillsIdeal k A D x := fun a ha => hx a (by
          change Ideal.Quotient.mk D a ∈ I'
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact I'.zero_mem)
        obtain ⟨xB, hxB⟩ := exists_kPointsPullHom_mk_eq D hxD
        refine ⟨xB, fun z hz => ?_, hxB⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        have := hx a hz; rw [← hxB] at this; exact this
      · rintro ⟨xB, hxB, rfl⟩ a ha
        exact hxB (Ideal.Quotient.mk D a) ha
    have hnorm_J' : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A J' g →
        KillsIdeal k A J' (pullD n'.1 * g * (pullD n'.1)⁻¹) ∧
        KillsIdeal k A J' ((pullD n'.1)⁻¹ * g * pullD n'.1) := by
      intro g hg
      obtain ⟨gB, hgB, rfl⟩ := (hkill_J'_iff g).mp hg
      have hn' := (killsIdeal_normalizerIdeal_kPoints_iff k B I' n'.1).mp
        ((mem_killSubgroup_iff _ _).mp n'.2) gB hgB
      constructor
      · rw [← map_inv, ← map_mul, ← map_mul]
        exact (hkill_J'_iff _).mpr ⟨_, hn'.1, rfl⟩
      · rw [← map_inv, ← map_mul, ← map_mul]
        exact (hkill_J'_iff _).mpr ⟨_, hn'.2, rfl⟩
    -- Use `hCJ' : centralizerIdeal k A J' = I` to see `KillsIdeal k A I t ↔ ∀ y killing J', t * y = y * t`!
    have hcent_J' : ∀ t : WithConv (A →ₐ[k] k),
        KillsIdeal k A I t ↔ ∀ y : WithConv (A →ₐ[k] k), KillsIdeal k A J' y → t * y = y * t := by
      intro t
      rw [← hCJ', killsIdeal_centralizerIdeal_kPoints_iff]
      constructor
      · intro h y hy; exact mul_inv_eq_iff_eq_mul.mp (h y hy)
      · intro h y hy; exact mul_inv_eq_iff_eq_mul.mpr (h y hy)
    rw [normalizerPoints, mem_killSubgroup_iff, killsIdeal_normalizerIdeal_kPoints_iff]
    intro t ht
    have ht_c := (hcent_J' t).mp ht
    constructor
    · rw [hcent_J']
      intro y hy
      have hy' := (hnorm_J' y hy).2
      have hcomm := ht_c _ hy'
      calc pullD n'.1 * t * (pullD n'.1)⁻¹ * y
          = pullD n'.1 * (t * ((pullD n'.1)⁻¹ * y * pullD n'.1)) * (pullD n'.1)⁻¹ := by group
        _ = pullD n'.1 * (((pullD n'.1)⁻¹ * y * pullD n'.1) * t) * (pullD n'.1)⁻¹ := by rw [hcomm]
        _ = y * (pullD n'.1 * t * (pullD n'.1)⁻¹) := by group
    · rw [hcent_J']
      intro y hy
      have hy' := (hnorm_J' y hy).1
      have hcomm := ht_c _ hy'
      calc (pullD n'.1)⁻¹ * t * pullD n'.1 * y
          = (pullD n'.1)⁻¹ * (t * (pullD n'.1 * y * (pullD n'.1)⁻¹)) * pullD n'.1 := by group
        _ = (pullD n'.1)⁻¹ * ((pullD n'.1 * y * (pullD n'.1)⁻¹) * t) * pullD n'.1 := by rw [hcomm]
        _ = y * ((pullD n'.1)⁻¹ * t * pullD n'.1) := by group
  let normMap : normalizerPoints k I' →* normalizerPoints k I :=
    { toFun := fun n' => ⟨pullD n'.1, hnorm_map n'⟩
      map_one' := Subtype.ext (map_one pullD)
      map_mul' := fun a b => Subtype.ext (map_mul pullD a.1 b.1) }
  let ιW : WeylGroup k I' →* WeylGroup k I :=
    QuotientGroup.lift _ ((QuotientGroup.mk' _).comp normMap) (by
      intro n' hn'
      rw [MonoidHom.mem_ker]
      change (QuotientGroup.mk (normMap n') : WeylGroup k I) = 1
      rw [QuotientGroup.eq_one_iff]
      have hn'T' : KillsIdeal k B I' n'.1 := by
        have := Subgroup.mem_subgroupOf.mp hn'
        rw [centralizerPoints_eq_killSubgroup_of_isReductive I' hredB hT', mem_killSubgroup_iff] at this
        exact this
      refine Subgroup.mem_subgroupOf.mpr ?_
      rw [centralizerPoints_eq_killSubgroup_of_isReductive I hred hT, mem_killSubgroup_iff]
      intro a ha
      exact hn'T' (Ideal.Quotient.mk D a) (hle ha))
  -- Step 2: `res (ιW w' • x) = w' • res x` for all `w' : WeylGroup k I'` and `x : CharLattice k I`!
  have hres_equiv : ∀ (w' : WeylGroup k I') (x : CharLattice k I),
      res (ιW w' • x) = w' • res x := by
    intro w' x
    induction w' using QuotientGroup.induction_on with | _ n' =>
    -- Compare action of `quotConj I (normMap n')⁻¹` and `quotConj I' n'⁻¹`!
    apply Additive.toMul.injective; apply GroupLike.val_injective
    let φ : (A ⧸ I) →ₐc[k] (B ⧸ I') :=
      quotLiftBialgHom I ((Bialgebra.Quotient.mkBialgHom (R := k) I').comp
        (Bialgebra.Quotient.mkBialgHom (R := k) D))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))
    change φ (quotConj I (normMap n')⁻¹ (Additive.toMul x).val) =
      quotConj I' n'⁻¹ (φ (Additive.toMul x).val)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul x).val
    rw [← ha]
    change Ideal.Quotient.mk I' (Ideal.Quotient.mk D (conjAlgEquiv (pullD n'.1)⁻¹ a)) =
      Ideal.Quotient.mk I' (conjAlgEquiv n'.1⁻¹ (Ideal.Quotient.mk D a))
    congr 1
    -- `Ideal.Quotient.mk D (conjAlgEquiv (pullD g) a) = conjAlgEquiv g (Ideal.Quotient.mk D a)`!
    have hconj_mk : ∀ (g : WithConv (B →ₐ[k] k)) (a : A),
        Ideal.Quotient.mk D (conjAlgEquiv (pullD g) a) = conjAlgEquiv g (Ideal.Quotient.mk D a) := by
      intro g a
      have hnil : IsNilpotent (Ideal.Quotient.mk D (conjAlgEquiv (pullD g) a) -
          conjAlgEquiv g (Ideal.Quotient.mk D a)) :=
        isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => by
          rw [map_sub, sub_eq_zero]
          let y := WithConv.toConv ψ
          have h1 := AlgHom.congr_fun (comp_conjAlgEquiv (pullD y) (pullD g)) a
          have h2 := AlgHom.congr_fun (comp_conjAlgEquiv y g) (Ideal.Quotient.mk D a)
          change (pullD y).ofConv (conjAlgEquiv (pullD g) a) =
            (pullD g * pullD y * (pullD g)⁻¹).ofConv a at h1
          change y.ofConv (conjAlgEquiv g (Ideal.Quotient.mk D a)) =
            (g * y * g⁻¹).ofConv (Ideal.Quotient.mk D a) at h2
          rw [← map_inv, ← map_mul, ← map_mul] at h1
          exact h1.trans h2.symm
      exact sub_eq_zero.mp hnil.eq_zero
    rw [← map_inv pullD]
    exact hconj_mk n'.1⁻¹ a
  -- Step 3: `ιW w' • x = x` for every `x ∈ res.ker`!
  have hker_fix : ∀ (w' : WeylGroup k I') (x : CharLattice k I),
      res x = 0 → ιW w' • x = x := by
    intro w' x hx
    induction w' using QuotientGroup.induction_on with | _ n' =>
    -- Every `t ∈ T(k)` has `[pullD n'⁻¹, t] ∈ T(k) ∩ H'(k) = T'(k)`!
    -- Therefore `(ιW w' • x) - x` vanishes on ALL `t ∈ T(k)`, hence is `0`!
    apply Additive.toMul.injective; apply GroupLike.val_injective
    have hnil : IsNilpotent ((Additive.toMul (ιW (QuotientGroup.mk n') • x)).val -
        (Additive.toMul x).val) :=
      isNilpotent_of_forall_algHom_eq_zero (k := k) fun ψ => by
        rw [map_sub, sub_eq_zero]
        let tI : WithConv ((A ⧸ I) →ₐ[k] k) := WithConv.toConv ψ
        let t : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) tI
        have htI : KillsIdeal k A I t := killsIdeal_kPointsPullHom_mk I tI
        let m : WithConv (A →ₐ[k] k) := pullD n'.1⁻¹
        have hmD : m ∈ derivedPoints k A :=
          (killsIdeal_derivedIdeal_iff m).mp (killsIdeal_kPointsPullHom_mk D n'.1⁻¹)
        have hcomm_mem : m * t * m⁻¹ * t⁻¹ ∈ derivedPoints k A :=
          Subgroup.commutator_mem_commutator (Subgroup.mem_top m) (Subgroup.mem_top t)
        have hm_norm : m ∈ normalizerPoints k I := by
          have := hnorm_map n'⁻¹
          simpa [m, map_inv] using this
        have hmtm_T : KillsIdeal k A I (m * t * m⁻¹) :=
          ((killsIdeal_normalizerIdeal_kPoints_iff k A I m).mp
            ((mem_killSubgroup_iff _ _).mp hm_norm) t htI).1
        have hcomm_T : KillsIdeal k A I (m * t * m⁻¹ * t⁻¹) := by
          rw [← mem_killSubgroup_iff] at hmtm_T htI ⊢
          exact (killSubgroup I).mul_mem hmtm_T ((killSubgroup I).inv_mem htI)
        -- Since `m * t * m⁻¹ * t⁻¹ ∈ H'(k) ∩ T(k)`, it commutes with `T'(k)` inside `H'(k)`, so it lies in `T'(k)`!
        obtain ⟨cB, hcB⟩ := exists_kPointsPullHom_mk_eq D ((killsIdeal_derivedIdeal_iff _).mpr hcomm_mem)
        have hcB_T' : KillsIdeal k B I' cB := by
          rw [← mem_killSubgroup_iff, ← centralizerPoints_eq_killSubgroup_of_isReductive I' hredB hT']
          rw [centralizerPoints, mem_killSubgroup_iff, killsIdeal_centralizerIdeal_kPoints_iff]
          intro y' hy'
          apply kPointsPullHom_mk_injective D
          rw [map_mul, map_mul, map_inv, hcB]
          -- `pullD y'` kills `I` (since `I ≤ J'`), and `T(k)` is commutative!
          have hy'I : KillsIdeal k A I (pullD y') := fun a ha => hy' (Ideal.Quotient.mk D a) (hle ha)
          -- `T(k)` is commutative because `A ⧸ I ≃ k[X(T)]`!
          have hT_comm : ∀ u v : WithConv (A →ₐ[k] k), KillsIdeal k A I u → KillsIdeal k A I v →
              u * v = v * u := by
            intro u v hu hv
            obtain ⟨uI, rfl⟩ := exists_kPointsPullHom_mk_eq I hu
            obtain ⟨vI, rfl⟩ := exists_kPointsPullHom_mk_eq I hv
            rw [← map_mul, ← map_mul]
            congr 1
            let eI := torusCharEquiv I hT.isTorus
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro z
            obtain ⟨w, rfl⟩ := eI.symm.surjective z
            have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv
              (mul_comm (kPointsPullHom (k := k) eI.symm.toBialgHom uI)
                (kPointsPullHom (k := k) eI.symm.toBialgHom vI))) w
            rw [← map_mul, ← map_mul] at h1
            exact h1
          rw [hT_comm _ _ hcomm_T hy'I, mul_inv_cancel_right]
        -- Now evaluate `x` (a group-like element of `A ⧸ I` with `res x = 0`) on `m * t * m⁻¹ * t⁻¹`: gives `1`!
        let cI : WithConv ((A ⧸ I) →ₐ[k] k) := kPointLift I (m * t * m⁻¹ * t⁻¹) hcomm_T
        have hcI_val : cI.ofConv (Additive.toMul x).val = 1 := by
          let φ : (A ⧸ I) →ₐc[k] (B ⧸ I') :=
            quotLiftBialgHom I ((Bialgebra.Quotient.mkBialgHom (R := k) I').comp
              (Bialgebra.Quotient.mkBialgHom (R := k) D))
              (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha))
          have hφx : φ (Additive.toMul x).val = 1 := by
            have := congrArg (fun z : CharLattice k I' => (Additive.toMul z).val) hx
            exact this
          let cT' : WithConv ((B ⧸ I') →ₐ[k] k) := kPointLift I' cB hcB_T'
          have hcI_eq : cI = kPointsPullHom (k := k) φ cT' := by
            apply kPointsPullHom_mk_injective I
            rw [kPointsPullHom_kPointLift, ← hcB]
            apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
          rw [hcI_eq]
          change cT'.ofConv (φ (Additive.toMul x).val) = 1
          rw [hφx, map_one]
        -- Relate `(ιW w' • x)` evaluated at `tI` to `x` evaluated at `(m * t * m⁻¹)_I = cI * tI`!
        have hgl_mul : ∀ u v : WithConv ((A ⧸ I) →ₐ[k] k),
            (u * v).ofConv (Additive.toMul x).val =
            u.ofConv (Additive.toMul x).val * v.ofConv (Additive.toMul x).val := by
          intro u v
          rw [AlgHom.convMul_def]
          change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map u.ofConv v.ofConv)
            (Coalgebra.comul (R := k) (Additive.toMul x).val)) = _
          rw [(Additive.toMul x).isGroupLikeElem_val.comul_eq_tmul_self]
          simp
        let mtmI : WithConv ((A ⧸ I) →ₐ[k] k) := kPointLift I (m * t * m⁻¹) hmtm_T
        have hmtm_eq : mtmI = cI * tI := by
          apply kPointsPullHom_mk_injective I
          rw [map_mul, kPointsPullHom_kPointLift, kPointsPullHom_kPointLift]
          change m * t * m⁻¹ = (m * t * m⁻¹ * t⁻¹) * t
          group
        have hlhs : tI.ofConv (Additive.toMul (ιW (QuotientGroup.mk n') • x)).val =
            mtmI.ofConv (Additive.toMul x).val := by
          obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Additive.toMul x).val
          have hact : (Additive.toMul (ιW (QuotientGroup.mk n') • x)).val =
              quotConj I (normMap n')⁻¹ (Additive.toMul x).val := rfl
          rw [hact, ← ha]
          change t.ofConv (conjAlgEquiv m a) = (m * t * m⁻¹).ofConv a
          exact AlgHom.congr_fun (comp_conjAlgEquiv t m) a
        change tI.ofConv (Additive.toMul (ιW (QuotientGroup.mk n') • x)).val = tI.ofConv (Additive.toMul x).val
        rw [hlhs, hmtm_eq, hgl_mul, hcI_val, one_mul]
    exact sub_eq_zero.mp hnil.eq_zero
  -- Step 4: Compare `w := ιW (s'_{res β})` with `s_β`!
  let β' := res β
  have hβ' : β' ∈ rootSet I' hT'.isTorus :=
    (derivedCharRes_bijOn_rootSet I hred hT I' hT' hle).mapsTo hβ
  let s' : WeylGroup k I' := (weylRootDatum I' hredB hT').s β'
  let c' : CocharLattice k I' := (weylRootDatum I' hredB hT').coroot β'
  let w : WeylGroup k I := ιW s'
  have hs'_sq : s' * s' = 1 := by
    haveI := faithfulSMul_weylGroup_charLattice I' hT'.isTorus
    apply eq_of_smul_eq_smul (α := CharLattice k I')
    intro y
    rw [mul_smul, one_smul]
    have hsm := (weylRootDatum I' hredB hT').s_smul hβ'
    have hc2 := (weylRootDatum I' hredB hT').coroot_self hβ'
    rw [hsm y, hsm, map_sub, map_zsmul, hc2,
      show c' y - c' y • (2 : ℤ) = -c' y by rw [smul_eq_mul]; ring, neg_zsmul]
    abel
  have hw_sq : w * w = 1 := by rw [← map_mul, hs'_sq, map_one]
  -- `w • β = -β` because `res (w • β) = s' • β' = -β' = res (-β)` and `res` is injective on `rootSet`!
  have hwβ : w • β = -β := by
    apply (derivedCharRes_bijOn_rootSet I hred hT I' hT' hle).injOn
      (smul_mem_rootSet I hT.isTorus w hβ) (neg_mem_rootSet I hred hT hβ)
    rw [hres_equiv, map_neg]
    have hsm := (weylRootDatum I' hredB hT').s_smul hβ' β'
    have hc2 := (weylRootDatum I' hredB hT').coroot_self hβ'
    rw [hsm, hc2]
    abel
  haveI : IsDomain (AddMonoidAlgebra k (CharLattice k I)) :=
    Function.Injective.isDomain (torusCharEquiv I hT.isTorus).symm.toAlgEquiv.toRingEquiv.toRingHom
      (torusCharEquiv I hT.isTorus).symm.injective
  haveI : Module.IsTorsionFree ℤ (CharLattice k I) := isTorsionFree_of_isDomain_diagHopf (k := k)
  have hsmul_zsmul : ∀ (gW : WeylGroup k I) (n : ℤ) (z : CharLattice k I),
      gW • (n • z) = n • (gW • z) := fun gW n z =>
    let f : CharLattice k I →+ CharLattice k I :=
      { toFun := fun x => gW • x, map_zero' := smul_zero gW, map_add' := smul_add gW }
    f.map_zsmul n z
  -- For EVERY `x : CharLattice k I`, `w • x = x - c' (res x) • β`!
  have hw_smul : ∀ x : CharLattice k I, w • x = x - c' (res x) • β := by
    intro x
    let δ : CharLattice k I := w • x - x + c' (res x) • β
    have hδ_ker : res δ = 0 := by
      dsimp only [δ]
      rw [map_add, map_sub, map_zsmul, hres_equiv, (weylRootDatum I' hredB hT').s_smul hβ' (res x)]
      abel
    have hwδ : w • δ = δ := hker_fix s' δ hδ_ker
    have h1 : w • (w • x - x) = -(w • x - x) := by
      rw [smul_sub, ← mul_smul, hw_sq, one_smul, neg_sub]
    have h2 : w • x - x = δ - c' (res x) • β := by dsimp only [δ]; abel
    have h3 : -(δ - c' (res x) • β) = δ + c' (res x) • β := by
      calc -(δ - c' (res x) • β)
          = -(w • x - x) := by rw [← h2]
        _ = w • (w • x - x) := h1.symm
        _ = w • (δ - c' (res x) • β) := by rw [h2]
        _ = w • δ - c' (res x) • (w • β) := by rw [smul_sub, hsmul_zsmul]
        _ = δ - c' (res x) • (-β) := by rw [hwδ, hwβ]
        _ = δ + c' (res x) • β := by rw [smul_neg, sub_neg_eq_add]
    have h2δ : (2 : ℤ) • δ = 0 := by
      have h4 := congrArg (fun z => z - c' (res x) • β + δ) h3
      abel_nf at h4
      exact h4.symm
    have hδ0 : δ = 0 := (smul_eq_zero.mp h2δ).resolve_left (by norm_num)
    dsimp only [δ] at hδ0
    exact eq_of_sub_eq_zero (by
      have : w • x - (x - c' (res x) • β) = w • x - x + c' (res x) • β := by abel
      rw [this, hδ0])
  -- Finally compare `w` with `s := (weylRootDatum I hred hT).s β` using finiteness of `W(G, T)`!
  let s : WeylGroup k I := (weylRootDatum I hred hT).s β
  let c : CocharLattice k I := (weylRootDatum I hred hT).coroot β
  let u : WeylGroup k I := s * w
  have hu_smul : ∀ x : CharLattice k I, u • x = x + (c' (res x) - c x) • β := by
    intro x
    rw [mul_smul, hw_smul x, smul_sub, hsmul_zsmul,
      (weylRootDatum I hred hT).s_smul hβ x,
      (weylRootDatum I hred hT).s_smul hβ β, (weylRootDatum I hred hT).coroot_self hβ,
      show β - (2 : ℤ) • β = -β by rw [two_zsmul]; abel, smul_neg, sub_zsmul]
    change x - c x • β - -(c' (res x) • β) = x + (c' (res x) • β - c x • β)
    abel
  have huβ : c' (res β) - c β = 0 := by
    rw [(weylRootDatum I' hredB hT').coroot_self hβ', (weylRootDatum I hred hT).coroot_self hβ, sub_self]
  have hu_pow : ∀ (m : ℕ) (x : CharLattice k I),
      (u ^ m) • x = x + (m : ℤ) • ((c' (res x) - c x) • β) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ', mul_smul, ih, hu_smul, map_add, map_zsmul, map_zsmul,
        map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul]
      simp only [smul_eq_mul]
      have hdiff : c' (res β) - c β = 0 := huβ
      rw [show c' (res x) + (m : ℤ) * ((c' (res x) - c x) * c' (res β)) -
          (c x + (m : ℤ) * ((c' (res x) - c x) * c β)) = c' (res x) - c x by
        linear_combination (m : ℤ) * (c' (res x) - c x) * hdiff]
      push_cast
      rw [add_zsmul, one_zsmul]
      abel
  haveI : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  have hord_pos : 0 < orderOf u := orderOf_pos u
  have h1 := hu_pow (orderOf u) χ
  rw [pow_orderOf_eq_one, one_smul] at h1
  have h2 : ((orderOf u : ℤ) * (c' (res χ) - c χ)) • β = 0 := by
    rw [mul_zsmul]
    have hsub := congrArg (fun z => z - χ) h1
    rw [sub_self, add_sub_cancel_left] at hsub
    exact hsub.symm
  have h3 : (orderOf u : ℤ) * (c' (res χ) - c χ) = 0 :=
    (smul_eq_zero.mp h2).resolve_right hβ.1
  have h4 : c' (res χ) - c χ = 0 :=
    (mul_eq_zero.mp h3).resolve_left (Int.natCast_ne_zero.mpr hord_pos.ne')
  exact sub_eq_zero.mp h4

/-! #### Main divisibility theorems for `|Z([H, H])|` -/

/-- **Main divisibility theorem (general connected reductive `H`, maximal torus `T' ≤ T` of `[H, H]`)**:
1. `X(T') ⧸ ℤΦ'` and `Z([H, H])(k)` are finite.
2. `|Z([H, H])(k)| ∣ |X(T') ⧸ ℤΦ'|` and `dim_k k[Z([H, H])] = |X(T') ⧸ ℤΦ'|`.
3. For any base `b` of `reductiveRootDatum I hred hT`,
   `|X(T') ⧸ ℤΦ'| ∣ |det C_Φ|`, `|Z([H, H])(k)| ∣ |det C_Φ|`, and `dim_k k[Z([H, H])] ∣ |det C_Φ|`. -/
theorem derived_center_divisibility (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    [DecidableEq (rootSet I hT.isTorus)]
    (I' : Ideal (A ⧸ derivedIdeal k A)) [I'.IsHopfIdeal k] [IsDomain ((A ⧸ derivedIdeal k A) ⧸ I')]
    (hT' : IsMaxTorusIdeal k (A ⧸ derivedIdeal k A) I')
    (hle : I ≤ Ideal.comap (Ideal.Quotient.mk (derivedIdeal k A)) I') :
    let B := A ⧸ derivedIdeal k A
    let Q' := CharLattice k I' ⧸ rootSpanSubgroup I' hT'.isTorus
    Finite Q' ∧
    Finite (WithConv ((B ⧸ centerIdeal k B) →ₐ[k] k)) ∧
    Nat.card (WithConv ((B ⧸ centerIdeal k B) →ₐ[k] k)) ∣ Nat.card Q' ∧
    Module.finrank k (B ⧸ centerIdeal k B) = Nat.card Q' ∧
    (∀ b : (reductiveRootDatum I hred hT).Base,
      Nat.card Q' ∣ b.cartanMatrix.det.natAbs ∧
      Nat.card (WithConv ((B ⧸ centerIdeal k B) →ₐ[k] k)) ∣ b.cartanMatrix.det.natAbs ∧
      Module.finrank k (B ⧸ centerIdeal k B) ∣ b.cartanMatrix.det.natAbs) := by
  classical
  let D := derivedIdeal k A
  let B := A ⧸ D
  haveI : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k D) Ideal.Quotient.mk_surjective
  have hredB : IsReductive k ((Spec ↧B).asOver (Spec ↧k)) := isReductive_derivedSubgroup hred
  let Q' := CharLattice k I' ⧸ rootSpanSubgroup I' hT'.isTorus
  haveI hfinQ' : Finite Q' :=
    (radicalIdeal_eq_ker_counit_iff_finite I' hredB hT').mp
      (radicalIdeal_derivedSubgroup_eq_ker_counit hred)
  have hfinZ : Finite (WithConv ((B ⧸ centerIdeal k B) →ₐ[k] k)) :=
    finite_centerPoints I' hredB hT'
  have hdvdZ : Nat.card (WithConv ((B ⧸ centerIdeal k B) →ₐ[k] k)) ∣ Nat.card Q' :=
    card_centerPoints_dvd I' hredB hT'
  have hdimZ : Module.finrank k (B ⧸ centerIdeal k B) = Nat.card Q' :=
    finrank_center_eq_card I' hredB hT'
  refine ⟨hfinQ', hfinZ, hdvdZ, hdimZ, fun b => ?_⟩
  -- Transport the base `b` of `P = reductiveRootDatum I hred hT` along `res` to a base `b'` of `P'`!
  let P := reductiveRootDatum I hred hT
  let P' := reductiveRootDatum I' hredB hT'
  let res := derivedCharRes I I' hle
  have hbij := derivedCharRes_bijOn_rootSet I hred hT I' hT' hle
  let eΦ : rootSet I hT.isTorus ≃ rootSet I' hT'.isTorus := hbij.equiv res
  have hpair_eq : ∀ u v : rootSet I hT.isTorus, P'.pairing (eΦ u) (eΦ v) = P.pairing u v := by
    intro u v
    exact derivedCharRes_coroot_eq I hred hT I' hT' hle v.2 u.1
  -- Show `res` is injective on `P.rootSpan ℤ` via nondegeneracy of `b.cartanMatrix`!
  have hres_inj_span : ∀ x ∈ P.rootSpan ℤ, res x = 0 → x = 0 := by
    intro x hx hresx
    have hmem : ∀ j : b.support, P.coroot j.1 x = 0 := by
      intro j
      change (weylRootDatum I hred hT).coroot j.1.1 x = 0
      rw [← derivedCharRes_coroot_eq I hred hT I' hT' hle j.1.2 x, hresx, map_zero]
    let c : b.support → ℤ := fun j => b.toWeightBasisInt.repr ⟨x, hx⟩ j
    have hx_eq : x = ∑ j : b.support, c j • P.root j.1 := by
      have h := b.toWeightBasisInt.sum_repr ⟨x, hx⟩
      have hval := congrArg Subtype.val h
      simpa [c, RootPairing.Base.toWeightBasisInt] using hval.symm
    have hmul : b.cartanMatrix.transpose *ᵥ c = 0 := by
      ext j₀
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      have hk0 := hmem j₀
      rw [hx_eq, map_sum] at hk0
      convert hk0 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, zsmul_eq_mul, mul_comm]
      congr 1
      change P.pairingIn ℤ j.1 j₀.1 = P.pairing j.1 j₀.1
      exact P.algebraMap_pairingIn ℤ j.1 j₀.1
    have hdet_ne : b.cartanMatrix.transpose.det ≠ 0 := by
      haveI : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
      rw [Matrix.det_transpose]
      exact (isFiniteCartan_cartanMatrix_of_rootDatum P b).det_ne_zero
    have hc0 : c = 0 := by
      have h1 := congrArg (fun v => b.cartanMatrix.transpose.adjugate *ᵥ v) hmul
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
        Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      ext j
      have hj := congrFun h1 j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      exact (mul_eq_zero.mp hj).resolve_left hdet_ne
    rw [hx_eq]
    exact Finset.sum_eq_zero fun j _ => by rw [hc0]; simp
  -- Construct the transported base `b' : P'.Base` with `b'.support = b.support.map eΦ.toEmbedding`!
  let e_supp : b.support ≃ (b.support.map eΦ.toEmbedding : Finset _) :=
    { toFun := fun j => ⟨eΦ j.1, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
      invFun := fun u => ⟨eΦ.symm u.1, by
        obtain ⟨j, hj, hju⟩ := Finset.mem_map.mp u.2
        have hju' : eΦ j = u.1 := hju
        rw [← hju', eΦ.symm_apply_apply]; exact hj⟩
      left_inv := fun j => Subtype.ext (eΦ.symm_apply_apply j.1)
      right_inv := fun u => Subtype.ext (eΦ.apply_symm_apply u.1) }
  let b' : P'.Base :=
    { support := b.support.map eΦ.toEmbedding
      linearIndepOn_root := by
        change LinearIndependent ℤ (fun u : b.support.map eΦ.toEmbedding => P'.root u.1)
        rw [Fintype.linearIndependent_iff]
        intro g hg
        let g0 : b.support → ℤ := fun j => g (e_supp j)
        have hsum_res : res (∑ j : b.support, g0 j • P.root j.1) = 0 := by
          rw [map_sum]
          have h1 : ∑ j : b.support, res (g0 j • P.root j.1) =
              ∑ u : b.support.map eΦ.toEmbedding, g u • P'.root u.1 := by
            refine Fintype.sum_equiv e_supp _ _ fun j => ?_
            rw [map_zsmul]; rfl
          exact h1.trans hg
        have hspan : (∑ j : b.support, g0 j • P.root j.1) ∈ P.rootSpan ℤ :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, rfl⟩)
        have hsum0 : ∑ j : b.support, g0 j • P.root j.1 = 0 := hres_inj_span _ hspan hsum_res
        have hli := Fintype.linearIndependent_iff.mp (b.linearIndepOn_root :
          LinearIndependent ℤ (fun j : b.support => P.root j.1)) g0 hsum0
        intro u
        have hgu : g u = g0 (e_supp.symm u) := by
          dsimp only [g0]; rw [e_supp.apply_symm_apply]
        rw [hgu]; exact hli (e_supp.symm u)
      linearIndepOn_coroot := by
        change LinearIndependent ℤ (fun u : b.support.map eΦ.toEmbedding => P'.coroot u.1)
        rw [Fintype.linearIndependent_iff]
        intro g hg
        let g0 : b.support → ℤ := fun j => g (e_supp j)
        have hsum0 : ∑ j : b.support, g0 j • P.coroot j.1 = 0 := by
          have hsum_apply : ∀ {α M : Type u} [AddCommGroup M] (s : Finset α)
              (f : α → M →+ ℤ) (x : M), (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
            intro α M _ s f x
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidHom.add_apply, ih]
          apply AddMonoidHom.ext; intro χ
          have h0_l : (∑ j : b.support, g0 j • P.coroot j.1) χ =
              ∑ j : b.support, (g0 j • P.coroot j.1) χ :=
            hsum_apply (M := CharLattice k I) Finset.univ (fun j : b.support => g0 j • P.coroot j.1) χ
          have h0_r : (∑ u : b.support.map eΦ.toEmbedding, g u • P'.coroot u.1) (res χ) =
              ∑ u : b.support.map eΦ.toEmbedding, (g u • P'.coroot u.1) (res χ) :=
            hsum_apply (M := CharLattice k I') Finset.univ
              (fun u : b.support.map eΦ.toEmbedding => g u • P'.coroot u.1) (res χ)
          rw [h0_l, AddMonoidHom.zero_apply]
          have h1 : ∑ j : b.support, (g0 j • P.coroot j.1) χ =
              (∑ u : b.support.map eΦ.toEmbedding, g u • P'.coroot u.1) (res χ) := by
            rw [h0_r]
            refine Fintype.sum_equiv e_supp _ _ fun j => ?_
            change g0 j • P.coroot j.1 χ = g (e_supp j) • P'.coroot (e_supp j).1 (res χ)
            congr 1
            exact (derivedCharRes_coroot_eq I hred hT I' hT' hle j.1.2 χ).symm
          rw [h1, hg, AddMonoidHom.zero_apply]
        have hli := Fintype.linearIndependent_iff.mp (b.linearIndepOn_coroot :
          LinearIndependent ℤ (fun j : b.support => P.coroot j.1)) g0 hsum0
        intro u
        have hgu : g u = g0 (e_supp.symm u) := by
          dsimp only [g0]; rw [e_supp.apply_symm_apply]
        rw [hgu]; exact hli (e_supp.symm u)
      root_mem_or_neg_mem := fun i' => by
        let i := eΦ.symm i'
        have hi_eq : P'.root i' = res (P.root i) := by
          change i'.1 = res (eΦ.symm i').1
          exact (congrArg Subtype.val (eΦ.apply_symm_apply i')).symm
        have hmap_closure : ∀ x ∈ AddSubmonoid.closure (P.root '' (b.support : Set _)),
            res x ∈ AddSubmonoid.closure (P'.root '' ((b.support.map eΦ.toEmbedding : Finset _) : Set _)) := by
          intro x hx
          refine AddSubmonoid.closure_induction ?_ (by rw [map_zero]; exact zero_mem _)
            (fun u v _ _ hu hv => by rw [map_add]; exact add_mem hu hv) hx
          rintro _ ⟨j, hj, rfl⟩
          exact AddSubmonoid.subset_closure ⟨eΦ j, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨j, hj, rfl⟩), rfl⟩
        rw [hi_eq]
        rcases b.root_mem_or_neg_mem i with hpos | hneg
        · exact Or.inl (hmap_closure _ hpos)
        · rw [← map_neg]; exact Or.inr (hmap_closure _ hneg)
      coroot_mem_or_neg_mem := fun i' => by
        let i := eΦ.symm i'
        have hcor_eq : ∀ u : rootSet I hT.isTorus,
            (P.coroot u : CharLattice k I →+ ℤ) = (P'.coroot (eΦ u) : CharLattice k I' →+ ℤ).comp res := by
          intro u; ext χ
          exact (derivedCharRes_coroot_eq I hred hT I' hT' hle u.2 χ).symm
        have hres_surj : Function.Surjective res := derivedCharRes_surjective I hT.isTorus I' hT'.isTorus hle
        have hpush : ∀ y ∈ AddSubmonoid.closure (P.coroot '' (b.support : Set _)),
            ∃ y' ∈ AddSubmonoid.closure (P'.coroot '' ((b.support.map eΦ.toEmbedding : Finset _) : Set _)),
              y = y'.comp res := by
          intro y hy
          refine AddSubmonoid.closure_induction ?_ ⟨0, zero_mem _, by ext; simp⟩ ?_ hy
          · rintro _ ⟨j, hj, rfl⟩
            exact ⟨P'.coroot (eΦ j),
              AddSubmonoid.subset_closure ⟨eΦ j, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨j, hj, rfl⟩), rfl⟩,
              hcor_eq j⟩
          · rintro u v _ _ ⟨u', hu', rfl⟩ ⟨v', hv', rfl⟩
            exact ⟨u' + v', add_mem hu' hv', by ext χ; simp⟩
        have hinj_comp : ∀ y₁ y₂ : CocharLattice k I', y₁.comp res = y₂.comp res → y₁ = y₂ := by
          intro y₁ y₂ h; ext χ'; obtain ⟨χ, rfl⟩ := hres_surj χ'
          exact DFunLike.congr_fun h χ
        have hi' : eΦ i = i' := eΦ.apply_symm_apply i'
        rcases b.coroot_mem_or_neg_mem i with hpos | hneg
        · obtain ⟨y', hy', heq⟩ := hpush _ hpos
          have heq' : P'.coroot i' = y' := hinj_comp _ _ (by rw [← heq, ← hi']; exact (hcor_eq i).symm)
          exact Or.inl (heq' ▸ hy')
        · obtain ⟨y', hy', heq⟩ := hpush _ hneg
          have heq' : -P'.coroot i' = y' := hinj_comp _ _ (by
            ext χ; change -(P'.coroot i' (res χ)) = y' (res χ)
            have h1 := DFunLike.congr_fun heq χ
            change -(P.coroot i χ) = y' (res χ) at h1
            rw [← h1, ← hi', hcor_eq i]; rfl)
          exact Or.inr (heq' ▸ hy') }
  -- `b'.cartanMatrix` equals `b.cartanMatrix` reindexed along `e_supp : b.support ≃ b'.support`!
  have hdet_eq : b'.cartanMatrix.det = b.cartanMatrix.det := by
    have hsub : b'.cartanMatrix.submatrix e_supp e_supp = b.cartanMatrix := by
      ext j₁ j₂
      simp only [Matrix.submatrix_apply, RootPairing.Base.cartanMatrix,
        RootPairing.Base.cartanMatrixIn_def]
      have h1 : P'.pairingIn ℤ (e_supp j₁).1 (e_supp j₂).1 = P'.pairing (e_supp j₁).1 (e_supp j₂).1 :=
        P'.algebraMap_pairingIn ℤ _ _
      have h2 : P.pairingIn ℤ j₁.1 j₂.1 = P.pairing j₁.1 j₂.1 := P.algebraMap_pairingIn ℤ _ _
      rw [h1, h2]
      exact hpair_eq j₁.1 j₂.1
    rw [← hsub, Matrix.det_submatrix_equiv_self]
  -- Apply `card_rootQuot_dvd_det_of_finite` to `(P', b')`!
  have hQ'_equiv : Q' ≃ (CharLattice k I' ⧸ P'.rootSpan ℤ) :=
    QuotientAddGroup.quotientAddEquivOfEq (rootSpanSubgroup_eq_rootDatum_rootSpan I' hredB hT') |>.toEquiv
  have : Finite (CharLattice k I' ⧸ P'.rootSpan ℤ) := Finite.of_equiv Q' hQ'_equiv
  have hdvd_det : Nat.card Q' ∣ b.cartanMatrix.det.natAbs := by
    haveI : Finite (rootSet I' hT'.isTorus) := finite_rootSet_subtype I' hT'
    rw [Nat.card_congr hQ'_equiv, ← hdet_eq]
    exact card_rootQuot_dvd_det_of_finite b'
  exact ⟨hdvd_det, hdvdZ.trans hdvd_det, hdimZ ▸ hdvd_det⟩

/-- **Main divisibility theorem (semisimple `H`, i.e. `Finite (X(T) ⧸ ℤΦ)`)**:
`|Z([H, H])(k)| ∣ |X(T) ⧸ ℤΦ|` and `dim_k k[Z([H, H])] ∣ |X(T) ⧸ ℤΦ|`. -/
theorem card_centerDerived_dvd_rootQuot_of_finite (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    [Finite (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus)] :
    let B := A ⧸ derivedIdeal k A
    Finite (WithConv ((B ⧸ centerIdeal k B) →ₐ[k] k)) ∧
    Nat.card (WithConv ((B ⧸ centerIdeal k B) →ₐ[k] k)) ∣
      Nat.card (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus) ∧
    Module.finrank k (B ⧸ centerIdeal k B) ∣
      Nat.card (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus) := by
  classical
  let B := A ⧸ derivedIdeal k A
  haveI : Algebra.FiniteType k B :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  obtain ⟨I', hT', hle⟩ := exists_maxTorus_derived_le I hT
  haveI := hT'.isHopfIdeal
  haveI := hT'.isDomain
  obtain ⟨hfinQ', hfinZ, hdvdZ, hdimZ, -⟩ := derived_center_divisibility I hred hT I' hT' hle
  -- `derivedCharRes` induces a surjection `X(T) ⧸ ℤΦ ↠ X(T') ⧸ ℤΦ'`, so `|X(T') ⧸ ℤΦ'| ∣ |X(T) ⧸ ℤΦ|`!
  let res := derivedCharRes I I' hle
  have hmap_span : ∀ x ∈ rootSpanSubgroup I hT.isTorus, res x ∈ rootSpanSubgroup I' hT'.isTorus := by
    intro x hx
    refine AddSubgroup.closure_induction ?_ (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv => by rw [map_add]; exact add_mem hu hv)
      (fun u _ hu => by rw [map_neg]; exact neg_mem hu) hx
    intro α hα
    exact AddSubgroup.subset_closure
      ((derivedCharRes_bijOn_rootSet I hred hT I' hT' hle).mapsTo hα)
  let qMap : (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus) →+
      (CharLattice k I' ⧸ rootSpanSubgroup I' hT'.isTorus) :=
    QuotientAddGroup.map (rootSpanSubgroup I hT.isTorus) (rootSpanSubgroup I' hT'.isTorus) res hmap_span
  have hqMap_surj : Function.Surjective qMap := by
    intro y
    induction y using QuotientAddGroup.induction_on with | _ x' =>
    obtain ⟨x, rfl⟩ := derivedCharRes_surjective I hT.isTorus I' hT'.isTorus hle x'
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  have hQ'_dvd_Q : Nat.card (CharLattice k I' ⧸ rootSpanSubgroup I' hT'.isTorus) ∣
      Nat.card (CharLattice k I ⧸ rootSpanSubgroup I hT.isTorus) := by
    let e := QuotientAddGroup.quotientKerEquivOfSurjective qMap hqMap_surj
    rw [← Nat.card_congr e.toEquiv]
    exact ⟨Nat.card qMap.ker, by rw [mul_comm, ← AddSubgroup.index_eq_card]; exact (AddSubgroup.card_mul_index qMap.ker).symm⟩
  exact ⟨hfinZ, hdvdZ.trans hQ'_dvd_Q, hdimZ ▸ hQ'_dvd_Q⟩

/-- **General connected reductive group version** (no finiteness assumption on `X(T) ⧸ ℤΦ`, using
the Cartan determinant `|det C_Φ| = |P(Φ) ⧸ ℤΦ|`):
`Z([H, H])(k)` is finite, and both `|Z([H, H])(k)|` and `dim_k k[Z([H, H])]` divide `|det C_Φ|`. -/
theorem card_centerDerived_dvd_det (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    [DecidableEq (rootSet I hT.isTorus)]
    (b : (reductiveRootDatum I hred hT).Base) :
    let B := A ⧸ derivedIdeal k A
    Finite (WithConv ((B ⧸ centerIdeal k B) →ₐ[k] k)) ∧
    Nat.card (WithConv ((B ⧸ centerIdeal k B) →ₐ[k] k)) ∣ b.cartanMatrix.det.natAbs ∧
    Module.finrank k (B ⧸ centerIdeal k B) ∣ b.cartanMatrix.det.natAbs := by
  obtain ⟨I', hT', hle⟩ := exists_maxTorus_derived_le I hT
  haveI := hT'.isHopfIdeal
  haveI := hT'.isDomain
  obtain ⟨_, hfinZ, _, _, hdet⟩ := derived_center_divisibility I hred hT I' hT' hle
  obtain ⟨_, h1, h2⟩ := hdet b
  exact ⟨hfinZ, h1, h2⟩

/-- **Corollary for very good primes**: if `p` is a very good prime for a connected reductive group
`(H, T)`, then `p` does not divide `|Z([H, H])(k)|` or `dim_k k[Z([H, H])]`. -/
theorem not_dvd_centerDerived_of_isVeryGood (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    {p : ℕ} (hp : p.Prime) (hvg : IsVeryGoodCharGroup I hred hT p) :
    let B := A ⧸ derivedIdeal k A
    ¬ (p ∣ Nat.card (WithConv ((B ⧸ centerIdeal k B) →ₐ[k] k))) ∧
    ¬ (p ∣ Module.finrank k (B ⧸ centerIdeal k B)) := by
  classical
  haveI : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  haveI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  haveI : (reductiveRootDatum I hred hT).IsReduced := isReduced_reductiveRootDatum I hred hT
  obtain ⟨b⟩ := nonempty_base_of_rootDatum (reductiveRootDatum I hred hT)
  have hndvd : ¬ (p ∣ b.cartanMatrix.det.natAbs) :=
    not_dvd_det_of_isVeryGoodCharRootDatum hp hvg b
  obtain ⟨_, h1, h2⟩ := card_centerDerived_dvd_det I hred hT b
  exact ⟨fun hd => hndvd (hd.trans h1), fun hd => hndvd (hd.trans h2)⟩

end DerivedSubgroup

end GroupScheme
end AlgebraicGeometry
