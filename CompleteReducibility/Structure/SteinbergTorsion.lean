/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CompleteReducibility.Structure.AffineWeyl
import CompleteReducibility.Structure.CenterDerived

/-!
# Steinberg's Theorem on Torsion Primes

Let `k` be an algebraically closed field, `G = Spec A` a connected reductive linear algebraic
group over `k`, `T = Spec (A ⧸ I)` a maximal torus of `G` with character lattice
`X(T) = CharLattice k I`, cocharacter lattice `Y(T) = CocharLattice k I`, root system
`Φ = rootSet I hT.isTorus`, and root datum `P = reductiveRootDatum I hred hT`.

## Main results

1. **Single-element centralizer component group bound** (`centralizer_component_injects_corootQuot`,
   `centralizer_connected_of_no_p_torsion`):
   For any `x ∈ T(k)` with `x ^ m = 1` (`0 < m`, `(m : k) ≠ 0`), the component group
   `C_G(x)(k) ⧸ C_G(x)°(k)` injects into the `m`-torsion subgroup of `Y(T) ⧸ ℤΦ^∨`.
   In particular, if `Y(T) ⧸ ℤΦ^∨` has no `p`-torsion and `x` is a `p`-element (`(p : k) ≠ 0`),
   then `C_G(x)` is connected on `k`-points.

2. **Steinberg's Theorem on Torsion Primes** (`steinberg_torsion_primes_tfae`, Steinberg 1975):
   For any prime `p` with `(p : k) ≠ 0`, the following four statements are equivalent:
   1. `p` is NOT a torsion prime of `(G, T)` (`¬ IsTorsionPrimeGroup I hred hT p`);
   2. For every closed subsystem `Ψ ⊆ Φ`, `Y(T) ⧸ ℤΨ^∨` has no `p`-torsion;
   3. Every finite commutative `p`-subgroup `E ≤ G(k)` is contained in a maximal torus of `G`;
   4. Every finite commutative `p`-subgroup `E ≤ G(k)` has connected centralizer `C_G(E)(k) = C_G(E)°(k)`.

3. **Very good prime corollaries** (`finiteAbelianPSubgroup_contained_in_maxTorus_of_isVeryGood`,
   `finiteAbelianPSubgroup_connected_centralizer_of_isVeryGood`):
   If `p` is very good for `(G, T)` with `(p : k) ≠ 0`, then every finite commutative `p`-subgroup
   of `G(k)` lies in a maximal torus and has connected centralizer.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix BigOperators

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### Section 1: Primitive roots of unity, reducedness of finite `DiagHopf`, and `cocharEvalPoint` -/

section TorusEvaluation

variable {k : Type u} [Field k] [IsAlgClosed k]

private lemma finsupp_sum_apply {α M R : Type*} [AddCommMonoid R]
    (s : Finset α) (f : α → M →₀ R) (n : M) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- For `0 < m` with `(m : k) ≠ 0` over an algebraically closed field `k`, there exists a
primitive `m`-th root of unity `ζ : kˣ` (`orderOf ζ = m`). -/
lemma exists_primitive_rootOfUnity {m : ℕ} (hm : 0 < m) (hmk : (m : k) ≠ 0) :
    ∃ ζ : kˣ, orderOf ζ = m := by
  haveI : NeZero m := ⟨hm.ne'⟩
  let U := rootsOfUnity m k
  -- Bijection `U ≃ (Multiplicative (ZMod m) →* kˣ)` to compute `Nat.card U = m`!
  let e : (Multiplicative (ULift.{u} (ZMod m)) →* kˣ) ≃ U :=
    { toFun := fun φ =>
        ⟨φ (Multiplicative.ofAdd (ULift.up (1 : ZMod m))), by
          rw [mem_rootsOfUnity]
          change (φ (Multiplicative.ofAdd (ULift.up (1 : ZMod m)))) ^ m = 1
          rw [← map_pow]
          have h1 : (Multiplicative.ofAdd (ULift.up (1 : ZMod m))) ^ m = 1 := by
            change Multiplicative.ofAdd (m • ULift.up (1 : ZMod m)) = Multiplicative.ofAdd 0
            congr 1; apply ULift.ext
            change m • (1 : ZMod m) = 0
            simp [nsmul_eq_mul]
          rw [h1, map_one]⟩
      invFun := fun u =>
        { toFun := fun x => (u.1 : kˣ) ^ (Multiplicative.toAdd x).down.val
          map_one' := by
            change (u.1 : kˣ) ^ (0 : ZMod m).val = 1
            simp
          map_mul' := fun x y => by
            let a := (Multiplicative.toAdd x).down
            let b := (Multiplicative.toAdd y).down
            change (u.1 : kˣ) ^ (a + b).val = (u.1 : kˣ) ^ a.val * (u.1 : kˣ) ^ b.val
            rw [← pow_add]
            have hpow : (u.1 : kˣ) ^ m = 1 := (mem_rootsOfUnity m u.1).mp u.2
            have hmod : (a + b).val = (a.val + b.val) % m := ZMod.val_add a b
            rw [hmod]
            have hdiv := Nat.div_add_mod (a.val + b.val) m
            conv_rhs => rw [← hdiv, pow_add, pow_mul, hpow, one_pow, one_mul] }
      left_inv := fun φ => by
        apply MonoidHom.ext; intro x
        let a := (Multiplicative.toAdd x).down
        change (φ (Multiplicative.ofAdd (ULift.up (1 : ZMod m)))) ^ a.val = φ x
        rw [← map_pow]
        congr 1
        change Multiplicative.ofAdd (a.val • ULift.up (1 : ZMod m)) = x
        have hx : a.val • ULift.up (1 : ZMod m) = Multiplicative.toAdd x := by
          apply ULift.ext
          change a.val • (1 : ZMod m) = a
          rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        rw [hx]; rfl
      right_inv := fun u => by
        apply Subtype.ext
        change (u.1 : kˣ) ^ (1 : ZMod m).val = u.1
        by_cases hm1 : m = 1
        · subst hm1
          have h1 : (u.1 : kˣ) ^ 1 = 1 := (mem_rootsOfUnity 1 u.1).mp u.2
          rw [pow_one] at h1
          rw [h1, one_pow]
        · have : 1 < m := by omega
          haveI : Fact (1 < m) := ⟨this⟩
          rw [ZMod.val_one, pow_one] }
  have hcard_Z : Nat.card (Multiplicative (ULift.{u} (ZMod m))) = m := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Equiv.ulift, Nat.card_zmod]
  have hcard_U : Nat.card U = m := by
    rw [← Nat.card_congr e]
    have hZ_ne : (Nat.card (Multiplicative (ULift.{u} (ZMod m))) : k) ≠ 0 := by
      rwa [hcard_Z]
    rw [card_monoidHom_units_eq (k := k) (Multiplicative (ULift.{u} (ZMod m))) hZ_ne, hcard_Z]
  haveI : IsCyclic U := rootsOfUnity.isCyclic k m
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := U)
  refine ⟨g.1, ?_⟩
  have hord_U : orderOf g = Nat.card U := by
    rw [← Nat.card_zpowers]
    have htop : Subgroup.zpowers g = ⊤ := by
      rw [eq_top_iff]; intro y _
      obtain ⟨n, rfl⟩ := hg y
      exact ⟨n, rfl⟩
    rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv]
  have hord_coe : orderOf (g.1 : kˣ) = orderOf g := by
    exact orderOf_injective U.subtype Subtype.val_injective g
  rw [hord_coe, hord_U, hcard_U]

/-- **Character separation for finite abelian groups of order prime to `char k`**:
if `M` is a finite abelian group with `(Nat.card M : k) ≠ 0`, then for every nonzero `d : M`
there exists a character `χ : Multiplicative M →* kˣ` with `χ (Multiplicative.ofAdd d) ≠ 1`. -/
lemma exists_monoidHom_units_ne_one {M : Type u} [AddCommGroup M] [Finite M]
    (hMk : (Nat.card M : k) ≠ 0) {d : M} (hd : d ≠ 0) :
    ∃ χ : Multiplicative M →* kˣ, χ (Multiplicative.ofAdd d) ≠ 1 := by
  let q := addOrderOf d
  have hq_pos : 0 < q := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite d)
  have hq_ne1 : q ≠ 1 := fun h1 => hd (by
    have h0 := addOrderOf_nsmul_eq_zero d
    change q • d = 0 at h0
    rwa [h1, one_nsmul] at h0)
  have hq_dvd : q ∣ Nat.card M := by
    have h1 : Nat.card (AddSubgroup.zmultiples d) = q := Nat.card_zmultiples d
    rw [← h1]
    exact ⟨(AddSubgroup.zmultiples d).index, (AddSubgroup.card_mul_index _).symm⟩
  have hqk : (q : k) ≠ 0 := by
    intro h0; apply hMk
    obtain ⟨t, ht⟩ := hq_dvd
    rw [ht, Nat.cast_mul, h0, zero_mul]
  obtain ⟨ζ, hζ⟩ := exists_primitive_rootOfUnity (k := k) hq_pos hqk
  have hζ_ne1 : ζ ≠ 1 := fun h1 => hq_ne1 (by rw [← hζ, h1, orderOf_one])
  have hmod : ∀ a b : ℤ, a • d = b • d → ζ ^ a = ζ ^ b := by
    intro a b hab
    have hsub : (a - b) • d = 0 := by rw [sub_smul, hab, sub_self]
    have hdvd : (q : ℤ) ∣ a - b := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
    obtain ⟨t, ht⟩ := hdvd
    have h1 : ζ ^ (a - b) = 1 := by
      rw [ht, zpow_mul, zpow_natCast, ← hζ, pow_orderOf_eq_one, one_zpow]
    rwa [zpow_sub, mul_inv_eq_one] at h1
  let H := AddSubgroup.zmultiples d
  let f : Multiplicative H →* kˣ :=
    { toFun := fun x => ζ ^ (AddSubgroup.mem_zmultiples_iff.mp (Multiplicative.toAdd x).2).choose
      map_one' := by
        have h0 : (AddSubgroup.mem_zmultiples_iff.mp (0 : H).2).choose • d = (0 : ℤ) • d := by
          rw [zero_zsmul]
          exact (AddSubgroup.mem_zmultiples_iff.mp (0 : H).2).choose_spec
        change ζ ^ (AddSubgroup.mem_zmultiples_iff.mp (0 : H).2).choose = 1
        rw [hmod _ 0 h0, zpow_zero]
      map_mul' := fun x y => by
        let a := (AddSubgroup.mem_zmultiples_iff.mp (Multiplicative.toAdd x).2).choose
        let b := (AddSubgroup.mem_zmultiples_iff.mp (Multiplicative.toAdd y).2).choose
        let c := (AddSubgroup.mem_zmultiples_iff.mp (Multiplicative.toAdd (x * y)).2).choose
        have ha : a • d = (Multiplicative.toAdd x).1 :=
          (AddSubgroup.mem_zmultiples_iff.mp (Multiplicative.toAdd x).2).choose_spec
        have hb : b • d = (Multiplicative.toAdd y).1 :=
          (AddSubgroup.mem_zmultiples_iff.mp (Multiplicative.toAdd y).2).choose_spec
        have hc : c • d = (Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1 :=
          (AddSubgroup.mem_zmultiples_iff.mp (Multiplicative.toAdd (x * y)).2).choose_spec
        change ζ ^ c = ζ ^ a * ζ ^ b
        rw [← zpow_add]
        exact hmod c (a + b) (by rw [hc, add_zsmul, ha, hb]) }
  obtain ⟨χ, hχ⟩ := exists_monoidHom_units_extend k H f
  refine ⟨χ, ?_⟩
  have h1 := hχ ⟨d, AddSubgroup.mem_zmultiples d⟩
  rw [h1]
  have hspec : (AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_zmultiples d)).choose • d =
      (1 : ℤ) • d := by
    rw [one_zsmul]
    exact (AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_zmultiples d)).choose_spec
  change ζ ^ (AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_zmultiples d)).choose ≠ 1
  rw [hmod _ 1 hspec, zpow_one]
  exact hζ_ne1

/-- For a finite abelian group `M` with `(Nat.card M : k) ≠ 0`, the diagonalizable Hopf algebra
`DiagHopf k M = AddMonoidAlgebra k M` is reduced (proved by finite character orthogonality). -/
lemma isReduced_diagHopf_of_card_ne_zero {M : Type u} [AddCommGroup M] [Finite M]
    (hMk : (Nat.card M : k) ≠ 0) : _root_.IsReduced (AddMonoidAlgebra k M) := by
  classical
  haveI : Fintype M := Fintype.ofFinite M
  haveI : Finite (Multiplicative M →* kˣ) := finite_monoidHom_units (k := k) (Multiplicative M)
  haveI : Fintype (Multiplicative M →* kˣ) := Fintype.ofFinite _
  rw [isReduced_iff]
  intro f ⟨r, hr⟩
  -- For every character `χ`, evaluating `f` at `χ` gives `0`!
  have heval0 : ∀ χ : Multiplicative M →* kˣ,
      ∑ m : M, f.coeff m * (χ (Multiplicative.ofAdd m) : k) = 0 := by
    intro χ
    let ψ : AddMonoidAlgebra k M →ₐ[k] k := ((kPointsDiagEquiv (k := k) M).symm χ).ofConv
    have hψ0 : ψ f = 0 := by
      have hpow : (ψ f) ^ r = 0 := by rw [← map_pow, hr, map_zero]
      exact IsReduced.eq_zero (ψ f) ⟨r, hpow⟩
    have hf_sum : f = ∑ m : M, AddMonoidAlgebra.single m (f.coeff m) := by
      ext m
      rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
      rw [Finset.sum_eq_single m]
      · simp [AddMonoidAlgebra.coeff_single]
      · intro b _ hbm; simp [AddMonoidAlgebra.coeff_single, hbm]
      · intro h; exact absurd (Finset.mem_univ m) h
    rw [hf_sum, map_sum] at hψ0
    convert hψ0 using 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsingle : ψ (AddMonoidAlgebra.single m (f.coeff m)) =
        f.coeff m * (χ (Multiplicative.ofAdd m) : k) := by
      have hsmul : AddMonoidAlgebra.single m (f.coeff m) =
          f.coeff m • AddMonoidAlgebra.single m (1 : k) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, smul_eq_mul]
      congr 1
      have hinv := (kPointsDiagEquiv (k := k) M).apply_symm_apply χ
      have hval := congrArg (fun φ : Multiplicative M →* kˣ => (φ (Multiplicative.ofAdd m) : k)) hinv
      exact hval
    exact hsingle.symm
  -- Character orthogonality: `∑ χ, χ(d) = if d = 0 then |M| else 0`!
  have horth : ∀ d : M, ∑ χ : Multiplicative M →* kˣ, (χ (Multiplicative.ofAdd d) : k) =
      if d = 0 then (Nat.card M : k) else 0 := by
    intro d
    by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl]
      have h1 : ∀ χ : Multiplicative M →* kˣ, (χ (Multiplicative.ofAdd (0 : M)) : k) = 1 :=
        fun χ => by change (χ 1 : k) = 1; rw [map_one]; rfl
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [← Nat.card_eq_fintype_card,
        card_monoidHom_units_eq (k := k) (Multiplicative M) (by
          rwa [Nat.card_congr Multiplicative.toAdd]),
        Nat.card_congr Multiplicative.toAdd]
    · rw [if_neg hd]
      obtain ⟨χ₀, hχ₀⟩ := exists_monoidHom_units_ne_one (k := k) hMk hd
      have hmul : (χ₀ (Multiplicative.ofAdd d) : k) *
          (∑ χ : Multiplicative M →* kˣ, (χ (Multiplicative.ofAdd d) : k)) =
          ∑ χ : Multiplicative M →* kˣ, (χ (Multiplicative.ofAdd d) : k) := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ fun χ => ?_
        change (χ₀ (Multiplicative.ofAdd d) : k) * (χ (Multiplicative.ofAdd d) : k) =
          ((χ₀ * χ) (Multiplicative.ofAdd d) : k)
        rw [MonoidHom.mul_apply, Units.val_mul]
      have hne : (χ₀ (Multiplicative.ofAdd d) : k) - 1 ≠ 0 := by
        intro h0
        apply hχ₀
        apply Units.ext
        exact sub_eq_zero.mp h0
      have hprod : ((χ₀ (Multiplicative.ofAdd d) : k) - 1) *
          (∑ χ : Multiplicative M →* kˣ, (χ (Multiplicative.ofAdd d) : k)) = 0 := by
        rw [sub_mul, one_mul, hmul, sub_self]
      exact (mul_eq_zero.mp hprod).resolve_left hne
  ext m₀
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hsum0 : ∑ χ : Multiplicative M →* kˣ,
      ((χ (Multiplicative.ofAdd m₀))⁻¹ : k) *
        (∑ m : M, f.coeff m * (χ (Multiplicative.ofAdd m) : k)) = 0 :=
    Finset.sum_eq_zero fun χ _ => by rw [heval0 χ, mul_zero]
  have hswap : ∑ χ : Multiplicative M →* kˣ,
      ((χ (Multiplicative.ofAdd m₀))⁻¹ : k) *
        (∑ m : M, f.coeff m * (χ (Multiplicative.ofAdd m) : k)) =
      ∑ m : M, f.coeff m * (∑ χ : Multiplicative M →* kˣ, (χ (Multiplicative.ofAdd (m - m₀)) : k)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun χ _ => ?_
    have hsub : (χ (Multiplicative.ofAdd (m - m₀)) : k) =
        ((χ (Multiplicative.ofAdd m₀))⁻¹ : k) * (χ (Multiplicative.ofAdd m) : k) := by
      have hm : Multiplicative.ofAdd (m - m₀) =
          (Multiplicative.ofAdd m₀)⁻¹ * Multiplicative.ofAdd m := by
        rw [sub_eq_neg_add]; rfl
      rw [hm, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [hsub]; ring
  rw [hswap] at hsum0
  simp_rw [horth] at hsum0
  have hcollapse : ∑ m : M, f.coeff m * (if m - m₀ = 0 then (Nat.card M : k) else 0) =
      f.coeff m₀ * (Nat.card M : k) := by
    rw [Finset.sum_eq_single m₀]
    · simp
    · intro m _ hm
      rw [if_neg (sub_ne_zero.mpr hm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ m₀) h
  rw [hcollapse] at hsum0
  exact (mul_eq_zero.mp hsum0).resolve_right hMk

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- Identification of the `k`-points `T(k) = killSubgroup k I` of a torus `T = Spec (A ⧸ I)` with
`Multiplicative (CharLattice k I) →* kˣ`. -/
noncomputable def torusPointsEquiv (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) :
    killSubgroup (k := k) I ≃* (Multiplicative (CharLattice k I) →* kˣ) :=
  let e1 : killSubgroup (k := k) I ≃* WithConv ((A ⧸ I) →ₐ[k] k) :=
    { toFun := fun t => WithConv.toConv (Ideal.Quotient.liftₐ I t.1.ofConv fun a ha =>
        (mem_killSubgroup_iff I t.1).mp t.2 a ha)
      invFun := fun g => ⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) g,
        (mem_killSubgroup_iff I _).mpr fun a ha => by
          change g.ofConv (Ideal.Quotient.mk I a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]⟩
      left_inv := fun t => Subtype.ext (WithConv.ofConv_injective (AlgHom.ext fun a => rfl))
      right_inv := fun g => WithConv.ofConv_injective (AlgHom.ext fun z => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl)
      map_mul' := fun t₁ t₂ => by
        apply kPointsPullHom_mk_injective (k := k) I
        rw [map_mul]
        rfl }
  let e2 : WithConv ((A ⧸ I) →ₐ[k] k) ≃* WithConv (AddMonoidAlgebra k (CharLattice k I) →ₐ[k] k) :=
    { toFun := kPointsPullHom (k := k) (torusCharEquiv I hT).symm.toBialgHom
      invFun := kPointsPullHom (k := k) (torusCharEquiv I hT).toBialgHom
      left_inv := fun g => WithConv.ofConv_injective (AlgHom.ext fun z => by
        change g.ofConv ((torusCharEquiv I hT).symm (torusCharEquiv I hT z)) = g.ofConv z
        rw [(torusCharEquiv I hT).symm_apply_apply])
      right_inv := fun g => WithConv.ofConv_injective (AlgHom.ext fun z => by
        change g.ofConv (torusCharEquiv I hT ((torusCharEquiv I hT).symm z)) = g.ofConv z
        rw [(torusCharEquiv I hT).apply_symm_apply])
      map_mul' := fun g₁ g₂ => map_mul _ g₁ g₂ }
  (e1.trans e2).trans (kPointsDiagEquiv (k := k) (CharLattice k I))

/-- Every torus has commutative `k`-points. -/
lemma killSubgroup_comm_of_isTorus (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {x y : WithConv (A →ₐ[k] k)} (hx : KillsIdeal k A I x) (hy : KillsIdeal k A I y) :
    x * y = y * x := by
  let x' : killSubgroup (k := k) I := ⟨x, (mem_killSubgroup_iff I x).mpr hx⟩
  let y' : killSubgroup (k := k) I := ⟨y, (mem_killSubgroup_iff I y).mpr hy⟩
  have h : x' * y' = y' * x' := (torusPointsEquiv I hT).injective (by
    rw [map_mul, map_mul, mul_comm])
  exact congrArg Subtype.val h

/-- Evaluation of a character `α : CharLattice k I` on a torus point `t ∈ T(k)`. -/
noncomputable def charEval (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (α : CharLattice k I) (t : killSubgroup (k := k) I) : kˣ :=
  torusPointsEquiv I hT t (Multiplicative.ofAdd α)

lemma charEval_mul_right (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (α : CharLattice k I) (t₁ t₂ : killSubgroup (k := k) I) :
    charEval I hT α (t₁ * t₂) = charEval I hT α t₁ * charEval I hT α t₂ := by
  simp only [charEval, map_mul, MonoidHom.mul_apply]

lemma charEval_one_right (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (α : CharLattice k I) :
    charEval I hT α 1 = 1 := by
  simp only [charEval, map_one, MonoidHom.one_apply]

lemma charEval_add_left (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (α β : CharLattice k I) (t : killSubgroup (k := k) I) :
    charEval I hT (α + β) t = charEval I hT α t * charEval I hT β t := by
  simp only [charEval, ofAdd_add, map_mul]

lemma charEval_zero_left (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (t : killSubgroup (k := k) I) :
    charEval I hT 0 t = 1 := by
  simp only [charEval, ofAdd_zero, map_one]

lemma charEval_neg_left (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (α : CharLattice k I) (t : killSubgroup (k := k) I) :
    charEval I hT (-α) t = (charEval I hT α t)⁻¹ := by
  simp only [charEval, ofAdd_neg, map_inv]

lemma charEval_zsmul_left (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (m : ℤ) (α : CharLattice k I) (t : killSubgroup (k := k) I) :
    charEval I hT (m • α) t = (charEval I hT α t) ^ m := by
  simp only [charEval, ofAdd_zsmul, map_zpow]

lemma charEval_val_eq (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (α : CharLattice k I) (t : killSubgroup (k := k) I) {f : A}
    (hf : torusChar I hT f = AddMonoidAlgebra.single α (1 : k)) :
    (charEval I hT α t : k) = t.1.ofConv f := by
  change Ideal.Quotient.liftₐ I t.1.ofConv (fun a ha => (mem_killSubgroup_iff I t.1).mp t.2 a ha)
    ((torusCharEquiv I hT).symm (AddMonoidAlgebra.single α 1)) = t.1.ofConv f
  rw [← hf, torusChar_apply, (torusCharEquiv I hT).symm_apply_apply]
  rfl

lemma killSubgroup_ext_charEval (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {t₁ t₂ : killSubgroup (k := k) I}
    (h : ∀ α : CharLattice k I, charEval I hT α t₁ = charEval I hT α t₂) : t₁ = t₂ := by
  apply (torusPointsEquiv I hT).injective
  apply MonoidHom.ext; intro m
  exact h (Multiplicative.toAdd m)

/-- The point `z(ζ) ∈ T(k) ⊆ G(k)` obtained by evaluating a cocharacter `z : CocharLattice k I`
at a scalar `ζ : kˣ`: on every character `α : CharLattice k I`, `α(z(ζ)) = ζ ^ (z α)`. -/
noncomputable def cocharEvalPoint (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (z : CocharLattice k I) (ζ : kˣ) : WithConv (A →ₐ[k] k) :=
  ((torusPointsEquiv I hT).symm
    { toFun := fun m => ζ ^ (z (Multiplicative.toAdd m))
      map_one' := by change ζ ^ z 0 = 1; rw [map_zero, zpow_zero]
      map_mul' := fun m₁ m₂ => by
        change ζ ^ z (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂) = _
        rw [map_add, zpow_add] }).1

lemma cocharEvalPoint_killsIdeal (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (z : CocharLattice k I) (ζ : kˣ) :
    KillsIdeal k A I (cocharEvalPoint I hT z ζ) :=
  (mem_killSubgroup_iff I _).mp (Subtype.coe_prop _)

lemma charEval_cocharEvalPoint (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (z : CocharLattice k I) (ζ : kˣ) (α : CharLattice k I) :
    charEval I hT α ⟨cocharEvalPoint I hT z ζ,
      (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT z ζ)⟩ = ζ ^ (z α) := by
  change (torusPointsEquiv I hT ((torusPointsEquiv I hT).symm _)) (Multiplicative.ofAdd α) = _
  rw [(torusPointsEquiv I hT).apply_symm_apply]
  rfl

lemma cocharEvalPoint_zero (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k))) (ζ : kˣ) :
    cocharEvalPoint I hT 0 ζ = 1 := by
  have h := killSubgroup_ext_charEval I hT
    (t₁ := ⟨cocharEvalPoint I hT 0 ζ,
      (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT 0 ζ)⟩)
    (t₂ := 1) fun α => by
    rw [charEval_cocharEvalPoint, charEval_one_right]; simp
  exact congrArg Subtype.val h

lemma cocharEvalPoint_add (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (z₁ z₂ : CocharLattice k I) (ζ : kˣ) :
    cocharEvalPoint I hT (z₁ + z₂) ζ =
      cocharEvalPoint I hT z₁ ζ * cocharEvalPoint I hT z₂ ζ := by
  let t₁ : killSubgroup (k := k) I := ⟨cocharEvalPoint I hT z₁ ζ,
    (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT z₁ ζ)⟩
  let t₂ : killSubgroup (k := k) I := ⟨cocharEvalPoint I hT z₂ ζ,
    (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT z₂ ζ)⟩
  let t₁₂ : killSubgroup (k := k) I := ⟨cocharEvalPoint I hT (z₁ + z₂) ζ,
    (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT (z₁ + z₂) ζ)⟩
  have h : t₁₂ = t₁ * t₂ := killSubgroup_ext_charEval I hT fun α => by
    rw [charEval_mul_right, charEval_cocharEvalPoint, charEval_cocharEvalPoint,
      charEval_cocharEvalPoint, AddMonoidHom.add_apply, zpow_add]
  exact congrArg Subtype.val h

lemma cocharEvalPoint_pow (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (z : CocharLattice k I) (ζ : kˣ) (n : ℕ) :
    (cocharEvalPoint I hT z ζ) ^ n = cocharEvalPoint I hT (n • z) ζ := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul, cocharEvalPoint_zero]
  | succ n ih => rw [pow_succ, ih, succ_nsmul, cocharEvalPoint_add]

lemma cocharEvalPoint_pow_eq_one_of_pow (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (z : CocharLattice k I) {ζ : kˣ} {m : ℕ} (hζ : ζ ^ m = 1) :
    (cocharEvalPoint I hT z ζ) ^ m = 1 := by
  rw [cocharEvalPoint_pow]
  have h := killSubgroup_ext_charEval I hT
    (t₁ := ⟨cocharEvalPoint I hT (m • z) ζ,
      (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT (m • z) ζ)⟩)
    (t₂ := 1) fun α => by
    rw [charEval_cocharEvalPoint, charEval_one_right, AddMonoidHom.smul_apply, nsmul_eq_mul,
      zpow_mul, zpow_natCast, hζ, one_zpow]
  exact congrArg Subtype.val h

/-- For a primitive `m`-th root of unity `ζ`, `z₁(ζ) = z₂(ζ)` iff `(m : ℤ) ∣ z₁ α - z₂ α` for
all characters `α` iff `z₁ - z₂ = (m : ℤ) • y` for some cocharacter `y`. -/
lemma cocharEvalPoint_eq_iff (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {z₁ z₂ : CocharLattice k I} {ζ : kˣ} {m : ℕ} (hζ : orderOf ζ = m) :
    cocharEvalPoint I hT z₁ ζ = cocharEvalPoint I hT z₂ ζ ↔
      ∃ y : CocharLattice k I, z₁ - z₂ = (m : ℤ) • y := by
  have hdiv_iff : cocharEvalPoint I hT z₁ ζ = cocharEvalPoint I hT z₂ ζ ↔
      ∀ α : CharLattice k I, (m : ℤ) ∣ z₁ α - z₂ α := by
    constructor
    · intro heq α
      have h1 : charEval I hT α ⟨cocharEvalPoint I hT z₁ ζ,
          (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT z₁ ζ)⟩ =
          charEval I hT α ⟨cocharEvalPoint I hT z₂ ζ,
          (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT z₂ ζ)⟩ := by
        congr 1; exact Subtype.ext heq
      rw [charEval_cocharEvalPoint, charEval_cocharEvalPoint] at h1
      rw [← hζ, orderOf_dvd_iff_zpow_eq_one, zpow_sub, h1, mul_inv_cancel]
    · intro hdvd
      have h := killSubgroup_ext_charEval I hT
        (t₁ := ⟨cocharEvalPoint I hT z₁ ζ,
          (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT z₁ ζ)⟩)
        (t₂ := ⟨cocharEvalPoint I hT z₂ ζ,
          (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT z₂ ζ)⟩) fun α => by
        rw [charEval_cocharEvalPoint, charEval_cocharEvalPoint]
        have h1 : ζ ^ (z₁ α - z₂ α) = 1 := (orderOf_dvd_iff_zpow_eq_one.mp (hζ.symm ▸ hdvd α))
        rwa [zpow_sub, mul_inv_eq_one] at h1
      exact congrArg Subtype.val h
  rw [hdiv_iff]
  constructor
  · intro hdvd
    haveI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT
    let B := Module.Free.chooseBasis ℤ (CharLattice k I)
    have hq : ∀ j, ∃ c : ℤ, z₁ (B j) - z₂ (B j) = (m : ℤ) * c := fun j => hdvd (B j)
    choose c hc using hq
    let yL : CharLattice k I →ₗ[ℤ] ℤ := B.constr ℤ c
    refine ⟨yL.toAddMonoidHom, ?_⟩
    apply AddMonoidHom.ext
    have hL : (z₁ - z₂).toIntLinearMap = (m : ℤ) • yL := by
      apply B.ext; intro j
      change z₁ (B j) - z₂ (B j) = (m : ℤ) * yL (B j)
      rw [hc j, B.constr_basis ℤ c j]
    intro α
    exact DFunLike.congr_fun hL α
  · rintro ⟨y, hy⟩ α
    refine ⟨y α, ?_⟩
    have h := DFunLike.congr_fun hy α
    change z₁ α - z₂ α = (m : ℤ) • y α at h
    rwa [zsmul_eq_mul] at h

/-- Every `m`-torsion point `x ∈ T(k)` (`x ^ m = 1`, `orderOf ζ = m`) is of the form
`cocharEvalPoint I hT z ζ` for some cocharacter `z : CocharLattice k I`. -/
lemma exists_cocharEvalPoint_eq_of_pow_eq_one (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    {x : WithConv (A →ₐ[k] k)} (hx : KillsIdeal k A I x)
    {m : ℕ} (hm : 0 < m) (hpow : x ^ m = 1) {ζ : kˣ} (hζ : orderOf ζ = m) :
    ∃ z : CocharLattice k I, x = cocharEvalPoint I hT z ζ := by
  classical
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT
  let B := Module.Free.chooseBasis ℤ (CharLattice k I)
  let x' : killSubgroup (k := k) I := ⟨x, (mem_killSubgroup_iff I x).mpr hx⟩
  -- Every `m`-th root of unity in `kˣ` is a power of `ζ`!
  have hζ_mem : ζ ∈ rootsOfUnity m k := by
    rw [mem_rootsOfUnity]; change ζ ^ m = 1; rw [← hζ, pow_orderOf_eq_one]
  let ζU : rootsOfUnity m k := ⟨ζ, hζ_mem⟩
  have hgen : ∀ u : rootsOfUnity m k, u ∈ Subgroup.zpowers ζU := by
    -- `Nat.card (rootsOfUnity m k) ≤ m = Nat.card (zpowers ζU)`!
    have hle : Nat.card (rootsOfUnity m k) ≤ m := by
      haveI : Finite (rootsOfUnity m k) := inferInstance
      have h1 : ∀ u : rootsOfUnity m k, (u.1 : k) ^ m = 1 := fun u => by
        have hu : (u.1 : kˣ) ^ m = 1 := (mem_rootsOfUnity m u.1).mp u.2
        rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
      let S : Finset k := (Polynomial.X ^ m - 1 : Polynomial k).roots.toFinset
      have hne : (Polynomial.X ^ m - 1 : Polynomial k) ≠ 0 := by
        intro h0
        have h1 := congrArg (fun P : Polynomial k => P.coeff m) h0
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hm.ne'] at h1
      have hcard_S : S.card ≤ m := by
        calc S.card ≤ (Polynomial.X ^ m - 1 : Polynomial k).roots.card := Multiset.toFinset_card_le _
          _ ≤ (Polynomial.X ^ m - 1 : Polynomial k).natDegree := Polynomial.card_roots' _
          _ ≤ m := by
            have hdeg : (Polynomial.X ^ m - 1 : Polynomial k).natDegree ≤
                max (Polynomial.X ^ m : Polynomial k).natDegree (1 : Polynomial k).natDegree :=
              Polynomial.natDegree_sub_le _ _
            simpa [Polynomial.natDegree_X_pow] using hdeg
      let inj : rootsOfUnity m k → S := fun u =>
        ⟨(u.1 : k), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (by
          simp [h1 u]))⟩
      have hinj : Function.Injective inj := fun u₁ u₂ h =>
        Subtype.ext (Units.ext (congrArg Subtype.val h))
      exact (Nat.card_le_card_of_injective inj hinj).trans (by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact hcard_S)
    have hcard_z : Nat.card (Subgroup.zpowers ζU) = m := by
      rw [Nat.card_zpowers]
      have : orderOf ζU = orderOf ζ :=
        (orderOf_injective (rootsOfUnity m k).subtype Subtype.val_injective ζU).symm
      rw [this, hζ]
    have htop : Subgroup.zpowers ζU = ⊤ := by
      haveI : Finite (rootsOfUnity m k) := inferInstance
      have hcard_eq : Nat.card (Subgroup.zpowers ζU) = Nat.card (rootsOfUnity m k) :=
        le_antisymm
          (Nat.card_le_card_of_injective (Subgroup.zpowers ζU).subtype Subtype.val_injective)
          (hcard_z.symm ▸ hle)
      have hidx : (Subgroup.zpowers ζU).index = 1 := by
        have hmul := Subgroup.card_mul_index (Subgroup.zpowers ζU)
        rw [hcard_eq] at hmul
        have hpos : 0 < Nat.card (rootsOfUnity m k) := Nat.card_pos
        nlinarith
      exact Subgroup.index_eq_one.mp hidx
    intro u; rw [htop]; trivial
  have hbasis : ∀ j, ∃ c : ℤ, charEval I hT (B j) x' = ζ ^ c := by
    intro j
    have hu_mem : charEval I hT (B j) x' ∈ rootsOfUnity m k := by
      rw [mem_rootsOfUnity]
      have hxp : x' ^ m = 1 := Subtype.ext (by simp [x', hpow])
      change (torusPointsEquiv I hT x' (Multiplicative.ofAdd (B j))) ^ m = 1
      rw [← MonoidHom.pow_apply, ← map_pow, hxp, map_one]; rfl
    obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨charEval I hT (B j) x', hu_mem⟩)
    refine ⟨c, ?_⟩
    have hc' := congrArg Subtype.val hc
    simpa [ζU] using hc'.symm
  choose c hc using hbasis
  let zL : CharLattice k I →ₗ[ℤ] ℤ := B.constr ℤ c
  refine ⟨zL.toAddMonoidHom, ?_⟩
  have heq : x' = ⟨cocharEvalPoint I hT zL.toAddMonoidHom ζ,
      (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT zL.toAddMonoidHom ζ)⟩ := by
    apply killSubgroup_ext_charEval I hT
    intro α
    rw [charEval_cocharEvalPoint]
    have hrep : α = ∑ j ∈ (B.repr α).support, (B.repr α j) • B j := by
      have h1 := (B.linearCombination_repr α).symm
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      exact h1
    rw [hrep]
    have hL : ∀ (s : Finset (Module.Free.ChooseBasisIndex ℤ (CharLattice k I)))
        (f : Module.Free.ChooseBasisIndex ℤ (CharLattice k I) → CharLattice k I),
        charEval I hT (∑ i ∈ s, f i) x' = ∏ i ∈ s, charEval I hT (f i) x' := by
      intro s f
      induction s using Finset.induction with
      | empty => simp [charEval_zero_left]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, charEval_add_left, ih]
    have hzpow_sum : ∀ (s : Finset (Module.Free.ChooseBasisIndex ℤ (CharLattice k I)))
        (g : Module.Free.ChooseBasisIndex ℤ (CharLattice k I) → ℤ),
        ζ ^ (∑ i ∈ s, g i) = ∏ i ∈ s, ζ ^ (g i) := by
      intro s g
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]
    rw [hL, map_sum, hzpow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [charEval_zsmul_left, hc j, map_zsmul, zsmul_eq_mul, zpow_mul, ← zpow_mul]
    change ζ ^ (c j * (B.repr α) j) = (ζ ^ ((B.repr α) j)) ^ zL (B j)
    rw [← zpow_mul, mul_comm, B.constr_basis ℤ c j]
  exact congrArg Subtype.val heq

/-- Conjugation by `n ∈ N_G(T)(k)` acts on `charEval` via `w⁻¹ • α`, where `w = [n] ∈ W(G, T)`. -/
lemma conj_charEval [IsDomain A] [Algebra.FiniteType k A] (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (n : normalizerPoints k I) (t : killSubgroup (k := k) I) (α : CharLattice k I)
    (ht' : n.1 * t.1 * n.1⁻¹ ∈ killSubgroup (k := k) I :=
      (mem_killSubgroup_iff I _).mpr
        (((mem_normalizerPoints_iff I n.1).mp n.2 t.1 ((mem_killSubgroup_iff I t.1).mp t.2)).1)) :
    charEval I hT α ⟨n.1 * t.1 * n.1⁻¹, ht'⟩ =
      charEval I hT ((QuotientGroup.mk n : WeylGroup k I)⁻¹ • α) t := by
  apply Units.ext
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective α.toMul.val
  have hf1 : torusChar I hT f = AddMonoidAlgebra.single α (1 : k) := by
    rw [torusChar_apply, hf]
    exact torusCharEquiv_groupLike I hT α.toMul
  have hf2 : torusChar I hT (conjAlgEquiv n.1 f) =
      AddMonoidAlgebra.single ((QuotientGroup.mk n : WeylGroup k I)⁻¹ • α) (1 : k) := by
    rw [torusChar_conjAlgEquiv I hT n f, hf1, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  rw [charEval_val_eq I hT α ⟨n.1 * t.1 * n.1⁻¹, ht'⟩ hf1,
    charEval_val_eq I hT ((QuotientGroup.mk n : WeylGroup k I)⁻¹ • α) t hf2]
  exact (AlgHom.congr_fun (comp_conjAlgEquiv t.1 n.1) f).symm

/-- Conjugation by `n ∈ N_G(T)(k)` sends `cocharEvalPoint z ζ` to
`cocharEvalPoint (weylActY (weylGroupEquivRootDatum [n]) z) ζ`. -/
lemma conj_cocharEvalPoint [IsDomain A] [Algebra.FiniteType k A]
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (n : normalizerPoints k I) (z : CocharLattice k I) (ζ : kˣ) :
    letI := finite_rootSet_subtype I hT
    letI := isReduced_reductiveRootDatum I hred hT
    n.1 * cocharEvalPoint I hT.isTorus z ζ * n.1⁻¹ =
      cocharEvalPoint I hT.isTorus
        (weylActY (weylGroupEquivRootDatum I hred hT (QuotientGroup.mk n)) z) ζ := by
  letI := finite_rootSet_subtype I hT
  letI := isReduced_reductiveRootDatum I hred hT
  let t : killSubgroup (k := k) I := ⟨cocharEvalPoint I hT.isTorus z ζ,
    (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT.isTorus z ζ)⟩
  have ht' : n.1 * t.1 * n.1⁻¹ ∈ killSubgroup (k := k) I :=
    (mem_killSubgroup_iff I _).mpr
      (((mem_normalizerPoints_iff I n.1).mp n.2 t.1 ((mem_killSubgroup_iff I t.1).mp t.2)).1)
  have heq : (⟨n.1 * t.1 * n.1⁻¹, ht'⟩ : killSubgroup (k := k) I) =
      ⟨cocharEvalPoint I hT.isTorus
        (weylActY (weylGroupEquivRootDatum I hred hT (QuotientGroup.mk n)) z) ζ,
       (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT.isTorus _ ζ)⟩ := by
    apply killSubgroup_ext_charEval I hT.isTorus; intro α
    rw [conj_charEval I hT.isTorus n t α, charEval_cocharEvalPoint, charEval_cocharEvalPoint]
    congr 1
    change z ((QuotientGroup.mk n : WeylGroup k I)⁻¹ • α) =
      ((weylGroupEquivRootDatum I hred hT (QuotientGroup.mk n))⁻¹.1.coweightMap z) α
    rw [← map_inv, weylGroupEquivRootDatum_coweightMap, inv_inv]
    rfl
  exact congrArg Subtype.val heq

end TorusEvaluation

local instance isHopfIdeal_map_mk_local {k : Type u} [Field k] {A : Type u} [CommRing A]
    [HopfAlgebra k A] (C I : Ideal A) [C.IsHopfIdeal k] [I.IsHopfIdeal k] :
    (Ideal.map (Ideal.Quotient.mk C) I).IsHopfIdeal k :=
  isHopfIdeal_map_mk (k := k) C I

local instance finiteType_quot_local {k : Type u} [Field k] {A : Type u} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (C : Ideal A) :
    Algebra.FiniteType k (A ⧸ C) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k C) Ideal.Quotient.mk_surjective

/-! ### Section 2: Lie algebra, root system, Weyl group, and coroots of `C_G(E)°` -/

section CentralizerRootDatum

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **Transvection uniqueness lemma**: if `w ∈ WeylGroup k I` acts on `X(T)` as a reflection
`x ↦ x - f(x) • α` for a root `α ∈ Φ` with `f(α) = 2`, then `w = s_α` and `f = α^∨`. -/
lemma weyl_reflection_unique_of_smul (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (w : WeylGroup k I) {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (f : CocharLattice k I) (hfα : f α = 2)
    (hw : ∀ x : CharLattice k I, w • x = x - f x • α) :
    w = (weylRootDatum I hred hT).s α ∧ f = (weylRootDatum I hred hT).coroot α := by
  haveI : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  haveI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  haveI : FaithfulSMul (WeylGroup k I) (CharLattice k I) :=
    faithfulSMul_weylGroup_charLattice I hT.isTorus
  let sα := (weylRootDatum I hred hT).s α
  let cα := (weylRootDatum I hred hT).coroot α
  obtain ⟨hcα, hsα⟩ := weylRootDatum_s_smul I hred hT hα
  let u : WeylGroup k I := w * sα
  have hu_smul : ∀ x : CharLattice k I, u • x = x + (cα x - f x) • α := by
    intro x
    change (w * sα) • x = _
    rw [mul_smul, hsα x, hw, map_sub, map_zsmul, hfα, zsmul_eq_mul]
    have h1 : (f x - cα x * 2) • α = f x • α - (cα x • α + cα x • α) := by
      rw [sub_smul, mul_comm (cα x) 2, mul_zsmul, two_zsmul]
    have h2 : (cα x - f x) • α = cα x • α - f x • α := sub_smul _ _ _
    change x - cα x • α - (f x - cα x * 2) • α = x + (cα x - f x) • α
    rw [h1, h2]
    abel
  have huα : u • α = α := by
    rw [hu_smul, hcα, hfα, sub_self, zero_zsmul, add_zero]
  have hu_zsmul : ∀ (c : ℤ) (y : CharLattice k I), u • (c • y) = c • (u • y) :=
    fun c y => map_zsmul (DistribSMul.toAddMonoidHom (CharLattice k I) u) c y
  have hu_pow : ∀ (m : ℕ) (x : CharLattice k I),
      (u ^ m) • x = x + (m : ℤ) • ((cα x - f x) • α) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ', mul_smul, ih, smul_add, hu_zsmul, hu_zsmul, huα, hu_smul]
      push_cast
      rw [add_zsmul, one_zsmul]; abel
  let N := Nat.card (WeylGroup k I)
  have hN_pos : 0 < N := Nat.card_pos
  have huN : u ^ N = 1 := pow_card_eq_one'
  have hf_eq : f = cα := by
    apply AddMonoidHom.ext; intro x
    have h1 := hu_pow N x
    rw [huN, one_smul] at h1
    have h0 : ((N : ℤ) * (cα x - f x)) • α = 0 := by
      rw [mul_zsmul]
      have h2 := congrArg (· - x) h1.symm
      simp only [add_sub_cancel_left, sub_self] at h2
      exact h2
    have hne0 : α ≠ 0 := hα.1
    have hcoeff0 : (N : ℤ) * (cα x - f x) = 0 := by
      by_contra hne
      exact hne0 ((smul_eq_zero.mp h0).resolve_left hne)
    have hsub0 : cα x - f x = 0 :=
      (mul_eq_zero.mp hcoeff0).resolve_left (Int.natCast_ne_zero.mpr hN_pos.ne')
    exact (sub_eq_zero.mp hsub0).symm
  have hu1 : u = 1 := by
    apply eq_of_smul_eq_smul (α := CharLattice k I)
    intro x
    rw [hu_smul, hf_eq, sub_self, zero_zsmul, add_zero, one_smul]
  have hsα_sq : sα * sα = 1 := by
    apply eq_of_smul_eq_smul (α := CharLattice k I)
    intro x
    rw [mul_smul, hsα, hsα, map_sub, map_zsmul, hcα, zsmul_eq_mul, one_smul]
    have h1 : (cα x - cα x * 2) • α = cα x • α - (cα x • α + cα x • α) := by
      rw [sub_smul, mul_comm (cα x) 2, mul_zsmul, two_zsmul]
    change x - cα x • α - (cα x - cα x * 2) • α = x
    rw [h1]
    abel
  have hw_eq : w = sα := by
    calc w = w * (sα * sα) := by rw [hsα_sq, mul_one]
      _ = u * sα := by rw [← mul_assoc]
      _ = sα := by rw [hu1, one_mul]
  exact ⟨hw_eq, hf_eq⟩

/-- Characters of `T = Spec (A ⧸ I)` that vanish identically on a subgroup `E ≤ T(k)`. -/
noncomputable def torusSubgroupPerp (I : Ideal A) [I.IsHopfIdeal k]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (E : Subgroup (WithConv (A →ₐ[k] k))) (hET : ∀ x ∈ E, KillsIdeal k A I x) :
    AddSubgroup (CharLattice k I) where
  carrier := {α | ∀ x : E, charEval I hT α ⟨x.1, (mem_killSubgroup_iff I x.1).mpr (hET x.1 x.2)⟩ = 1}
  zero_mem' := fun _ => charEval_zero_left I hT _
  add_mem' := fun ha hb x => by rw [charEval_add_left, ha x, hb x, mul_one]
  neg_mem' := fun ha x => by rw [charEval_neg_left, ha x, inv_one]

/-- **Exact diagonalizable ideal of a finite subgroup `E ≤ T(k)` of order prime to `char k`**:
the kernel `I_D` of `kerCharHom I hT (QuotientAddGroup.mk' (torusSubgroupPerp I hT E hET))` satisfies:
1. `I_D` is a reduced Hopf ideal with `(A ⧸ I_D) ≃ₐc[k] DiagHopf k (X(T) ⧸ K_E)`;
2. `KillsIdeal k A I_D g ↔ g ∈ (E : Set _)`. -/
lemma diagIdeal_of_finite_torus_subgroup (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hET : ∀ x ∈ E, KillsIdeal k A I x) (hEk : (Nat.card E : k) ≠ 0) :
    let K_E := torusSubgroupPerp I hT E hET
    let M_E := CharLattice k I ⧸ K_E
    let π_E : CharLattice k I →+ M_E := QuotientAddGroup.mk' K_E
    let I_D := RingHom.ker (kerCharHom I hT π_E).toAlgHom.toRingHom
    Finite M_E ∧ (Nat.card M_E : k) ≠ 0 ∧
    I_D.IsHopfIdeal k ∧ _root_.IsReduced (A ⧸ I_D) ∧
    (∃ eD : (A ⧸ I_D) ≃ₐc[k] AddMonoidAlgebra k M_E,
      ∀ a : A, eD (Ideal.Quotient.mk I_D a) = kerCharHom I hT π_E a) ∧
    (∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I_D g ↔ g ∈ (E : Set (WithConv (A →ₐ[k] k)))) := by
  intro K_E M_E π_E I_D
  -- Helper: `E` is commutative, so `Nat.card (E →* kˣ) = Nat.card E`!
  have hcard_dualE : Nat.card (E →* kˣ) = Nat.card E ∧ Finite (E →* kˣ) := by
    let hcomm : CommGroup E :=
      { (inferInstance : Group E) with
        mul_comm := fun x y => Subtype.ext (killSubgroup_comm_of_isTorus I hT (hET x.1 x.2) (hET y.1 y.2)) }
    exact ⟨@card_monoidHom_units_eq _ _ _ _ hcomm _ hEk, finite_monoidHom_units (k := k) E⟩
  let inclE : E →* killSubgroup (k := k) I :=
    { toFun := fun x => ⟨x.1, (mem_killSubgroup_iff I x.1).mpr (hET x.1 x.2)⟩
      map_one' := Subtype.ext ((OneMemClass.coe_one E).trans (OneMemClass.coe_one _).symm)
      map_mul' := fun x y => Subtype.ext ((Subgroup.coe_mul E x y).trans (Subgroup.coe_mul _ _ _).symm) }
  -- Inject `M_E ↪ (E →* kˣ)`!
  let toDualE : CharLattice k I →+ Additive (E →* kˣ) :=
    { toFun := fun α => Additive.ofMul
        { toFun := fun x => charEval I hT α (inclE x)
          map_one' := by rw [map_one, charEval_one_right]
          map_mul' := fun x y => by rw [map_mul, charEval_mul_right] }
      map_zero' := by
        apply Additive.toMul.injective; apply MonoidHom.ext; intro x
        exact charEval_zero_left I hT (inclE x)
      map_add' := fun α β => by
        apply Additive.toMul.injective; apply MonoidHom.ext; intro x
        exact charEval_add_left I hT α β (inclE x) }
  have hinjM_ker : K_E ≤ toDualE.ker := fun α hα =>
    Additive.toMul.injective (MonoidHom.ext fun x => hα x)
  let injM : M_E →+ Additive (E →* kˣ) :=
    QuotientAddGroup.lift K_E toDualE hinjM_ker
  have hinjM : Function.Injective injM := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using QuotientAddGroup.induction_on with | _ α =>
    change injM (QuotientAddGroup.mk α) = 0 at hq
    dsimp only [injM] at hq
    rw [QuotientAddGroup.lift_mk] at hq
    apply (QuotientAddGroup.eq_zero_iff α).mpr
    intro x
    exact congrArg (fun φ : E →* kˣ => φ x) (congrArg Additive.toMul hq)
  haveI : Finite (E →* kˣ) := hcard_dualE.2
  haveI : Finite M_E := Finite.of_injective injM hinjM
  -- Inject `E ↪ (Multiplicative M_E →* kˣ)`!
  let evalAdd : E → CharLattice k I →+ Additive kˣ := fun x =>
    { toFun := fun α => Additive.ofMul (charEval I hT α (inclE x))
      map_zero' := by change Additive.ofMul (charEval I hT 0 (inclE x)) = 0; rw [charEval_zero_left]; rfl
      map_add' := fun α β => by
        change Additive.ofMul (charEval I hT (α + β) (inclE x)) = _
        rw [charEval_add_left]; rfl }
  let evalQuot : E → M_E →+ Additive kˣ := fun x =>
    QuotientAddGroup.lift K_E (evalAdd x) fun α hα => by
      have hx : charEval I hT α (inclE x) = 1 := hα x
      change Additive.ofMul (charEval I hT α (inclE x)) = 0
      rw [hx]; rfl
  let injE : E →* (Multiplicative M_E →* kˣ) :=
    { toFun := fun x =>
        { toFun := fun m => Additive.toMul (evalQuot x (Multiplicative.toAdd m))
          map_one' := by change Additive.toMul (evalQuot x 0) = 1; rw [map_zero]; rfl
          map_mul' := fun m₁ m₂ => by
            change Additive.toMul (evalQuot x (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)) = _
            rw [map_add]; rfl }
      map_one' := by
        apply MonoidHom.ext; intro m
        induction m using Multiplicative.rec with | ofAdd q =>
        induction q using QuotientAddGroup.induction_on with | _ α =>
        change Additive.toMul (evalQuot 1 (QuotientAddGroup.mk α)) = 1
        dsimp only [evalQuot]
        rw [QuotientAddGroup.lift_mk]
        change charEval I hT α (inclE 1) = 1
        rw [map_one, charEval_one_right]
      map_mul' := fun x y => by
        apply MonoidHom.ext; intro m
        induction m using Multiplicative.rec with | ofAdd q =>
        induction q using QuotientAddGroup.induction_on with | _ α =>
        change Additive.toMul (evalQuot (x * y) (QuotientAddGroup.mk α)) =
          Additive.toMul (evalQuot x (QuotientAddGroup.mk α)) *
            Additive.toMul (evalQuot y (QuotientAddGroup.mk α))
        dsimp only [evalQuot]
        rw [QuotientAddGroup.lift_mk, QuotientAddGroup.lift_mk, QuotientAddGroup.lift_mk]
        change charEval I hT α (inclE (x * y)) =
          charEval I hT α (inclE x) * charEval I hT α (inclE y)
        rw [map_mul, charEval_mul_right] }
  have hinjE_apply : ∀ (x : E) (α : CharLattice k I),
      injE x (Multiplicative.ofAdd (π_E α)) = charEval I hT α (inclE x) := fun x α => by
    change Additive.toMul (evalQuot x (QuotientAddGroup.mk α)) = _
    dsimp only [evalQuot]
    rw [QuotientAddGroup.lift_mk]; rfl
  have hinjE : Function.Injective injE := by
    intro x y hxy
    apply Subtype.ext
    have hsub : inclE x = inclE y := by
      apply killSubgroup_ext_charEval I hT; intro α
      rw [← hinjE_apply x α, ← hinjE_apply y α, hxy]
    exact congrArg (fun t : killSubgroup (k := k) I => t.1) hsub
  haveI : Finite (Multiplicative M_E →* kˣ) := finite_monoidHom_units (k := k) (Multiplicative M_E)
  have hle1 : Nat.card M_E ≤ Nat.card E := by
    calc Nat.card M_E ≤ Nat.card (Additive (E →* kˣ)) := Nat.card_le_card_of_injective injM hinjM
      _ = Nat.card (E →* kˣ) := Nat.card_congr Additive.toMul
      _ = Nat.card E := hcard_dualE.1
  have hle2 : Nat.card E ≤ Nat.card (Multiplicative M_E →* kˣ) :=
    Nat.card_le_card_of_injective injE hinjE
  have hle3 : Nat.card (Multiplicative M_E →* kˣ) ≤ Nat.card M_E := by
    have hdvd := card_monoidHom_units_dvd (k := k) (Multiplicative M_E)
    rw [Nat.card_congr Multiplicative.toAdd] at hdvd
    exact Nat.le_of_dvd Nat.card_pos hdvd
  have hcard_eq : Nat.card M_E = Nat.card E := le_antisymm hle1 (hle2.trans hle3)
  have hcard_dual : Nat.card E = Nat.card (Multiplicative M_E →* kˣ) :=
    le_antisymm hle2 (hle3.trans hle1)
  have hsurjE : Function.Surjective injE := by
    letI := Fintype.ofFinite E
    letI := Fintype.ofFinite (Multiplicative M_E →* kˣ)
    have hc : Fintype.card E = Fintype.card (Multiplicative M_E →* kˣ) := by
      rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact ((Fintype.bijective_iff_injective_and_card injE).mpr ⟨hinjE, hc⟩).2
  have hMk : (Nat.card M_E : k) ≠ 0 := hcard_eq.symm ▸ hEk
  have hsurj_ker : Function.Surjective (kerCharHom I hT π_E) := by
    have h1 : Function.Surjective (AddMonoidAlgebra.mapDomainBialgHom k π_E) := by
      intro f
      classical
      have hrep : f = ∑ m ∈ f.coeff.support, f.coeff m • AddMonoidAlgebra.single m (1 : k) := by
        ext m
        rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
        by_cases hm : m ∈ f.coeff.support
        · rw [Finset.sum_eq_single m]
          · simp [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single]
          · intro b _ hbm; simp [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, hbm]
          · intro h; exact absurd hm h
        · rw [Finsupp.notMem_support_iff.mp hm]
          exact (Finset.sum_eq_zero fun b hb => by
            have hbm : b ≠ m := fun h => hm (h ▸ hb)
            simp [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, hbm]).symm
      choose lift hlift using fun m : M_E => QuotientAddGroup.mk'_surjective K_E m
      refine ⟨∑ m ∈ f.coeff.support, f.coeff m • AddMonoidAlgebra.single (lift m) (1 : k), ?_⟩
      conv_rhs => rw [hrep]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, AddMonoidAlgebra.mapDomainBialgHom_single, hlift m]
    exact h1.comp ((torusCharEquiv I hT).surjective.comp Ideal.Quotient.mk_surjective)
  have hID_hopf : I_D.IsHopfIdeal k := isHopfIdeal_ker_bialgHom (kerCharHom I hT π_E)
  let eD : (A ⧸ I_D) ≃ₐc[k] AddMonoidAlgebra k M_E :=
    quotBialgEquivOfSurjective I_D (kerCharHom I hT π_E) hsurj_ker fun _ => Iff.rfl
  have hID_red : _root_.IsReduced (A ⧸ I_D) := by
    have hredM := isReduced_diagHopf_of_card_ne_zero (k := k) hMk
    rw [isReduced_iff] at hredM ⊢
    intro z ⟨r, hr⟩
    have h0 : eD z = 0 := hredM (eD z) ⟨r, by rw [← map_pow, hr, map_zero]⟩
    exact eD.injective (h0.trans (map_zero eD).symm)
  -- Helper: evaluating `torusPointsEquiv I hT t` via `kPointsDiagEquiv.symm` on `torusChar I hT a` recovers `t.1.ofConv a`!
  have hdiag_eval : ∀ (t : killSubgroup (k := k) I) (a : A),
      ((kPointsDiagEquiv (k := k) (CharLattice k I)).symm (torusPointsEquiv I hT t)).ofConv
        (torusChar I hT a) = t.1.ofConv a := by
    intro t a
    let tI : WithConv ((A ⧸ I) →ₐ[k] k) :=
      WithConv.toConv (Ideal.Quotient.liftₐ I t.1.ofConv fun b hb => (mem_killSubgroup_iff I t.1).mp t.2 b hb)
    have h1 : (kPointsDiagEquiv (k := k) (CharLattice k I)).symm (torusPointsEquiv I hT t) =
        kPointsPullHom (k := k) (torusCharEquiv I hT).symm.toBialgHom tI :=
      (kPointsDiagEquiv (k := k) (CharLattice k I)).symm_apply_apply _
    rw [h1]
    change tI.ofConv ((torusCharEquiv I hT).symm (torusCharEquiv I hT (Ideal.Quotient.mk I a))) = _
    rw [(torusCharEquiv I hT).symm_apply_apply]; rfl
  have hpoint_eval : ∀ (x : E) (a : A),
      x.1.ofConv a = ((kPointsDiagEquiv (k := k) M_E).symm (injE x)).ofConv (kerCharHom I hT π_E a) := by
    intro x a
    have hcomp : ((kPointsDiagEquiv (k := k) M_E).symm (injE x)).ofConv.comp
        (AddMonoidAlgebra.mapDomainAlgHom k k π_E) =
        ((kPointsDiagEquiv (k := k) (CharLattice k I)).symm
          (torusPointsEquiv I hT (inclE x))).ofConv := by
      apply AddMonoidAlgebra.algHom_ext
      · intro α
        rw [AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
        have hL := congrArg (fun ψ : Multiplicative M_E →* kˣ => (ψ (Multiplicative.ofAdd (π_E α)) : k))
          ((kPointsDiagEquiv (k := k) M_E).apply_symm_apply (injE x))
        have hR := congrArg (fun ψ : Multiplicative (CharLattice k I) →* kˣ => (ψ (Multiplicative.ofAdd α) : k))
          ((kPointsDiagEquiv (k := k) (CharLattice k I)).apply_symm_apply
            (torusPointsEquiv I hT (inclE x)))
        change ((kPointsDiagEquiv (k := k) M_E).symm (injE x)).ofConv (AddMonoidAlgebra.single (π_E α) 1) =
          (injE x (Multiplicative.ofAdd (π_E α)) : k) at hL
        rw [hinjE_apply x α] at hL
        exact hL.trans hR.symm
      · exact AlgHom.ext fun c => (AlgHom.commutes _ c).trans (AlgHom.commutes _ c).symm
    rw [kerCharHom_apply, ← AlgHom.comp_apply, hcomp, hdiag_eval]; rfl
  refine ⟨inferInstance, hMk, hID_hopf, hID_red, ⟨eD, fun _ => rfl⟩, fun g => ?_⟩
  constructor
  · intro hg
    let gD : WithConv ((A ⧸ I_D) →ₐ[k] k) :=
      WithConv.toConv (Ideal.Quotient.liftₐ I_D g.ofConv fun a ha => hg a ha)
    let φ : Multiplicative M_E →* kˣ :=
      kPointsDiagEquiv (k := k) M_E (kPointsPullHom (k := k) eD.symm.toBialgHom gD)
    obtain ⟨x, hx⟩ := hsurjE φ
    suffices hgx : g = x.1 by rw [hgx]; exact x.2
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    have hga : g.ofConv a = ((kPointsDiagEquiv (k := k) M_E).symm φ).ofConv (kerCharHom I hT π_E a) := by
      have h1 : (kPointsDiagEquiv (k := k) M_E).symm φ =
          kPointsPullHom (k := k) eD.symm.toBialgHom gD := (kPointsDiagEquiv (k := k) M_E).symm_apply_apply _
      rw [h1]
      change g.ofConv a = gD.ofConv (eD.symm (eD (Ideal.Quotient.mk I_D a)))
      rw [eD.symm_apply_apply]; rfl
    rw [hga, ← hx, hpoint_eval x a]
  · intro hg a ha
    have h0 : kerCharHom I hT π_E a = 0 := ha
    rw [hpoint_eval ⟨g, hg⟩ a, h0, map_zero]

/-- **Lie algebra of `C_G(E)°`**: for a finite subgroup `E ≤ T(k)` with `(Nat.card E : k) ≠ 0`,
`pointDerivationKill (centralizerIdentityIdeal k A E)` equals
`pointDerivationKill (diagCentralizerIdeal k A (kerCharHom I hT π_E))`. -/
lemma pointDerivationKill_centralizerIdentityIdeal_eq (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hET : ∀ x ∈ E, KillsIdeal k A I x) (hEk : (Nat.card E : k) ≠ 0) :
    let K_E := torusSubgroupPerp I hT E hET
    let π_E : CharLattice k I →+ (CharLattice k I ⧸ K_E) := QuotientAddGroup.mk' K_E
    pointDerivationKill (k := k) (centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) =
      pointDerivationKill (k := k) (diagCentralizerIdeal k A (kerCharHom I hT π_E)) := by
  intro K_E π_E
  obtain ⟨_, _, hID_hopf, hID_red, ⟨eD, heD⟩, hID_pts⟩ :=
    diagIdeal_of_finite_torus_subgroup I hT E hET hEk
  let M_E := CharLattice k I ⧸ K_E
  let I_D := RingHom.ker (kerCharHom I hT π_E).toAlgHom.toRingHom
  haveI : I_D.IsHopfIdeal k := hID_hopf
  haveI : _root_.IsReduced (A ⧸ I_D) := hID_red
  let I_C := centralizerIdeal k A I_D
  have hIC_eq_diag : I_C = diagCentralizerIdeal k A (kerCharHom I hT π_E) := by
    have h1 := centralizerIdeal_eq_diagCentralizerIdeal (k := k) (A := A) I_D eD
    have hcomp : eD.toBialgHom.comp (Bialgebra.Quotient.mkBialgHom (R := k) I_D) =
        kerCharHom I hT π_E := by
      apply BialgHom.coe_algHom_injective; apply AlgHom.ext; intro a
      exact heD a
    rw [hcomp] at h1
    exact h1
  rw [← hIC_eq_diag]
  haveI : _root_.IsReduced (A ⧸ I_C) := isReduced_centralizer_of_diagEquiv I_D eD
  haveI : Algebra.FiniteType k (A ⧸ I_C) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I_C) Ideal.Quotient.mk_surjective
  let C0 := centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))
  haveI : Algebra.FiniteType k (A ⧸ C0) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k C0) Ideal.Quotient.mk_surjective
  -- Show `C0 = (identityComponentIdeal k (A ⧸ I_C)).comap (Ideal.Quotient.mk I_C)`!
  let p0 : Ideal (A ⧸ I_C) := identityComponentIdeal k (A ⧸ I_C)
  let I_C0 : Ideal A := p0.comap (Ideal.Quotient.mk I_C)
  haveI : I_C0.IsHopfIdeal k := isHopfIdeal_comap_mk (k := k) I_C p0
  haveI : p0.IsPrime := (identityComponentIdeal_mem_minimalPrimes k (A ⧸ I_C)).1.1
  haveI : I_C0.IsPrime := Ideal.comap_isPrime _ _
  have hIC_pts : ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A I_C g ↔ g ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k))) := by
    intro g
    rw [killsIdeal_centralizerIdeal_kPoints_iff, Subgroup.mem_centralizer_iff]
    constructor
    · intro h x hx
      have h1 := h x ((hID_pts x).mpr hx)
      exact (mul_inv_eq_iff_eq_mul.mp h1).symm
    · intro h x hx
      exact mul_inv_eq_iff_eq_mul.mpr (h x ((hID_pts x).mp hx)).symm
  have hC0_eq : C0 = I_C0 := by
    apply le_antisymm
    · refine centralizerIdentityIdeal_le (k := k) (A := A) _ I_C0 fun g hg => ?_
      refine (hIC_pts g).mp fun a ha => hg a ?_
      change Ideal.Quotient.mk I_C a ∈ p0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact zero_mem _
    · refine comap_identityComponentIdeal_le I_C C0 ?_ (killsIdeal_one (k := k) C0)
      exact le_of_forall_killsIdeal (k := k) I_C C0 fun g hg =>
        (hIC_pts g).mpr (mem_centralizer_of_killsIdeal_centralizerIdentityIdeal hg)
  have hle_kill : pointDerivationKill (k := k) C0 ≤ pointDerivationKill (k := k) I_C := by
    intro D hD a ha
    apply hD a
    rw [hC0_eq]
    change Ideal.Quotient.mk I_C a ∈ p0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact zero_mem _
  -- Equal `finrank`s via `algDim_eq_finrank_pointDerivation` + `algDim_quotient_identityComponentIdeal`!
  let eC0 : (A ⧸ C0) ≃ₐ[k] ((A ⧸ I_C) ⧸ p0) :=
    AlgEquiv.ofBijective
      (Ideal.Quotient.liftₐ C0 ((Ideal.Quotient.mkₐ k p0).comp (Ideal.Quotient.mkₐ k I_C))
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (by
          change a ∈ I_C0; rwa [← hC0_eq])))
      ⟨fun x y hxy => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply Ideal.Quotient.eq.mpr
        rw [hC0_eq]
        change Ideal.Quotient.mk I_C (a - b) ∈ p0
        rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        exact hxy,
       fun z => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk C0 a, rfl⟩⟩
  have hdim_eq : algDim (A ⧸ C0) = algDim (A ⧸ I_C) := by
    rw [algDim_eq_of_ringEquiv eC0.toRingEquiv, algDim_quotient_identityComponentIdeal]
  obtain ⟨hfin0, hfr0⟩ := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ C0)
  obtain ⟨hfinC, hfrC⟩ := algDim_eq_finrank_pointDerivation (k := k) (A := A ⧸ I_C)
  let eq0 := pointDerivationQuotEquiv (k := k) C0
  let eqC := pointDerivationQuotEquiv (k := k) I_C
  haveI : Module.Finite k (pointDerivationKill (k := k) I_C) := Module.Finite.equiv eqC
  have hfr_eq : Module.finrank k (pointDerivationKill (k := k) C0) =
      Module.finrank k (pointDerivationKill (k := k) I_C) := by
    rw [← LinearEquiv.finrank_eq eq0, ← LinearEquiv.finrank_eq eqC, hfr0, hfrC, hdim_eq]
  exact Submodule.eq_of_le_of_finrank_eq hle_kill hfr_eq

/-- For a finite subgroup `E ≤ T(k)`, `C_G(E)°` contains `T` (`centralizerIdentityIdeal k A E ≤ I`). -/
lemma centralizerIdentityIdeal_le_torus (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (E : Subgroup (WithConv (A →ₐ[k] k))) (hET : ∀ x ∈ E, KillsIdeal k A I x) :
    centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))) ≤ I := by
  haveI : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  refine centralizerIdentityIdeal_le (k := k) (A := A) _ I fun t ht => ?_
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  exact killSubgroup_comm_of_isTorus I hT (hET x hx) ht

/-- Given a connected reductive subgroup `H = Spec (A ⧸ C)` with `C ≤ I` (`T ≤ H`), the canonical
isomorphism `((A ⧸ C) ⧸ I_H) ≃ₐc[k] (A ⧸ I)` induces `CharLattice k I_H ≃+ CharLattice k I`
and `CocharLattice k I_H ≃+ CocharLattice k I`. -/
noncomputable def subquotCharEquiv (C I : Ideal A) [C.IsHopfIdeal k] [I.IsHopfIdeal k] (hCI : C ≤ I) :
    CharLattice k (Ideal.map (Ideal.Quotient.mk C) I) ≃+ CharLattice k I :=
  let eIC := (map_mk_hopfIdeal_properties (k := k) C I hCI).2.choose
  MulEquiv.toAdditive (groupLikeMulEquiv eIC)

noncomputable def subquotCocharEquiv (C I : Ideal A) [C.IsHopfIdeal k] [I.IsHopfIdeal k] (hCI : C ≤ I) :
    CocharLattice k (Ideal.map (Ideal.Quotient.mk C) I) ≃+ CocharLattice k I where
  toFun y := y.comp (subquotCharEquiv (k := k) C I hCI).symm.toAddMonoidHom
  invFun y := y.comp (subquotCharEquiv (k := k) C I hCI).toAddMonoidHom
  left_inv y := by ext α; simp
  right_inv y := by ext α; simp
  map_add' y₁ y₂ := by ext α; rfl

/-- Compatibility of `torusChar` on `H = Spec (A ⧸ C)` and `G = Spec A` under `subquotCharEquiv`. -/
lemma torusChar_subquot_comp (C I : Ideal A) [C.IsHopfIdeal k] [I.IsHopfIdeal k]
    [IsDomain (A ⧸ C)] [IsDomain (A ⧸ I)] (hCI : C ≤ I)
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (hTH : IsTorus k ((Spec ↧((A ⧸ C) ⧸ Ideal.map (Ideal.Quotient.mk C) I)).asOver (Spec ↧k)))
    (a : A) :
    torusChar (Ideal.map (Ideal.Quotient.mk C) I) hTH (Ideal.Quotient.mk C a) =
      AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I)
        (N := CharLattice k (Ideal.map (Ideal.Quotient.mk C) I)) k k
        (subquotCharEquiv (k := k) C I hCI).symm.toAddMonoidHom (torusChar I hT a) := by
  let I_H := Ideal.map (Ideal.Quotient.mk C) I
  let eIC := (map_mk_hopfIdeal_properties (k := k) C I hCI).2.choose
  have heIC := (map_mk_hopfIdeal_properties (k := k) C I hCI).2.choose_spec
  have h1 : (torusCharEquiv I_H hTH).toAlgEquiv.toAlgHom.comp eIC.symm.toAlgEquiv.toAlgHom =
      (AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I) (N := CharLattice k I_H) k k
        (subquotCharEquiv (k := k) C I hCI).symm.toAddMonoidHom).comp
        (torusCharEquiv I hT).toAlgEquiv.toAlgHom := by
    apply algHom_ext_groupLike (M := CharLattice k I) (torusCharEquiv I hT)
    intro x
    change torusCharEquiv I_H hTH (eIC.symm.toBialgHom x.val) =
      AddMonoidAlgebra.mapDomainAlgHom k k (subquotCharEquiv (k := k) C I hCI).symm.toAddMonoidHom
        (torusCharEquiv I hT x.val)
    rw [← groupLikeMap_val eIC.symm.toBialgHom x, torusCharEquiv_groupLike, torusCharEquiv_groupLike,
      AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  have h2 := AlgHom.congr_fun h1 (Ideal.Quotient.mk I a)
  change torusCharEquiv I_H hTH (eIC.symm (Ideal.Quotient.mk I a)) =
    AddMonoidAlgebra.mapDomainAlgHom k k (subquotCharEquiv (k := k) C I hCI).symm.toAddMonoidHom
      (torusChar I hT a) at h2
  rw [← heIC a, eIC.symm_apply_apply] at h2
  exact h2

/-- Compatibility of `pdWeightSpace` under `pdRestrict C`: `pdRestrict C` maps
`pdWeightSpace I_H ν` into `pdWeightSpace I (subquotCharEquiv C I hCI ν)`, and conversely
every `D ∈ pdWeightSpace I α ⊓ pointDerivationKill C` is `pdRestrict C D'` for a unique
`D' ∈ pdWeightSpace I_H ((subquotCharEquiv C I hCI).symm α)`. -/
lemma pdRestrict_mem_pdWeightSpace_iff (C I : Ideal A) [C.IsHopfIdeal k] [I.IsHopfIdeal k]
    [IsDomain (A ⧸ C)] [IsDomain (A ⧸ I)] (hCI : C ≤ I)
    (hT : IsTorus k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)))
    (hTH : IsTorus k ((Spec ↧((A ⧸ C) ⧸ Ideal.map (Ideal.Quotient.mk C) I)).asOver (Spec ↧k)))
    (ν : CharLattice k (Ideal.map (Ideal.Quotient.mk C) I)) (D' : PointDerivation k (A ⧸ C)) :
    D' ∈ pdWeightSpace (Ideal.map (Ideal.Quotient.mk C) I) hTH ν ↔
      pdRestrict C D' ∈ pdWeightSpace I hT (subquotCharEquiv (k := k) C I hCI ν) := by
  let I_H := Ideal.map (Ideal.Quotient.mk C) I
  let eChar := subquotCharEquiv (k := k) C I hCI
  have hcomp_char := torusChar_subquot_comp C I hCI hT hTH
  have hpd_comp : ∀ μ' : CharLattice k I_H,
      pdRestrict C (torusWeightProj I_H hTH μ' D') =
        pdDiagWeightProj (M := CharLattice k I_H)
          ((torusChar I_H hTH).comp (Bialgebra.Quotient.mkBialgHom (R := k) C))
          μ' (pdRestrict C D') := fun μ' => by
    ext a
    change D' (diagConjCoeff (M := CharLattice k I_H) (torusChar I_H hTH) μ'
      (Bialgebra.Quotient.mkBialgHom (R := k) C a)) =
      D' (Bialgebra.Quotient.mkBialgHom (R := k) C (diagConjCoeff (M := CharLattice k I_H) _ μ' a))
    rw [← map_diagConjCoeff_comp (M := CharLattice k I_H) (Bialgebra.Quotient.mkBialgHom (R := k) C)
      (torusChar I_H hTH) μ' a]
  have hproj_eq : ∀ α' : CharLattice k I,
      torusWeightProj I hT α' (pdRestrict C D') =
        pdRestrict C (torusWeightProj I_H hTH (eChar.symm α') D') := by
    intro α'
    have h1 := pdDiagWeightProj_mapDomain_comp (M := CharLattice k I) (N := CharLattice k I_H)
      (torusChar I hT) eChar.symm.toAddMonoidHom
      ((torusChar I_H hTH).comp (Bialgebra.Quotient.mkBialgHom (R := k) C))
      hcomp_char α' (eChar.symm α') (pdRestrict C D')
    simp only [AddEquiv.coe_toAddMonoidHom, ↓reduceIte] at h1
    rw [← hpd_comp] at h1
    have hother : ∀ α'' : CharLattice k I, α'' ≠ α' →
        torusWeightProj I hT α'' (pdRestrict C (torusWeightProj I_H hTH (eChar.symm α') D')) = 0 := by
      intro α'' hne
      have h2 := pdDiagWeightProj_mapDomain_comp (M := CharLattice k I) (N := CharLattice k I_H)
        (torusChar I hT) eChar.symm.toAddMonoidHom
        ((torusChar I_H hTH).comp (Bialgebra.Quotient.mkBialgHom (R := k) C))
        hcomp_char α'' (eChar.symm α') (pdRestrict C D')
      have hne' : eChar.symm.toAddMonoidHom α'' ≠ eChar.symm α' := fun h => hne (eChar.symm.injective h)
      rw [if_neg hne', ← hpd_comp] at h2
      exact h2
    obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I hT
    have hsum := torusWeightProj_sum I hT hS (pdRestrict C (torusWeightProj I_H hTH (eChar.symm α') D'))
    rw [← hsum]
    by_cases hmem : α' ∈ S
    · rw [Finset.sum_eq_single α' (fun α'' _ hne => hother α'' hne) (fun h => absurd hmem h)]
      exact h1.symm
    · rw [Finset.sum_eq_zero fun α'' hα'' => hother α'' (fun h => hmem (h ▸ hα''))]
      exact hS (pdRestrict C D') α' hmem
  have hpd_inj : Function.Injective (pdRestrict (k := k) C) := by
    intro D₁ D₂ h
    ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg (fun F : PointDerivation k A => F a) h
  rw [mem_pdWeightSpace_iff, mem_pdWeightSpace_iff]
  have hkey := hproj_eq (eChar ν)
  rw [eChar.symm_apply_apply] at hkey
  rw [hkey]
  exact ⟨fun h => congrArg (pdRestrict C) h, fun h => hpd_inj h⟩

/-- **Root system of `C_G(E)°`**: under `subquotCharEquiv C0 I hle`, the roots of
`(C_G(E)°, T)` are precisely `{α ∈ rootSet I hT.isTorus | ∀ x ∈ E, charEval I hT α x = 1}`. -/
theorem rootSet_centralizerIdentityIdeal_iff (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsMaxTorusIdeal k A I)
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hET : ∀ x ∈ E, KillsIdeal k A I x) (hEk : (Nat.card E : k) ≠ 0)
    (C0 : Ideal A) [C0.IsHopfIdeal k] [IsDomain (A ⧸ C0)]
    (hC0 : C0 = centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))))
    (hle : C0 ≤ I)
    (hTH : IsTorus k ((Spec ↧((A ⧸ C0) ⧸ Ideal.map (Ideal.Quotient.mk C0) I)).asOver (Spec ↧k)))
    (ν : CharLattice k (Ideal.map (Ideal.Quotient.mk C0) I)) :
    ν ∈ rootSet (Ideal.map (Ideal.Quotient.mk C0) I) hTH ↔
      subquotCharEquiv (k := k) C0 I hle ν ∈ rootSet I hT.isTorus ∧
      ∀ x : E, charEval I hT.isTorus (subquotCharEquiv (k := k) C0 I hle ν)
        ⟨x.1, (mem_killSubgroup_iff I x.1).mpr (hET x.1 x.2)⟩ = 1 := by
  let I_H := Ideal.map (Ideal.Quotient.mk C0) I
  let eChar := subquotCharEquiv (k := k) C0 I hle
  let K_E := torusSubgroupPerp I hT.isTorus E hET
  let M_E := CharLattice k I ⧸ K_E
  let π_E : CharLattice k I →+ M_E := QuotientAddGroup.mk' K_E
  have hLie_eq : pointDerivationKill (k := k) C0 =
      pointDerivationKill (k := k) (diagCentralizerIdeal k A (kerCharHom I hT.isTorus π_E)) := by
    rw [hC0]
    exact pointDerivationKill_centralizerIdentityIdeal_eq I hT.isTorus E hET hEk
  have hpd_iff := pdRestrict_mem_pdWeightSpace_iff C0 I hle hT.isTorus hTH
  have hpd_inj : Function.Injective (pdRestrict (k := k) C0) := fun D₁ D₂ h => by
    ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg (fun F : PointDerivation k A => F a) h
  have hpd_zero : pdRestrict (k := k) C0 0 = 0 := by ext a; rfl
  constructor
  · intro hν
    obtain ⟨D', hD', hD'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν.2
    have hD_wt : pdRestrict C0 D' ∈ pdWeightSpace I hT.isTorus (eChar ν) := (hpd_iff ν D').mp hD'
    have hD_ne0 : pdRestrict C0 D' ≠ 0 := fun h0 => hD'0 (hpd_inj (h0.trans hpd_zero.symm))
    have hα_ne0 : eChar ν ≠ 0 := fun h0 => hν.1 (eChar.injective (h0.trans (map_zero eChar).symm))
    have hα_root : eChar ν ∈ rootSet I hT.isTorus :=
      ⟨hα_ne0, fun hbot => hD_ne0 ((Submodule.mem_bot k).mp (hbot ▸ hD_wt))⟩
    refine ⟨hα_root, ?_⟩
    by_contra hnot
    have hπ_ne : π_E (eChar ν) ≠ 0 := fun h0 => hnot ((QuotientAddGroup.eq_zero_iff (eChar ν)).mp h0)
    have hD_kill : pdRestrict C0 D' ∈ pointDerivationKill (k := k) (diagCentralizerIdeal k A (kerCharHom I hT.isTorus π_E)) :=
      hLie_eq ▸ pdRestrict_mem C0 D'
    have hproj0 : pdDiagWeightProj (M := M_E) (kerCharHom I hT.isTorus π_E) (π_E (eChar ν)) (pdRestrict C0 D') = 0 := by
      ext a
      exact hD_kill _ (Ideal.subset_span ⟨a, π_E (eChar ν), hπ_ne, rfl⟩)
    have hcomp := pdDiagWeightProj_mapDomain_comp (M := CharLattice k I) (N := M_E)
      (torusChar I hT.isTorus) π_E (kerCharHom I hT.isTorus π_E)
      (kerCharHom_apply I hT.isTorus π_E) (eChar ν) (π_E (eChar ν)) (pdRestrict C0 D')
    rw [if_pos rfl, hproj0, map_zero] at hcomp
    have hself := (mem_pdWeightSpace_iff I hT.isTorus (eChar ν) (pdRestrict C0 D')).mp hD_wt
    exact hD_ne0 (hself.symm.trans hcomp.symm)
  · rintro ⟨hα_root, hα_triv⟩
    have hν_ne0 : ν ≠ 0 := fun h0 => hα_root.1 (by rw [h0, map_zero])
    refine ⟨hν_ne0, ?_⟩
    obtain ⟨D, hD_wt, hD_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα_root.2
    have hπ0 : π_E (eChar ν) = 0 := (QuotientAddGroup.eq_zero_iff (eChar ν)).mpr hα_triv
    have hD_other : ∀ χ : CharLattice k I, π_E χ ≠ 0 → torusWeightProj I hT.isTorus χ D = 0 := by
      intro χ hχ
      have hne : χ ≠ eChar ν := fun h => hχ (h ▸ hπ0)
      have h1 := (mem_pdWeightSpace_iff I hT.isTorus (eChar ν) D).mp hD_wt
      rw [← h1, torusWeightProj_comp, if_neg hne]
    have hD_zero_diag : pdDiagWeightProj (M := M_E) (kerCharHom I hT.isTorus π_E) 0 D = D := by
      obtain ⟨S, hS⟩ := exists_finset_pdDiagWeightProj_eq_zero (M := M_E) (kerCharHom I hT.isTorus π_E)
      have hsum := pdDiagWeightProj_sum (M := M_E) (kerCharHom I hT.isTorus π_E) hS D
      conv_rhs => rw [← hsum]
      by_cases h0S : (0 : M_E) ∈ S
      · rw [Finset.sum_eq_single (0 : M_E)]
        · intro m _ hm
          exact pdDiagWeightProj_kerCharHom_eq_zero I hT.isTorus π_E hD_other hm
        · intro h; exact absurd h0S h
      · rw [hS D 0 h0S]
        exact (Finset.sum_eq_zero fun m hm =>
          pdDiagWeightProj_kerCharHom_eq_zero I hT.isTorus π_E hD_other (fun h => h0S (h ▸ hm))).symm
    have hD_kill : D ∈ pointDerivationKill (k := k) C0 := by
      rw [hLie_eq, ← hD_zero_diag]
      exact pdDiagWeightProj_zero_mem_kill (M := M_E) (kerCharHom I hT.isTorus π_E) D
    let D' : PointDerivation k (A ⧸ C0) := (pointDerivationQuotEquiv (k := k) C0).symm ⟨D, hD_kill⟩
    have hD'_eq : pdRestrict C0 D' = D :=
      congrArg Subtype.val ((pointDerivationQuotEquiv (k := k) C0).apply_symm_apply ⟨D, hD_kill⟩)
    have hD'_wt : D' ∈ pdWeightSpace I_H hTH ν := (hpd_iff ν D').mpr (hD'_eq.symm ▸ hD_wt)
    have hD'_ne0 : D' ≠ 0 := fun h0 => hD_ne0 (by rw [← hD'_eq, h0, hpd_zero])
    intro hbot
    exact hD'_ne0 ((Submodule.mem_bot k).mp (hbot ▸ hD'_wt))

/-- Pullback of `normalizerPoints k I_H` into `normalizerPoints k I` for a connected reductive
subgroup `H = Spec (A ⧸ C)` containing `T = Spec (A ⧸ I)`. -/
noncomputable def subquotWeylIncl (C I : Ideal A) [C.IsHopfIdeal k] [I.IsHopfIdeal k]
    [IsDomain (A ⧸ C)] [IsDomain (A ⧸ I)]
    [IsDomain ((A ⧸ C) ⧸ Ideal.map (Ideal.Quotient.mk C) I)] (hCI : C ≤ I) :
    WeylGroup k (Ideal.map (Ideal.Quotient.mk C) I) →* WeylGroup k I := by
  let I_H := Ideal.map (Ideal.Quotient.mk C) I
  let φ := Bialgebra.Quotient.mkBialgHom (R := k) C
  have hpull_I : ∀ x : WithConv ((A ⧸ C) →ₐ[k] k),
      KillsIdeal k A I (kPointsPullHom (k := k) φ x) ↔ KillsIdeal k (A ⧸ C) I_H x := by
    intro x
    constructor
    · intro hx z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨a, ha, rfl⟩; exact hx a ha
      · exact map_zero _
      · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
      · intro r u _ hu; rw [smul_eq_mul, map_mul, hu, mul_zero]
    · intro hx a ha
      exact hx _ (Ideal.mem_map_of_mem _ ha)
  have hlift_I : ∀ t : WithConv (A →ₐ[k] k), KillsIdeal k A I t →
      ∃ tH : WithConv ((A ⧸ C) →ₐ[k] k), KillsIdeal k (A ⧸ C) I_H tH ∧
        kPointsPullHom (k := k) φ tH = t := by
    intro t ht
    let tH : WithConv ((A ⧸ C) →ₐ[k] k) :=
      WithConv.toConv (Ideal.Quotient.liftₐ C t.ofConv fun a ha => ht a (hCI ha))
    have hpull : kPointsPullHom (k := k) φ tH = t :=
      WithConv.ofConv_injective (AlgHom.ext fun a => rfl)
    exact ⟨tH, (hpull_I tH).mp (hpull.symm ▸ ht), hpull⟩
  let toN : normalizerPoints k I_H →* normalizerPoints k I :=
    { toFun := fun n => ⟨kPointsPullHom (k := k) φ n.1, by
        rw [mem_normalizerPoints_iff]
        intro t ht
        obtain ⟨tH, htH, rfl⟩ := hlift_I t ht
        have h1 := (mem_normalizerPoints_iff I_H n.1).mp n.2 tH htH
        constructor
        · rw [← map_inv, ← map_mul, ← map_mul]
          exact (hpull_I _).mpr h1.1
        · rw [← map_inv, ← map_mul, ← map_mul]
          exact (hpull_I _).mpr h1.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
  refine QuotientGroup.lift _ ((QuotientGroup.mk' _).comp toN) ?_
  rintro n hn
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf]
  rw [Subgroup.mem_subgroupOf] at hn
  change kPointsPullHom (k := k) φ n.1 ∈ centralizerPoints k I
  rw [mem_centralizerPoints_iff]
  intro t ht
  obtain ⟨tH, htH, rfl⟩ := hlift_I t ht
  rw [← map_inv, ← map_mul, ← map_mul, (mem_centralizerPoints_iff I_H n.1).mp hn tH htH]

/-- Equivariance, injectivity, reflection preservation, and coroot preservation for
`subquotWeylIncl` on a connected reductive subgroup `H = Spec (A ⧸ C)` with `C ≤ I`. -/
theorem subquotWeylIncl_properties (C I : Ideal A) [C.IsHopfIdeal k] [I.IsHopfIdeal k]
    [IsDomain (A ⧸ C)] [IsDomain (A ⧸ I)]
    [IsDomain ((A ⧸ C) ⧸ Ideal.map (Ideal.Quotient.mk C) I)] (hCI : C ≤ I)
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hCred : IsReductive k ((Spec ↧(A ⧸ C)).asOver (Spec ↧k)))
    (hT : IsMaxTorusIdeal k A I)
    (hIH : IsMaxTorusIdeal k (A ⧸ C) (Ideal.map (Ideal.Quotient.mk C) I)) :
    let I_H := Ideal.map (Ideal.Quotient.mk C) I
    let ιW := subquotWeylIncl (k := k) C I hCI
    let eChar := subquotCharEquiv (k := k) C I hCI
    let eCochar := subquotCocharEquiv (k := k) C I hCI
    -- (1) Equivariance on characters
    (∀ (w : WeylGroup k I_H) (χ : CharLattice k I_H),
      eChar (w • χ) = ιW w • eChar χ) ∧
    -- (2) Injectivity
    Function.Injective ιW ∧
    -- (3) Exact range in `WeylGroup k I` = classes represented by `n ∈ N_G(T)(k)` killing `C`
    (∀ w : WeylGroup k I, w ∈ ιW.range ↔
      ∃ n : normalizerPoints k I, QuotientGroup.mk n = w ∧ KillsIdeal k A C n.1) ∧
    -- (4) Reflection & coroot preservation for every root `ν ∈ Φ(H, T)`
    (∀ (ν : CharLattice k I_H) (hν : ν ∈ rootSet I_H hIH.isTorus),
      ∃ (hα : eChar ν ∈ rootSet I hT.isTorus),
        ιW ((weylRootDatum I_H hCred hIH).s ν) = (weylRootDatum I hred hT).s (eChar ν) ∧
        eCochar ((weylRootDatum I_H hCred hIH).coroot ν) = (weylRootDatum I hred hT).coroot (eChar ν)) ∧
    -- (5) Range equals closure of reflections of roots of `H`
    (ιW.range = Subgroup.closure {w : WeylGroup k I |
      ∃ (ν : CharLattice k I_H), ν ∈ rootSet I_H hIH.isTorus ∧
        w = (weylRootDatum I hred hT).s (eChar ν)}) := by
  intro I_H ιW eChar eCochar
  let φ := Bialgebra.Quotient.mkBialgHom (R := k) C
  have hcomp_char := torusChar_subquot_comp C I hCI hT.isTorus hIH.isTorus
  -- (1) Equivariance on characters
  have hequiv : ∀ (w : WeylGroup k I_H) (χ : CharLattice k I_H), eChar (w • χ) = ιW w • eChar χ := by
    intro w χ
    induction w using QuotientGroup.induction_on with | _ nH =>
    let nG : normalizerPoints k I := ⟨kPointsPullHom (k := k) φ nH.1, by
      rw [mem_normalizerPoints_iff]
      intro t ht
      let tH : WithConv ((A ⧸ C) →ₐ[k] k) :=
        WithConv.toConv (Ideal.Quotient.liftₐ C t.ofConv fun a ha => ht a (hCI ha))
      have hpull : kPointsPullHom (k := k) φ tH = t :=
        WithConv.ofConv_injective (AlgHom.ext fun a => rfl)
      have htH : KillsIdeal k (A ⧸ C) I_H tH := by
        intro z hz
        refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ hu hv => by rw [map_add, hu, hv, add_zero])
          (fun _ _ _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
        rintro _ ⟨a, ha, rfl⟩; exact ht a ha
      have h1 := (mem_normalizerPoints_iff I_H nH.1).mp nH.2 tH htH
      rw [← hpull]
      constructor
      · rw [← map_inv, ← map_mul, ← map_mul]; intro a ha; exact h1.1 _ (Ideal.mem_map_of_mem _ ha)
      · rw [← map_inv, ← map_mul, ← map_mul]; intro a ha; exact h1.2 _ (Ideal.mem_map_of_mem _ ha)⟩
    have hι : ιW (QuotientGroup.mk nH) = QuotientGroup.mk nG := rfl
    rw [hι]
    -- Compare via `w⁻¹ • χ` using `torusChar_conjAlgEquiv`!
    suffices hinv : ∀ (mH : normalizerPoints k I_H) (ψ : CharLattice k I_H),
        eChar ((QuotientGroup.mk mH : WeylGroup k I_H)⁻¹ • ψ) =
          (ιW (QuotientGroup.mk mH))⁻¹ • eChar ψ by
      have h2 := hinv nH⁻¹ χ
      have hm : (QuotientGroup.mk nH⁻¹ : WeylGroup k I_H)⁻¹ = QuotientGroup.mk nH := by
        rw [QuotientGroup.mk_inv, inv_inv]
      rw [hm, QuotientGroup.mk_inv, map_inv, inv_inv] at h2
      exact h2
    intro mH ψ
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (eChar ψ).toMul.val
    have hf1 : torusChar I hT.isTorus f = AddMonoidAlgebra.single (eChar ψ) (1 : k) := by
      rw [torusChar_apply, hf]
      exact torusCharEquiv_groupLike I hT.isTorus (eChar ψ).toMul
    have hf1H : torusChar I_H hIH.isTorus (Ideal.Quotient.mk C f) = AddMonoidAlgebra.single ψ (1 : k) := by
      rw [hcomp_char f, hf1, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
      exact congrArg (fun z => AddMonoidAlgebra.single z (1 : k)) (eChar.symm_apply_apply ψ)
    have hconj_mk : Ideal.Quotient.mk C (conjAlgEquiv (kPointsPullHom (k := k) φ mH.1) f) =
        conjAlgEquiv mH.1 (Ideal.Quotient.mk C f) := by
      have h1 : ∀ tH : WithConv ((A ⧸ C) →ₐ[k] k),
          tH.ofConv (Ideal.Quotient.mk C (conjAlgEquiv (kPointsPullHom (k := k) φ mH.1) f)) =
          tH.ofConv (conjAlgEquiv mH.1 (Ideal.Quotient.mk C f)) := by
        intro tH
        have hL := AlgHom.congr_fun (comp_conjAlgEquiv (kPointsPullHom (k := k) φ tH)
          (kPointsPullHom (k := k) φ mH.1)) f
        have hR := AlgHom.congr_fun (comp_conjAlgEquiv tH mH.1) (Ideal.Quotient.mk C f)
        change (kPointsPullHom (k := k) φ tH).ofConv (conjAlgEquiv (kPointsPullHom (k := k) φ mH.1) f) =
          (kPointsPullHom (k := k) φ mH.1 * kPointsPullHom (k := k) φ tH *
            (kPointsPullHom (k := k) φ mH.1)⁻¹).ofConv f at hL
        change tH.ofConv (conjAlgEquiv mH.1 (Ideal.Quotient.mk C f)) =
          (mH.1 * tH * mH.1⁻¹).ofConv (Ideal.Quotient.mk C f) at hR
        change (kPointsPullHom (k := k) φ tH).ofConv (conjAlgEquiv (kPointsPullHom (k := k) φ mH.1) f) =
          tH.ofConv (conjAlgEquiv mH.1 (Ideal.Quotient.mk C f))
        rw [hL, hR, ← map_inv, ← map_mul, ← map_mul]
        rfl
      have hsub : Ideal.Quotient.mk C (conjAlgEquiv (kPointsPullHom (k := k) φ mH.1) f) -
          conjAlgEquiv mH.1 (Ideal.Quotient.mk C f) = 0 := by
        have hnil : IsNilpotent (Ideal.Quotient.mk C (conjAlgEquiv (kPointsPullHom (k := k) φ mH.1) f) -
            conjAlgEquiv mH.1 (Ideal.Quotient.mk C f)) :=
          isNilpotent_of_forall_algHom_eq_zero (k := k) fun t => by
            rw [map_sub, h1 (WithConv.toConv t), sub_self]
        exact IsReduced.eq_zero _ hnil
      exact sub_eq_zero.mp hsub
    have hL := torusChar_conjAlgEquiv I_H hIH.isTorus mH (Ideal.Quotient.mk C f)
    rw [hf1H, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single] at hL
    have hR := hcomp_char (conjAlgEquiv (kPointsPullHom (k := k) φ mH.1) f)
    rw [hconj_mk] at hR
    have hR2 := torusChar_conjAlgEquiv I hT.isTorus ⟨kPointsPullHom (k := k) φ mH.1, by
      rw [mem_normalizerPoints_iff]
      intro t ht
      let tH : WithConv ((A ⧸ C) →ₐ[k] k) :=
        WithConv.toConv (Ideal.Quotient.liftₐ C t.ofConv fun a ha => ht a (hCI ha))
      have hpull : kPointsPullHom (k := k) φ tH = t :=
        WithConv.ofConv_injective (AlgHom.ext fun a => rfl)
      have htH : KillsIdeal k (A ⧸ C) I_H tH := by
        intro z hz
        refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ hu hv => by rw [map_add, hu, hv, add_zero])
          (fun _ _ _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
        rintro _ ⟨a, ha, rfl⟩; exact ht a ha
      have h1 := (mem_normalizerPoints_iff I_H mH.1).mp mH.2 tH htH
      rw [← hpull]
      constructor
      · rw [← map_inv, ← map_mul, ← map_mul]; intro a ha; exact h1.1 _ (Ideal.mem_map_of_mem _ ha)
      · rw [← map_inv, ← map_mul, ← map_mul]; intro a ha; exact h1.2 _ (Ideal.mem_map_of_mem _ ha)⟩ f
    rw [hf1, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single] at hR2
    rw [hR2, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single] at hR
    have hsingle := hL.symm.trans hR
    have heq' := (AddMonoidAlgebra.single_left_inj (one_ne_zero : (1 : k) ≠ 0)).mp hsingle
    change (QuotientGroup.mk mH : WeylGroup k I_H)⁻¹ • ψ =
      eChar.symm ((ιW (QuotientGroup.mk mH))⁻¹ • eChar ψ) at heq'
    rw [heq', eChar.apply_symm_apply]
  -- (2) Injectivity (from equivariance + `faithfulSMul_weylGroup_charLattice`!)
  have hinj : Function.Injective ιW := by
    haveI : FaithfulSMul (WeylGroup k I_H) (CharLattice k I_H) :=
      faithfulSMul_weylGroup_charLattice I_H hIH.isTorus
    intro w₁ w₂ h
    apply eq_of_smul_eq_smul (α := CharLattice k I_H)
    intro χ
    apply eChar.injective
    rw [hequiv w₁ χ, hequiv w₂ χ, h]
  -- (3) Exact range characterization
  have hrange : ∀ w : WeylGroup k I, w ∈ ιW.range ↔
      ∃ n : normalizerPoints k I, QuotientGroup.mk n = w ∧ KillsIdeal k A C n.1 := by
    intro w
    constructor
    · rintro ⟨wH, rfl⟩
      induction wH using QuotientGroup.induction_on with | _ nH =>
      refine ⟨⟨kPointsPullHom (k := k) φ nH.1, ?_⟩, rfl, fun a ha => by
        change nH.1.ofConv (Ideal.Quotient.mk C a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]⟩
      rw [mem_normalizerPoints_iff]
      intro t ht
      let tH : WithConv ((A ⧸ C) →ₐ[k] k) :=
        WithConv.toConv (Ideal.Quotient.liftₐ C t.ofConv fun a ha => ht a (hCI ha))
      have hpull : kPointsPullHom (k := k) φ tH = t :=
        WithConv.ofConv_injective (AlgHom.ext fun a => rfl)
      have htH : KillsIdeal k (A ⧸ C) I_H tH := by
        intro z hz
        refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ hu hv => by rw [map_add, hu, hv, add_zero])
          (fun _ _ _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
        rintro _ ⟨a, ha, rfl⟩; exact ht a ha
      have h1 := (mem_normalizerPoints_iff I_H nH.1).mp nH.2 tH htH
      rw [← hpull]
      constructor
      · rw [← map_inv, ← map_mul, ← map_mul]; intro a ha; exact h1.1 _ (Ideal.mem_map_of_mem _ ha)
      · rw [← map_inv, ← map_mul, ← map_mul]; intro a ha; exact h1.2 _ (Ideal.mem_map_of_mem _ ha)
    · rintro ⟨n, rfl, hnC⟩
      let nH_pt : WithConv ((A ⧸ C) →ₐ[k] k) :=
        WithConv.toConv (Ideal.Quotient.liftₐ C n.1.ofConv fun a ha => hnC a ha)
      have hpull_n : kPointsPullHom (k := k) φ nH_pt = n.1 :=
        WithConv.ofConv_injective (AlgHom.ext fun a => rfl)
      have hnH : nH_pt ∈ normalizerPoints k I_H := by
        rw [mem_normalizerPoints_iff]
        intro tH htH
        have ht : KillsIdeal k A I (kPointsPullHom (k := k) φ tH) := fun a ha =>
          htH _ (Ideal.mem_map_of_mem _ ha)
        have h1 := (mem_normalizerPoints_iff I n.1).mp n.2 _ ht
        simp only [← hpull_n, ← map_inv, ← map_mul] at h1
        constructor
        · intro z hz
          refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ hu hv => by rw [map_add, hu, hv, add_zero])
            (fun _ _ _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
          rintro _ ⟨a, ha, rfl⟩; exact h1.1 a ha
        · intro z hz
          refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ hu hv => by rw [map_add, hu, hv, add_zero])
            (fun _ _ _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
          rintro _ ⟨a, ha, rfl⟩; exact h1.2 a ha
      refine ⟨QuotientGroup.mk ⟨nH_pt, hnH⟩, ?_⟩
      change QuotientGroup.mk (⟨kPointsPullHom (k := k) φ nH_pt, _⟩ : normalizerPoints k I) =
        QuotientGroup.mk n
      exact congrArg QuotientGroup.mk (Subtype.ext hpull_n)
  -- (4) Reflection & coroot preservation via `weyl_reflection_unique_of_smul`!
  have hrefl : ∀ (ν : CharLattice k I_H) (hν : ν ∈ rootSet I_H hIH.isTorus),
      ∃ (hα : eChar ν ∈ rootSet I hT.isTorus),
        ιW ((weylRootDatum I_H hCred hIH).s ν) = (weylRootDatum I hred hT).s (eChar ν) ∧
        eCochar ((weylRootDatum I_H hCred hIH).coroot ν) = (weylRootDatum I hred hT).coroot (eChar ν) := by
    intro ν hν
    obtain ⟨D', hD', hD'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν.2
    have hD_wt := (pdRestrict_mem_pdWeightSpace_iff C I hCI hT.isTorus hIH.isTorus ν D').mp hD'
    have hpd_inj : Function.Injective (pdRestrict (k := k) C) := fun D₁ D₂ h => by
      ext z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact congrArg (fun F : PointDerivation k A => F a) h
    have hpd_zero : pdRestrict (k := k) C 0 = 0 := by ext a; rfl
    have hα : eChar ν ∈ rootSet I hT.isTorus :=
      ⟨fun h0 => hν.1 (eChar.injective (h0.trans (map_zero eChar).symm)),
       fun hbot => hD'0 (hpd_inj ((Submodule.mem_bot k).mp (hbot ▸ hD_wt) |>.trans hpd_zero.symm))⟩
    obtain ⟨hcν, hsν⟩ := weylRootDatum_s_smul I_H hCred hIH hν
    have hsmul : ∀ x : CharLattice k I,
        ιW ((weylRootDatum I_H hCred hIH).s ν) • x =
          x - (eCochar ((weylRootDatum I_H hCred hIH).coroot ν) x) • eChar ν := by
      intro x
      have hx : x = eChar (eChar.symm x) := (eChar.apply_symm_apply x).symm
      conv_lhs => rw [hx]
      rw [← hequiv, hsν, map_sub, map_zsmul, eChar.apply_symm_apply]
      rfl
    have hfα : eCochar ((weylRootDatum I_H hCred hIH).coroot ν) (eChar ν) = 2 := by
      change (weylRootDatum I_H hCred hIH).coroot ν (eChar.symm (eChar ν)) = 2
      rw [eChar.symm_apply_apply, hcν]
    exact ⟨hα, weyl_reflection_unique_of_smul I hred hT _ hα _ hfα hsmul⟩
  -- (5) Range equals closure of reflections of roots of `H`!
  have hrange_cl : ιW.range = Subgroup.closure {w : WeylGroup k I |
      ∃ (ν : CharLattice k I_H), ν ∈ rootSet I_H hIH.isTorus ∧
        w = (weylRootDatum I hred hT).s (eChar ν)} := by
    obtain ⟨y, hy⟩ := exists_isRegularCochar I_H hIH.isTorus
    have htopH : Subgroup.closure ((weylRootDatum I_H hCred hIH).s '' (rootSet I_H hIH.isTorus)) = ⊤ := by
      rw [eq_top_iff, ← closure_weyl_simple_reflections_eq_top I_H hCred hIH hy]
      exact Subgroup.closure_mono (Set.image_mono fun _ h => h.1.1)
    have hmap : Subgroup.map ιW ⊤ = ιW.range := MonoidHom.range_eq_map ιW |>.symm
    rw [← hmap, ← htopH, MonoidHom.map_closure]
    congr 1; ext w
    constructor
    · rintro ⟨_, ⟨ν, hν, rfl⟩, rfl⟩
      obtain ⟨_, hs_eq, _⟩ := hrefl ν hν
      exact ⟨ν, hν, hs_eq⟩
    · rintro ⟨ν, hν, rfl⟩
      obtain ⟨_, hs_eq, _⟩ := hrefl ν hν
      exact ⟨(weylRootDatum I_H hCred hIH).s ν, ⟨ν, hν, rfl⟩, hs_eq⟩
  exact ⟨hequiv, hinj, hrange, hrefl, hrange_cl⟩

/-- Quotient isomorphism `(M₁ ⧸ S₁) ≃+ (M₂ ⧸ S₂)` induced by an additive equivalence `e : M₁ ≃+ M₂`
carrying `S₁` onto `S₂`. -/
private noncomputable def submoduleQuotEquivOfAddEquiv {M₁ M₂ : Type*}
    [AddCommGroup M₁] [AddCommGroup M₂] (e : M₁ ≃+ M₂)
    (S₁ : Submodule ℤ M₁) (S₂ : Submodule ℤ M₂)
    (hmap : Submodule.map e.toAddMonoidHom.toIntLinearMap S₁ = S₂) :
    (M₁ ⧸ S₁) ≃+ (M₂ ⧸ S₂) :=
  let toF : (M₁ ⧸ S₁) →ₗ[ℤ] (M₂ ⧸ S₂) :=
    Submodule.liftQ S₁ ((Submodule.mkQ S₂).comp e.toAddMonoidHom.toIntLinearMap) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hmap]
      exact ⟨x, hx, rfl⟩)
  let invF : (M₂ ⧸ S₂) →ₗ[ℤ] (M₁ ⧸ S₁) :=
    Submodule.liftQ S₂ ((Submodule.mkQ S₁).comp e.symm.toAddMonoidHom.toIntLinearMap) (by
      intro y hy
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rw [← hmap] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      change e.symm (e x) ∈ S₁
      rwa [e.symm_apply_apply])
  { toFun := toF
    invFun := invF
    left_inv := fun q => by
      induction q using Submodule.Quotient.induction_on with | _ x =>
      change Submodule.Quotient.mk (e.symm (e x)) = Submodule.Quotient.mk x
      rw [e.symm_apply_apply]
    right_inv := fun q => by
      induction q using Submodule.Quotient.induction_on with | _ y =>
      change Submodule.Quotient.mk (e (e.symm y)) = Submodule.Quotient.mk y
      rw [e.apply_symm_apply]
    map_add' := fun x y => map_add toF x y }

/-- **Coroot-quotient isomorphism for `C_G(E)°`**: for a finite subgroup `E ≤ T(k)` with
`(Nat.card E : k) ≠ 0`, `Y(T_H) ⧸ ℤΦ(C_G(E)°, T_H)^∨ ≃+ Y(T) ⧸ ℤΨ^∨`, where
`Ψ = {α ∈ Φ(G, T) | ∀ x ∈ E, charEval α x = 1}`. -/
noncomputable def centralizerCorootQuotEquiv (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hET : ∀ x ∈ E, KillsIdeal k A I x) (hEk : (Nat.card E : k) ≠ 0)
    (C0 : Ideal A) [C0.IsHopfIdeal k] [IsDomain (A ⧸ C0)]
    (hC0 : C0 = centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))))
    (hle : C0 ≤ I)
    [IsDomain ((A ⧸ C0) ⧸ Ideal.map (Ideal.Quotient.mk C0) I)]
    (hCred : IsReductive k ((Spec ↧(A ⧸ C0)).asOver (Spec ↧k)))
    (hIH : IsMaxTorusIdeal k (A ⧸ C0) (Ideal.map (Ideal.Quotient.mk C0) I)) :
    (CocharLattice k (Ideal.map (Ideal.Quotient.mk C0) I) ⧸
      (reductiveRootDatum (Ideal.map (Ideal.Quotient.mk C0) I) hCred hIH).corootSpan ℤ) ≃+
      (CocharLattice k I ⧸ subsystemCorootSpan (reductiveRootDatum I hred hT)
        {α : rootSet I hT.isTorus | ∀ x : E, charEval I hT.isTorus α.1
          ⟨x.1, (mem_killSubgroup_iff I x.1).mpr (hET x.1 x.2)⟩ = 1}) := by
  let I_H := Ideal.map (Ideal.Quotient.mk C0) I
  let Ψ : Set (rootSet I hT.isTorus) :=
    {α | ∀ x : E, charEval I hT.isTorus α.1
      ⟨x.1, (mem_killSubgroup_iff I x.1).mpr (hET x.1 x.2)⟩ = 1}
  let eCochar := subquotCocharEquiv (k := k) C0 I hle
  let eChar := subquotCharEquiv (k := k) C0 I hle
  have hroots := rootSet_centralizerIdentityIdeal_iff I hT E hET hEk C0 hC0 hle hIH.isTorus
  have hprops := subquotWeylIncl_properties C0 I hle hred hCred hT hIH
  have hmap_span : Submodule.map eCochar.toAddMonoidHom.toIntLinearMap
      ((reductiveRootDatum I_H hCred hIH).corootSpan ℤ) =
      subsystemCorootSpan (reductiveRootDatum I hred hT) Ψ := by
    rw [RootPairing.corootSpan, subsystemCorootSpan, Submodule.map_span]
    congr 1; ext y
    constructor
    · rintro ⟨_, ⟨ν, rfl⟩, rfl⟩
      have hν := (hroots ν.1).mp ν.2
      obtain ⟨_, _, hcor⟩ := hprops.2.2.2.1 ν.1 ν.2
      refine ⟨⟨eChar ν.1, hν.1⟩, hν.2, ?_⟩
      exact hcor.symm
    · rintro ⟨α, hαΨ, rfl⟩
      let ν := eChar.symm α.1
      have hν : ν ∈ rootSet I_H hIH.isTorus :=
        (hroots ν).mpr ⟨by
          change eChar (eChar.symm α.1) ∈ rootSet I hT.isTorus
          rw [eChar.apply_symm_apply]; exact α.2,
          fun x => by
            change charEval I hT.isTorus (eChar (eChar.symm α.1)) _ = 1
            rw [eChar.apply_symm_apply]; exact hαΨ x⟩
      obtain ⟨_, _, hcor⟩ := hprops.2.2.2.1 ν hν
      refine ⟨(reductiveRootDatum I_H hCred hIH).coroot ⟨ν, hν⟩, ⟨⟨ν, hν⟩, rfl⟩, ?_⟩
      change eCochar ((weylRootDatum I_H hCred hIH).coroot ν) = (weylRootDatum I hred hT).coroot α.1
      rw [hcor]
      change (weylRootDatum I hred hT).coroot (eChar (eChar.symm α.1)) = _
      rw [eChar.apply_symm_apply]
  exact submoduleQuotEquivOfAddEquiv eCochar _ _ hmap_span

/-- **Maximal-torus conjugacy lifting for `C_G(E)(k)`**:
every `g ∈ C_G(E)(k)` (`E ≤ T(k)` finite, `(Nat.card E : k) ≠ 0`) factors as `g = h * n` with
`KillsIdeal k A C_G(E)° h` and `n ∈ N_G(T)(k) ∩ C_G(E)(k)`. -/
lemma exists_centralizerIdentity_mul_normalizer (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsMaxTorusIdeal k A I)
    (E : Subgroup (WithConv (A →ₐ[k] k))) (hET : ∀ x ∈ E, KillsIdeal k A I x)
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k)))) :
    let C0 := centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))
    ∃ (h : WithConv (A →ₐ[k] k)) (n : normalizerPoints k I),
      KillsIdeal k A C0 h ∧ n.1 ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k))) ∧
      g = h * n.1 := by
  intro C0
  haveI : Algebra.FiniteType k (A ⧸ C0) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k C0) Ideal.Quotient.mk_surjective
  have hle : C0 ≤ I := centralizerIdentityIdeal_le_torus I hT.isTorus E hET
  -- Conjugating `I` by `g` gives another maximal torus `I' = comap (conj g) I` containing `C0`!
  -- Note: `KillsIdeal I' t ↔ KillsIdeal I (g⁻¹ * t * g)`.
  let I' : Ideal A := Ideal.comap (conjAlgEquiv g).toRingHom I
  obtain ⟨hI'_hopf, hI'_dom, _, _, _, hI'_tor_imp⟩ := conj_hopfIdeal_properties g I
  haveI : I'.IsHopfIdeal k := hI'_hopf
  haveI : IsDomain (A ⧸ I') := hI'_dom
  have hI'_tor : IsTorus k ((Spec ↧(A ⧸ I')).asOver (Spec ↧k)) := hI'_tor_imp hT.isTorus
  have hI'_max : IsMaxTorusIdeal k A I' := by
    rw [isMaxTorusIdeal_iff]
    refine ⟨hI'_tor, fun J _ _ hJ hJI' => ?_⟩
    let J' : Ideal A := Ideal.comap (conjAlgEquiv g⁻¹).toRingHom J
    obtain ⟨hJ'_hopf, hJ'_dom, _, _, _, hJ'_tor_imp⟩ := conj_hopfIdeal_properties g⁻¹ J
    haveI : J'.IsHopfIdeal k := hJ'_hopf
    haveI : IsDomain (A ⧸ J') := hJ'_dom
    have hJ'_tor : IsTorus k ((Spec ↧(A ⧸ J')).asOver (Spec ↧k)) := hJ'_tor_imp hJ
    have hJ'I : J' ≤ I := fun a ha => by
      have h1 : conjAlgEquiv g (conjAlgEquiv g⁻¹ a) ∈ I := hJI' ha
      rwa [← conjAlgEquiv_mul, inv_mul_cancel, conjAlgEquiv_one] at h1
    have hJ'eq : J' = I := hT.forall_eq J' hJ'_tor hJ'I
    apply le_antisymm hJI'
    intro a ha
    have h1 : conjAlgEquiv g a ∈ J' := hJ'eq.symm ▸ ha
    change conjAlgEquiv g⁻¹ (conjAlgEquiv g a) ∈ J at h1
    rwa [← conjAlgEquiv_mul, mul_inv_cancel, conjAlgEquiv_one] at h1
  have hkills_comap : ∀ (x t : WithConv (A →ₐ[k] k)),
      KillsIdeal k A (Ideal.comap (conjAlgEquiv x).toRingHom I) t ↔ KillsIdeal k A I (x⁻¹ * t * x) := by
    intro x t
    constructor
    · intro ht a ha
      have hmem : conjAlgEquiv x⁻¹ a ∈ Ideal.comap (conjAlgEquiv x).toRingHom I := by
        change conjAlgEquiv x (conjAlgEquiv x⁻¹ a) ∈ I
        rwa [← conjAlgEquiv_mul, inv_mul_cancel, conjAlgEquiv_one]
      have h1 := AlgHom.congr_fun (comp_conjAlgEquiv t x⁻¹) a
      rw [inv_inv] at h1
      change t.ofConv (conjAlgEquiv x⁻¹ a) = (x⁻¹ * t * x).ofConv a at h1
      rw [← h1]; exact ht _ hmem
    · intro ht a ha
      have h1 := AlgHom.congr_fun (comp_conjAlgEquiv t x⁻¹) (conjAlgEquiv x a)
      rw [inv_inv] at h1
      change t.ofConv (conjAlgEquiv x⁻¹ (conjAlgEquiv x a)) = (x⁻¹ * t * x).ofConv (conjAlgEquiv x a) at h1
      rw [← conjAlgEquiv_mul, mul_inv_cancel, conjAlgEquiv_one] at h1
      rw [h1]; exact ht _ ha
  have hC0_le_I' : C0 ≤ I' := by
    haveI : I'.IsPrime := (Ideal.Quotient.isDomain_iff_prime I').mp inferInstance
    refine centralizerIdentityIdeal_le (k := k) (A := A) _ I' fun t ht => ?_
    have hconj : KillsIdeal k A I (g⁻¹ * t * g) := (hkills_comap g t).mp ht
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    have hxg : x * g = g * x := Subgroup.mem_centralizer_iff.mp hg x hx
    have hx_comm := killSubgroup_comm_of_isTorus I hT.isTorus (hET x hx) hconj
    calc x * t = g * (x * (g⁻¹ * t * g)) * g⁻¹ := by
          symm
          calc g * (x * (g⁻¹ * t * g)) * g⁻¹ = (g * x) * g⁻¹ * t * (g * g⁻¹) := by group
            _ = (x * g) * g⁻¹ * t * 1 := by rw [← hxg, mul_inv_cancel]
            _ = x * t := by group
      _ = g * ((g⁻¹ * t * g) * x) * g⁻¹ := by rw [hx_comm]
      _ = t * (g * x) * g⁻¹ := by group
      _ = t * (x * g) * g⁻¹ := by rw [← hxg]
      _ = t * x := by group
  -- Both `I_H` and `I'_H` are maximal tori of `A ⧸ C0`!
  let I_H := Ideal.map (Ideal.Quotient.mk C0) I
  let I'_H := Ideal.map (Ideal.Quotient.mk C0) I'
  haveI : I_H.IsHopfIdeal k := (map_mk_hopfIdeal_properties (k := k) C0 I hle).1
  haveI : IsDomain ((A ⧸ C0) ⧸ I_H) :=
    let e := (map_mk_hopfIdeal_properties (k := k) C0 I hle).2.choose
    Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom e.injective
  haveI : I'_H.IsHopfIdeal k := (map_mk_hopfIdeal_properties (k := k) C0 I' hC0_le_I').1
  haveI : IsDomain ((A ⧸ C0) ⧸ I'_H) :=
    let e := (map_mk_hopfIdeal_properties (k := k) C0 I' hC0_le_I').2.choose
    Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom e.injective
  have hIH := IsMaxTorusIdeal.map_mk C0 hT hle
  have hI'H := IsMaxTorusIdeal.map_mk C0 hI'_max hC0_le_I'
  obtain ⟨hH, hhH⟩ := maximalTori_conjugate I'_H hI'H.isTorus hI'H.forall_eq I_H hIH.isTorus hIH.forall_eq
  let φ := Bialgebra.Quotient.mkBialgHom (R := k) C0
  let h : WithConv (A →ₐ[k] k) := kPointsPullHom (k := k) φ hH
  have hh_C0 : KillsIdeal k A C0 h := fun a ha => by
    change hH.ofConv (Ideal.Quotient.mk C0 a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have hh_cent : h ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k))) :=
    mem_centralizer_of_killsIdeal_centralizerIdentityIdeal hh_C0
  have hconj_mk : ∀ a : A, Ideal.Quotient.mk C0 (conjAlgEquiv h a) =
      conjAlgEquiv hH (Ideal.Quotient.mk C0 a) := fun a => by
    have hnil : IsNilpotent (Ideal.Quotient.mk C0 (conjAlgEquiv h a) -
        conjAlgEquiv hH (Ideal.Quotient.mk C0 a)) :=
      isNilpotent_of_forall_algHom_eq_zero (k := k) fun x => by
        rw [map_sub]
        let xH := WithConv.toConv x
        have hL := AlgHom.congr_fun (comp_conjAlgEquiv (kPointsPullHom (k := k) φ xH) h) a
        have hR := AlgHom.congr_fun (comp_conjAlgEquiv xH hH) (Ideal.Quotient.mk C0 a)
        change (kPointsPullHom (k := k) φ xH).ofConv (conjAlgEquiv h a) = _ at hL
        change xH.ofConv (conjAlgEquiv hH (Ideal.Quotient.mk C0 a)) = _ at hR
        change (kPointsPullHom (k := k) φ xH).ofConv (conjAlgEquiv h a) -
          xH.ofConv (conjAlgEquiv hH (Ideal.Quotient.mk C0 a)) = 0
        rw [hL, hR, show h * kPointsPullHom (k := k) φ xH * h⁻¹ =
          kPointsPullHom (k := k) φ (hH * xH * hH⁻¹) by rw [map_mul, map_mul, map_inv]]
        exact sub_self _
    exact sub_eq_zero.mp (IsReduced.eq_zero _ hnil)
  have hcomap : Ideal.comap (conjAlgEquiv h).toRingHom I = I' := by
    ext a
    have h1 : a ∈ Ideal.comap (conjAlgEquiv h).toRingHom I ↔
        Ideal.Quotient.mk C0 a ∈ Ideal.comap (conjAlgEquiv hH).toRingHom I_H := by
      change conjAlgEquiv h a ∈ I ↔ conjAlgEquiv hH (Ideal.Quotient.mk C0 a) ∈ I_H
      rw [← hconj_mk a]
      constructor
      · exact fun ha => Ideal.mem_map_of_mem _ ha
      · intro ha
        have h2 : conjAlgEquiv h a ∈ Ideal.comap (Ideal.Quotient.mk C0) I_H := ha
        rwa [comap_map_mk_of_le hle] at h2
    rw [h1, hhH]
    change Ideal.Quotient.mk C0 a ∈ I'_H ↔ a ∈ I'
    constructor
    · intro ha; have h2 : a ∈ Ideal.comap (Ideal.Quotient.mk C0) I'_H := ha
      rwa [comap_map_mk_of_le hC0_le_I'] at h2
    · exact fun ha => Ideal.mem_map_of_mem _ ha
  -- Therefore `KillsIdeal I (h⁻¹ * t * h) ↔ KillsIdeal I (g⁻¹ * t * g)` for all `t`, so `h⁻¹ * g ∈ N_G(T)(k)`!
  have hn_mem : h⁻¹ * g ∈ normalizerPoints k I := by
    rw [mem_normalizerPoints_iff]
    intro s hs
    have heq_iff : ∀ t : WithConv (A →ₐ[k] k),
        KillsIdeal k A I (h⁻¹ * t * h) ↔ KillsIdeal k A I (g⁻¹ * t * g) := fun t => by
      rw [← hkills_comap h t, hcomap, hkills_comap g t]
    constructor
    · have h1 := (heq_iff (g * s * g⁻¹)).mpr (by
        have : g⁻¹ * (g * s * g⁻¹) * g = s := by group
        rwa [this])
      have : h⁻¹ * (g * s * g⁻¹) * h = (h⁻¹ * g) * s * (h⁻¹ * g)⁻¹ := by group
      rwa [this] at h1
    · have h1 := (heq_iff (h * s * h⁻¹)).mp (by
        have : h⁻¹ * (h * s * h⁻¹) * h = s := by group
        rwa [this])
      have : g⁻¹ * (h * s * h⁻¹) * g = (h⁻¹ * g)⁻¹ * s * (h⁻¹ * g) := by group
      rwa [this] at h1
  refine ⟨h, ⟨h⁻¹ * g, hn_mem⟩, hh_C0, ?_, by group⟩
  exact (Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k)))).mul_mem
    ((Subgroup.centralizer _).inv_mem hh_cent) hg

/-- **Transport of root datum along conjugation of maximal tori**:
if `I₁, I₂` are maximal torus ideals of `G = Spec A` and `I₂` has no `p`-torsion in
`Y(T₁) ⧸ ℤΨ^∨` for every closed subsystem `Ψ ⊆ Φ(G, T₁)`, then the same holds for `I₂`. -/
lemma no_closed_coroot_p_torsion_of_maxTorus (I₁ I₂ : Ideal A)
    [I₁.IsHopfIdeal k] [IsDomain (A ⧸ I₁)] [I₂.IsHopfIdeal k] [IsDomain (A ⧸ I₂)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (hT₁ : IsMaxTorusIdeal k A I₁) (hT₂ : IsMaxTorusIdeal k A I₂) {p : ℕ}
    (hno : ∀ Ψ : Set (rootSet I₁ hT₁.isTorus),
      IsClosedSubsystem (reductiveRootDatum I₁ hred hT₁) Ψ →
      ∀ q : CocharLattice k I₁ ⧸ subsystemCorootSpan (reductiveRootDatum I₁ hred hT₁) Ψ,
        p • q = 0 → q = 0) :
    ∀ Ψ : Set (rootSet I₂ hT₂.isTorus),
      IsClosedSubsystem (reductiveRootDatum I₂ hred hT₂) Ψ →
      ∀ q : CocharLattice k I₂ ⧸ subsystemCorootSpan (reductiveRootDatum I₂ hred hT₂) Ψ,
        p • q = 0 → q = 0 := by
  obtain ⟨g, hg⟩ := maximalTori_conjugate I₂ hT₂.isTorus hT₂.forall_eq I₁ hT₁.isTorus hT₁.forall_eq
  -- `conjBialgEquiv g` induces `e : (A ⧸ I₂) ≃ₐc[k] (A ⧸ I₁)`!
  let e : (A ⧸ I₂) ≃ₐc[k] (A ⧸ I₁) :=
    quotBialgEquivOfSurjective I₂
      ((Bialgebra.Quotient.mkBialgHom (R := k) I₁).comp (conjBialgEquiv g).toBialgHom)
      (Ideal.Quotient.mk_surjective.comp (conjBialgEquiv g).surjective)
      (fun a => by
        change Ideal.Quotient.mk I₁ (conjAlgEquiv g a) = 0 ↔ a ∈ I₂
        rw [Ideal.Quotient.eq_zero_iff_mem, ← hg]; rfl)
  have he_mk : ∀ a : A, e (Ideal.Quotient.mk I₂ a) = Ideal.Quotient.mk I₁ (conjAlgEquiv g a) :=
    fun _ => rfl
  let eChar : CharLattice k I₂ ≃+ CharLattice k I₁ := MulEquiv.toAdditive (groupLikeMulEquiv e)
  let eCochar : CocharLattice k I₂ ≃+ CocharLattice k I₁ :=
    { toFun := fun y => y.comp eChar.symm.toAddMonoidHom
      invFun := fun y => y.comp eChar.toAddMonoidHom
      left_inv := fun y => by ext x; simp
      right_inv := fun y => by ext x; simp
      map_add' := fun _ _ => by ext x; rfl }
  -- `torusChar I₁ (conjAlgEquiv g a) = mapDomain eChar (torusChar I₂ a)`!
  have hcomp_char : ∀ a : A,
      torusChar I₁ hT₁.isTorus (conjAlgEquiv g a) =
        AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I₂) (N := CharLattice k I₁) k k
          eChar.toAddMonoidHom (torusChar I₂ hT₂.isTorus a) := by
    intro a
    have h1 : (torusCharEquiv I₁ hT₁.isTorus).toAlgEquiv.toAlgHom.comp e.toAlgEquiv.toAlgHom =
        (AddMonoidAlgebra.mapDomainAlgHom (M := CharLattice k I₂) (N := CharLattice k I₁) k k
          eChar.toAddMonoidHom).comp (torusCharEquiv I₂ hT₂.isTorus).toAlgEquiv.toAlgHom := by
      apply algHom_ext_groupLike (M := CharLattice k I₂) (torusCharEquiv I₂ hT₂.isTorus)
      intro x
      change torusCharEquiv I₁ hT₁.isTorus (e.toBialgHom x.val) =
        AddMonoidAlgebra.mapDomainAlgHom k k eChar.toAddMonoidHom (torusCharEquiv I₂ hT₂.isTorus x.val)
      rw [← groupLikeMap_val e.toBialgHom x, torusCharEquiv_groupLike, torusCharEquiv_groupLike,
        AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
      rfl
    have h2 := AlgHom.congr_fun h1 (Ideal.Quotient.mk I₂ a)
    change torusCharEquiv I₁ hT₁.isTorus (e (Ideal.Quotient.mk I₂ a)) = _ at h2
    rwa [he_mk a] at h2
  -- `pdComp D (conjAlgEquiv g)` sends `pdWeightSpace I₁ (eChar α)` to `pdWeightSpace I₂ α`!
  have hcounit_conj : ∀ (x : WithConv (A →ₐ[k] k)) (a : A),
      Coalgebra.counit (R := k) ((conjAlgEquiv x).toAlgHom a) = Coalgebra.counit (R := k) a := fun x a =>
    LinearMap.congr_fun (conjBialgEquiv x).toBialgHom.counit_comp a
  have hroot_iff : ∀ α : CharLattice k I₂, α ∈ rootSet I₂ hT₂.isTorus ↔ eChar α ∈ rootSet I₁ hT₁.isTorus := by
    intro α
    have hbij : ∀ (β : CharLattice k I₂) (D : PointDerivation k A),
        D ∈ pdWeightSpace I₁ hT₁.isTorus (eChar β) ↔
          pdComp D (conjAlgEquiv g).toAlgHom (hcounit_conj g) ∈ pdWeightSpace I₂ hT₂.isTorus β := by
      intro β D
      have hpd : ∀ γ' : CharLattice k I₁,
          pdComp (torusWeightProj I₁ hT₁.isTorus γ' D) (conjAlgEquiv g).toAlgHom (hcounit_conj g) =
            pdDiagWeightProj (M := CharLattice k I₁)
              ((torusChar I₁ hT₁.isTorus).comp (conjBialgEquiv g).toBialgHom)
              γ' (pdComp D (conjAlgEquiv g).toAlgHom (hcounit_conj g)) := fun γ' => by
        ext a
        change D (diagConjCoeff (M := CharLattice k I₁) (torusChar I₁ hT₁.isTorus) γ'
          ((conjBialgEquiv g).toBialgHom a)) =
          D ((conjBialgEquiv g).toBialgHom (diagConjCoeff (M := CharLattice k I₁) _ γ' a))
        rw [← map_diagConjCoeff_comp (M := CharLattice k I₁) (conjBialgEquiv g).toBialgHom
          (torusChar I₁ hT₁.isTorus) γ' a]
      have hproj : ∀ δ : CharLattice k I₂,
          torusWeightProj I₂ hT₂.isTorus δ (pdComp D (conjAlgEquiv g).toAlgHom (hcounit_conj g)) =
            pdComp (torusWeightProj I₁ hT₁.isTorus (eChar δ) D) (conjAlgEquiv g).toAlgHom (hcounit_conj g) := by
        intro δ
        have h1 := pdDiagWeightProj_mapDomain_comp (M := CharLattice k I₂) (N := CharLattice k I₁)
          (torusChar I₂ hT₂.isTorus) eChar.toAddMonoidHom
          ((torusChar I₁ hT₁.isTorus).comp (conjBialgEquiv g).toBialgHom)
          hcomp_char δ (eChar δ) (pdComp D (conjAlgEquiv g).toAlgHom (hcounit_conj g))
        simp only [AddEquiv.coe_toAddMonoidHom, ↓reduceIte] at h1
        rw [← hpd] at h1
        have hother : ∀ δ' : CharLattice k I₂, δ' ≠ δ →
            torusWeightProj I₂ hT₂.isTorus δ'
              (pdComp (torusWeightProj I₁ hT₁.isTorus (eChar δ) D) (conjAlgEquiv g).toAlgHom (hcounit_conj g)) = 0 := by
          intro δ' hne
          have h2 := pdDiagWeightProj_mapDomain_comp (M := CharLattice k I₂) (N := CharLattice k I₁)
            (torusChar I₂ hT₂.isTorus) eChar.toAddMonoidHom
            ((torusChar I₁ hT₁.isTorus).comp (conjBialgEquiv g).toBialgHom)
            hcomp_char δ' (eChar δ) (pdComp D (conjAlgEquiv g).toAlgHom (hcounit_conj g))
          have hne' : eChar.toAddMonoidHom δ' ≠ eChar δ := fun h => hne (eChar.injective h)
          simp only [hne', ↓reduceIte] at h2
          rw [← hpd] at h2
          exact h2
        obtain ⟨S, hS⟩ := exists_finset_torusWeightProj_eq_zero I₂ hT₂.isTorus
        have hsum := torusWeightProj_sum I₂ hT₂.isTorus hS
          (pdComp (torusWeightProj I₁ hT₁.isTorus (eChar δ) D) (conjAlgEquiv g).toAlgHom (hcounit_conj g))
        rw [← hsum]
        by_cases hmem : δ ∈ S
        · rw [Finset.sum_eq_single δ (fun δ' _ hne => hother δ' hne) (fun h => absurd hmem h)]
          exact h1.symm
        · rw [Finset.sum_eq_zero fun δ' hδ' => hother δ' (fun h => hmem (h ▸ hδ'))]
          exact hS _ δ hmem
      have hinj_pd : Function.Injective (fun F : PointDerivation k A =>
          pdComp F (conjAlgEquiv g).toAlgHom (hcounit_conj g)) := by
        intro F₁ F₂ h
        ext a
        have h1 := congrArg (fun F : PointDerivation k A => F (conjAlgEquiv g⁻¹ a)) h
        change F₁ (conjAlgEquiv g (conjAlgEquiv g⁻¹ a)) = F₂ (conjAlgEquiv g (conjAlgEquiv g⁻¹ a)) at h1
        rwa [← conjAlgEquiv_mul, inv_mul_cancel, conjAlgEquiv_one] at h1
      rw [mem_pdWeightSpace_iff, mem_pdWeightSpace_iff, hproj β]
      exact ⟨fun h => congrArg (fun F => pdComp F (conjAlgEquiv g).toAlgHom (hcounit_conj g)) h,
        fun h => hinj_pd h⟩
    have hsurj_pd : ∀ E : PointDerivation k A, ∃ D : PointDerivation k A,
        pdComp D (conjAlgEquiv g).toAlgHom (hcounit_conj g) = E := fun E =>
      ⟨pdComp E (conjAlgEquiv g⁻¹).toAlgHom (hcounit_conj g⁻¹), by
        ext a; change E (conjAlgEquiv g⁻¹ (conjAlgEquiv g a)) = E a
        rw [← conjAlgEquiv_mul, mul_inv_cancel, conjAlgEquiv_one]⟩
    have hinj_pd : ∀ D : PointDerivation k A,
        pdComp D (conjAlgEquiv g).toAlgHom (hcounit_conj g) = 0 → D = 0 := by
      intro D h; ext a
      have h1 := congrArg (fun F : PointDerivation k A => F (conjAlgEquiv g⁻¹ a)) h
      change D (conjAlgEquiv g (conjAlgEquiv g⁻¹ a)) = 0 at h1
      rwa [← conjAlgEquiv_mul, inv_mul_cancel, conjAlgEquiv_one] at h1
    constructor
    · intro hα
      refine ⟨fun h0 => hα.1 (eChar.injective (h0.trans (map_zero eChar).symm)), ?_⟩
      obtain ⟨E, hE, hE0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
      obtain ⟨D, rfl⟩ := hsurj_pd E
      have hD : D ∈ pdWeightSpace I₁ hT₁.isTorus (eChar α) := (hbij α D).mpr hE
      intro hbot
      have hD0 : D = 0 := (Submodule.mem_bot k).mp (hbot ▸ hD)
      apply hE0; ext a; change D (conjAlgEquiv g a) = 0; rw [hD0]; rfl
    · intro hα
      refine ⟨fun h0 => hα.1 (by rw [h0, map_zero]), ?_⟩
      obtain ⟨D, hD, hD0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
      have hE := (hbij α D).mp hD
      intro hbot
      exact hD0 (hinj_pd D ((Submodule.mem_bot k).mp (hbot ▸ hE)))
  -- Conjugation by `g⁻¹` maps `WeylGroup k I₂ →* WeylGroup k I₁` equivariantly with `eChar`!
  have hkills_g : ∀ t : WithConv (A →ₐ[k] k),
      KillsIdeal k A I₂ t ↔ KillsIdeal k A I₁ (g⁻¹ * t * g) := by
    intro t
    have h1 : I₂ = Ideal.comap (conjAlgEquiv g).toRingHom I₁ := hg.symm
    rw [h1]
    constructor
    · intro ht a ha
      have hmem : conjAlgEquiv g⁻¹ a ∈ Ideal.comap (conjAlgEquiv g).toRingHom I₁ := by
        change conjAlgEquiv g (conjAlgEquiv g⁻¹ a) ∈ I₁
        rwa [← conjAlgEquiv_mul, inv_mul_cancel, conjAlgEquiv_one]
      have h2 := AlgHom.congr_fun (comp_conjAlgEquiv t g⁻¹) a
      rw [inv_inv] at h2
      change t.ofConv (conjAlgEquiv g⁻¹ a) = (g⁻¹ * t * g).ofConv a at h2
      rw [← h2]; exact ht _ hmem
    · intro ht a ha
      have h2 := AlgHom.congr_fun (comp_conjAlgEquiv t g⁻¹) (conjAlgEquiv g a)
      rw [inv_inv] at h2
      change t.ofConv (conjAlgEquiv g⁻¹ (conjAlgEquiv g a)) = (g⁻¹ * t * g).ofConv (conjAlgEquiv g a) at h2
      rw [← conjAlgEquiv_mul, mul_inv_cancel, conjAlgEquiv_one] at h2
      rw [h2]; exact ht _ ha
  let conjN : normalizerPoints k I₂ →* normalizerPoints k I₁ :=
    { toFun := fun n => ⟨g⁻¹ * n.1 * g, by
        rw [mem_normalizerPoints_iff]
        intro t ht
        have ht2 : KillsIdeal k A I₂ (g * t * g⁻¹) := (hkills_g _).mpr (by
          have : g⁻¹ * (g * t * g⁻¹) * g = t := by group
          rwa [this])
        have h1 := (mem_normalizerPoints_iff I₂ n.1).mp n.2 _ ht2
        constructor
        · have := (hkills_g _).mp h1.1
          have hgrp : g⁻¹ * (n.1 * (g * t * g⁻¹) * n.1⁻¹) * g = (g⁻¹ * n.1 * g) * t * (g⁻¹ * n.1 * g)⁻¹ := by group
          rwa [hgrp] at this
        · have := (hkills_g _).mp h1.2
          have hgrp : g⁻¹ * (n.1⁻¹ * (g * t * g⁻¹) * n.1) * g = (g⁻¹ * n.1 * g)⁻¹ * t * (g⁻¹ * n.1 * g) := by group
          rwa [hgrp] at this⟩
      map_one' := Subtype.ext (by change g⁻¹ * 1 * g = 1; group)
      map_mul' := fun x y => Subtype.ext (by
        change g⁻¹ * (x.1 * y.1) * g = (g⁻¹ * x.1 * g) * (g⁻¹ * y.1 * g); group) }
  let conjW : WeylGroup k I₂ →* WeylGroup k I₁ :=
    QuotientGroup.lift _ ((QuotientGroup.mk' _).comp conjN) fun n hn => by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
        Subgroup.mem_subgroupOf]
      rw [Subgroup.mem_subgroupOf] at hn
      change g⁻¹ * n.1 * g ∈ centralizerPoints k I₁
      rw [mem_centralizerPoints_iff]
      intro t ht
      have ht2 : KillsIdeal k A I₂ (g * t * g⁻¹) := (hkills_g _).mpr (by
        have : g⁻¹ * (g * t * g⁻¹) * g = t := by group
        rwa [this])
      have hcomm := (mem_centralizerPoints_iff I₂ n.1).mp hn _ ht2
      calc (g⁻¹ * n.1 * g) * t * (g⁻¹ * n.1 * g)⁻¹ = g⁻¹ * (n.1 * (g * t * g⁻¹) * n.1⁻¹) * g := by group
        _ = g⁻¹ * (g * t * g⁻¹) * g := by rw [hcomm]
        _ = t := by group
  have hequivW : ∀ (w : WeylGroup k I₂) (χ : CharLattice k I₂), eChar (w • χ) = conjW w • eChar χ := by
    suffices hinv : ∀ (n : normalizerPoints k I₂) (χ : CharLattice k I₂),
        eChar ((QuotientGroup.mk n : WeylGroup k I₂)⁻¹ • χ) = (conjW (QuotientGroup.mk n))⁻¹ • eChar χ by
      intro w χ
      induction w using QuotientGroup.induction_on with | _ n =>
      have h1 := hinv n⁻¹ χ
      have hm : (QuotientGroup.mk n⁻¹ : WeylGroup k I₂)⁻¹ = QuotientGroup.mk n := by
        rw [QuotientGroup.mk_inv, inv_inv]
      rw [hm, QuotientGroup.mk_inv, map_inv, inv_inv] at h1
      exact h1
    intro n χ
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective χ.toMul.val
    have hf2 : torusChar I₂ hT₂.isTorus f = AddMonoidAlgebra.single χ (1 : k) := by
      rw [torusChar_apply, hf]
      exact torusCharEquiv_groupLike I₂ hT₂.isTorus χ.toMul
    have hL := torusChar_conjAlgEquiv I₂ hT₂.isTorus n f
    rw [hf2, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single] at hL
    have hconj_eq : conjAlgEquiv (g⁻¹ * n.1 * g) (conjAlgEquiv g f) = conjAlgEquiv g (conjAlgEquiv n.1 f) := by
      rw [← conjAlgEquiv_mul, ← conjAlgEquiv_mul]
      congr 1; group
    have hR := torusChar_conjAlgEquiv I₁ hT₁.isTorus (conjN n) (conjAlgEquiv g f)
    change torusChar I₁ hT₁.isTorus (conjAlgEquiv (g⁻¹ * n.1 * g) (conjAlgEquiv g f)) = _ at hR
    rw [hconj_eq, hcomp_char (conjAlgEquiv n.1 f), hL, hcomp_char f, hf2] at hR
    simp only [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single] at hR
    exact (AddMonoidAlgebra.single_left_inj (one_ne_zero : (1 : k) ≠ 0)).mp hR
  -- Coroot preservation via `weyl_reflection_unique_of_smul`!
  have hcoroot : ∀ (α : CharLattice k I₂) (hα : α ∈ rootSet I₂ hT₂.isTorus),
      eCochar ((weylRootDatum I₂ hred hT₂).coroot α) = (weylRootDatum I₁ hred hT₁).coroot (eChar α) := by
    intro α hα
    obtain ⟨hcα, hsα⟩ := weylRootDatum_s_smul I₂ hred hT₂ hα
    have hα₁ : eChar α ∈ rootSet I₁ hT₁.isTorus := (hroot_iff α).mp hα
    have hsmul : ∀ x : CharLattice k I₁,
        conjW ((weylRootDatum I₂ hred hT₂).s α) • x =
          x - (eCochar ((weylRootDatum I₂ hred hT₂).coroot α) x) • eChar α := by
      intro x
      have hx : x = eChar (eChar.symm x) := (eChar.apply_symm_apply x).symm
      conv_lhs => rw [hx]
      rw [← hequivW, hsα, map_sub, map_zsmul, eChar.apply_symm_apply]; rfl
    have hfα : eCochar ((weylRootDatum I₂ hred hT₂).coroot α) (eChar α) = 2 := by
      change (weylRootDatum I₂ hred hT₂).coroot α (eChar.symm (eChar α)) = 2
      rw [eChar.symm_apply_apply, hcα]
    exact (weyl_reflection_unique_of_smul I₁ hred hT₁ _ hα₁ _ hfα hsmul).2
  -- Transport `Ψ` to `Ψ₁`!
  intro Ψ hΨ q hq
  let Ψ₁ : Set (rootSet I₁ hT₁.isTorus) :=
    {β | ∃ α ∈ Ψ, eChar α.1 = β.1}
  have hΨ₁ : IsClosedSubsystem (reductiveRootDatum I₁ hred hT₁) Ψ₁ :=
    { neg_mem := by
        rintro β₁ β₂ ⟨α₁, hα₁, hβ₁⟩ hneg
        let α₂_val := eChar.symm β₂.1
        have hα₂_mem : α₂_val ∈ rootSet I₂ hT₂.isTorus :=
          (hroot_iff α₂_val).mpr (by simpa [α₂_val] using β₂.2)
        have hneg₂ : (reductiveRootDatum I₂ hred hT₂).root ⟨α₂_val, hα₂_mem⟩ =
            -(reductiveRootDatum I₂ hred hT₂).root α₁ := by
          apply eChar.injective
          change eChar (eChar.symm β₂.1) = eChar (-α₁.1)
          rw [eChar.apply_symm_apply, map_neg, hβ₁]
          exact hneg
        exact ⟨⟨α₂_val, hα₂_mem⟩, hΨ.neg_mem hα₁ hneg₂, eChar.apply_symm_apply β₂.1⟩
      add_mem := by
        rintro β₁ β₂ β₃ ⟨α₁, hα₁, hβ₁⟩ ⟨α₂, hα₂, hβ₂⟩ hadd
        let α₃_val := eChar.symm β₃.1
        have hα₃_mem : α₃_val ∈ rootSet I₂ hT₂.isTorus :=
          (hroot_iff α₃_val).mpr (by simpa [α₃_val] using β₃.2)
        have hadd₂ : (reductiveRootDatum I₂ hred hT₂).root ⟨α₃_val, hα₃_mem⟩ =
            (reductiveRootDatum I₂ hred hT₂).root α₁ + (reductiveRootDatum I₂ hred hT₂).root α₂ := by
          apply eChar.injective
          change eChar (eChar.symm β₃.1) = eChar (α₁.1 + α₂.1)
          rw [eChar.apply_symm_apply, map_add, hβ₁, hβ₂]
          exact hadd
        exact ⟨⟨α₃_val, hα₃_mem⟩, hΨ.add_mem hα₁ hα₂ hadd₂, eChar.apply_symm_apply β₃.1⟩ }
  have hmap_span : Submodule.map eCochar.toAddMonoidHom.toIntLinearMap
      (subsystemCorootSpan (reductiveRootDatum I₂ hred hT₂) Ψ) =
      subsystemCorootSpan (reductiveRootDatum I₁ hred hT₁) Ψ₁ := by
    rw [subsystemCorootSpan, subsystemCorootSpan, Submodule.map_span]
    congr 1; ext y
    constructor
    · rintro ⟨_, ⟨α, hαΨ, rfl⟩, rfl⟩
      have hα₁ : eChar α.1 ∈ rootSet I₁ hT₁.isTorus := (hroot_iff α.1).mp α.2
      refine ⟨⟨eChar α.1, hα₁⟩, ⟨α, hαΨ, rfl⟩, ?_⟩
      exact (hcoroot α.1 α.2).symm
    · rintro ⟨β, ⟨α, hαΨ, hαβ⟩, rfl⟩
      refine ⟨(reductiveRootDatum I₂ hred hT₂).coroot α, ⟨α, hαΨ, rfl⟩, ?_⟩
      change eCochar ((weylRootDatum I₂ hred hT₂).coroot α.1) = (weylRootDatum I₁ hred hT₁).coroot β.1
      rw [hcoroot α.1 α.2, hαβ]
  let eQ : (CocharLattice k I₂ ⧸ subsystemCorootSpan (reductiveRootDatum I₂ hred hT₂) Ψ) ≃+
      (CocharLattice k I₁ ⧸ subsystemCorootSpan (reductiveRootDatum I₁ hred hT₁) Ψ₁) :=
    submoduleQuotEquivOfAddEquiv eCochar _ _ hmap_span
  have hq₁ : p • eQ q = 0 := by rw [← map_nsmul, hq, map_zero]
  exact eQ.injective ((hno Ψ₁ hΨ₁ (eQ q) hq₁).trans (map_zero eQ).symm)

end CentralizerRootDatum

/-! ### Section 3: Single-element centralizer component group bound -/

section SingleElementCentralizer

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **Steinberg's component-group injection** for a single semisimple element `x ∈ T(k)` of finite
order `m` prime to `char k`:
`C_G(x)(k) ⧸ C_G(x)°(k)` injects into the `m`-torsion subgroup of `Y(T) ⧸ ℤΦ^∨`. -/
theorem centralizer_component_injects_corootQuot
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    {x : WithConv (A →ₐ[k] k)} (hx : KillsIdeal k A I x)
    {m : ℕ} (hm : 0 < m) (hmk : (m : k) ≠ 0) (hpow : x ^ m = 1) :
    let C0 := centralizerIdentityIdeal k A {x}
    let Cpts := Subgroup.centralizer ({x} : Set (WithConv (A →ₐ[k] k)))
    let C0sub : Subgroup Cpts := (killSubgroup (k := k) C0).subgroupOf Cpts
    let P := reductiveRootDatum I hred hT
    ∃ (φ : Cpts →* Multiplicative (CocharLattice k I ⧸ P.corootSpan ℤ)),
      φ.ker = C0sub ∧
      ∀ g : Cpts, (φ g) ^ m = 1 := by
  intro C0 Cpts C0sub P
  haveI : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  haveI : P.IsReduced := isReduced_reductiveRootDatum I hred hT
  haveI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  haveI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  obtain ⟨b⟩ := nonempty_base_of_rootDatum P
  -- Work with `E := Subgroup.zpowers x`, which has the same centralizer and `C0`!
  let E := Subgroup.zpowers x
  have hfo : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpow⟩
  haveI : Finite E := Nat.finite_of_card_ne_zero (by
    rw [Nat.card_zpowers]; exact (orderOf_pos_iff.mpr hfo).ne')
  have hEk : (Nat.card E : k) ≠ 0 := by
    rw [Nat.card_zpowers]
    intro h0; apply hmk
    obtain ⟨t, ht⟩ := orderOf_dvd_of_pow_eq_one hpow
    rw [ht, Nat.cast_mul, h0, zero_mul]
  have hET : ∀ y ∈ E, KillsIdeal k A I y := by
    rintro _ ⟨r, rfl⟩
    exact (mem_killSubgroup_iff I _).mp ((killSubgroup (k := k) I).zpow_mem
      ((mem_killSubgroup_iff I x).mpr hx) r)
  have hcent_eq : Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k))) = Cpts :=
    centralizer_zpowers_eq x
  have hC0_eq : centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))) = C0 := by
    dsimp only [C0]
    rw [centralizerIdentityIdeal_eq_closureIdentityIdeal,
      centralizerIdentityIdeal_eq_closureIdentityIdeal, hcent_eq]
  have hle : C0 ≤ I := hC0_eq ▸ centralizerIdentityIdeal_le_torus I hT.isTorus E hET
  have hCred : IsReductive k ((Spec ↧(A ⧸ C0)).asOver (Spec ↧k)) :=
    (isReductive_centralizer_of_pow_eq_one hred x hm hmk hpow).2
  -- Represent `x = cocharEvalPoint I hT.isTorus z ζ` for a primitive `m`-th root `ζ`!
  obtain ⟨ζ, hζ⟩ := exists_primitive_rootOfUnity (k := k) hm hmk
  obtain ⟨z, hz⟩ := exists_cocharEvalPoint_eq_of_pow_eq_one I hT.isTorus hx hm hpow hζ
  -- Subgroup `W_x ≤ WeylGroup k I` fixing `x`!
  let Wx : Subgroup (WeylGroup k I) :=
    { carrier := {w | ∃ y : CocharLattice k I,
        weylActY (weylGroupEquivRootDatum I hred hT w) z - z = (m : ℤ) • y}
      one_mem' := ⟨0, by rw [map_one, weylActY_one, sub_self, smul_zero]⟩
      mul_mem' := by
        rintro w₁ w₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
        refine ⟨y₁ + weylActY (weylGroupEquivRootDatum I hred hT w₁) y₂, ?_⟩
        rw [map_mul, weylActY_mul, smul_add, ← hy₁, ← weylActY_zsmul, ← hy₂, weylActY_sub]; abel
      inv_mem' := by
        rintro w ⟨y, hy⟩
        refine ⟨-weylActY (weylGroupEquivRootDatum I hred hT w⁻¹) y, ?_⟩
        rw [smul_neg, ← weylActY_zsmul, ← hy, weylActY_sub, ← weylActY_mul, ← map_mul,
          inv_mul_cancel, map_one, weylActY_one]; abel }
  -- Uniqueness of `y` in `weylActY wP z - z = m • y`!
  have hy_uniq : ∀ (w : WeylGroup k I) (y₁ y₂ : CocharLattice k I),
      weylActY (weylGroupEquivRootDatum I hred hT w) z - z = (m : ℤ) • y₁ →
      weylActY (weylGroupEquivRootDatum I hred hT w) z - z = (m : ℤ) • y₂ →
      y₁ = y₂ := by
    intro w y₁ y₂ h1 h2
    have hsub : (m : ℤ) • (y₁ - y₂) = 0 := by rw [smul_sub, ← h1, ← h2, sub_self]
    apply AddMonoidHom.ext; intro α
    have hα := DFunLike.congr_fun hsub α
    change (m : ℤ) • (y₁ α - y₂ α) = 0 at hα
    rw [zsmul_eq_mul] at hα
    exact sub_eq_zero.mp ((mul_eq_zero.mp hα).resolve_left (Int.natCast_ne_zero.mpr hm.ne'))
  -- Construct `ψ : Wx →* Multiplicative (CocharLattice k I ⧸ P.corootSpan ℤ)`!
  let ψ : Wx →* Multiplicative (CocharLattice k I ⧸ P.corootSpan ℤ) :=
    { toFun := fun w => Multiplicative.ofAdd (Submodule.Quotient.mk w.2.choose)
      map_one' := by
        have h0 : (1 : Wx).2.choose = 0 :=
          hy_uniq 1 _ 0 (1 : Wx).2.choose_spec (by rw [map_one, weylActY_one, sub_self, smul_zero])
        change Multiplicative.ofAdd (Submodule.Quotient.mk (1 : Wx).2.choose) = 1
        rw [h0, Submodule.Quotient.mk_zero]; rfl
      map_mul' := fun w₁ w₂ => by
        let y₁ := w₁.2.choose
        let y₂ := w₂.2.choose
        have hy₁ := w₁.2.choose_spec
        have hy₂ := w₂.2.choose_spec
        have h12 : (w₁ * w₂).2.choose = y₁ + weylActY (weylGroupEquivRootDatum I hred hT w₁.1) y₂ := by
          refine hy_uniq (w₁.1 * w₂.1) _ _ (w₁ * w₂).2.choose_spec ?_
          rw [map_mul, weylActY_mul, smul_add, ← hy₁, ← weylActY_zsmul, ← hy₂, weylActY_sub]; abel
        change Multiplicative.ofAdd (Submodule.Quotient.mk (w₁ * w₂).2.choose) =
          Multiplicative.ofAdd (Submodule.Quotient.mk y₁ + Submodule.Quotient.mk y₂)
        congr 1
        rw [h12, Submodule.Quotient.mk_add]
        congr 1
        rw [Submodule.Quotient.eq]
        exact weylActY_sub_self_mem_corootSpan (weylGroupEquivRootDatum I hred hT w₁.1) y₂ }
  -- Every `ψ w` is `m`-torsion!
  have hψ_pow : ∀ w : Wx, (ψ w) ^ m = 1 := by
    intro w
    change Multiplicative.ofAdd (m • Submodule.Quotient.mk w.2.choose) = Multiplicative.ofAdd 0
    congr 1
    rw [← natCast_zsmul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← w.2.choose_spec]
    exact weylActY_sub_self_mem_corootSpan (weylGroupEquivRootDatum I hred hT w.1) z
  -- Kernel of `ψ` = `W(C_G(x)°, T)`!
  let I_H := Ideal.map (Ideal.Quotient.mk C0) I
  haveI : IsDomain ((A ⧸ C0) ⧸ I_H) :=
    let e := (map_mk_hopfIdeal_properties (k := k) C0 I hle).2.choose
    Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom e.injective
  have hIH := IsMaxTorusIdeal.map_mk C0 hT hle
  let ιW := subquotWeylIncl (k := k) C0 I hle
  have hprops := subquotWeylIncl_properties C0 I hle hred hCred hT hIH
  have hroots_E := rootSet_centralizerIdentityIdeal_iff I hT E hET hEk C0 hC0_eq.symm hle hIH.isTorus
  have hker_ψ : ∀ w : Wx, ψ w = 1 ↔ w.1 ∈ ιW.range := by
    intro w
    let f : RootDualQ P := (1 / (m : ℚ)) • evalYQ P z
    have hstab_iff : ∀ α : rootSet I hT.isTorus,
        α ∈ stabilizerRoots f ↔ (m : ℤ) ∣ z α.1 := by
      intro α
      have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      constructor
      · rintro ⟨r, hr⟩
        simp only [f, LinearMap.smul_apply, evalYQ_apply, smul_eq_mul] at hr
        have h1 : (z α.1 : ℚ) = ((m : ℤ) * r : ℤ) := by
          push_cast
          have h2 := congrArg ((m : ℚ) * ·) hr
          field_simp [hmQ] at h2 ⊢
          change (z α.1 : ℚ) = (m : ℚ) * (r : ℚ) at h2
          exact h2
        exact ⟨r, by exact_mod_cast h1⟩
      · rintro ⟨r, hr⟩
        refine ⟨r, ?_⟩
        simp only [f, LinearMap.smul_apply, evalYQ_apply, smul_eq_mul]
        change (1 / (m : ℚ)) * (z α.1 : ℚ) = (r : ℚ)
        rw [hr, Int.cast_mul, Int.cast_natCast]
        field_simp [hmQ]
    have hrootH_iff : ∀ α : rootSet I hT.isTorus,
        (subquotCharEquiv (k := k) C0 I hle).symm α.1 ∈ rootSet I_H hIH.isTorus ↔ (m : ℤ) ∣ z α.1 := by
      intro α
      -- Transport `hroots_E` across `hC0_eq`!
      have hrootC0 : ∀ ν : CharLattice k I_H,
          ν ∈ rootSet I_H hIH.isTorus ↔
            subquotCharEquiv (k := k) C0 I hle ν ∈ rootSet I hT.isTorus ∧
            charEval I hT.isTorus (subquotCharEquiv (k := k) C0 I hle ν)
              ⟨x, (mem_killSubgroup_iff I x).mpr hx⟩ = 1 := by
        intro ν
        rw [hroots_E ν]
        constructor
        · rintro ⟨hα, hall⟩
          exact ⟨hα, hall ⟨x, Subgroup.mem_zpowers x⟩⟩
        · rintro ⟨hα, hx1⟩
          refine ⟨hα, fun ⟨y, hy⟩ => ?_⟩
          obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
          have hpow' : (⟨x ^ r, (mem_killSubgroup_iff I _).mpr (hET _ ⟨r, rfl⟩)⟩ : killSubgroup (k := k) I) =
              (⟨x, (mem_killSubgroup_iff I x).mpr hx⟩ : killSubgroup (k := k) I) ^ r := by
            apply Subtype.ext; simp
          rw [hpow']
          change torusPointsEquiv I hT.isTorus (_ ^ r) _ = 1
          rw [map_zpow, MonoidHom.zpow_apply, show torusPointsEquiv I hT.isTorus _ _ = 1 from hx1, one_zpow]
      rw [hrootC0, (subquotCharEquiv (k := k) C0 I hle).apply_symm_apply]
      have hx_eq : (⟨x, (mem_killSubgroup_iff I x).mpr hx⟩ : killSubgroup (k := k) I) =
          ⟨cocharEvalPoint I hT.isTorus z ζ,
            (mem_killSubgroup_iff I _).mpr (cocharEvalPoint_killsIdeal I hT.isTorus z ζ)⟩ :=
        Subtype.ext hz
      rw [hx_eq, charEval_cocharEvalPoint, ← orderOf_dvd_iff_zpow_eq_one, hζ]
      exact ⟨fun h => h.2, fun h => ⟨α.2, h⟩⟩
    constructor
    · intro hψ1
      have hy_mem : w.2.choose ∈ P.corootSpan ℤ := by
        have h0 : Submodule.Quotient.mk (p := P.corootSpan ℤ) w.2.choose = 0 :=
          congrArg Multiplicative.toAdd hψ1
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
      let u : ExtendedAffineWeyl P := ⟨weylGroupEquivRootDatum I hred hT w.1, -w.2.choose⟩
      have hu_mem : u ∈ affineWeylSubgroup P := by
        rw [mem_affineWeylSubgroup]; exact Submodule.neg_mem _ hy_mem
      have hu_fix : extAffAct u f = f := by
        have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        simp only [extAffAct, f, u, weylActDualQ_smul, weylActDualQ_evalYQ, evalYQ_neg]
        have h1 : evalYQ P w.2.choose = (1 / (m : ℚ)) • evalYQ P ((m : ℤ) • w.2.choose) := by
          rw [evalYQ_zsmul, smul_smul, Int.cast_natCast, one_div_mul_cancel hmQ, one_smul]
        rw [h1, ← smul_neg, ← smul_add, ← evalYQ_neg, ← evalYQ_add, ← w.2.choose_spec]
        congr 2; abel
      have hwP_mem := weyl_mem_closure_stabilizerRoots b f hu_mem hu_fix
      -- Pull back from `P.weylGroup` to `WeylGroup k I` via `weylGroupEquivRootDatum`!
      rw [hprops.2.2.2.2]
      let eW := weylGroupEquivRootDatum I hred hT
      have hsub : Subgroup.closure {v : P.weylGroup | ∃ α ∈ stabilizerRoots f, v = weylRefl P α} ≤
          Subgroup.map eW.toMonoidHom (Subgroup.closure {v : WeylGroup k I |
            ∃ ν : CharLattice k I_H, ν ∈ rootSet I_H hIH.isTorus ∧
              v = (weylRootDatum I hred hT).s (subquotCharEquiv (k := k) C0 I hle ν)}) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨α, hαf, rfl⟩
        have hν : (subquotCharEquiv (k := k) C0 I hle).symm α.1 ∈ rootSet I_H hIH.isTorus :=
          (hrootH_iff α).mpr ((hstab_iff α).mp hαf)
        refine ⟨(weylRootDatum I hred hT).s α.1,
          Subgroup.subset_closure ⟨(subquotCharEquiv (k := k) C0 I hle).symm α.1, hν, by
            rw [(subquotCharEquiv (k := k) C0 I hle).apply_symm_apply]⟩, ?_⟩
        apply Subtype.ext
        exact weylGroupEquivRootDatum_s I hred hT α
      obtain ⟨w', hw', heq⟩ := hsub hwP_mem
      rwa [← eW.injective heq]
    · intro hw_ran
      rw [hprops.2.2.2.2] at hw_ran
      -- Every reflection `s_α` with `α ∈ Φ(H, T)` has `(m : ℤ) ∣ z α`, hence lies in `ker ψ`!
      let K_W : Subgroup (WeylGroup k I) :=
        { carrier := {v | ∃ h : v ∈ Wx, ψ ⟨v, h⟩ = 1}
          one_mem' := ⟨Wx.one_mem, map_one ψ⟩
          mul_mem' := by
            rintro v₁ v₂ ⟨h₁, hψ₁⟩ ⟨h₂, hψ₂⟩
            refine ⟨Wx.mul_mem h₁ h₂, ?_⟩
            change ψ (⟨v₁, h₁⟩ * ⟨v₂, h₂⟩) = 1
            rw [map_mul, hψ₁, hψ₂, mul_one]
          inv_mem' := by
            rintro v ⟨hv, hψv⟩
            refine ⟨Wx.inv_mem hv, ?_⟩
            change ψ (⟨v, hv⟩⁻¹) = 1
            rw [map_inv, hψv, inv_one] }
      have hle_K : Subgroup.closure {v : WeylGroup k I |
          ∃ ν : CharLattice k I_H, ν ∈ rootSet I_H hIH.isTorus ∧
            v = (weylRootDatum I hred hT).s (subquotCharEquiv (k := k) C0 I hle ν)} ≤ K_W := by
        rw [Subgroup.closure_le]
        rintro _ ⟨ν, hν, rfl⟩
        obtain ⟨hα, _, _⟩ := hprops.2.2.2.1 ν hν
        let α : rootSet I hT.isTorus := ⟨subquotCharEquiv (k := k) C0 I hle ν, hα⟩
        have hdvd : (m : ℤ) ∣ z α.1 := (hrootH_iff α).mp (by
          rwa [(subquotCharEquiv (k := k) C0 I hle).symm_apply_apply])
        obtain ⟨r, hr⟩ := hdvd
        have hs_eq : weylGroupEquivRootDatum I hred hT ((weylRootDatum I hred hT).s α.1) =
            weylRefl P α := Subtype.ext (weylGroupEquivRootDatum_s I hred hT α)
        have hact : weylActY (weylGroupEquivRootDatum I hred hT ((weylRootDatum I hred hT).s α.1)) z - z =
            (m : ℤ) • ((-r) • P.coroot α) := by
          rw [hs_eq, weylActY_refl]
          have hpair : P.toLinearMap (P.root α) z = (m : ℤ) * r := hr
          rw [hpair, ← mul_zsmul, sub_sub_cancel_left, mul_neg, neg_smul]
        refine ⟨⟨(-r) • P.coroot α, hact⟩, ?_⟩
        have hch : (⟨(weylRootDatum I hred hT).s α.1, ⟨(-r) • P.coroot α, hact⟩⟩ : Wx).2.choose =
            (-r) • P.coroot α :=
          hy_uniq _ _ _ (⟨(weylRootDatum I hred hT).s α.1, ⟨(-r) • P.coroot α, hact⟩⟩ : Wx).2.choose_spec hact
        change Multiplicative.ofAdd (Submodule.Quotient.mk _) = 1
        rw [hch]
        have hmem_sp : (-r) • P.coroot α ∈ P.corootSpan ℤ :=
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
        rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem_sp]; rfl
      obtain ⟨_, hψ1⟩ := hle_K hw_ran
      exact hψ1
  -- Lift every `g ∈ Cpts` to `w_g ∈ Wx` via `exists_centralizerIdentity_mul_normalizer`!
  have hlift_g : ∀ g : Cpts, ∃ (h : WithConv (A →ₐ[k] k)) (n : normalizerPoints k I),
      KillsIdeal k A C0 h ∧ QuotientGroup.mk n ∈ Wx ∧ g.1 = h * n.1 := by
    intro g
    obtain ⟨h, n, hhC0, hn_cent, hgn⟩ :=
      exists_centralizerIdentity_mul_normalizer I hT E hET (by rw [hcent_eq]; exact g.2)
    rw [hC0_eq] at hhC0
    have hnx : n.1 * x * n.1⁻¹ = x := by
      have h1 : x * n.1 = n.1 * x := Subgroup.mem_centralizer_iff.mp (hcent_eq ▸ hn_cent) x rfl
      rw [← h1, mul_inv_cancel_right]
    have hw_mem : (QuotientGroup.mk n : WeylGroup k I) ∈ Wx := by
      have hconj := conj_cocharEvalPoint I hred hT n z ζ
      rw [← hz, hnx, hz] at hconj
      exact (cocharEvalPoint_eq_iff I hT.isTorus hζ).mp hconj.symm
    exact ⟨h, n, hhC0, hw_mem, hgn⟩
  -- Well-definedness of `g ↦ ψ ⟨[n], _⟩`!
  have hwd : ∀ (h₁ h₂ : WithConv (A →ₐ[k] k)) (n₁ n₂ : normalizerPoints k I)
      (hw₁ : QuotientGroup.mk n₁ ∈ Wx) (hw₂ : QuotientGroup.mk n₂ ∈ Wx),
      KillsIdeal k A C0 h₁ → KillsIdeal k A C0 h₂ → h₁ * n₁.1 = h₂ * n₂.1 →
      ψ ⟨QuotientGroup.mk n₁, hw₁⟩ = ψ ⟨QuotientGroup.mk n₂, hw₂⟩ := by
    intro h₁ h₂ n₁ n₂ hw₁ hw₂ hh₁ hh₂ heq
    have hdiff : n₁.1 * n₂.1⁻¹ = h₁⁻¹ * h₂ := by
      calc n₁.1 * n₂.1⁻¹ = h₁⁻¹ * (h₁ * n₁.1) * n₂.1⁻¹ := by group
        _ = h₁⁻¹ * (h₂ * n₂.1) * n₂.1⁻¹ := by rw [heq]
        _ = h₁⁻¹ * h₂ := by group
    have hdiff_C0 : KillsIdeal k A C0 (n₁.1 * n₂.1⁻¹) := by
      rw [hdiff]
      exact (mem_killSubgroup_iff C0 _).mp ((killSubgroup (k := k) C0).mul_mem
        ((killSubgroup (k := k) C0).inv_mem ((mem_killSubgroup_iff C0 h₁).mpr hh₁))
        ((mem_killSubgroup_iff C0 h₂).mpr hh₂))
    have hran : QuotientGroup.mk (n₁ * n₂⁻¹) ∈ ιW.range :=
      (hprops.2.2.1 _).mpr ⟨n₁ * n₂⁻¹, rfl, hdiff_C0⟩
    have hq_eq : (⟨QuotientGroup.mk n₁, hw₁⟩ * ⟨QuotientGroup.mk n₂, hw₂⟩⁻¹ : Wx).1 =
        QuotientGroup.mk (n₁ * n₂⁻¹) := by
      change QuotientGroup.mk n₁ * (QuotientGroup.mk n₂)⁻¹ = QuotientGroup.mk (n₁ * n₂⁻¹)
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
    have h1 : ψ (⟨QuotientGroup.mk n₁, hw₁⟩ * ⟨QuotientGroup.mk n₂, hw₂⟩⁻¹) = 1 :=
      (hker_ψ _).mpr (hq_eq.symm ▸ hran)
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1
  -- Build `φ : Cpts →* Multiplicative (CocharLattice k I ⧸ P.corootSpan ℤ)`!
  let φ : Cpts →* Multiplicative (CocharLattice k I ⧸ P.corootSpan ℤ) :=
    { toFun := fun g => ψ ⟨QuotientGroup.mk (hlift_g g).choose_spec.choose,
        (hlift_g g).choose_spec.choose_spec.2.1⟩
      map_one' := by
        let h := (hlift_g 1).choose
        let n := (hlift_g 1).choose_spec.choose
        have hhC0 : KillsIdeal k A C0 h := (hlift_g 1).choose_spec.choose_spec.1
        have hw : QuotientGroup.mk n ∈ Wx := (hlift_g 1).choose_spec.choose_spec.2.1
        have heq : (1 : WithConv (A →ₐ[k] k)) = h * n.1 := (hlift_g 1).choose_spec.choose_spec.2.2
        have hw1 : QuotientGroup.mk (1 : normalizerPoints k I) ∈ Wx := by
          rw [QuotientGroup.mk_one]; exact Wx.one_mem
        have hq1 : (⟨QuotientGroup.mk (1 : normalizerPoints k I), hw1⟩ : Wx) = 1 :=
          Subtype.ext (QuotientGroup.mk_one _)
        have hres := hwd h 1 n 1 hw hw1 hhC0 (killsIdeal_one C0) (by rw [← heq]; simp)
        rw [hq1, map_one] at hres
        exact hres
      map_mul' := fun g₁ g₂ => by
        let h₁ := (hlift_g g₁).choose
        let n₁ := (hlift_g g₁).choose_spec.choose
        have hh₁ : KillsIdeal k A C0 h₁ := (hlift_g g₁).choose_spec.choose_spec.1
        have hw₁ : QuotientGroup.mk n₁ ∈ Wx := (hlift_g g₁).choose_spec.choose_spec.2.1
        have heq₁ : g₁.1 = h₁ * n₁.1 := (hlift_g g₁).choose_spec.choose_spec.2.2
        let h₂ := (hlift_g g₂).choose
        let n₂ := (hlift_g g₂).choose_spec.choose
        have hh₂ : KillsIdeal k A C0 h₂ := (hlift_g g₂).choose_spec.choose_spec.1
        have hw₂ : QuotientGroup.mk n₂ ∈ Wx := (hlift_g g₂).choose_spec.choose_spec.2.1
        have heq₂ : g₂.1 = h₂ * n₂.1 := (hlift_g g₂).choose_spec.choose_spec.2.2
        let h₁₂ := (hlift_g (g₁ * g₂)).choose
        let n₁₂ := (hlift_g (g₁ * g₂)).choose_spec.choose
        have hh₁₂ : KillsIdeal k A C0 h₁₂ := (hlift_g (g₁ * g₂)).choose_spec.choose_spec.1
        have hw₁₂ : QuotientGroup.mk n₁₂ ∈ Wx := (hlift_g (g₁ * g₂)).choose_spec.choose_spec.2.1
        have heq₁₂ : (g₁ * g₂).1 = h₁₂ * n₁₂.1 := (hlift_g (g₁ * g₂)).choose_spec.choose_spec.2.2
        -- `C0 = centralizerIdentityIdeal k A {x}` is normalized by `n₁ ∈ Cpts`, so `n₁ * h₂ * n₁⁻¹` kills `C0`!
        have hn₁_Cpts : n₁.1 ∈ Cpts := by
          have hh₁_Cpts : h₁ ∈ Cpts := hcent_eq ▸
            mem_centralizer_of_killsIdeal_centralizerIdentityIdeal (hC0_eq.symm ▸ hh₁)
          have hrel : n₁.1 = h₁⁻¹ * g₁.1 := by rw [heq₁]; group
          rw [hrel]; exact Cpts.mul_mem (Cpts.inv_mem hh₁_Cpts) g₁.2
        have hconj_h₂ : KillsIdeal k A C0 (n₁.1 * h₂ * n₁.1⁻¹) := by
          let C0' : Ideal A := Ideal.comap (conjAlgEquiv n₁.1).toRingHom C0
          obtain ⟨hC0'_hopf, hC0'_dom, _, hC0'_kills, _, _⟩ := conj_hopfIdeal_properties n₁.1 C0
          haveI : C0'.IsHopfIdeal k := hC0'_hopf
          haveI : IsDomain (A ⧸ C0') := hC0'_dom
          haveI : C0'.IsPrime := (Ideal.Quotient.isDomain_iff_prime C0').mp inferInstance
          have hC0_le_C0' : C0 ≤ C0' := by
            refine centralizerIdentityIdeal_le (k := k) (A := A) {x} C0' fun y hy => ?_
            have hy_conj : KillsIdeal k A C0 (n₁.1⁻¹ * y * n₁.1) := (hC0'_kills y).mp hy
            have hy_cent : n₁.1⁻¹ * y * n₁.1 ∈ Cpts :=
              mem_centralizer_of_killsIdeal_centralizerIdentityIdeal hy_conj
            have hy_eq : y = n₁.1 * (n₁.1⁻¹ * y * n₁.1) * n₁.1⁻¹ := by group
            rw [hy_eq]
            exact Cpts.mul_mem (Cpts.mul_mem hn₁_Cpts hy_cent) (Cpts.inv_mem hn₁_Cpts)
          intro a ha
          have h1 := AlgHom.congr_fun (comp_conjAlgEquiv h₂ n₁.1) a
          change h₂.ofConv (conjAlgEquiv n₁.1 a) = (n₁.1 * h₂ * n₁.1⁻¹).ofConv a at h1
          rw [← h1]
          exact hh₂ _ (hC0_le_C0' ha)
        have hh_prod : KillsIdeal k A C0 (h₁ * (n₁.1 * h₂ * n₁.1⁻¹)) :=
          (mem_killSubgroup_iff C0 _).mp ((killSubgroup (k := k) C0).mul_mem
            ((mem_killSubgroup_iff C0 h₁).mpr hh₁) ((mem_killSubgroup_iff C0 _).mpr hconj_h₂))
        have heq_mul : h₁₂ * n₁₂.1 = (h₁ * (n₁.1 * h₂ * n₁.1⁻¹)) * (n₁ * n₂).1 := by
          rw [← heq₁₂]
          change g₁.1 * g₂.1 = (h₁ * (n₁.1 * h₂ * n₁.1⁻¹)) * (n₁.1 * n₂.1)
          rw [heq₁, heq₂]; group
        have hw_mul : QuotientGroup.mk (n₁ * n₂) ∈ Wx := by
          rw [QuotientGroup.mk_mul]; exact Wx.mul_mem hw₁ hw₂
        have hres := hwd h₁₂ (h₁ * (n₁.1 * h₂ * n₁.1⁻¹)) n₁₂ (n₁ * n₂) hw₁₂ hw_mul
          hh₁₂ hh_prod heq_mul
        have hq_mul : (⟨QuotientGroup.mk (n₁ * n₂), hw_mul⟩ : Wx) =
            ⟨QuotientGroup.mk n₁, hw₁⟩ * ⟨QuotientGroup.mk n₂, hw₂⟩ :=
          Subtype.ext (QuotientGroup.mk_mul _ n₁ n₂)
        rw [hq_mul, map_mul] at hres
        exact hres }
  refine ⟨φ, ?_, fun g => hψ_pow _⟩
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_killSubgroup_iff]
  let h := (hlift_g g).choose
  let n := (hlift_g g).choose_spec.choose
  have hhC0 : KillsIdeal k A C0 h := (hlift_g g).choose_spec.choose_spec.1
  have hw : QuotientGroup.mk n ∈ Wx := (hlift_g g).choose_spec.choose_spec.2.1
  have hgn : g.1 = h * n.1 := (hlift_g g).choose_spec.choose_spec.2.2
  change ψ ⟨QuotientGroup.mk n, hw⟩ = 1 ↔ KillsIdeal k A C0 g.1
  rw [hker_ψ, hprops.2.2.1]
  constructor
  · rintro ⟨n', hn'_eq, hn'_C0⟩
    have hdiff_cent : n'⁻¹ * n ∈ (centralizerPoints k I).subgroupOf (normalizerPoints k I) :=
      QuotientGroup.eq.mp hn'_eq
    have hdiff_I : KillsIdeal k A I (n'.1⁻¹ * n.1) := by
      have h1 : n'.1⁻¹ * n.1 ∈ centralizerPoints k I := hdiff_cent
      rw [centralizerPoints_eq_killSubgroup_of_isReductive I hred hT, mem_killSubgroup_iff] at h1
      exact h1
    have hdiff_C0 : KillsIdeal k A C0 (n'.1⁻¹ * n.1) := fun a ha => hdiff_I a (hle ha)
    have hn_C0 : KillsIdeal k A C0 n.1 := by
      have : n.1 = n'.1 * (n'.1⁻¹ * n.1) := by group
      rw [this]
      exact (mem_killSubgroup_iff C0 _).mp ((killSubgroup (k := k) C0).mul_mem
        ((mem_killSubgroup_iff C0 _).mpr hn'_C0) ((mem_killSubgroup_iff C0 _).mpr hdiff_C0))
    rw [hgn]
    exact (mem_killSubgroup_iff C0 _).mp ((killSubgroup (k := k) C0).mul_mem
      ((mem_killSubgroup_iff C0 _).mpr hhC0) ((mem_killSubgroup_iff C0 _).mpr hn_C0))
  · intro hgC0
    have hn_C0 : KillsIdeal k A C0 n.1 := by
      have : n.1 = h⁻¹ * g.1 := by rw [hgn]; group
      rw [this]
      exact (mem_killSubgroup_iff C0 _).mp ((killSubgroup (k := k) C0).mul_mem
        ((killSubgroup (k := k) C0).inv_mem ((mem_killSubgroup_iff C0 _).mpr hhC0))
        ((mem_killSubgroup_iff C0 _).mpr hgC0))
    exact ⟨n, rfl, hn_C0⟩

/-- **Connectedness of single-element centralizers when `Y ⧸ ℤΦ^∨` has no `p`-torsion**:
if `x ∈ T(k)` satisfies `x ^ (p ^ a) = 1` (`p` prime, `(p : k) ≠ 0`) and `Y(T) ⧸ ℤΦ^∨` has no
`p`-torsion, then `C_G(x)(k) = C_G(x)°(k)`. -/
theorem centralizer_connected_of_no_p_torsion
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    {p : ℕ} (hp : p.Prime) (hpk : (p : k) ≠ 0)
    (hno : ∀ q : CocharLattice k I ⧸ (reductiveRootDatum I hred hT).corootSpan ℤ,
      p • q = 0 → q = 0)
    {x : WithConv (A →ₐ[k] k)} (hx : KillsIdeal k A I x)
    {a : ℕ} (hpow : x ^ (p ^ a) = 1) :
    ∀ g ∈ Subgroup.centralizer ({x} : Set (WithConv (A →ₐ[k] k))),
      KillsIdeal k A (centralizerIdentityIdeal k A {x}) g := by
  have hm_pos : 0 < p ^ a := pow_pos hp.pos a
  have hmk : ((p ^ a : ℕ) : k) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero a hpk
  obtain ⟨φ, hker, hpow_φ⟩ :=
    centralizer_component_injects_corootQuot I hred hT hx hm_pos hmk hpow
  have hno_pow : ∀ (r : ℕ) (q : CocharLattice k I ⧸ (reductiveRootDatum I hred hT).corootSpan ℤ),
      (p ^ r) • q = 0 → q = 0 := by
    intro r
    induction r with
    | zero => intro q hq; simpa using hq
    | succ r ih =>
      intro q hq
      rw [pow_succ, mul_nsmul] at hq
      exact ih q (hno _ hq)
  intro g hg
  have h1 : φ ⟨g, hg⟩ = 1 := by
    have hp1 : (φ ⟨g, hg⟩) ^ (p ^ a) = 1 := hpow_φ ⟨g, hg⟩
    have hq : (p ^ a) • Multiplicative.toAdd (φ ⟨g, hg⟩) = 0 := congrArg Multiplicative.toAdd hp1
    exact Multiplicative.toAdd.injective (hno_pow a _ hq)
  have hmem : (⟨g, hg⟩ : Subgroup.centralizer ({x} : Set (WithConv (A →ₐ[k] k)))) ∈ φ.ker := h1
  rw [hker, Subgroup.mem_subgroupOf, mem_killSubgroup_iff] at hmem
  exact hmem

end SingleElementCentralizer

/-! ### Section 4: Steinberg's Theorem on Torsion Primes -/

section SteinbergTheorem

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- Every finite nontrivial subgroup `E` can be decomposed as `E = E₁ ⊔ Subgroup.zpowers x` for a
strictly smaller subgroup `E₁ < E` and some `x ∈ E`. -/
private lemma exists_proper_subgroup_sup_zpowers {G : Type*} [Group G]
    (E : Subgroup G) [Finite E] (hcard : 1 < Nat.card E) :
    ∃ (E₁ : Subgroup G) (x : G), E₁ < E ∧ x ∈ E ∧ E = E₁ ⊔ Subgroup.zpowers x := by
  classical
  haveI : Fintype E := Fintype.ofFinite E
  let P : ℕ → Prop := fun n => ∃ S : Finset G, S.card = n ∧ Subgroup.closure (S : Set G) = E
  have hex : ∃ n, P n := by
    refine ⟨(Finset.univ.image (fun g : E => g.1)).card, Finset.univ.image (fun g : E => g.1), rfl, ?_⟩
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro a ha
      rw [Finset.mem_coe, Finset.mem_image] at ha
      rcases ha with ⟨g, _, rfl⟩
      exact g.2
    · intro g hg
      exact Subgroup.subset_closure (Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩)
  obtain ⟨S, hScard, hSgen⟩ := Nat.find_spec hex
  have hSne : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rw [h0, Finset.coe_empty, Subgroup.closure_empty] at hSgen
    have : Nat.card E = 1 := by rw [← hSgen]; exact Nat.card_unique
    omega
  obtain ⟨x, hxS⟩ := hSne
  let S' := S.erase x
  let E₁ := Subgroup.closure (S' : Set G)
  have hE₁_le : E₁ ≤ E := by
    rw [← hSgen]; exact Subgroup.closure_mono (Finset.coe_subset.mpr (Finset.erase_subset x S))
  have hE₁_ne : E₁ ≠ E := by
    intro heq
    have hlt : S'.card < Nat.find hex := by
      rw [← hScard]; exact Finset.card_erase_lt_of_mem hxS
    exact Nat.find_min hex hlt ⟨S', rfl, heq⟩
  have hxE : x ∈ E := hSgen ▸ Subgroup.subset_closure hxS
  refine ⟨E₁, x, lt_of_le_of_ne hE₁_le hE₁_ne, hxE, ?_⟩
  apply le_antisymm
  · rw [← hSgen, Subgroup.closure_le]
    intro g hg
    by_cases hgx : g = x
    · rw [hgx]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers x)
    · exact Subgroup.mem_sup_left (Subgroup.subset_closure (Finset.mem_erase.mpr ⟨hgx, hg⟩))
  · exact sup_le hE₁_le ((Subgroup.zpowers_le).mpr hxE)

/-- **Lifting a Weyl element of order `p` to a `p`-element in `N_G(T)(k) ∩ C_G(s)(k)`**:
if `w₀ ∈ WeylGroup k I` has `w₀ ^ p = 1` and `n₀ ∈ N_G(T)(k)` represents `w₀` and centralizes
`s ∈ T(k)`, then there exists `g ∈ N_G(T)(k)` representing `w₀`, centralizing `s`, and having
`p`-power order (`∃ b, g ^ (p ^ b) = 1`). -/
private lemma exists_p_element_lift_of_weyl_order_p
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    {p : ℕ} (hp : p.Prime)
    (n₀ : normalizerPoints k I) (hw₀ : (QuotientGroup.mk n₀ : WeylGroup k I) ^ p = 1)
    {s : WithConv (A →ₐ[k] k)} (hs : KillsIdeal k A I s) (hns : n₀.1 * s * n₀.1⁻¹ = s) :
    ∃ (g : normalizerPoints k I) (b : ℕ),
      (QuotientGroup.mk g : WeylGroup k I) = QuotientGroup.mk n₀ ∧
      g.1 * s * g.1⁻¹ = s ∧
      g.1 ^ (p ^ b) = 1 := by
  let w₀ : WeylGroup k I := QuotientGroup.mk n₀
  -- `t₀ := n₀ ^ p ∈ T(k)` and commutes with `n₀`!
  have ht₀_T : n₀.1 ^ p ∈ killSubgroup (k := k) I := by
    have h1 : (QuotientGroup.mk (n₀ ^ p) : WeylGroup k I) = 1 := by
      rw [QuotientGroup.mk_pow]; exact hw₀
    have h2 : n₀ ^ p ∈ (centralizerPoints k I).subgroupOf (normalizerPoints k I) :=
      (QuotientGroup.eq_one_iff _).mp h1
    change n₀.1 ^ p ∈ centralizerPoints k I at h2
    rwa [centralizerPoints_eq_killSubgroup_of_isReductive I hred hT] at h2
  let t₀ : killSubgroup (k := k) I := ⟨n₀.1 ^ p, ht₀_T⟩
  have ht₀_comm : n₀.1 * t₀.1 * n₀.1⁻¹ = t₀.1 := by
    change n₀.1 * n₀.1 ^ p * n₀.1⁻¹ = n₀.1 ^ p
    rw [← pow_succ', pow_succ, mul_inv_cancel_right]
  -- Coinvariant quotient `Q = X(T) ⧸ (w₀⁻¹ - 1) X(T)`!
  let L_sub : Submodule ℤ (CharLattice k I) :=
    Submodule.span ℤ {y | ∃ χ : CharLattice k I, y = w₀⁻¹ • χ - χ}
  let Q := CharLattice k I ⧸ L_sub
  let πQ : CharLattice k I →+ Q := (Submodule.mkQ L_sub).toAddMonoidHom
  -- `p`-primary torsion submodule `Tp ≤ Q` is finitely generated (Noetherian `ℤ`-module), hence bounded exponent `p ^ a`!
  haveI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  haveI : Module.Finite ℤ Q := Module.Finite.of_surjective (Submodule.mkQ L_sub) (Submodule.mkQ_surjective _)
  haveI : _root_.IsNoetherian ℤ Q := inferInstance
  let Tp : Submodule ℤ Q :=
    { carrier := {q | ∃ a : ℕ, (p ^ a : ℤ) • q = 0}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro q₁ q₂ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
        refine ⟨a₁ + a₂, ?_⟩
        rw [smul_add, pow_add, mul_zsmul, mul_zsmul, h₂, smul_zero, add_zero, ← mul_zsmul,
          mul_comm, mul_zsmul, h₁, smul_zero]
      smul_mem' := by
        rintro r q ⟨a, h⟩
        refine ⟨a, ?_⟩
        rw [smul_comm, h, smul_zero] }
  obtain ⟨S_tp, hS_tp⟩ := (_root_.IsNoetherian.noetherian Tp)
  have hex_tp : ∀ q : S_tp, ∃ a : ℕ, (p ^ a : ℤ) • (q.1 : Q) = 0 := fun q =>
    Submodule.subset_span q.2 |> fun h => by rw [hS_tp] at h; exact h
  choose exp_tp hexp_tp using hex_tp
  classical
  let a : ℕ := S_tp.attach.sup exp_tp
  have ha_kill : ∀ q ∈ Tp, (p ^ a : ℤ) • q = 0 := by
    intro q hq
    rw [← hS_tp] at hq
    refine Submodule.span_induction ?_ (smul_zero _)
      (fun u v _ _ hu hv => by rw [smul_add, hu, hv, add_zero])
      (fun r u _ hu => by rw [smul_comm, hu, smul_zero]) hq
    intro x hx
    have hle : exp_tp ⟨x, hx⟩ ≤ a := Finset.le_sup (f := exp_tp) (Finset.mem_attach S_tp ⟨x, hx⟩)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add, mul_comm, mul_zsmul, hexp_tp ⟨x, hx⟩, smul_zero]
  -- `Q' := Q ⧸ Tp` has NO `p`-torsion!
  let Q' := Q ⧸ Tp
  let πQ' : Q →+ Q' := (Submodule.mkQ Tp).toAddMonoidHom
  have hQ'_no_p : ∀ (r : ℕ) (q' : Q'), (p ^ r : ℤ) • q' = 0 → q' = 0 := by
    intro r q' hq'
    induction q' using Submodule.Quotient.induction_on with | _ q =>
    have hmem : (p ^ r : ℤ) • q ∈ Tp := by
      have : Submodule.Quotient.mk (p := Tp) ((p ^ r : ℤ) • q) = 0 := by
        rw [Submodule.Quotient.mk_smul]; exact hq'
      exact (Submodule.Quotient.mk_eq_zero Tp).mp this
    obtain ⟨b, hb⟩ := hmem
    have hq_mem : q ∈ Tp := ⟨b + r, by rw [pow_add, mul_zsmul]; exact hb⟩
    exact (Submodule.Quotient.mk_eq_zero Tp).mpr hq_mem
  -- `ψ₀ := torusPointsEquiv t₀` kills `L_sub` because `n₀` commutes with `t₀`!
  have ht₀_kills_L : ∀ χ ∈ L_sub, charEval I hT.isTorus χ t₀ = 1 := by
    intro χ hχ
    refine Submodule.span_induction ?_ (charEval_zero_left I hT.isTorus t₀)
      (fun u v _ _ hu hv => by rw [charEval_add_left, hu, hv, mul_one])
      (fun r u _ hu => by rw [charEval_zsmul_left, hu, one_zpow]) hχ
    rintro _ ⟨α, rfl⟩
    rw [sub_eq_add_neg, charEval_add_left, charEval_neg_left, mul_inv_eq_one]
    have hc := conj_charEval I hT.isTorus n₀ t₀ α
    have heq : (⟨n₀.1 * t₀.1 * n₀.1⁻¹,
        (mem_killSubgroup_iff I _).mpr
          (((mem_normalizerPoints_iff I n₀.1).mp n₀.2 t₀.1 ((mem_killSubgroup_iff I t₀.1).mp t₀.2)).1)⟩ :
        killSubgroup (k := k) I) = t₀ := Subtype.ext ht₀_comm
    rw [heq] at hc
    exact hc.symm
  -- Descend `(charEval · t₀) ^ (p ^ a)` to `Q'`, then extend along injective `q' ↦ (p ^ (a + 1)) • q'`!
  let ψ_Q : Q →+ Additive kˣ :=
    QuotientAddGroup.lift L_sub.toAddSubgroup
      { toFun := fun χ => Additive.ofMul (charEval I hT.isTorus χ t₀)
        map_zero' := by change Additive.ofMul (charEval I hT.isTorus 0 t₀) = 0; rw [charEval_zero_left]; rfl
        map_add' := fun α β => by
          change Additive.ofMul (charEval I hT.isTorus (α + β) t₀) = _
          rw [charEval_add_left]; rfl }
      fun χ hχ => by
        change Additive.ofMul (charEval I hT.isTorus χ t₀) = 0
        rw [ht₀_kills_L χ hχ]; rfl
  let ψ_Q' : Q' →+ Additive kˣ :=
    QuotientAddGroup.lift Tp.toAddSubgroup ((p ^ a : ℤ) • ψ_Q) fun q hq => by
      change (p ^ a : ℤ) • ψ_Q q = 0
      rw [← map_zsmul, ha_kill q hq, map_zero]
  let mulP : Q' →+ Q' :=
    { toFun := fun q' => (p ^ (a + 1) : ℤ) • q'
      map_zero' := smul_zero _
      map_add' := fun _ _ => smul_add _ _ _ }
  have hmulP_inj : Function.Injective mulP := by
    rw [injective_iff_map_eq_zero]
    intro q' hq'
    exact hQ'_no_p (a + 1) q' hq'
  let f_range : Multiplicative mulP.range →* kˣ :=
    { toFun := fun x => Additive.toMul (ψ_Q' (Multiplicative.toAdd x).2.choose)
      map_one' := by
        have h0 : (Multiplicative.toAdd (1 : Multiplicative mulP.range)).2.choose = 0 :=
          hmulP_inj ((Multiplicative.toAdd (1 : Multiplicative mulP.range)).2.choose_spec.trans (map_zero mulP).symm)
        rw [h0, map_zero]; rfl
      map_mul' := fun x y => by
        let a₁ := (Multiplicative.toAdd x).2.choose
        let a₂ := (Multiplicative.toAdd y).2.choose
        let a₁₂ := (Multiplicative.toAdd (x * y)).2.choose
        have h12 : a₁₂ = a₁ + a₂ := hmulP_inj (by
          rw [map_add, (Multiplicative.toAdd x).2.choose_spec, (Multiplicative.toAdd y).2.choose_spec]
          exact (Multiplicative.toAdd (x * y)).2.choose_spec)
        change Additive.toMul (ψ_Q' a₁₂) = Additive.toMul (ψ_Q' a₁) * Additive.toMul (ψ_Q' a₂)
        rw [h12, map_add]; rfl }
  obtain ⟨F, hF⟩ := exists_monoidHom_units_extend k mulP.range f_range
  -- Pull `F` back to `c ∈ killSubgroup k I`!
  let c : killSubgroup (k := k) I := (torusPointsEquiv I hT.isTorus).symm
    { toFun := fun m => F (Multiplicative.ofAdd (πQ' (πQ (Multiplicative.toAdd m))))
      map_one' := by
        change F (Multiplicative.ofAdd (πQ' (πQ 0))) = 1
        rw [map_zero, map_zero]; exact map_one F
      map_mul' := fun m₁ m₂ => by
        change F (Multiplicative.ofAdd (πQ' (πQ (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)))) = _
        rw [map_add, map_add, ofAdd_add, map_mul] }
  have hc_char : ∀ χ : CharLattice k I,
      charEval I hT.isTorus χ c = F (Multiplicative.ofAdd (πQ' (πQ χ))) := fun χ => by
    change (torusPointsEquiv I hT.isTorus ((torusPointsEquiv I hT.isTorus).symm _)) _ = _
    rw [(torusPointsEquiv I hT.isTorus).apply_symm_apply]; rfl
  -- (1) `c` commutes with `n₀`!
  have hc_comm_n₀ : n₀.1 * c.1 * n₀.1⁻¹ = c.1 := by
    have hsub : (⟨n₀.1 * c.1 * n₀.1⁻¹,
        (mem_killSubgroup_iff I _).mpr
          (((mem_normalizerPoints_iff I n₀.1).mp n₀.2 c.1 ((mem_killSubgroup_iff I c.1).mp c.2)).1)⟩ :
        killSubgroup (k := k) I) = c := by
      apply killSubgroup_ext_charEval I hT.isTorus; intro χ
      rw [conj_charEval I hT.isTorus n₀ c χ, hc_char, hc_char]
      congr 3
      apply (Submodule.Quotient.eq L_sub).mpr
      exact Submodule.subset_span ⟨χ, rfl⟩
    exact congrArg Subtype.val hsub
  -- (2) `c ^ (p ^ (a + 1)) = t₀ ^ (p ^ a)`!
  have hc_pow : c ^ (p ^ (a + 1)) = t₀ ^ (p ^ a) := by
    apply killSubgroup_ext_charEval I hT.isTorus; intro χ
    have hL : charEval I hT.isTorus χ (c ^ (p ^ (a + 1))) = (charEval I hT.isTorus χ c) ^ (p ^ (a + 1)) := by
      simp only [charEval, map_pow, MonoidHom.pow_apply]
    have hR : charEval I hT.isTorus χ (t₀ ^ (p ^ a)) = (charEval I hT.isTorus χ t₀) ^ (p ^ a) := by
      simp only [charEval, map_pow, MonoidHom.pow_apply]
    rw [hL, hR, hc_char]
    let q' := πQ' (πQ χ)
    have hpowF : (F (Multiplicative.ofAdd q')) ^ (p ^ (a + 1)) =
        F (Multiplicative.ofAdd (mulP q')) := by
      rw [← map_pow]
      congr 1
      change Multiplicative.ofAdd ((p ^ (a + 1)) • q') = Multiplicative.ofAdd ((p ^ (a + 1) : ℤ) • q')
      rw [← Int.natCast_pow, natCast_zsmul]
    rw [hpowF]
    have hmem : mulP q' ∈ mulP.range := ⟨q', rfl⟩
    have hF_val := hF ⟨mulP q', hmem⟩
    rw [hF_val]
    have hch : (Multiplicative.toAdd (Multiplicative.ofAdd (⟨mulP q', hmem⟩ : mulP.range))).2.choose = q' :=
      hmulP_inj (Multiplicative.toAdd (Multiplicative.ofAdd (⟨mulP q', hmem⟩ : mulP.range))).2.choose_spec
    change Additive.toMul (ψ_Q' _) = _
    rw [hch]
    change Additive.toMul ((p ^ a : ℤ) • Additive.ofMul (charEval I hT.isTorus χ t₀)) = _
    rw [← Int.natCast_pow, natCast_zsmul]; rfl
  -- Define `g := c⁻¹ * n₀`!
  have hc_norm : c.1 ∈ normalizerPoints k I := by
    rw [mem_normalizerPoints_iff]
    intro t ht
    have hcomm := killSubgroup_comm_of_isTorus I hT.isTorus ((mem_killSubgroup_iff I c.1).mp c.2) ht
    have h1 : c.1 * t * c.1⁻¹ = t := by rw [hcomm, mul_inv_cancel_right]
    have h2 : c.1⁻¹ * t * c.1 = t := by rw [mul_assoc, ← hcomm]; group
    rw [h1, h2]; exact ⟨ht, ht⟩
  let cN : normalizerPoints k I := ⟨c.1, hc_norm⟩
  let g : normalizerPoints k I := cN⁻¹ * n₀
  refine ⟨g, a + 1, ?_, ?_, ?_⟩
  · -- `[g] = [n₀]` in `WeylGroup k I`!
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    have hc1 : (QuotientGroup.mk cN : WeylGroup k I) = 1 := by
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      change c.1 ∈ centralizerPoints k I
      rw [centralizerPoints_eq_killSubgroup_of_isReductive I hred hT]
      exact c.2
    rw [hc1, inv_one, one_mul]
  · -- `g * s * g⁻¹ = s`!
    change (c.1⁻¹ * n₀.1) * s * (c.1⁻¹ * n₀.1)⁻¹ = s
    have hcs := killSubgroup_comm_of_isTorus I hT.isTorus ((mem_killSubgroup_iff I c.1).mp c.2) hs
    calc (c.1⁻¹ * n₀.1) * s * (c.1⁻¹ * n₀.1)⁻¹ = c.1⁻¹ * (n₀.1 * s * n₀.1⁻¹) * c.1 := by group
      _ = c.1⁻¹ * (s * c.1) := by rw [hns, mul_assoc]
      _ = c.1⁻¹ * (c.1 * s) := by rw [hcs]
      _ = s := by group
  · -- `g ^ (p ^ (a + 1)) = 1`!
    have hcomm_cn : Commute c.1⁻¹ n₀.1 := by
      have h1 : c.1 * n₀.1 = n₀.1 * c.1 := by
        calc c.1 * n₀.1 = (n₀.1 * c.1 * n₀.1⁻¹) * n₀.1 := by rw [hc_comm_n₀]
          _ = n₀.1 * c.1 := by group
      exact (show Commute c.1 n₀.1 from h1).inv_left
    change (c.1⁻¹ * n₀.1) ^ (p ^ (a + 1)) = 1
    have hcp : c.1 ^ (p ^ (a + 1)) = (n₀.1 ^ p) ^ (p ^ a) := by
      have := congrArg Subtype.val hc_pow
      simpa [t₀] using this
    rw [hcomm_cn.mul_pow, inv_pow, hcp, pow_succ', pow_mul, inv_mul_cancel]

/-- **Case A witness for Steinberg's theorem**: if `Y(T) ⧸ ℤΦ^∨` has `p`-torsion (`p` prime,
`(p : k) ≠ 0`), then there exist commuting elements `s, g ∈ G(k)` with `s ^ p = 1`,
`∃ b, g ^ (p ^ b) = 1`, and `¬ KillsIdeal k A (centralizerIdentityIdeal k A {s}) g`. -/
private lemma exists_noncentral_p_pair_of_corootQuot_p_torsion
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    {p : ℕ} (hp : p.Prime) (hpk : (p : k) ≠ 0)
    (htor : ∃ q : CocharLattice k I ⧸ (reductiveRootDatum I hred hT).corootSpan ℤ,
      q ≠ 0 ∧ p • q = 0) :
    ∃ (s g : WithConv (A →ₐ[k] k)) (b : ℕ),
      KillsIdeal k A I s ∧
      s * g = g * s ∧
      s ^ p = 1 ∧
      g ^ (p ^ b) = 1 ∧
      ¬ KillsIdeal k A (centralizerIdentityIdeal k A {s}) g := by
  let P := reductiveRootDatum I hred hT
  haveI : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  haveI : P.IsReduced := isReduced_reductiveRootDatum I hred hT
  haveI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  haveI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  obtain ⟨base⟩ := nonempty_base_of_rootDatum P
  obtain ⟨q, hq0, hpq⟩ := htor
  induction q using Submodule.Quotient.induction_on with | _ y =>
  have hy_not : y ∉ P.corootSpan ℤ := fun h => hq0 ((Submodule.Quotient.mk_eq_zero _).mpr h)
  have hpy : (p : ℤ) • y ∈ P.corootSpan ℤ := by
    rw [← natCast_zsmul] at hpq
    rw [← Submodule.Quotient.mk_eq_zero]
    rw [Submodule.Quotient.mk_smul, natCast_zsmul]; exact hpq
  -- Apply the Alcove Automorphism Converse Lemma (`AffineWeyl.lean`)!
  obtain ⟨z₀, w₀P, y₀, hw₀_pow, _, _, hz₀_act, hw₀_not⟩ :=
    exists_torsion_witness_of_corootQuot_p_torsion base hp hy_not hpy
  let eW := weylGroupEquivRootDatum I hred hT
  let w₀ : WeylGroup k I := eW.symm w₀P
  have hw₀_pow' : w₀ ^ p = 1 := eW.injective (by rw [map_pow, map_one, eW.apply_symm_apply]; exact hw₀_pow)
  obtain ⟨n₀, hn₀⟩ := QuotientGroup.mk_surjective w₀
  obtain ⟨ζ, hζ⟩ := exists_primitive_rootOfUnity (k := k) hp.pos hpk
  let s := cocharEvalPoint I hT.isTorus z₀ ζ
  have hs_I : KillsIdeal k A I s := cocharEvalPoint_killsIdeal I hT.isTorus z₀ ζ
  have hs_pow : s ^ p = 1 :=
    cocharEvalPoint_pow_eq_one_of_pow I hT.isTorus z₀ (by rw [← hζ, pow_orderOf_eq_one])
  have hn₀_s : n₀.1 * s * n₀.1⁻¹ = s := by
    change n₀.1 * cocharEvalPoint I hT.isTorus z₀ ζ * n₀.1⁻¹ = cocharEvalPoint I hT.isTorus z₀ ζ
    rw [conj_cocharEvalPoint I hred hT n₀ z₀ ζ, hn₀, eW.apply_symm_apply]
    exact (cocharEvalPoint_eq_iff I hT.isTorus hζ).mpr ⟨-y₀, by rw [smul_neg, ← neg_smul]; exact hz₀_act⟩
  -- Lift `w₀` to a `p`-element `g ∈ N_G(T)(k) ∩ C_G(s)(k)`!
  obtain ⟨g, b, hg_mk, hgs, hg_pow⟩ :=
    exists_p_element_lift_of_weyl_order_p I hred hT hp n₀ (hn₀.symm ▸ hw₀_pow') hs_I hn₀_s
  refine ⟨s, g.1, b, hs_I, ?_, hs_pow, hg_pow, ?_⟩
  · calc s * g.1 = (g.1 * s * g.1⁻¹) * g.1 := by rw [hgs]
      _ = g.1 * s := by group
  · -- Prove `¬ KillsIdeal k A (centralizerIdentityIdeal k A {s}) g.1`!
    intro hg_C0
    let C0 := centralizerIdentityIdeal k A {s}
    let E := Subgroup.zpowers s
    have hfo : IsOfFinOrder s := isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, hs_pow⟩
    haveI : Finite E := Nat.finite_of_card_ne_zero (by
      rw [Nat.card_zpowers]; exact (orderOf_pos_iff.mpr hfo).ne')
    have hEk : (Nat.card E : k) ≠ 0 := by
      rw [Nat.card_zpowers]
      intro h0; apply hpk
      obtain ⟨t, ht⟩ := orderOf_dvd_of_pow_eq_one hs_pow
      rw [ht, Nat.cast_mul, h0, zero_mul]
    have hET : ∀ y ∈ E, KillsIdeal k A I y := by
      rintro _ ⟨r, rfl⟩
      exact (mem_killSubgroup_iff I _).mp ((killSubgroup (k := k) I).zpow_mem
        ((mem_killSubgroup_iff I s).mpr hs_I) r)
    have hC0_eq : centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))) = C0 := by
      dsimp only [C0]
      rw [centralizerIdentityIdeal_eq_closureIdentityIdeal,
        centralizerIdentityIdeal_eq_closureIdentityIdeal, centralizer_zpowers_eq]
    have hle : C0 ≤ I := hC0_eq ▸ centralizerIdentityIdeal_le_torus I hT.isTorus E hET
    have hCred : IsReductive k ((Spec ↧(A ⧸ C0)).asOver (Spec ↧k)) :=
      (isReductive_centralizer_of_pow_eq_one hred s hp.pos hpk hs_pow).2
    let I_H := Ideal.map (Ideal.Quotient.mk C0) I
    haveI : IsDomain ((A ⧸ C0) ⧸ I_H) :=
      let e := (map_mk_hopfIdeal_properties (k := k) C0 I hle).2.choose
      Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom e.injective
    have hIH := IsMaxTorusIdeal.map_mk C0 hT hle
    have hprops := subquotWeylIncl_properties C0 I hle hred hCred hT hIH
    have hroots_E := rootSet_centralizerIdentityIdeal_iff I hT E hET hEk C0 hC0_eq.symm hle hIH.isTorus
    have hw₀_ran : w₀ ∈ (subquotWeylIncl (k := k) C0 I hle).range :=
      (hprops.2.2.1 w₀).mpr ⟨g, hg_mk.trans hn₀, hg_C0⟩
    rw [hprops.2.2.2.2] at hw₀_ran
    -- Image of `subquotWeylIncl.range` under `eW` lies in `Subgroup.closure {s_α | p ∣ z₀ α}`!
    have hmem_P : w₀P ∈ Subgroup.closure {w : P.weylGroup |
        ∃ α : rootSet I hT.isTorus, (p : ℤ) ∣ P.toLinearMap (P.root α) z₀ ∧ w = weylRefl P α} := by
      have hsub : Subgroup.map eW.toMonoidHom (Subgroup.closure {w : WeylGroup k I |
          ∃ ν : CharLattice k I_H, ν ∈ rootSet I_H hIH.isTorus ∧
            w = (weylRootDatum I hred hT).s (subquotCharEquiv (k := k) C0 I hle ν)}) ≤
          Subgroup.closure {w : P.weylGroup |
            ∃ α : rootSet I hT.isTorus, (p : ℤ) ∣ P.toLinearMap (P.root α) z₀ ∧ w = weylRefl P α} := by
        rw [MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨_, ⟨ν, hν, rfl⟩, rfl⟩
        have hν_E : subquotCharEquiv (k := k) C0 I hle ν ∈ rootSet I hT.isTorus ∧
            charEval I hT.isTorus (subquotCharEquiv (k := k) C0 I hle ν)
              ⟨s, (mem_killSubgroup_iff I s).mpr hs_I⟩ = 1 :=
          ⟨((hroots_E ν).mp hν).1, ((hroots_E ν).mp hν).2 ⟨s, Subgroup.mem_zpowers s⟩⟩
        let α : rootSet I hT.isTorus := ⟨subquotCharEquiv (k := k) C0 I hle ν, hν_E.1⟩
        have hdvd : (p : ℤ) ∣ z₀ α.1 := by
          have h2 := hν_E.2
          rw [charEval_cocharEvalPoint] at h2
          rwa [← orderOf_dvd_iff_zpow_eq_one, hζ] at h2
        refine Subgroup.subset_closure ⟨α, hdvd, ?_⟩
        apply Subtype.ext
        exact weylGroupEquivRootDatum_s I hred hT α
      have hw₀_map : w₀P ∈ Subgroup.map eW.toMonoidHom _ := ⟨w₀, hw₀_ran, eW.apply_symm_apply w₀P⟩
      exact hsub hw₀_map
    exact hw₀_not hmem_P

/-- **Steinberg's Theorem on Torsion Primes** (Steinberg 1975, Theorem 2.28):
for a connected reductive group `G = Spec A` with maximal torus `T = Spec (A ⧸ I)` over an
algebraically closed field `k`, and a prime `p` with `(p : k) ≠ 0`, the following four conditions
are equivalent:
1. `p` is NOT a torsion prime of `(G, T)`;
2. for every closed subsystem `Ψ ⊆ Φ(G, T)`, `Y(T) ⧸ ℤΨ^∨` has no `p`-torsion;
3. every finite commutative `p`-subgroup `E ≤ G(k)` is contained in a maximal torus of `G`;
4. every finite commutative `p`-subgroup `E ≤ G(k)` has connected centralizer
   `C_G(E)(k) = C_G(E)°(k)`. -/
theorem steinberg_torsion_primes_tfae
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    {p : ℕ} (hp : p.Prime) (hpk : (p : k) ≠ 0) :
    List.TFAE
      [ ¬ IsTorsionPrimeGroup I hred hT p,
        ∀ Ψ : Set (rootSet I hT.isTorus),
          IsClosedSubsystem (reductiveRootDatum I hred hT) Ψ →
          ∀ q : CocharLattice k I ⧸ subsystemCorootSpan (reductiveRootDatum I hred hT) Ψ,
            p • q = 0 → q = 0,
        ∀ (E : Subgroup (WithConv (A →ₐ[k] k))), Finite E →
          (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) → IsPGroup p E →
          ∃ (J : Ideal A) (_ : J.IsHopfIdeal k) (_ : IsDomain (A ⧸ J)),
            IsMaxTorusIdeal k A J ∧ ∀ x ∈ E, KillsIdeal k A J x,
        ∀ (E : Subgroup (WithConv (A →ₐ[k] k))), Finite E →
          (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) → IsPGroup p E →
          ∀ g ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k))),
            KillsIdeal k A (centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) g ] := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  haveI : (reductiveRootDatum I hred hT).IsReduced := isReduced_reductiveRootDatum I hred hT
  haveI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  haveI : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  -- Helper: given `E` finite commutative `p`-group with `E = E₁ ⊔ ⟨x⟩` where `E₁ ≤ T₁(k)` and
  -- `C_G(E₁)` is connected, produce a maximal torus `I₂` containing `E` (and `C_G(E₁)° ≤ I₂`)!
  have hstep_torus :
      ∀ (E E₁ : Subgroup (WithConv (A →ₐ[k] k))) (x : WithConv (A →ₐ[k] k)),
        Finite E → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → IsPGroup p E →
        E₁ ≤ E → x ∈ E → E = E₁ ⊔ Subgroup.zpowers x →
        (∃ (I₁ : Ideal A) (_ : I₁.IsHopfIdeal k) (_ : IsDomain (A ⧸ I₁)),
          IsMaxTorusIdeal k A I₁ ∧ ∀ e ∈ E₁, KillsIdeal k A I₁ e) →
        (∀ g ∈ Subgroup.centralizer (E₁ : Set (WithConv (A →ₐ[k] k))),
          KillsIdeal k A (centralizerIdentityIdeal k A (E₁ : Set (WithConv (A →ₐ[k] k)))) g) →
        ∃ (I₂ : Ideal A) (_ : I₂.IsHopfIdeal k) (_ : IsDomain (A ⧸ I₂)),
          IsMaxTorusIdeal k A I₂ ∧
          centralizerIdentityIdeal k A (E₁ : Set (WithConv (A →ₐ[k] k))) ≤ I₂ ∧
          ∀ e ∈ E, KillsIdeal k A I₂ e := by
    intro E E₁ x hEfin hEcomm hEp hE₁le hxE hEsup hE₁T hE₁conn
    obtain ⟨I₁, hI₁_hopf, hI₁_dom, hT₁, hE₁I₁⟩ := hE₁T
    let C₁ := centralizerIdentityIdeal k A (E₁ : Set (WithConv (A →ₐ[k] k)))
    haveI : Algebra.FiniteType k (A ⧸ C₁) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k C₁) Ideal.Quotient.mk_surjective
    have hle₁ : C₁ ≤ I₁ := centralizerIdentityIdeal_le_torus I₁ hT₁.isTorus E₁ hE₁I₁
    have hx_cent : x ∈ Subgroup.centralizer (E₁ : Set (WithConv (A →ₐ[k] k))) :=
      Subgroup.mem_centralizer_iff.mpr fun e he => hEcomm e (hE₁le he) x hxE
    have hx_C₁ : KillsIdeal k A C₁ x := hE₁conn x hx_cent
    -- Lift `x` to `x₁ ∈ (Spec (A ⧸ C₁))(k)` and show `IsSemisimplePoint x₁`!
    let x₁ : WithConv ((A ⧸ C₁) →ₐ[k] k) :=
      WithConv.toConv (Ideal.Quotient.liftₐ C₁ x.ofConv fun a ha => hx_C₁ a ha)
    let φ₁ := Bialgebra.Quotient.mkBialgHom (R := k) C₁
    have hpull_x₁ : kPointsPullHom (k := k) φ₁ x₁ = x :=
      WithConv.ofConv_injective (AlgHom.ext fun _ => rfl)
    obtain ⟨r, hr⟩ := hEp ⟨x, hxE⟩
    have hx_pow : x ^ (p ^ r) = 1 := by
      have := congrArg Subtype.val hr; simpa using this
    have hx₁_pow : x₁ ^ (p ^ r) = 1 := kPointsPullHom_mk_injective (k := k) C₁ (by
      rw [map_pow, map_one, hpull_x₁, hx_pow])
    have hx₁_ss : IsSemisimplePoint x₁ :=
      isSemisimplePoint_of_pow_eq_one (by rw [Nat.cast_pow]; exact pow_ne_zero r hpk) hx₁_pow
    -- By `exists_maximalTorus_mem_of_isSemisimple` in `Spec (A ⧸ C₁)`, `x₁` lies in a maximal torus `J₂`!
    obtain ⟨J₂, hJ₂_hopf, hJ₂_dom, hJ₂_tor, hx₁_J₂, hJ₂_max⟩ :=
      exists_maximalTorus_mem_of_isSemisimple x₁ hx₁_ss
    -- `J₁ := I₁.map (mk C₁)` is also a maximal torus of `Spec (A ⧸ C₁)`, hence conjugate to `J₂`!
    let J₁ := Ideal.map (Ideal.Quotient.mk C₁) I₁
    haveI : J₁.IsHopfIdeal k := (map_mk_hopfIdeal_properties (k := k) C₁ I₁ hle₁).1
    haveI : IsDomain ((A ⧸ C₁) ⧸ J₁) :=
      let e := (map_mk_hopfIdeal_properties (k := k) C₁ I₁ hle₁).2.choose
      Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom e.injective
    have hJ₁_max := IsMaxTorusIdeal.map_mk C₁ hT₁ hle₁
    obtain ⟨hH, hhH⟩ := maximalTori_conjugate J₂ hJ₂_tor hJ₂_max J₁ hJ₁_max.isTorus hJ₁_max.forall_eq
    let h := kPointsPullHom (k := k) φ₁ hH
    have hh_C₁ : KillsIdeal k A C₁ h := fun a ha => by
      change hH.ofConv (Ideal.Quotient.mk C₁ a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    have hh_cent : h ∈ Subgroup.centralizer (E₁ : Set (WithConv (A →ₐ[k] k))) :=
      mem_centralizer_of_killsIdeal_centralizerIdentityIdeal hh_C₁
    let I₂ : Ideal A := J₂.comap (Ideal.Quotient.mk C₁)
    haveI : I₂.IsHopfIdeal k := isHopfIdeal_comap_mk (k := k) C₁ J₂
    let eI₂ := quotComapBialgEquiv (k := k) C₁ J₂
    haveI : IsDomain (A ⧸ I₂) :=
      Function.Injective.isDomain eI₂.toAlgEquiv.toRingEquiv.toRingHom eI₂.injective
    -- `I₂ = I₁.comap (conjAlgEquiv h).toRingHom`!
    have hconj_mk : ∀ a : A, Ideal.Quotient.mk C₁ (conjAlgEquiv h a) =
        conjAlgEquiv hH (Ideal.Quotient.mk C₁ a) := fun a => by
      have hnil : IsNilpotent (Ideal.Quotient.mk C₁ (conjAlgEquiv h a) -
          conjAlgEquiv hH (Ideal.Quotient.mk C₁ a)) :=
        isNilpotent_of_forall_algHom_eq_zero (k := k) fun y => by
          rw [map_sub]
          let yH := WithConv.toConv y
          have hL := AlgHom.congr_fun (comp_conjAlgEquiv (kPointsPullHom (k := k) φ₁ yH) h) a
          have hR := AlgHom.congr_fun (comp_conjAlgEquiv yH hH) (Ideal.Quotient.mk C₁ a)
          change (kPointsPullHom (k := k) φ₁ yH).ofConv (conjAlgEquiv h a) = _ at hL
          change yH.ofConv (conjAlgEquiv hH (Ideal.Quotient.mk C₁ a)) = _ at hR
          change (kPointsPullHom (k := k) φ₁ yH).ofConv (conjAlgEquiv h a) -
            yH.ofConv (conjAlgEquiv hH (Ideal.Quotient.mk C₁ a)) = 0
          rw [hL, hR, show h * kPointsPullHom (k := k) φ₁ yH * h⁻¹ =
            kPointsPullHom (k := k) φ₁ (hH * yH * hH⁻¹) by rw [map_mul, map_mul, map_inv]]
          exact sub_self _
      exact sub_eq_zero.mp (IsReduced.eq_zero _ hnil)
    have hI₂_eq : I₂ = Ideal.comap (conjAlgEquiv h).toRingHom I₁ := by
      ext a
      change Ideal.Quotient.mk C₁ a ∈ J₂ ↔ conjAlgEquiv h a ∈ I₁
      rw [← hhH]
      change conjAlgEquiv hH (Ideal.Quotient.mk C₁ a) ∈ J₁ ↔ conjAlgEquiv h a ∈ I₁
      rw [← hconj_mk a]
      constructor
      · intro ha; have h1 : conjAlgEquiv h a ∈ Ideal.comap (Ideal.Quotient.mk C₁) J₁ := ha
        rwa [comap_map_mk_of_le hle₁] at h1
      · exact fun ha => Ideal.mem_map_of_mem _ ha
    -- Hence `I₂` is a maximal torus of `G`!
    have hT₂ : IsMaxTorusIdeal k A I₂ := by
      rw [isMaxTorusIdeal_iff]
      refine ⟨isTorus_of_bialgEquiv eI₂ hJ₂_tor, fun K _ _ hK hKI₂ => ?_⟩
      let K' : Ideal A := Ideal.comap (conjAlgEquiv h⁻¹).toRingHom K
      obtain ⟨hK'_hopf, hK'_dom, _, _, _, hK'_tor_imp⟩ := conj_hopfIdeal_properties h⁻¹ K
      haveI : K'.IsHopfIdeal k := hK'_hopf
      haveI : IsDomain (A ⧸ K') := hK'_dom
      have hK'_tor := hK'_tor_imp hK
      have hK'I₁ : K' ≤ I₁ := fun a ha => by
        have h1 : conjAlgEquiv h (conjAlgEquiv h⁻¹ a) ∈ I₁ := (hI₂_eq ▸ hKI₂) ha
        rwa [← conjAlgEquiv_mul, inv_mul_cancel, conjAlgEquiv_one] at h1
      have hK'eq := hT₁.forall_eq K' hK'_tor hK'I₁
      apply le_antisymm hKI₂
      intro a ha
      have ha1 : conjAlgEquiv h a ∈ I₁ := by rw [hI₂_eq] at ha; exact ha
      have h1 : conjAlgEquiv h a ∈ K' := hK'eq.symm ▸ ha1
      change conjAlgEquiv h⁻¹ (conjAlgEquiv h a) ∈ K at h1
      rwa [← conjAlgEquiv_mul, mul_inv_cancel, conjAlgEquiv_one] at h1
    have hC₁_le_I₂ : C₁ ≤ I₂ := fun a ha => by
      change Ideal.Quotient.mk C₁ a ∈ J₂
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact zero_mem _
    have hx_I₂ : KillsIdeal k A I₂ x := fun a ha => hx₁_J₂ (Ideal.Quotient.mk C₁ a) ha
    have hE₁_I₂ : ∀ e ∈ E₁, KillsIdeal k A I₂ e := by
      intro e he a ha
      rw [hI₂_eq] at ha
      have h1 := AlgHom.congr_fun (comp_conjAlgEquiv e h) a
      change e.ofConv (conjAlgEquiv h a) = (h * e * h⁻¹).ofConv a at h1
      have hhe : h * e * h⁻¹ = e := by
        have hc := Subgroup.mem_centralizer_iff.mp hh_cent e he
        rw [← hc, mul_inv_cancel_right]
      -- Use `conjAlgEquiv h⁻¹`: `a ∈ comap (conj h) I₁` means `conj h a ∈ I₁`, so `e (conj h a) = 0`!
      have h2 := hE₁I₁ e he (conjAlgEquiv h a) ha
      rw [h1, hhe] at h2
      exact h2
    refine ⟨I₂, inferInstance, inferInstance, hT₂, hC₁_le_I₂, fun e he => ?_⟩
    have hsub : E ≤ killSubgroup (k := k) I₂ := by
      rw [hEsup]
      refine sup_le (fun y hy => (mem_killSubgroup_iff I₂ y).mpr (hE₁_I₂ y hy)) ?_
      rw [Subgroup.zpowers_le, mem_killSubgroup_iff]
      exact hx_I₂
    exact (mem_killSubgroup_iff I₂ e).mp (hsub he)
  -- Helper: `(2) → (3) ∧ (4)` by strong induction on `Nat.card E`!
  have h2_to_34 :
      (∀ Ψ : Set (rootSet I hT.isTorus),
        IsClosedSubsystem (reductiveRootDatum I hred hT) Ψ →
        ∀ q : CocharLattice k I ⧸ subsystemCorootSpan (reductiveRootDatum I hred hT) Ψ,
          p • q = 0 → q = 0) →
      ∀ (n : ℕ) (E : Subgroup (WithConv (A →ₐ[k] k))), Finite E → Nat.card E = n →
        (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) → IsPGroup p E →
        (∃ (J : Ideal A) (_ : J.IsHopfIdeal k) (_ : IsDomain (A ⧸ J)),
          IsMaxTorusIdeal k A J ∧ ∀ x ∈ E, KillsIdeal k A J x) ∧
        (∀ g ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k))),
          KillsIdeal k A (centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) g) := by
    intro h2 n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro E hEfin hcard hEcomm hEp
      by_cases hn1 : n ≤ 1
      · have hpos : 0 < n := hcard ▸ Nat.card_pos
        have hn : n = 1 := by omega
        have hEbot : E = ⊥ := by
          obtain ⟨y, hy⟩ := Nat.card_eq_one_iff_exists.mp (hcard.trans hn)
          rw [eq_bot_iff]; intro e he
          have h1 : (⟨e, he⟩ : E) = 1 := (hy ⟨e, he⟩).trans (hy 1).symm
          exact congrArg Subtype.val h1
        refine ⟨⟨I, inferInstance, inferInstance, hT, fun x hx => ?_⟩, fun g _ => ?_⟩
        · rw [hEbot, Subgroup.mem_bot] at hx; subst hx; exact killsIdeal_one I
        · have hC_bot : centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))) = ⊥ := by
            haveI : (⊥ : Ideal A).IsHopfIdeal k :=
              { counit_eq_zero := fun _ ha => by rw [Ideal.mem_bot.mp ha, map_zero]
                map_mkQ_comul_eq_zero := fun _ ha => by rw [Ideal.mem_bot.mp ha, map_zero, map_zero]
                antipode_mem := fun _ ha => by rw [Ideal.mem_bot.mp ha, map_zero]; exact zero_mem _ }
            haveI : (⊥ : Ideal A).IsPrime :=
              ⟨by simp, fun {a b} hab => by
                simpa [Ideal.mem_bot] using mul_eq_zero.mp (Ideal.mem_bot.mp hab)⟩
            rw [eq_bot_iff]
            refine centralizerIdentityIdeal_le (k := k) (A := A) _ ⊥ fun y _ => ?_
            rw [Subgroup.mem_centralizer_iff]; intro x hx
            rw [SetLike.mem_coe, hEbot, Subgroup.mem_bot] at hx; subst hx; simp
          rw [hC_bot]; exact fun a ha => by rw [Ideal.mem_bot.mp ha, map_zero]
      · have hlt1 : 1 < Nat.card E := by omega
        obtain ⟨E₁, x, hE₁lt, hxE, hEsup⟩ := exists_proper_subgroup_sup_zpowers E hlt1
        haveI : Finite E₁ := Finite.of_injective (Subgroup.inclusion hE₁lt.le)
          (Subgroup.inclusion_injective hE₁lt.le)
        have hE₁card_lt : Nat.card E₁ < n := by
          rw [← hcard]
          haveI : Fintype E := Fintype.ofFinite E
          haveI : Fintype E₁ := Fintype.ofFinite E₁
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_not_surjective
            (Subgroup.inclusion hE₁lt.le) (Subgroup.inclusion_injective hE₁lt.le)
            (fun hsurj => hE₁lt.ne (le_antisymm hE₁lt.le fun y hy => by
              obtain ⟨⟨z, hz⟩, hzy⟩ := hsurj ⟨y, hy⟩
              have hzy' : z = y := congrArg Subtype.val hzy
              exact hzy' ▸ hz))
        have hE₁comm : ∀ a ∈ E₁, ∀ b ∈ E₁, a * b = b * a :=
          fun a ha b hb => hEcomm a (hE₁lt.le ha) b (hE₁lt.le hb)
        have hE₁p : IsPGroup p E₁ := fun ⟨y, hy⟩ => by
          obtain ⟨r, hr⟩ := hEp ⟨y, hE₁lt.le hy⟩
          exact ⟨r, Subtype.ext (by simpa using congrArg Subtype.val hr)⟩
        obtain ⟨hE₁T, hE₁conn⟩ := ih (Nat.card E₁) hE₁card_lt E₁ inferInstance rfl hE₁comm hE₁p
        obtain ⟨I₂, hI₂_hopf, hI₂_dom, hT₂, hC₁_le_I₂, hEI₂⟩ :=
          hstep_torus E E₁ x hEfin hEcomm hEp hE₁lt.le hxE hEsup hE₁T hE₁conn
        refine ⟨⟨I₂, hI₂_hopf, hI₂_dom, hT₂, hEI₂⟩, ?_⟩
        -- Prove connectedness of `C_G(E)` using `centralizer_connected_of_no_p_torsion` on `H₁ = C_G(E₁)°`!
        let C₁ := centralizerIdentityIdeal k A (E₁ : Set (WithConv (A →ₐ[k] k)))
        have hE₁k : (Nat.card E₁ : k) ≠ 0 := by
          obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hE₁p
          rw [hr, Nat.cast_pow]; exact pow_ne_zero r hpk
        have hC₁red : IsReductive k ((Spec ↧(A ⧸ C₁)).asOver (Spec ↧k)) :=
          (isReductive_centralizer_identityComponent_of_finite hred E₁ hE₁comm hE₁k).2
        let I₂H := Ideal.map (Ideal.Quotient.mk C₁) I₂
        haveI : IsDomain ((A ⧸ C₁) ⧸ I₂H) :=
          let e := (map_mk_hopfIdeal_properties (k := k) C₁ I₂ hC₁_le_I₂).2.choose
          Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom e.injective
        have hT₂H : IsMaxTorusIdeal k (A ⧸ C₁) I₂H := IsMaxTorusIdeal.map_mk C₁ hT₂ hC₁_le_I₂
        -- `Y(T₂H) ⧸ ℤΦ(H₁, T₂H)^∨` has no `p`-torsion!
        have hno_H₁ : ∀ q : CocharLattice k I₂H ⧸ (reductiveRootDatum I₂H hC₁red hT₂H).corootSpan ℤ,
            p • q = 0 → q = 0 := by
          let eQ := centralizerCorootQuotEquiv I₂ hred hT₂ E₁
            (fun e he => hEI₂ e (hE₁lt.le he)) hE₁k C₁ rfl hC₁_le_I₂ hC₁red hT₂H
          let Ψ : Set (rootSet I₂ hT₂.isTorus) :=
            {α | ∀ e : E₁, charEval I₂ hT₂.isTorus α.1
              ⟨e.1, (mem_killSubgroup_iff I₂ e.1).mpr (hEI₂ e.1 (hE₁lt.le e.2))⟩ = 1}
          have hΨ_closed : IsClosedSubsystem (reductiveRootDatum I₂ hred hT₂) Ψ :=
            { neg_mem := by
                rintro α β hα hneg e
                have h1 : β.1 = -α.1 := hneg
                rw [h1, charEval_neg_left, hα e, inv_one]
              add_mem := by
                rintro α β γ' hα hβ hadd e
                have h1 : γ'.1 = α.1 + β.1 := hadd
                rw [h1, charEval_add_left, hα e, hβ e, mul_one] }
          have hno_I₂ := no_closed_coroot_p_torsion_of_maxTorus I I₂ hred hT hT₂ h2 Ψ hΨ_closed
          intro q hq
          have hq' : p • eQ q = 0 := by rw [← map_nsmul, hq, map_zero]
          exact eQ.injective ((hno_I₂ (eQ q) hq').trans (map_zero eQ).symm)
        -- Lift `x` to `x₁ ∈ H₁(k)` killing `I₂H`!
        let x₁ : WithConv ((A ⧸ C₁) →ₐ[k] k) :=
          WithConv.toConv (Ideal.Quotient.liftₐ C₁ x.ofConv fun a ha => hEI₂ x hxE a (hC₁_le_I₂ ha))
        have hx₁_I₂H : KillsIdeal k (A ⧸ C₁) I₂H x₁ := by
          intro z hz
          refine Submodule.span_induction ?_ (map_zero _)
            (fun _ _ _ _ hu hv => by rw [map_add, hu, hv, add_zero])
            (fun _ _ _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
          rintro _ ⟨a, ha, rfl⟩; exact hEI₂ x hxE a ha
        obtain ⟨r, hr⟩ := hEp ⟨x, hxE⟩
        have hx₁_pow : x₁ ^ (p ^ r) = 1 := kPointsPullHom_mk_injective (k := k) C₁ (by
          rw [map_pow, map_one]
          have hpull : kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) C₁) x₁ = x :=
            WithConv.ofConv_injective (AlgHom.ext fun _ => rfl)
          rw [hpull]
          have := congrArg Subtype.val hr; simpa using this)
        have hH₁_conn := centralizer_connected_of_no_p_torsion I₂H hC₁red hT₂H hp hpk hno_H₁ hx₁_I₂H hx₁_pow
        -- Now take any `g ∈ Subgroup.centralizer E`!
        intro g hg
        have hg_C₁ : KillsIdeal k A C₁ g :=
          hE₁conn g (Subgroup.mem_centralizer_iff.mpr fun e he =>
            Subgroup.mem_centralizer_iff.mp hg e (hE₁lt.le he))
        let g₁ : WithConv ((A ⧸ C₁) →ₐ[k] k) :=
          WithConv.toConv (Ideal.Quotient.liftₐ C₁ g.ofConv fun a ha => hg_C₁ a ha)
        have hg₁_cent : g₁ ∈ Subgroup.centralizer ({x₁} : Set (WithConv ((A ⧸ C₁) →ₐ[k] k))) := by
          rw [Subgroup.mem_centralizer_iff]
          rintro _ rfl
          apply kPointsPullHom_mk_injective (k := k) C₁
          rw [map_mul, map_mul]
          exact Subgroup.mem_centralizer_iff.mp hg x hxE
        have hg₁_C₂ : KillsIdeal k (A ⧸ C₁) (centralizerIdentityIdeal k (A ⧸ C₁) {x₁}) g₁ :=
          hH₁_conn g₁ hg₁_cent
        -- `C₂ := (centralizerIdentityIdeal k (A ⧸ C₁) {x₁}).comap (mk C₁)` contains `centralizerIdentityIdeal k A E`!
        let C₂ : Ideal A := (centralizerIdentityIdeal k (A ⧸ C₁) {x₁}).comap (Ideal.Quotient.mk C₁)
        haveI : C₂.IsHopfIdeal k := isHopfIdeal_comap_mk (k := k) C₁ _
        haveI : C₂.IsPrime := Ideal.comap_isPrime _ _
        have hCE_le_C₂ : centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k))) ≤ C₂ := by
          refine centralizerIdentityIdeal_le (k := k) (A := A) _ C₂ fun y hy => ?_
          have hy_C₁ : KillsIdeal k A C₁ y := fun a ha => hy a (by
            change Ideal.Quotient.mk C₁ a ∈ centralizerIdentityIdeal k (A ⧸ C₁) {x₁}
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact zero_mem _)
          have hy_cent_E₁ : y ∈ Subgroup.centralizer (E₁ : Set (WithConv (A →ₐ[k] k))) :=
            mem_centralizer_of_killsIdeal_centralizerIdentityIdeal hy_C₁
          let y₁ : WithConv ((A ⧸ C₁) →ₐ[k] k) :=
            WithConv.toConv (Ideal.Quotient.liftₐ C₁ y.ofConv fun a ha => hy_C₁ a ha)
          have hy₁_C₂ : KillsIdeal k (A ⧸ C₁) (centralizerIdentityIdeal k (A ⧸ C₁) {x₁}) y₁ := by
            intro z hz; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z; exact hy a hz
          have hy₁_x₁ : x₁ * y₁ = y₁ * x₁ :=
            Subgroup.mem_centralizer_iff.mp (mem_centralizer_of_killsIdeal_centralizerIdentityIdeal hy₁_C₂) x₁ rfl
          have hy_x : x * y = y * x := by
            have := congrArg (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) C₁)) hy₁_x₁
            rw [map_mul, map_mul] at this
            exact this
          have hle_cent : E ≤ Subgroup.centralizer ({y} : Set (WithConv (A →ₐ[k] k))) := by
            rw [hEsup]
            refine sup_le (fun e he => Subgroup.mem_centralizer_iff.mpr fun _ h => by
              rw [Set.mem_singleton_iff.mp h]; exact (Subgroup.mem_centralizer_iff.mp hy_cent_E₁ e he).symm) ?_
            rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
            rintro _ rfl; exact hy_x.symm
          rw [Subgroup.mem_centralizer_iff]
          intro e he
          exact (Subgroup.mem_centralizer_iff.mp (hle_cent he) y rfl).symm
        intro a ha
        exact hg₁_C₂ (Ideal.Quotient.mk C₁ a) (hCE_le_C₂ ha)
  -- Assemble the 4-way `List.TFAE`!
  tfae_have 1 ↔ 2 := by
    change ¬ IsTorsionPrimeRootDatum (reductiveRootDatum I hred hT) p ↔ _
    exact not_isTorsionPrimeRootDatum_iff_no_closed_coroot_p_torsion (reductiveRootDatum I hred hT) hp
  tfae_have 2 → 4 := fun h2 E hEfin hEcomm hEp =>
    (h2_to_34 h2 (Nat.card E) E hEfin rfl hEcomm hEp).2
  tfae_have 4 → 3 := by
    intro h4
    suffices h : ∀ (n : ℕ) (E : Subgroup (WithConv (A →ₐ[k] k))), Finite E → Nat.card E = n →
        (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) → IsPGroup p E →
        ∃ (J : Ideal A) (_ : J.IsHopfIdeal k) (_ : IsDomain (A ⧸ J)),
          IsMaxTorusIdeal k A J ∧ ∀ x ∈ E, KillsIdeal k A J x by
      intro E hEfin hEcomm hEp; exact h (Nat.card E) E hEfin rfl hEcomm hEp
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro E hEfin hcard hEcomm hEp
      by_cases hn1 : n ≤ 1
      · have hpos : 0 < n := hcard ▸ Nat.card_pos
        have hn : n = 1 := by omega
        have hEbot : E = ⊥ := by
          obtain ⟨y, hy⟩ := Nat.card_eq_one_iff_exists.mp (hcard.trans hn)
          rw [eq_bot_iff]; intro e he
          exact congrArg Subtype.val ((hy ⟨e, he⟩).trans (hy 1).symm)
        refine ⟨I, inferInstance, inferInstance, hT, fun x hx => ?_⟩
        rw [hEbot, Subgroup.mem_bot] at hx; subst hx; exact killsIdeal_one I
      · obtain ⟨E₁, x, hE₁lt, hxE, hEsup⟩ := exists_proper_subgroup_sup_zpowers E (by omega)
        haveI : Finite E₁ := Finite.of_injective (Subgroup.inclusion hE₁lt.le)
          (Subgroup.inclusion_injective hE₁lt.le)
        have hE₁card_lt : Nat.card E₁ < n := by
          rw [← hcard]
          haveI : Fintype E := Fintype.ofFinite E
          haveI : Fintype E₁ := Fintype.ofFinite E₁
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_not_surjective
            (Subgroup.inclusion hE₁lt.le) (Subgroup.inclusion_injective hE₁lt.le)
            (fun hsurj => hE₁lt.ne (le_antisymm hE₁lt.le fun y hy => by
              obtain ⟨⟨z, hz⟩, hzy⟩ := hsurj ⟨y, hy⟩
              have hzy' : z = y := congrArg Subtype.val hzy
              exact hzy' ▸ hz))
        have hE₁comm : ∀ a ∈ E₁, ∀ b ∈ E₁, a * b = b * a :=
          fun a ha b hb => hEcomm a (hE₁lt.le ha) b (hE₁lt.le hb)
        have hE₁p : IsPGroup p E₁ := fun ⟨y, hy⟩ => by
          obtain ⟨r, hr⟩ := hEp ⟨y, hE₁lt.le hy⟩
          exact ⟨r, Subtype.ext (by simpa using congrArg Subtype.val hr)⟩
        have hE₁T := ih (Nat.card E₁) hE₁card_lt E₁ inferInstance rfl hE₁comm hE₁p
        have hE₁conn := h4 E₁ inferInstance hE₁comm hE₁p
        obtain ⟨I₂, hI₂_hopf, hI₂_dom, hT₂, _, hEI₂⟩ :=
          hstep_torus E E₁ x hEfin hEcomm hEp hE₁lt.le hxE hEsup hE₁T hE₁conn
        exact ⟨I₂, hI₂_hopf, hI₂_dom, hT₂, hEI₂⟩
  tfae_have 3 → 1 := by
    intro h3 htor
    -- Helper: finite commutative `p`-group generated by a finite commuting set of `p`-elements!
    have hmk_pgroup : ∀ (S : Finset (WithConv (A →ₐ[k] k))),
        (∀ a ∈ S, ∀ b ∈ S, a * b = b * a) →
        (∀ a ∈ S, ∃ r : ℕ, a ^ (p ^ r) = 1) →
        let E := Subgroup.closure (S : Set (WithConv (A →ₐ[k] k)))
        Finite E ∧ (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) ∧ IsPGroup p E := by
      intro S hScomm hSp E
      have hEcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x := by
        intro x hx
        refine Subgroup.closure_induction (p := fun x _ => ∀ y ∈ E, x * y = y * x)
          (fun a ha y hy => Subgroup.closure_induction (p := fun y _ => a * y = y * a)
            (fun b hb => hScomm a ha b hb) (by simp)
            (fun u v _ _ hu hv => by rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc])
            (fun u _ hu => by
              calc a * u⁻¹ = u⁻¹ * (u * a) * u⁻¹ := by group
                _ = u⁻¹ * (a * u) * u⁻¹ := by rw [hu]
                _ = u⁻¹ * a := by group) hy)
          (fun _ _ => by simp)
          (fun u v _ _ hu hv y hy => by rw [mul_assoc, hv y hy, ← mul_assoc, hu y hy, mul_assoc])
          (fun u _ hu y hy => by
            calc u⁻¹ * y = u⁻¹ * (y * u) * u⁻¹ := by group
              _ = u⁻¹ * (u * y) * u⁻¹ := by rw [hu y hy]
              _ = y * u⁻¹ := by group) hx
      choose rexp hrexp using fun a : S => hSp a.1 a.2
      classical
      let R := S.attach.sup rexp
      have hS_pow : ∀ a ∈ S, a ^ (p ^ R) = 1 := by
        intro a ha
        have hle : rexp ⟨a, ha⟩ ≤ R := Finset.le_sup (f := rexp) (Finset.mem_attach S ⟨a, ha⟩)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [hd, pow_add, pow_mul, hrexp ⟨a, ha⟩, one_pow]
      have hE_pow : ∀ x ∈ E, x ^ (p ^ R) = 1 := by
        intro x hx
        refine Subgroup.closure_induction (p := fun x _ => x ^ (p ^ R) = 1)
          (fun a ha => hS_pow a ha) (one_pow _)
          (fun u v hu hv hup hvp => by
            rw [(show Commute u v from hEcomm u hu v hv).mul_pow, hup, hvp, mul_one])
          (fun u _ hup => by rw [inv_pow, hup, inv_one]) hx
      have hEp : IsPGroup p E := fun ⟨x, hx⟩ => ⟨R, Subtype.ext (by simpa using hE_pow x hx)⟩
      -- Finiteness of `E`: surjective map `(S → Fin (p ^ R)) → E`!
      haveI : NeZero (p ^ R) := ⟨(pow_pos hp.pos R).ne'⟩
      letI : CommGroup E :=
        { (inferInstance : Group E) with
          mul_comm := fun x y => Subtype.ext (hEcomm x.1 x.2 y.1 y.2) }
      let f : (S → Fin (p ^ R)) → E := fun e =>
        ∏ a : S, (⟨a.1, Subgroup.subset_closure a.2⟩ : E) ^ (e a).val
      have hf_surj : Function.Surjective f := by
        intro ⟨x, hx⟩
        have hmem : ∀ y ∈ E, ∃ e : S → Fin (p ^ R), (f e).1 = y := by
          intro y hy
          refine Subgroup.closure_induction (p := fun y _ => ∃ e : S → Fin (p ^ R), (f e).1 = y)
            (fun a ha => by
              by_cases hR0 : p ^ R = 1
              · refine ⟨fun _ => ⟨0, pow_pos hp.pos R⟩, ?_⟩
                have ha1 : a = 1 := by have := hS_pow a ha; rwa [hR0, pow_one] at this
                rw [ha1]
                change (∏ b : S, (⟨b.1, Subgroup.subset_closure b.2⟩ : E) ^ 0).1 = 1
                simp
              · have hgt : 1 < p ^ R := by have := pow_pos hp.pos R; omega
                refine ⟨fun b => if b.1 = a then ⟨1, hgt⟩ else ⟨0, pow_pos hp.pos R⟩, ?_⟩
                have hprod : ∏ b : S, (⟨b.1, Subgroup.subset_closure b.2⟩ : E) ^
                    (if b.1 = a then (⟨1, hgt⟩ : Fin (p ^ R)) else ⟨0, pow_pos hp.pos R⟩).val =
                    ⟨a, Subgroup.subset_closure ha⟩ := by
                  rw [Finset.prod_eq_single (⟨a, ha⟩ : S)]
                  · simp
                  · intro b _ hb
                    have hne : b.1 ≠ a := fun h => hb (Subtype.ext h)
                    simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                exact congrArg Subtype.val hprod)
            ⟨fun _ => ⟨0, pow_pos hp.pos R⟩, by
              change (∏ b : S, (⟨b.1, Subgroup.subset_closure b.2⟩ : E) ^ 0).1 = 1; simp⟩
            (by
              rintro u v _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
              refine ⟨fun b => ⟨((e₁ b).val + (e₂ b).val) % (p ^ R), Nat.mod_lt _ (pow_pos hp.pos R)⟩, ?_⟩
              have hprod : f (fun b => ⟨((e₁ b).val + (e₂ b).val) % (p ^ R), Nat.mod_lt _ (pow_pos hp.pos R)⟩) =
                  f e₁ * f e₂ := by
                simp only [f, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun b _ => ?_
                rw [← pow_add]
                have hbpow : (⟨b.1, Subgroup.subset_closure b.2⟩ : E) ^ (p ^ R) = 1 :=
                  Subtype.ext (by simpa using hS_pow b.1 b.2)
                have hdiv := Nat.div_add_mod ((e₁ b).val + (e₂ b).val) (p ^ R)
                conv_rhs => rw [← hdiv, pow_add, pow_mul, hbpow, one_pow, one_mul]
              exact congrArg Subtype.val hprod)
            (by
              rintro u _ ⟨e, rfl⟩
              refine ⟨fun b => ⟨(p ^ R - (e b).val) % (p ^ R), Nat.mod_lt _ (pow_pos hp.pos R)⟩, ?_⟩
              have hprod : f (fun b => ⟨(p ^ R - (e b).val) % (p ^ R), Nat.mod_lt _ (pow_pos hp.pos R)⟩) * f e = 1 := by
                simp only [f, ← Finset.prod_mul_distrib]
                refine Finset.prod_eq_one fun b _ => ?_
                rw [← pow_add]
                have hbpow : (⟨b.1, Subgroup.subset_closure b.2⟩ : E) ^ (p ^ R) = 1 :=
                  Subtype.ext (by simpa using hS_pow b.1 b.2)
                by_cases h0 : (e b).val = 0
                · simp [h0]
                · have hlt : (e b).val < p ^ R := (e b).isLt
                  have hsub : p ^ R - (e b).val < p ^ R := by omega
                  rw [Nat.mod_eq_of_lt hsub, Nat.sub_add_cancel (le_of_lt hlt), hbpow]
              have hinv : f (fun b => ⟨(p ^ R - (e b).val) % (p ^ R), Nat.mod_lt _ (pow_pos hp.pos R)⟩) = (f e)⁻¹ :=
                eq_inv_of_mul_eq_one_left hprod
              exact congrArg Subtype.val hinv) hy
        obtain ⟨e, he⟩ := hmem x hx
        exact ⟨e, Subtype.ext he⟩
      exact ⟨Finite.of_surjective f hf_surj, hEcomm, hEp⟩
    -- Split on the definition of `IsTorsionPrimeGroup` (`IsTorsionPrimeRootDatum`)!
    rcases htor.2 with hsys | hquot
    · -- **Case B**: `p` is a torsion prime of some irreducible component `C₀` of `b`!
      let P := reductiveRootDatum I hred hT
      obtain ⟨_, base, C₀, j, hj⟩ := hsys
      have htor_comp : (compDynkinType base C₀).IsTorsionPrime p :=
        (comp_isTorsionPrime_iff base C₀ hp).mp ⟨j, hj⟩
      obtain ⟨z, _, _, y, hy_not, hpy⟩ :=
        exists_corootSpan_witness_of_comp_torsionPrime base C₀ hp htor_comp
      obtain ⟨ζ, hζ⟩ := exists_primitive_rootOfUnity (k := k) hp.pos hpk
      let s₁ := cocharEvalPoint I hT.isTorus z ζ
      have hs₁_I : KillsIdeal k A I s₁ := cocharEvalPoint_killsIdeal I hT.isTorus z ζ
      have hs₁_pow : s₁ ^ p = 1 :=
        cocharEvalPoint_pow_eq_one_of_pow I hT.isTorus z (by rw [← hζ, pow_orderOf_eq_one])
      let C₁ := centralizerIdentityIdeal k A {s₁}
      let E₁ := Subgroup.zpowers s₁
      have hfo₁ : IsOfFinOrder s₁ := isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, hs₁_pow⟩
      haveI : Finite E₁ := Nat.finite_of_card_ne_zero (by
        rw [Nat.card_zpowers]; exact (orderOf_pos_iff.mpr hfo₁).ne')
      have hE₁k : (Nat.card E₁ : k) ≠ 0 := by
        rw [Nat.card_zpowers]; intro h0; apply hpk
        obtain ⟨t, ht⟩ := orderOf_dvd_of_pow_eq_one hs₁_pow
        rw [ht, Nat.cast_mul, h0, zero_mul]
      have hE₁T : ∀ e ∈ E₁, KillsIdeal k A I e := by
        rintro _ ⟨r, rfl⟩
        exact (mem_killSubgroup_iff I _).mp ((killSubgroup (k := k) I).zpow_mem
          ((mem_killSubgroup_iff I s₁).mpr hs₁_I) r)
      have hC₁_eq : centralizerIdentityIdeal k A (E₁ : Set (WithConv (A →ₐ[k] k))) = C₁ := by
        dsimp only [C₁]
        rw [centralizerIdentityIdeal_eq_closureIdentityIdeal,
          centralizerIdentityIdeal_eq_closureIdentityIdeal, centralizer_zpowers_eq]
      have hle₁ : C₁ ≤ I := hC₁_eq ▸ centralizerIdentityIdeal_le_torus I hT.isTorus E₁ hE₁T
      have hC₁red : IsReductive k ((Spec ↧(A ⧸ C₁)).asOver (Spec ↧k)) :=
        (isReductive_centralizer_of_pow_eq_one hred s₁ hp.pos hpk hs₁_pow).2
      let I₁ := Ideal.map (Ideal.Quotient.mk C₁) I
      haveI : IsDomain ((A ⧸ C₁) ⧸ I₁) :=
        let e := (map_mk_hopfIdeal_properties (k := k) C₁ I hle₁).2.choose
        Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom e.injective
      have hT₁ := IsMaxTorusIdeal.map_mk C₁ hT hle₁
      -- Show `Y(T₁) ⧸ ℤΦ(H₁, T₁)^∨` has `p`-torsion via `centralizerCorootQuotEquiv`!
      have htor_H₁ : ∃ q : CocharLattice k I₁ ⧸ (reductiveRootDatum I₁ hC₁red hT₁).corootSpan ℤ,
          q ≠ 0 ∧ p • q = 0 := by
        let eQ := centralizerCorootQuotEquiv I hred hT E₁ hE₁T hE₁k C₁ hC₁_eq.symm hle₁ hC₁red hT₁
        -- Match `Ψ_E₁` with `{α | (p : ℤ) ∣ P.toLinearMap (P.root α) z}`!
        have hΨ_eq : ({α : rootSet I hT.isTorus |
            ∀ e : E₁, charEval I hT.isTorus α.1
              ⟨e.1, (mem_killSubgroup_iff I e.1).mpr (hE₁T e.1 e.2)⟩ = 1} : Set (rootSet I hT.isTorus)) =
            {α : rootSet I hT.isTorus | (p : ℤ) ∣ P.toLinearMap (P.root α) z} := by
          ext α
          constructor
          · intro hall
            have h1 := hall ⟨s₁, Subgroup.mem_zpowers s₁⟩
            rw [charEval_cocharEvalPoint] at h1
            exact hζ ▸ orderOf_dvd_iff_zpow_eq_one.mpr h1
          · intro hdvd ⟨e, he⟩
            obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp he
            have hpow' : (⟨s₁ ^ r, (mem_killSubgroup_iff I _).mpr (hE₁T _ ⟨r, rfl⟩)⟩ : killSubgroup (k := k) I) =
                (⟨s₁, (mem_killSubgroup_iff I s₁).mpr hs₁_I⟩ : killSubgroup (k := k) I) ^ r := by
              apply Subtype.ext; simp
            rw [hpow']
            change torusPointsEquiv I hT.isTorus (_ ^ r) _ = 1
            rw [map_zpow, MonoidHom.zpow_apply]
            have h1 : charEval I hT.isTorus α.1 ⟨s₁, (mem_killSubgroup_iff I s₁).mpr hs₁_I⟩ = 1 := by
              rw [charEval_cocharEvalPoint, ← orderOf_dvd_iff_zpow_eq_one, hζ]; exact hdvd
            change (charEval I hT.isTorus α.1 ⟨s₁, (mem_killSubgroup_iff I s₁).mpr hs₁_I⟩) ^ r = 1
            rw [h1, one_zpow]
        let q₀ : CocharLattice k I ⧸ subsystemCorootSpan P
            {α : rootSet I hT.isTorus | (p : ℤ) ∣ P.toLinearMap (P.root α) z} :=
          Submodule.Quotient.mk y
        have hq₀_ne : q₀ ≠ 0 := fun h => hy_not ((Submodule.Quotient.mk_eq_zero _).mp h)
        have hq₀_p : p • q₀ = 0 := by
          rw [← natCast_zsmul]; change Submodule.Quotient.mk ((p : ℤ) • y) = 0
          exact (Submodule.Quotient.mk_eq_zero _).mpr hpy
        -- Transport `q₀` across `hΨ_eq` and `eQ.symm`!
        let q₁ : CocharLattice k I ⧸ subsystemCorootSpan P
            {α : rootSet I hT.isTorus | ∀ e : E₁, charEval I hT.isTorus α.1
              ⟨e.1, (mem_killSubgroup_iff I e.1).mpr (hE₁T e.1 e.2)⟩ = 1} :=
          (Submodule.quotEquivOfEq _ _ (by rw [hΨ_eq])).symm q₀
        have hq₁_ne : q₁ ≠ 0 := fun h => hq₀_ne ((Submodule.quotEquivOfEq _ _ (by rw [hΨ_eq])).symm.injective (h.trans (map_zero _).symm))
        have hq₁_p : p • q₁ = 0 := by rw [← map_nsmul, hq₀_p, map_zero]
        exact ⟨eQ.symm q₁,
          fun h => hq₁_ne (eQ.symm.injective (h.trans (map_zero _).symm)),
          by rw [← map_nsmul, hq₁_p, map_zero]⟩
      -- Apply Case A inside `H₁ = Spec (A ⧸ C₁)`!
      obtain ⟨s₂H, gH, b, hs₂H_I₁, hs₂gH, hs₂H_pow, hgH_pow, hgH_not⟩ :=
        exists_noncentral_p_pair_of_corootQuot_p_torsion I₁ hC₁red hT₁ hp hpk htor_H₁
      let φ₁ := Bialgebra.Quotient.mkBialgHom (R := k) C₁
      let s₂ := kPointsPullHom (k := k) φ₁ s₂H
      let g := kPointsPullHom (k := k) φ₁ gH
      have hs₂_C₁ : KillsIdeal k A C₁ s₂ := fun a ha => by
        change s₂H.ofConv (Ideal.Quotient.mk C₁ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
      have hg_C₁ : KillsIdeal k A C₁ g := fun a ha => by
        change gH.ofConv (Ideal.Quotient.mk C₁ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
      have hs₁s₂ : s₁ * s₂ = s₂ * s₁ :=
        Subgroup.mem_centralizer_iff.mp (mem_centralizer_of_killsIdeal_centralizerIdentityIdeal hs₂_C₁) s₁ rfl
      have hs₁g : s₁ * g = g * s₁ :=
        Subgroup.mem_centralizer_iff.mp (mem_centralizer_of_killsIdeal_centralizerIdentityIdeal hg_C₁) s₁ rfl
      have hs₂g : s₂ * g = g * s₂ := by rw [← map_mul, ← map_mul, hs₂gH]
      have hs₂_pow : s₂ ^ p = 1 := by rw [← map_pow, hs₂H_pow, map_one]
      have hg_pow : g ^ (p ^ b) = 1 := by rw [← map_pow, hgH_pow, map_one]
      classical
      let S : Finset (WithConv (A →ₐ[k] k)) := {s₁, s₂, g}
      obtain ⟨hEfin, hEcomm, hEp⟩ := hmk_pgroup S
        (by
          intro a ha b' hb'
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb'
          rcases ha with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
          · rfl
          · exact hs₁s₂
          · exact hs₁g
          · exact hs₁s₂.symm
          · rfl
          · exact hs₂g
          · exact hs₁g.symm
          · exact hs₂g.symm
          · rfl)
        (by
          intro a ha
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact ⟨1, by rwa [pow_one]⟩
          · exact ⟨1, by rwa [pow_one]⟩
          · exact ⟨b, hg_pow⟩)
      -- By `(3)`, `E = ⟨s₁, s₂, g⟩` lies in a maximal torus `J` of `G`!
      obtain ⟨J, hJ_hopf, hJ_dom, hTJ, hEJ⟩ :=
        h3 (Subgroup.closure (S : Set (WithConv (A →ₐ[k] k)))) hEfin hEcomm hEp
      have hs₁_J : KillsIdeal k A J s₁ := hEJ s₁ (Subgroup.subset_closure (by simp [S]))
      have hs₂_J : KillsIdeal k A J s₂ := hEJ s₂ (Subgroup.subset_closure (by simp [S]))
      have hg_J : KillsIdeal k A J g := hEJ g (Subgroup.subset_closure (by simp [S]))
      haveI : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp inferInstance
      have hC₁_le_J : C₁ ≤ J := centralizerIdentityIdeal_le (k := k) (A := A) _ J fun t ht =>
        Subgroup.mem_centralizer_iff.mpr fun _ h => by
          rw [Set.mem_singleton_iff.mp h]; exact killSubgroup_comm_of_isTorus J hTJ.isTorus hs₁_J ht
      let J_H := Ideal.map (Ideal.Quotient.mk C₁) J
      haveI : J_H.IsHopfIdeal k := (map_mk_hopfIdeal_properties (k := k) C₁ J hC₁_le_J).1
      haveI : IsDomain ((A ⧸ C₁) ⧸ J_H) :=
        let e := (map_mk_hopfIdeal_properties (k := k) C₁ J hC₁_le_J).2.choose
        Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom e.injective
      haveI : J_H.IsPrime := (Ideal.Quotient.isDomain_iff_prime J_H).mp inferInstance
      have hJH_tor := (IsMaxTorusIdeal.map_mk C₁ hTJ hC₁_le_J).isTorus
      have hs₂H_JH : KillsIdeal k (A ⧸ C₁) J_H s₂H := by
        intro z hz
        refine Submodule.span_induction ?_ (map_zero _)
          (fun _ _ _ _ hu hv => by rw [map_add, hu, hv, add_zero])
          (fun _ _ _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
        rintro _ ⟨a, ha, rfl⟩; exact hs₂_J a ha
      have hgH_JH : KillsIdeal k (A ⧸ C₁) J_H gH := by
        intro z hz
        refine Submodule.span_induction ?_ (map_zero _)
          (fun _ _ _ _ hu hv => by rw [map_add, hu, hv, add_zero])
          (fun _ _ _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) hz
        rintro _ ⟨a, ha, rfl⟩; exact hg_J a ha
      have hC₂_le_JH : centralizerIdentityIdeal k (A ⧸ C₁) {s₂H} ≤ J_H :=
        centralizerIdentityIdeal_le (k := k) (A := A ⧸ C₁) _ J_H fun t ht =>
          Subgroup.mem_centralizer_iff.mpr fun _ h => by
            rw [Set.mem_singleton_iff.mp h]; exact killSubgroup_comm_of_isTorus J_H hJH_tor hs₂H_JH ht
      exact hgH_not fun z hz => hgH_JH z (hC₂_le_JH hz)
    · -- **Case A**: `Y(T) ⧸ ℤΦ^∨` directly has `p`-torsion!
      obtain ⟨s, g, b, _, hsg, hs_pow, hg_pow, hg_not⟩ :=
        exists_noncentral_p_pair_of_corootQuot_p_torsion I hred hT hp hpk hquot
      classical
      let S : Finset (WithConv (A →ₐ[k] k)) := {s, g}
      obtain ⟨hEfin, hEcomm, hEp⟩ := hmk_pgroup S
        (by
          intro a ha b' hb'
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb'
          rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
          · rfl
          · exact hsg
          · exact hsg.symm
          · rfl)
        (by
          intro a ha
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact ⟨1, by rwa [pow_one]⟩
          · exact ⟨b, hg_pow⟩)
      obtain ⟨J, hJ_hopf, hJ_dom, hTJ, hEJ⟩ :=
        h3 (Subgroup.closure (S : Set (WithConv (A →ₐ[k] k)))) hEfin hEcomm hEp
      have hs_J : KillsIdeal k A J s := hEJ s (Subgroup.subset_closure (by simp [S]))
      have hg_J : KillsIdeal k A J g := hEJ g (Subgroup.subset_closure (by simp [S]))
      haveI : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp inferInstance
      have hC_le_J : centralizerIdentityIdeal k A {s} ≤ J :=
        centralizerIdentityIdeal_le (k := k) (A := A) _ J fun t ht =>
          Subgroup.mem_centralizer_iff.mpr fun _ h => by
            rw [Set.mem_singleton_iff.mp h]; exact killSubgroup_comm_of_isTorus J hTJ.isTorus hs_J ht
      exact hg_not fun a ha => hg_J a (hC_le_J ha)
  tfae_finish

/-- If `p` is NOT a torsion prime of `(G, T)` (`(p : k) ≠ 0`), then every finite commutative
`p`-subgroup `E ≤ G(k)` is contained in a maximal torus of `G`. -/
theorem finiteAbelianPSubgroup_contained_in_maxTorus_of_not_isTorsionPrime
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    {p : ℕ} (hp : p.Prime) (hpk : (p : k) ≠ 0)
    (hnot : ¬ IsTorsionPrimeGroup I hred hT p)
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hEp : IsPGroup p E) :
    ∃ (J : Ideal A) (_ : J.IsHopfIdeal k) (_ : IsDomain (A ⧸ J)),
      IsMaxTorusIdeal k A J ∧ ∀ x ∈ E, KillsIdeal k A J x := by
  have hiff : ¬ IsTorsionPrimeGroup I hred hT p ↔
      ∀ (E : Subgroup (WithConv (A →ₐ[k] k))), Finite E →
        (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) → IsPGroup p E →
        ∃ (J : Ideal A) (_ : J.IsHopfIdeal k) (_ : IsDomain (A ⧸ J)),
          IsMaxTorusIdeal k A J ∧ ∀ x ∈ E, KillsIdeal k A J x :=
    (steinberg_torsion_primes_tfae I hred hT hp hpk).out 1 3
  exact hiff.mp hnot E inferInstance hcomm hEp

/-- If `p` is NOT a torsion prime of `(G, T)` (`(p : k) ≠ 0`), then every finite commutative
`p`-subgroup `E ≤ G(k)` has connected centralizer `C_G(E)(k) = C_G(E)°(k)`. -/
theorem finiteAbelianPSubgroup_connected_centralizer_of_not_isTorsionPrime
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    {p : ℕ} (hp : p.Prime) (hpk : (p : k) ≠ 0)
    (hnot : ¬ IsTorsionPrimeGroup I hred hT p)
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hEp : IsPGroup p E) :
    ∀ g ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k))),
      KillsIdeal k A (centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) g := by
  have hiff : ¬ IsTorsionPrimeGroup I hred hT p ↔
      ∀ (E : Subgroup (WithConv (A →ₐ[k] k))), Finite E →
        (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) → IsPGroup p E →
        ∀ g ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k))),
          KillsIdeal k A (centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) g :=
    (steinberg_torsion_primes_tfae I hred hT hp hpk).out 1 4
  exact hiff.mp hnot E inferInstance hcomm hEp

/-- Conversely, if `p` IS a torsion prime of `(G, T)` (`(p : k) ≠ 0`), then there exists a finite
commutative `p`-subgroup `E ≤ G(k)` not contained in any maximal torus of `G`. -/
theorem exists_finiteAbelianPSubgroup_not_in_maxTorus_of_isTorsionPrime
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    {p : ℕ} (hp : p.Prime) (hpk : (p : k) ≠ 0)
    (htor : IsTorsionPrimeGroup I hred hT p) :
    ∃ (E : Subgroup (WithConv (A →ₐ[k] k))),
      Finite E ∧ (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) ∧ IsPGroup p E ∧
      ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        IsMaxTorusIdeal k A J → ¬ ∀ x ∈ E, KillsIdeal k A J x := by
  by_contra hall
  push Not at hall
  have hiff : (∀ (E : Subgroup (WithConv (A →ₐ[k] k))), Finite E →
      (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) → IsPGroup p E →
      ∃ (J : Ideal A) (_ : J.IsHopfIdeal k) (_ : IsDomain (A ⧸ J)),
        IsMaxTorusIdeal k A J ∧ ∀ x ∈ E, KillsIdeal k A J x) ↔
      ¬ IsTorsionPrimeGroup I hred hT p :=
    (steinberg_torsion_primes_tfae I hred hT hp hpk).out 3 1
  exact hiff.mp (fun E hfin hcomm hEp => by
    obtain ⟨J, h1, h2, h3, h4⟩ := hall E hfin hcomm hEp
    exact ⟨J, h1, h2, h3, h4⟩) htor

/-- If `p` is very good for `(G, T)` (`(p : k) ≠ 0`), then every finite commutative `p`-subgroup
of `G(k)` is contained in a maximal torus of `G`. -/
theorem finiteAbelianPSubgroup_contained_in_maxTorus_of_isVeryGood
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    {p : ℕ} (hp : p.Prime) (hpk : (p : k) ≠ 0)
    (hvg : IsVeryGoodCharGroup I hred hT p)
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hEp : IsPGroup p E) :
    ∃ (J : Ideal A) (_ : J.IsHopfIdeal k) (_ : IsDomain (A ⧸ J)),
      IsMaxTorusIdeal k A J ∧ ∀ x ∈ E, KillsIdeal k A J x := by
  haveI : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  haveI : (reductiveRootDatum I hred hT).IsReduced := isReduced_reductiveRootDatum I hred hT
  haveI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  have hnot : ¬ IsTorsionPrimeGroup I hred hT p :=
    not_isTorsionPrimeRootDatum_of_isVeryGood hp hvg
  exact finiteAbelianPSubgroup_contained_in_maxTorus_of_not_isTorsionPrime I hred hT hp hpk hnot E hcomm hEp

/-- If `p` is very good for `(G, T)` (`(p : k) ≠ 0`), then every finite commutative `p`-subgroup
of `G(k)` has connected centralizer `C_G(E)(k) = C_G(E)°(k)`. -/
theorem finiteAbelianPSubgroup_connected_centralizer_of_isVeryGood
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
    {p : ℕ} (hp : p.Prime) (hpk : (p : k) ≠ 0)
    (hvg : IsVeryGoodCharGroup I hred hT p)
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hEp : IsPGroup p E) :
    ∀ g ∈ Subgroup.centralizer (E : Set (WithConv (A →ₐ[k] k))),
      KillsIdeal k A (centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) g := by
  haveI : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  haveI : (reductiveRootDatum I hred hT).IsReduced := isReduced_reductiveRootDatum I hred hT
  haveI : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  have hnot : ¬ IsTorsionPrimeGroup I hred hT p :=
    not_isTorsionPrimeRootDatum_of_isVeryGood hp hvg
  exact finiteAbelianPSubgroup_connected_centralizer_of_not_isTorsionPrime I hred hT hp hpk hnot E hcomm hEp

end SteinbergTheorem

end GroupScheme
end AlgebraicGeometry

