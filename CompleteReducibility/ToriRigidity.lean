import CompleteReducibility.JordanKolchin
import CompleteReducibility.MaximalTorus
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Diagonalisable Groups, Tori, Commutative Decomposition, Centralizers, and Rigidity of Tori

This file establishes the structure theory of diagonalisable group schemes, split tori and tori
over algebraically closed fields, smooth commutative algebraic groups, scheme-theoretic
centralizers/normalizers/centers, and the rigidity theorem for tori:

1. **Dedekind linear independence & subgroups of diagonalisable groups**:
   * `linearIndependent_groupLike`: group-like elements of any Hopf algebra over a field are
     linearly independent.
   * `diagHopf_quot_bialgEquiv`: every Hopf ideal `I` of `k[M]` gives a bialgebra isomorphism
     `k[M] / I ≃ₐc[k] k[M / N_I]` where `N_I = {m ∈ M | e_m - 1 ∈ I}`.
   * `isTorsionFree_of_isDomain_diagHopf`: if `k[Q]` is an integral domain, `Q` is `ℤ`-torsion-free.
   * `isSplitTorus_of_hopfIdeal_diagHopf`: every connected reduced (`IsDomain`) closed
     subgroup scheme of `D_k(M)` (for finitely generated `M`) is a split torus.

2. **Tori vs. split tori over algebraically closed fields & characterization of tori**:
   * `diagHopfBaseChangeIso`: `S ⊗[R] R[M] ≅ S[M]` as Hopf algebras over `S`.
   * `isTorus_iff_isSplitTorus_of_isAlgClosed`: over `k = k̄`, `IsTorus k G ↔ IsSplitTorus k G`
     (and `T.IsMaximalTorus k ↔ T.IsMaximalSplitTorus k`).
   * `exists_diagHopf_bialgEquiv_of_comm_semisimple` and `isSplitTorus_of_comm_connected_semisimple`: a smooth
     (connected) commutative group scheme over `k = k̄` whose `k`-points are all semisimple is
     diagonalisable (a split torus).

3. **Jordan decomposition of smooth commutative algebraic groups**:
   * `jordan_mul_of_commute` and `jordan_inv`: functoriality of multiplicative Jordan–Chevalley
     for commuting elements and inverses.
   * `exists_simultaneous_block_jordan_basis`: simultaneous diagonalization of a commuting family
     of semisimple automorphisms and upper-unitriangularization of a commuting unipotent submonoid.
   * `comm_semisimple_unipotent_decomp`: for a smooth commutative affine group scheme `C = Spec A`
     over `k = k̄`, the semisimple and unipotent projections `π_s, π_u : A →ₐc[k] A` are regular
     Hopf algebra endomorphisms inducing `C ≅ C_s × C_u` with `C_s` diagonalisable (a split torus
     when `C` is connected) and `C_u` unipotent.

4. **Scheme-theoretic centralizers, normalizers, and centers**:
   * `conjCoact`, `invConjCoact`: conjugation coactions `A →ₐ[R] A ⊗[R] A`.
   * `centralizerIdeal`, `centralizerScheme` (`C_G(H)`), `centerIdeal`, `centerScheme` (`Z(G)`),
     `normalizerIdeal`, `normalizerScheme` (`N_G(H)`), `centralizerSetIdeal`, `centralizerSetScheme`
     (`C_G(S)`), all proved to be Hopf ideals via `isHopfIdeal_of_forall_subgroup` with their exact
     functor-of-points universal properties.

5. **Rigidity of tori and finiteness of the Weyl group**:
   * `rigidity_of_diagonalizable`: for any diagonalisable closed subgroup `D ≃ D_k(M)` of `Spec A`,
     any connected reduced (`IsDomain`) Hopf quotient of `N_G(D)` lies in `C_G(D)` scheme-theoretically.
   * `identityComponent_normalizer_le_centralizer`: `N_G(D)° ≤ C_G(D)` scheme-theoretically.
   * `finite_normalizer_quot_centralizer`: `N_G(D)(k) / C_G(D)(k)` is finite (in particular the
     Weyl group `N_G(T)(k) / C_G(T)(k)` of any torus `T` is finite).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### 1. Dedekind Linear Independence and Closed Subgroups of `DiagScheme k M` -/

section DedekindAndDiagSubgroups

variable {k : Type u} [Field k]

/-- Helper: every nonzero vector in a vector space over a field admits a linear functional not
vanishing on it. -/
private lemma exists_linearMap_ne_zero {V : Type*} [AddCommGroup V] [Module k V]
    {v : V} (hv : v ≠ 0) : ∃ φ : V →ₗ[k] k, φ v ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  have hne : b.repr v ≠ 0 := fun h => hv (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext hall)
  exact ⟨b.coord i, hi⟩

/-- Helper: evaluating a finite sum of `Finsupp`s at a point equals the sum of evaluations. -/
private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, ih, Finset.sum_insert hi]

/-- **Dedekind's Lemma for Hopf algebras**: group-like elements of any Hopf algebra `A` over a
field `k` are `k`-linearly independent. -/
theorem linearIndependent_groupLike (A : Type*) [CommRing A] [HopfAlgebra k A] :
    LinearIndependent k (fun g : GroupLike k A => (g : A)) := by
  classical
  rw [linearIndependent_iff']
  suffices h : ∀ (n : ℕ) (s : Finset (GroupLike k A)), s.card = n →
      ∀ (c : GroupLike k A → k), (∑ g ∈ s, c g • (g : A)) = 0 → ∀ g ∈ s, c g = 0 by
    intro s c hsum g hg
    exact h s.card s rfl c hsum g hg
  intro n
  induction n with
  | zero =>
    intro s hs _ _ g hg
    exact absurd (Finset.card_eq_zero.mp hs ▸ hg) (Finset.notMem_empty g)
  | succ n ih =>
    intro s hs c hsum
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨g₀, hg₀⟩ := hne
    let t := s.erase g₀
    have ht_card : t.card = n := by
      dsimp only [t]
      rw [Finset.card_erase_of_mem hg₀, hs]
      omega
    -- Apply `Δ - (· ⊗ₜ g₀)` to `∑ g ∈ s, c g • g = 0`: the `g₀` term cancels!
    have hΔ : (∑ g ∈ s, c g • ((g : A) ⊗ₜ[k] (g : A))) = 0 := by
      have h1 := congrArg (Coalgebra.comul (R := k) (A := A)) hsum
      rw [map_sum, map_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_smul, g.isGroupLikeElem_val.comul_eq_tmul_self]
    have hR : (∑ g ∈ s, c g • ((g : A) ⊗ₜ[k] (g₀ : A))) = 0 := by
      have h1 := congrArg (fun a : A => a ⊗ₜ[k] (g₀ : A)) hsum
      rw [TensorProduct.zero_tmul, TensorProduct.sum_tmul] at h1
      simpa only [TensorProduct.smul_tmul'] using h1
    have hdiff : (∑ g ∈ t, c g • ((g : A) ⊗ₜ[k] ((g : A) - (g₀ : A)))) = 0 := by
      have hsub : (∑ g ∈ s, c g • ((g : A) ⊗ₜ[k] ((g : A) - (g₀ : A)))) = 0 := by
        calc (∑ g ∈ s, c g • ((g : A) ⊗ₜ[k] ((g : A) - (g₀ : A))))
            = (∑ g ∈ s, c g • ((g : A) ⊗ₜ[k] (g : A))) -
                (∑ g ∈ s, c g • ((g : A) ⊗ₜ[k] (g₀ : A))) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [TensorProduct.tmul_sub, smul_sub]
          _ = 0 := by rw [hΔ, hR, sub_self]
      rw [← Finset.add_sum_erase s _ hg₀, sub_self, TensorProduct.tmul_zero, smul_zero,
        zero_add] at hsub
      exact hsub
    -- For every functional `φ : A →ₗ[k] k`, applying `id ⊗ φ` kills the sum over `t`!
    have hct : ∀ g ∈ t, c g = 0 := by
      intro g hg
      have hne_g : (g : A) - (g₀ : A) ≠ 0 := by
        intro h0
        have hval : (g : A) = (g₀ : A) := sub_eq_zero.mp h0
        have heq : g = g₀ := by ext : 1; exact hval
        exact (Finset.mem_erase.mp hg).1 heq
      obtain ⟨φ, hφ⟩ := exists_linearMap_ne_zero (k := k) hne_g
      let ev : A ⊗[k] A →ₗ[k] A := (TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A
      have hev := congrArg ev hdiff
      rw [map_sum, map_zero] at hev
      have hev' : (∑ x ∈ t, (c x * φ ((x : A) - (g₀ : A))) • (x : A)) = 0 := by
        simpa only [ev, LinearMap.comp_apply, map_smul, LinearMap.lTensor_tmul,
          LinearEquiv.coe_coe, TensorProduct.rid_tmul, smul_smul] using hev
      have hprod0 := ih t ht_card (fun x => c x * φ ((x : A) - (g₀ : A))) hev' g hg
      exact (mul_eq_zero.mp hprod0).resolve_right hφ
    -- Now `c g₀ • g₀ = 0`, and `counit g₀ = 1 ≠ 0`, so `c g₀ = 0`!
    have hcg₀ : c g₀ = 0 := by
      rw [← Finset.add_sum_erase s _ hg₀] at hsum
      have hrest : (∑ g ∈ t, c g • (g : A)) = 0 :=
        Finset.sum_eq_zero fun g hg => by rw [hct g hg, zero_smul]
      rw [hrest, add_zero] at hsum
      have hc0 := congrArg (Coalgebra.counit (R := k) (A := A)) hsum
      rw [map_smul, g₀.isGroupLikeElem_val.counit_eq_one, map_zero, smul_eq_mul, mul_one] at hc0
      exact hc0
    intro g hg
    by_cases hgg : g = g₀
    · exact hgg ▸ hcg₀
    · exact hct g (Finset.mem_erase.mpr ⟨hgg, hg⟩)

/-- Helper: every `AddMonoidHom` `f : M →+ Q` induces a bialgebra homomorphism
`DiagHopf R M →ₐc[R] DiagHopf R Q`. -/
noncomputable def diagMapBialgHom (R : Type u) [CommRing R] {M Q : Type u}
    [AddCommGroup M] [AddCommGroup Q] (f : M →+ Q) :
    DiagHopf R M →ₐc[R] DiagHopf R Q :=
  let φ : DiagHopf R M →ₐ[R] DiagHopf R Q :=
    AddMonoidAlgebra.lift R (DiagHopf R Q) M
      { toFun := fun m => AddMonoidAlgebra.single (f (Multiplicative.toAdd m)) (1 : R)
        map_one' := by
          change AddMonoidAlgebra.single (f 0) (1 : R) = 1
          rw [map_zero, AddMonoidAlgebra.one_def]
        map_mul' := fun a b => by
          change AddMonoidAlgebra.single (f (Multiplicative.toAdd a + Multiplicative.toAdd b)) (1 : R) =
            AddMonoidAlgebra.single (f (Multiplicative.toAdd a)) (1 : R) *
              AddMonoidAlgebra.single (f (Multiplicative.toAdd b)) (1 : R)
          rw [map_add, AddMonoidAlgebra.single_mul_single, one_mul] }
  have hφ_single : ∀ (m : M) (r : R), φ (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single (f m) r := fun m r => by
    dsimp [φ]
    rw [AddMonoidAlgebra.lift_single]
    change r • AddMonoidAlgebra.single (f m) (1 : R) = _
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  { __ := φ
    map_smul' := fun r x => map_smul φ r x
    counit_comp := by
      apply LinearMap.ext; intro x
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        change Coalgebra.counit (R := R) (φ (a + b)) = Coalgebra.counit (R := R) (a + b)
        rw [map_add, map_add, map_add]
        exact congrArg₂ (· + ·) ha hb
      | single m r =>
        change Coalgebra.counit (R := R) (φ (AddMonoidAlgebra.single m r)) =
          Coalgebra.counit (R := R) (AddMonoidAlgebra.single m r)
        rw [hφ_single]; simp
    map_comp_comul := by
      apply LinearMap.ext; intro x
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        change (TensorProduct.map φ.toLinearMap φ.toLinearMap) (Coalgebra.comul (R := R) (a + b)) =
          Coalgebra.comul (R := R) (φ (a + b))
        rw [map_add, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) ha hb
      | single m r =>
        change (TensorProduct.map φ.toLinearMap φ.toLinearMap)
            (Coalgebra.comul (R := R) (AddMonoidAlgebra.single m r)) =
          Coalgebra.comul (R := R) (φ (AddMonoidAlgebra.single m r))
        rw [AddMonoidAlgebra.comul_single, hφ_single, AddMonoidAlgebra.comul_single]
        change (φ (AddMonoidAlgebra.single m (1 : R))) ⊗ₜ[R] (φ (AddMonoidAlgebra.single m r)) =
          AddMonoidAlgebra.single (f m) (1 : R) ⊗ₜ[R] AddMonoidAlgebra.single (f m) r
        rw [hφ_single, hφ_single] }

@[simp]
lemma diagMapBialgHom_single (R : Type u) [CommRing R] {M Q : Type u}
    [AddCommGroup M] [AddCommGroup Q] (f : M →+ Q) (m : M) (r : R) :
    diagMapBialgHom R f (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single (f m) r := by
  change (AddMonoidAlgebra.lift R (DiagHopf R Q) M _) (AddMonoidAlgebra.single m r) = _
  rw [AddMonoidAlgebra.lift_single]
  change r • AddMonoidAlgebra.single (f m) (1 : R) = _
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- An `AddEquiv` `e : M ≃+ Q` induces a bialgebra equivalence `DiagHopf R M ≃ₐc[R] DiagHopf R Q`. -/
noncomputable def diagEquivBialgEquiv (R : Type u) [CommRing R] {M Q : Type u}
    [AddCommGroup M] [AddCommGroup Q] (e : M ≃+ Q) :
    DiagHopf R M ≃ₐc[R] DiagHopf R Q :=
  BialgEquiv.ofAlgEquiv
    (AlgEquiv.ofAlgHom (diagMapBialgHom R e.toAddMonoidHom).toAlgHom
      (diagMapBialgHom R e.symm.toAddMonoidHom).toAlgHom
      (by
        apply AddMonoidAlgebra.algHom_ext'
        · apply MonoidHom.ext; intro q
          change diagMapBialgHom R e.toAddMonoidHom
            (diagMapBialgHom R e.symm.toAddMonoidHom (AddMonoidAlgebra.single (Multiplicative.toAdd q) (1 : R))) = _
          rw [diagMapBialgHom_single, diagMapBialgHom_single]
          change AddMonoidAlgebra.single (e (e.symm (Multiplicative.toAdd q))) (1 : R) = _
          rw [e.apply_symm_apply]; rfl
        · apply AlgHom.ext; intro r; simp)
      (by
        apply AddMonoidAlgebra.algHom_ext'
        · apply MonoidHom.ext; intro m
          change diagMapBialgHom R e.symm.toAddMonoidHom
            (diagMapBialgHom R e.toAddMonoidHom (AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : R))) = _
          rw [diagMapBialgHom_single, diagMapBialgHom_single]
          change AddMonoidAlgebra.single (e.symm (e (Multiplicative.toAdd m))) (1 : R) = _
          rw [e.symm_apply_apply]; rfl
        · apply AlgHom.ext; intro r; simp))
    (by
      apply AlgHom.ext; intro x
      exact LinearMap.congr_fun (diagMapBialgHom R e.toAddMonoidHom).counit_comp x)
    (by
      apply AlgHom.ext; intro x
      exact LinearMap.congr_fun (diagMapBialgHom R e.toAddMonoidHom).map_comp_comul x)

/-- The character kernel `N_I = {m ∈ M | e_m - 1 ∈ I}` of a Hopf ideal `I` of `DiagHopf k M`. -/
def diagIdealSubgroup {M : Type u} [AddCommGroup M] (I : Ideal (DiagHopf k M)) :
    AddSubgroup M where
  carrier := {m : M | AddMonoidAlgebra.single m (1 : k) - 1 ∈ I}
  zero_mem' := by
    change AddMonoidAlgebra.single (0 : M) (1 : k) - 1 ∈ I
    rw [← AddMonoidAlgebra.one_def, sub_self]
    exact I.zero_mem
  add_mem' {m₁ m₂} h₁ h₂ := by
    change AddMonoidAlgebra.single (m₁ + m₂) (1 : k) - 1 ∈ I
    have heq : AddMonoidAlgebra.single (m₁ + m₂) (1 : k) - 1 =
        AddMonoidAlgebra.single m₁ (1 : k) * (AddMonoidAlgebra.single m₂ (1 : k) - 1) +
        (AddMonoidAlgebra.single m₁ (1 : k) - 1) := by
      rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, one_mul]
      abel
    rw [heq]
    exact I.add_mem (I.mul_mem_left _ h₂) h₁
  neg_mem' {m} hm := by
    change AddMonoidAlgebra.single (-m) (1 : k) - 1 ∈ I
    have heq : AddMonoidAlgebra.single (-m) (1 : k) - 1 =
        -(AddMonoidAlgebra.single (-m) (1 : k) * (AddMonoidAlgebra.single m (1 : k) - 1)) := by
      rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
        ← AddMonoidAlgebra.one_def]
      abel
    rw [heq]
    exact I.neg_mem (I.mul_mem_left _ hm)

/-- **Classification of closed subgroup schemes of `D_k(M)`**: for any Hopf ideal `I` of
`DiagHopf k M` over a field `k`, `DiagHopf k M ⧸ I` is canonically isomorphic as a `k`-bialgebra
to `DiagHopf k (M ⧸ diagIdealSubgroup I)`. -/
noncomputable def diagHopf_quot_bialgEquiv {M : Type u} [AddCommGroup M]
    (I : Ideal (DiagHopf k M)) [I.IsHopfIdeal k] :
    (DiagHopf k M ⧸ I) ≃ₐc[k] DiagHopf k (M ⧸ diagIdealSubgroup (k := k) I) := by
  let N := diagIdealSubgroup (k := k) I
  let qHom : M →+ M ⧸ N := QuotientAddGroup.mk' N
  let proj : DiagHopf k M →ₐc[k] DiagHopf k (M ⧸ N) := diagMapBialgHom k qHom
  -- Define the inverse map `ψ : DiagHopf k (M ⧸ N) →ₐ[k] DiagHopf k M ⧸ I` directly via `QuotientAddGroup.lift`!
  let toGL_add : M →+ Additive (Units (DiagHopf k M ⧸ I)) :=
    { toFun := fun m => Additive.ofMul
        { val := Ideal.Quotient.mk I (AddMonoidAlgebra.single m (1 : k))
          inv := Ideal.Quotient.mk I (AddMonoidAlgebra.single (-m) (1 : k))
          val_inv := by
            rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
              ← AddMonoidAlgebra.one_def, map_one]
          inv_val := by
            rw [← map_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
              ← AddMonoidAlgebra.one_def, map_one] }
      map_zero' := by
        apply Additive.toMul.injective; ext : 1
        change Ideal.Quotient.mk I (AddMonoidAlgebra.single (0 : M) (1 : k)) = 1
        rw [← AddMonoidAlgebra.one_def, map_one]
      map_add' := fun m₁ m₂ => by
        apply Additive.toMul.injective; ext : 1
        change Ideal.Quotient.mk I (AddMonoidAlgebra.single (m₁ + m₂) (1 : k)) =
          Ideal.Quotient.mk I (AddMonoidAlgebra.single m₁ (1 : k)) *
            Ideal.Quotient.mk I (AddMonoidAlgebra.single m₂ (1 : k))
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul] }
  have hkill_N : ∀ m ∈ N, toGL_add m = 0 := fun m hm => by
    apply Additive.toMul.injective; ext : 1
    change Ideal.Quotient.mk I (AddMonoidAlgebra.single m (1 : k)) = 1
    have h0 : Ideal.Quotient.mk I (AddMonoidAlgebra.single m (1 : k) - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0
  let liftU : (M ⧸ N) →+ Additive (Units (DiagHopf k M ⧸ I)) :=
    QuotientAddGroup.lift N toGL_add hkill_N
  let ψ : DiagHopf k (M ⧸ N) →ₐ[k] (DiagHopf k M ⧸ I) :=
    AddMonoidAlgebra.lift k (DiagHopf k M ⧸ I) (M ⧸ N)
      { toFun := fun q => ((Additive.toMul (liftU (Multiplicative.toAdd q)) : Units _) : DiagHopf k M ⧸ I)
        map_one' := by
          change ((Additive.toMul (liftU 0) : Units _) : DiagHopf k M ⧸ I) = 1
          rw [map_zero]; rfl
        map_mul' := fun q₁ q₂ => by
          change ((Additive.toMul (liftU (Multiplicative.toAdd q₁ + Multiplicative.toAdd q₂)) : Units _) : DiagHopf k M ⧸ I) = _
          rw [map_add]; rfl }
  have hψ_single : ∀ (m : M) (r : k),
      ψ (AddMonoidAlgebra.single (qHom m) r) =
        Ideal.Quotient.mk I (AddMonoidAlgebra.single m r) := fun m r => by
    dsimp [ψ]
    rw [AddMonoidAlgebra.lift_single]
    change r • ((Additive.toMul (liftU (QuotientAddGroup.mk m)) : Units _) : DiagHopf k M ⧸ I) = _
    change r • Ideal.Quotient.mkₐ k I (AddMonoidAlgebra.single m (1 : k)) =
      Ideal.Quotient.mkₐ k I (AddMonoidAlgebra.single m r)
    rw [← map_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  -- `ψ ∘ proj = Ideal.Quotient.mkₐ k I`!
  have hψ_comp : ψ.comp proj.toAlgHom = Ideal.Quotient.mkₐ k I := by
    apply AddMonoidAlgebra.algHom_ext'
    · apply MonoidHom.ext; intro m
      change ψ (proj (AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : k))) =
        Ideal.Quotient.mk I (AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : k))
      rw [diagMapBialgHom_single, hψ_single]
    · apply AlgHom.ext; intro r
      change ψ (proj (AddMonoidAlgebra.single (0 : M) r)) =
        Ideal.Quotient.mk I (AddMonoidAlgebra.single (0 : M) r)
      rw [diagMapBialgHom_single, hψ_single]
  -- `ψ` is injective by Dedekind's linear independence of group-like elements!
  have hψ_inj : Function.Injective ψ := by
    classical
    -- Each `q : M ⧸ N` maps under `ψ` to a group-like element `g(q)` of `DiagHopf k M ⧸ I`!
    have hgl : ∀ q : M ⧸ N, IsGroupLikeElem k (ψ (AddMonoidAlgebra.single q (1 : k))) := fun q => by
      obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective q
      change IsGroupLikeElem k (ψ (AddMonoidAlgebra.single (qHom m) (1 : k)))
      rw [hψ_single]
      have hm : IsGroupLikeElem k (AddMonoidAlgebra.single m (1 : k)) :=
        ⟨by simp, by rw [AddMonoidAlgebra.comul_single]; simp⟩
      exact hm.map (Bialgebra.Quotient.mkBialgHom (R := k) I)
    let gFun : (M ⧸ N) → GroupLike k (DiagHopf k M ⧸ I) :=
      fun q => ⟨ψ (AddMonoidAlgebra.single q (1 : k)), hgl q⟩
    have hgFun_inj : Function.Injective gFun := by
      intro q₁ q₂ hq
      obtain ⟨m₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
      obtain ⟨m₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
      have hval : Ideal.Quotient.mk I (AddMonoidAlgebra.single m₁ (1 : k)) =
          Ideal.Quotient.mk I (AddMonoidAlgebra.single m₂ (1 : k)) := by
        have h1 := congrArg GroupLike.val hq
        change ψ (AddMonoidAlgebra.single (qHom m₁) (1 : k)) =
          ψ (AddMonoidAlgebra.single (qHom m₂) (1 : k)) at h1
        rwa [hψ_single, hψ_single] at h1
      have hmem : AddMonoidAlgebra.single m₁ (1 : k) - AddMonoidAlgebra.single m₂ (1 : k) ∈ I :=
        Ideal.Quotient.eq.mp hval
      have hmem' : AddMonoidAlgebra.single (m₁ - m₂) (1 : k) - 1 ∈ I := by
        have hmul := I.mul_mem_left (AddMonoidAlgebra.single (-m₂) (1 : k)) hmem
        rw [mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          one_mul, neg_add_cancel, ← AddMonoidAlgebra.one_def, neg_add_eq_sub] at hmul
        exact hmul
      exact QuotientAddGroup.eq.mpr (by
        have : -(m₁ - m₂) ∈ N := N.neg_mem hmem'
        simpa [neg_sub, neg_add_eq_sub] using this)
    have hind : LinearIndependent k (fun q : M ⧸ N => ψ (AddMonoidAlgebra.single q (1 : k))) :=
      (linearIndependent_groupLike (k := k) (DiagHopf k M ⧸ I)).comp gFun hgFun_inj
    intro x y hxy
    have h0 : ψ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    suffices hsub0 : x - y = 0 from sub_eq_zero.mp hsub0
    let z := x - y
    have hz : ψ z = 0 := h0
    have hsum : (∑ q ∈ z.coeff.support, z.coeff q • ψ (AddMonoidAlgebra.single q (1 : k))) = 0 := by
      have hz_eq : z = ∑ q ∈ z.coeff.support, z.coeff q • AddMonoidAlgebra.single q (1 : k) := by
        ext q
        rw [AddMonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
        by_cases hq : q ∈ z.coeff.support
        · rw [Finset.sum_eq_single q]
          · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single,
              Finsupp.single_eq_same, smul_eq_mul, mul_one]
          · intro q' _ hq'
            rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single,
              Finsupp.single_eq_of_ne hq'.symm, smul_zero]
          · intro h; exact absurd hq h
        · rw [Finset.sum_eq_zero]
          · exact Finsupp.notMem_support_iff.mp hq
          · intro q' hq'
            have hne : q' ≠ q := fun h => hq (h ▸ hq')
            rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single,
              Finsupp.single_eq_of_ne hne.symm, smul_zero]
      calc (∑ q ∈ z.coeff.support, z.coeff q • ψ (AddMonoidAlgebra.single q (1 : k)))
          = ψ (∑ q ∈ z.coeff.support, z.coeff q • AddMonoidAlgebra.single q (1 : k)) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun _ _ => (map_smul ψ _ _).symm
        _ = ψ z := by rw [← hz_eq]
        _ = 0 := hz
    ext q
    by_cases hq : q ∈ z.coeff.support
    · exact (linearIndependent_iff'.mp hind) z.coeff.support (fun r => z.coeff r) hsum q hq
    · exact Finsupp.notMem_support_iff.mp hq
  -- Therefore `I ≤ ker proj`, so `proj` descends to `φ : DiagHopf k M ⧸ I →ₐ[k] DiagHopf k (M ⧸ N)`!
  have hI_le : ∀ x ∈ I, proj x = 0 := fun x hx => by
    apply hψ_inj
    rw [map_zero]
    have := AlgHom.congr_fun hψ_comp x
    change ψ (proj x) = Ideal.Quotient.mk I x at this
    rw [this, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  let φ : (DiagHopf k M ⧸ I) →ₐ[k] DiagHopf k (M ⧸ N) :=
    Ideal.Quotient.liftₐ I proj.toAlgHom hI_le
  have hφψ : φ.comp ψ = AlgHom.id k _ := by
    apply AddMonoidAlgebra.algHom_ext'
    · apply MonoidHom.ext; intro q
      obtain ⟨m, hm⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd q)
      change φ (ψ (AddMonoidAlgebra.single (Multiplicative.toAdd q) (1 : k))) =
        AddMonoidAlgebra.single (Multiplicative.toAdd q) (1 : k)
      rw [← hm]
      change φ (ψ (AddMonoidAlgebra.single (qHom m) (1 : k))) = AddMonoidAlgebra.single (qHom m) (1 : k)
      rw [hψ_single]
      change proj (AddMonoidAlgebra.single m (1 : k)) = _
      rw [diagMapBialgHom_single]
    · apply AlgHom.ext; intro r
      change φ (ψ (AddMonoidAlgebra.single (0 : M ⧸ N) r)) = AddMonoidAlgebra.single (0 : M ⧸ N) r
      rw [← map_zero qHom, hψ_single]
      change proj (AddMonoidAlgebra.single (0 : M) r) = AddMonoidAlgebra.single (qHom 0) r
      rw [diagMapBialgHom_single]
  have hψφ : ψ.comp φ = AlgHom.id k _ := by
    apply Ideal.Quotient.algHom_ext k
    exact hψ_comp
  exact BialgEquiv.ofAlgEquiv (AlgEquiv.ofAlgHom φ ψ hφψ hψφ)
    (by
      apply Ideal.Quotient.algHom_ext k
      apply AlgHom.ext; intro x
      change Coalgebra.counit (R := k) (proj x) = Coalgebra.counit (R := k) (Ideal.Quotient.mk I x)
      rw [Bialgebra.Quotient.counit_mk]
      exact LinearMap.congr_fun proj.counit_comp x)
    (by
      apply Ideal.Quotient.algHom_ext k
      apply AlgHom.ext; intro x
      change (Algebra.TensorProduct.map φ φ) (Coalgebra.comul (R := k) (Ideal.Quotient.mk I x)) =
        Coalgebra.comul (R := k) (proj x)
      rw [Bialgebra.Quotient.comul_mk]
      have h1 : (Algebra.TensorProduct.map φ φ).toLinearMap ∘ₗ
            (TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap (Ideal.Quotient.mkₐ k I).toLinearMap) =
          TensorProduct.map proj.toAlgHom.toLinearMap proj.toAlgHom.toLinearMap := by
        apply TensorProduct.ext'; intro a b; rfl
      have h2 := LinearMap.congr_fun h1 (Coalgebra.comul (R := k) x)
      exact h2.trans (LinearMap.congr_fun proj.map_comp_comul x))

/-- Characteristic-free criterion: if `DiagHopf k Q = k[Q]` is an integral domain, then the
abelian group `Q` is `ℤ`-torsion-free. -/
theorem isTorsionFree_of_isDomain_diagHopf {Q : Type u} [AddCommGroup Q]
    [IsDomain (DiagHopf k Q)] : Module.IsTorsionFree ℤ Q := by
  classical
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro z q hzq
  by_contra h
  push Not at h
  obtain ⟨hz0, hq0⟩ := h
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
  have hnat : z.natAbs • q = 0 := by
    rcases Int.natAbs_eq z with hzeq | hzeq
    · rw [← natCast_zsmul, ← hzeq]; exact hzq
    · have hneg : -(z.natAbs • q) = 0 := by
        rw [← natCast_zsmul, ← neg_zsmul, ← hzeq]; exact hzq
      exact neg_eq_zero.mp hneg
  -- Let `m = addOrderOf q > 0`: then `m • q = 0` and `0, q, 2•q, ..., (m-1)•q` are pairwise distinct!
  have hord_pos : 0 < addOrderOf q := addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨z.natAbs, hpos, hnat⟩)
  let m := addOrderOf q
  let x : DiagHopf k Q := AddMonoidAlgebra.single q (1 : k)
  have hxm : x ^ m = 1 := by
    have hpow : ∀ n : ℕ, x ^ n = AddMonoidAlgebra.single (n • q) (1 : k) := by
      intro n; induction n with
      | zero => simp [AddMonoidAlgebra.one_def]
      | succ n ih =>
        rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
    rw [hpow m, addOrderOf_nsmul_eq_zero, ← AddMonoidAlgebra.one_def]
  have hfac : (x - 1) * (∑ i ∈ Finset.range m, x ^ i) = 0 := by
    have := geom_sum_mul x m
    rw [hxm, sub_self] at this
    rw [mul_comm, this]
  have hxne1 : x - 1 ≠ 0 := by
    intro h0
    have hx1 : x = 1 := sub_eq_zero.mp h0
    have hcoeff := congrArg (fun f : DiagHopf k Q => f.coeff q) hx1
    simp [x, AddMonoidAlgebra.one_def, hq0.symm] at hcoeff
  have hsum_ne0 : (∑ i ∈ Finset.range m, x ^ i) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f : DiagHopf k Q => f.coeff (0 : Q)) h0
    rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_sum, finsupp_finset_sum_apply,
      Finsupp.zero_apply] at hcoeff
    have hpow : ∀ n : ℕ, x ^ n = AddMonoidAlgebra.single (n • q) (1 : k) := by
      intro n; induction n with
      | zero => simp [AddMonoidAlgebra.one_def]
      | succ n ih =>
        rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
    rw [Finset.sum_eq_single 0] at hcoeff
    · rw [hpow 0, zero_nsmul, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hcoeff
      exact one_ne_zero hcoeff
    · intro i hi hi0
      rw [hpow i, AddMonoidAlgebra.coeff_single]
      have hne : i • q ≠ 0 := by
        intro hzero
        have hdvd : m ∣ i := addOrderOf_dvd_of_nsmul_eq_zero hzero
        have hlt : i < m := Finset.mem_range.mp hi
        exact hi0 (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
      exact Finsupp.single_eq_of_ne hne.symm
    · intro h0mem; exact absurd (Finset.mem_range.mpr hord_pos) h0mem
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hxne1 h1
  · exact hsum_ne0 h2

/-- Any finitely generated torsion-free abelian group `Q` in universe `u` is isomorphic to
`DiagM.{u} r` for some `r : ℕ`, so `DiagScheme k Q` is a split torus! -/
theorem isSplitTorus_diagScheme_of_fg_torsionFree {Q : Type u} [AddCommGroup Q]
    [AddGroup.FG Q] [Module.IsTorsionFree ℤ Q] :
    IsSplitTorus k (DiagScheme k Q) := by
  have : Module.Finite ℤ Q := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ Q
  have : Finite (Module.Free.ChooseBasisIndex ℤ Q) := Module.Finite.finite_basis b
  let : Fintype (Module.Free.ChooseBasisIndex ℤ Q) := Fintype.ofFinite _
  let r := Fintype.card (Module.Free.ChooseBasisIndex ℤ Q)
  let eIdx : Module.Free.ChooseBasisIndex ℤ Q ≃ Fin r := Fintype.equivFin _
  let eQ : Q ≃+ DiagM.{u} r :=
    (b.reindex eIdx).equivFun.toAddEquiv.trans AddEquiv.ulift.symm
  let eBialg : DiagHopf k Q ≃ₐc[k] DiagHopf k (DiagM.{u} r) := diagEquivBialgEquiv k eQ
  let eHopf : CommHopfAlgCat.of k (DiagHopf k Q) ≅ CommHopfAlgCat.of k (DiagHopf k (DiagM.{u} r)) :=
    CommHopfAlgCat.isoMk eBialg
  let eIso : DiagScheme k Q ≅ SplitTorus k r :=
    { hom := hopfSpecHom k eHopf.inv
      inv := hopfSpecHom k eHopf.hom
      hom_inv_id := by
        change ((hopfSpec ↧k).map eHopf.inv.op ≫ (hopfSpec ↧k).map eHopf.hom.op).hom.hom = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id,
          CategoryTheory.Functor.map_id]; rfl
      inv_hom_id := by
        change ((hopfSpec ↧k).map eHopf.hom.op ≫ (hopfSpec ↧k).map eHopf.inv.op).hom.hom = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id,
          CategoryTheory.Functor.map_id]; rfl }
  exact ⟨r, eIso, by dsimp [eIso]; infer_instance⟩

/-- Every connected reduced (`IsDomain`) closed subgroup scheme of `DiagScheme k M` (for a
finitely generated abelian group `M`) is a split torus! -/
theorem isSplitTorus_of_hopfIdeal_diagHopf {M : Type u} [AddCommGroup M] [AddGroup.FG M]
    (I : Ideal (DiagHopf k M)) [I.IsHopfIdeal k] [IsDomain (DiagHopf k M ⧸ I)] :
    IsSplitTorus k (ClosedSubgroupScheme.ofHopfIdeal k (DiagHopf k M) I).carrier := by
  let N := diagIdealSubgroup (k := k) I
  let eB : (DiagHopf k M ⧸ I) ≃ₐc[k] DiagHopf k (M ⧸ N) := diagHopf_quot_bialgEquiv I
  have : IsDomain (DiagHopf k (M ⧸ N)) :=
    MulEquiv.isDomain (DiagHopf k M ⧸ I) eB.toAlgEquiv.toRingEquiv.symm.toMulEquiv
  have : Module.IsTorsionFree ℤ (M ⧸ N) := isTorsionFree_of_isDomain_diagHopf (k := k)
  have : AddGroup.FG (M ⧸ N) :=
    AddGroup.fg_of_surjective (f := QuotientAddGroup.mk' N) QuotientAddGroup.mk_surjective
  obtain ⟨r, eT, hT⟩ := isSplitTorus_diagScheme_of_fg_torsionFree (k := k) (Q := M ⧸ N)
  let eHopf : CommHopfAlgCat.of k (DiagHopf k M ⧸ I) ≅ CommHopfAlgCat.of k (DiagHopf k (M ⧸ N)) :=
    CommHopfAlgCat.isoMk eB
  let eQ : ((Spec ↧(DiagHopf k M ⧸ I)).asOver (Spec ↧k)) ≅ DiagScheme k (M ⧸ N) :=
    { hom := hopfSpecHom k eHopf.inv
      inv := hopfSpecHom k eHopf.hom
      hom_inv_id := by
        change ((hopfSpec ↧k).map eHopf.inv.op ≫ (hopfSpec ↧k).map eHopf.hom.op).hom.hom = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id,
          CategoryTheory.Functor.map_id]; rfl
      inv_hom_id := by
        change ((hopfSpec ↧k).map eHopf.hom.op ≫ (hopfSpec ↧k).map eHopf.inv.op).hom.hom = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id,
          CategoryTheory.Functor.map_id]; rfl }
  have hQmon : IsMonHom eQ.hom := by dsimp [eQ]; infer_instance
  have hTmon : IsMonHom eT.hom := hT
  exact ⟨r, eQ ≪≫ eT, by change IsMonHom (eQ.hom ≫ eT.hom); infer_instance⟩

end DedekindAndDiagSubgroups

/-! ### 2. Base Change of `DiagHopf`, Tori vs. Split Tori over `k = k̄`, and Torus Characterization -/

section ToriAndSplitTori

open scoped CategoryTheory.MonObj

/-- Base change of `DiagHopf R M = R[M]` along `R →+* S`: `S ⊗[R] R[M] →ₐc[S] S[M]`. -/
noncomputable def diagHopfBaseChangeTo (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (M : Type u) [AddCommGroup M] :
    S ⊗[R] DiagHopf R M →ₐc[S] DiagHopf S M :=
  let incl : DiagHopf R M →ₐ[R] DiagHopf S M :=
    AddMonoidAlgebra.lift R (DiagHopf S M) M
      { toFun := fun m => AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : S)
        map_one' := by
          change AddMonoidAlgebra.single (0 : M) (1 : S) = 1
          rw [AddMonoidAlgebra.one_def]
        map_mul' := fun a b => by
          change AddMonoidAlgebra.single (Multiplicative.toAdd a + Multiplicative.toAdd b) (1 : S) =
            AddMonoidAlgebra.single (Multiplicative.toAdd a) (1 : S) *
              AddMonoidAlgebra.single (Multiplicative.toAdd b) (1 : S)
          rw [AddMonoidAlgebra.single_mul_single, one_mul] }
  let φ : S ⊗[R] DiagHopf R M →ₐ[S] DiagHopf S M :=
    Algebra.TensorProduct.lift (Algebra.ofId S (DiagHopf S M)) incl (fun _ _ => Commute.all _ _)
  have hφ_single : ∀ (s : S) (m : M) (r : R),
      φ (s ⊗ₜ[R] AddMonoidAlgebra.single m r) =
        AddMonoidAlgebra.single m (s * algebraMap R S r) := fun s m r => by
    change (Algebra.TensorProduct.lift (Algebra.ofId S (DiagHopf S M)) incl
      (fun _ _ => Commute.all _ _)) (s ⊗ₜ[R] AddMonoidAlgebra.single m r) = _
    rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
    dsimp only [incl]
    rw [AddMonoidAlgebra.lift_single]
    change (algebraMap S (DiagHopf S M) s) * (r • AddMonoidAlgebra.single m (1 : S)) = _
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single,
      AddMonoidAlgebra.smul_single, smul_eq_mul, Algebra.smul_def, mul_one]
  { __ := φ
    map_smul' := fun s x => map_smul φ s x
    counit_comp := by
      apply LinearMap.ext; intro x
      induction x using TensorProduct.inductionOn with
      | add a b ha hb =>
        change Coalgebra.counit (R := S) (φ (a + b)) = Coalgebra.counit (R := S) (a + b)
        rw [map_add, map_add, map_add]
        exact congrArg₂ (· + ·) ha hb
      | tmul s a =>
        induction a using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a₁ a₂ h₁ h₂ =>
          rw [TensorProduct.tmul_add]
          change Coalgebra.counit (R := S) (φ (s ⊗ₜ[R] a₁ + s ⊗ₜ[R] a₂)) =
            Coalgebra.counit (R := S) (s ⊗ₜ[R] a₁ + s ⊗ₜ[R] a₂)
          rw [map_add, map_add, map_add]
          exact congrArg₂ (· + ·) h₁ h₂
        | single m r =>
          change Coalgebra.counit (R := S) (φ (s ⊗ₜ[R] AddMonoidAlgebra.single m r)) =
            Coalgebra.counit (R := S) (s ⊗ₜ[R] AddMonoidAlgebra.single m r)
          rw [hφ_single, AddMonoidAlgebra.counit_single, TensorProduct.counit_tmul,
            AddMonoidAlgebra.counit_single]
          change s * algebraMap R S r = r • s
          rw [Algebra.smul_def, mul_comm]
    map_comp_comul := by
      apply LinearMap.ext; intro x
      induction x using TensorProduct.inductionOn with
      | add a b ha hb =>
        change (TensorProduct.map φ.toLinearMap φ.toLinearMap) (Coalgebra.comul (R := S) (a + b)) =
          Coalgebra.comul (R := S) (φ (a + b))
        rw [map_add, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) ha hb
      | tmul s a =>
        induction a using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a₁ a₂ h₁ h₂ =>
          rw [TensorProduct.tmul_add]
          change (TensorProduct.map φ.toLinearMap φ.toLinearMap)
              (Coalgebra.comul (R := S) (s ⊗ₜ[R] a₁ + s ⊗ₜ[R] a₂)) =
            Coalgebra.comul (R := S) (φ (s ⊗ₜ[R] a₁ + s ⊗ₜ[R] a₂))
          rw [map_add, map_add, map_add, map_add]
          exact congrArg₂ (· + ·) h₁ h₂
        | single m r =>
          have hcomul_lhs : Coalgebra.comul (R := S) (s ⊗ₜ[R] AddMonoidAlgebra.single m r) =
              ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R)) ⊗ₜ[S]
                (s ⊗ₜ[R] AddMonoidAlgebra.single m r) := by
            rw [TensorProduct.comul_tmul, AddMonoidAlgebra.comul_single]; rfl
          have hcomul_rhs : Coalgebra.comul (R := S)
              (AddMonoidAlgebra.single m (s * algebraMap R S r)) =
              AddMonoidAlgebra.single m (1 : S) ⊗ₜ[S]
                AddMonoidAlgebra.single m (s * algebraMap R S r) := by
            rw [AddMonoidAlgebra.comul_single]; rfl
          change (TensorProduct.map φ.toLinearMap φ.toLinearMap)
              (Coalgebra.comul (R := S) (s ⊗ₜ[R] AddMonoidAlgebra.single m r)) =
            Coalgebra.comul (R := S) (φ (s ⊗ₜ[R] AddMonoidAlgebra.single m r))
          rw [hcomul_lhs, TensorProduct.map_tmul]
          change φ ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R)) ⊗ₜ[S]
              φ (s ⊗ₜ[R] AddMonoidAlgebra.single m r) =
            Coalgebra.comul (R := S) (φ (s ⊗ₜ[R] AddMonoidAlgebra.single m r))
          rw [hφ_single, hφ_single, map_one, one_mul, hcomul_rhs] }

/-- Inverse base-change bialgebra map `S[M] →ₐc[S] S ⊗[R] R[M]`. -/
noncomputable def diagHopfBaseChangeFrom (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (M : Type u) [AddCommGroup M] :
    DiagHopf S M →ₐc[S] S ⊗[R] DiagHopf R M :=
  let ψ : DiagHopf S M →ₐ[S] S ⊗[R] DiagHopf R M :=
    AddMonoidAlgebra.lift S (S ⊗[R] DiagHopf R M) M
      { toFun := fun m => (1 : S) ⊗ₜ[R] AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : R)
        map_one' := by
          change (1 : S) ⊗ₜ[R] AddMonoidAlgebra.single (0 : M) (1 : R) = 1
          rw [← AddMonoidAlgebra.one_def]; rfl
        map_mul' := fun a b => by
          change (1 : S) ⊗ₜ[R]
              AddMonoidAlgebra.single (Multiplicative.toAdd a + Multiplicative.toAdd b) (1 : R) =
            ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single (Multiplicative.toAdd a) (1 : R)) *
              ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single (Multiplicative.toAdd b) (1 : R))
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            AddMonoidAlgebra.single_mul_single, one_mul] }
  have hψ_single : ∀ (m : M) (s : S), ψ (AddMonoidAlgebra.single m s) =
      s ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R) := fun m s => by
    dsimp [ψ]
    rw [AddMonoidAlgebra.lift_single]
    change s • ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R)) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  { __ := ψ
    map_smul' := fun s x => map_smul ψ s x
    counit_comp := by
      apply LinearMap.ext; intro x
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        change Coalgebra.counit (R := S) (ψ (a + b)) = Coalgebra.counit (R := S) (a + b)
        rw [map_add, map_add, map_add]
        exact congrArg₂ (· + ·) ha hb
      | single m s =>
        change Coalgebra.counit (R := S) (ψ (AddMonoidAlgebra.single m s)) =
          Coalgebra.counit (R := S) (AddMonoidAlgebra.single m s)
        rw [hψ_single]; simp
    map_comp_comul := by
      apply LinearMap.ext; intro x
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        change (TensorProduct.map ψ.toLinearMap ψ.toLinearMap) (Coalgebra.comul (R := S) (a + b)) =
          Coalgebra.comul (R := S) (ψ (a + b))
        rw [map_add, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) ha hb
      | single m s =>
        have hcomul_lhs : Coalgebra.comul (R := S) (AddMonoidAlgebra.single m s) =
            AddMonoidAlgebra.single m (1 : S) ⊗ₜ[S] AddMonoidAlgebra.single m s := by
          rw [AddMonoidAlgebra.comul_single]; rfl
        have hcomul_rhs : Coalgebra.comul (R := S) (s ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R)) =
            ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R)) ⊗ₜ[S]
              (s ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R)) := by
          rw [TensorProduct.comul_tmul, AddMonoidAlgebra.comul_single]; rfl
        change (TensorProduct.map ψ.toLinearMap ψ.toLinearMap)
            (Coalgebra.comul (R := S) (AddMonoidAlgebra.single m s)) =
          Coalgebra.comul (R := S) (ψ (AddMonoidAlgebra.single m s))
        rw [hcomul_lhs, TensorProduct.map_tmul]
        change ψ (AddMonoidAlgebra.single m (1 : S)) ⊗ₜ[S] ψ (AddMonoidAlgebra.single m s) =
          Coalgebra.comul (R := S) (ψ (AddMonoidAlgebra.single m s))
        rw [hψ_single, hψ_single, hcomul_rhs] }

lemma diagHopfBaseChangeTo_single (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (M : Type u) [AddCommGroup M] (s : S) (m : M) (r : R) :
    diagHopfBaseChangeTo R S M (s ⊗ₜ[R] AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single m (s * algebraMap R S r) := by
  change (Algebra.TensorProduct.lift (Algebra.ofId S (DiagHopf S M)) _ (fun _ _ => Commute.all _ _))
    (s ⊗ₜ[R] AddMonoidAlgebra.single m r) = _
  rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, AddMonoidAlgebra.lift_single]
  change (algebraMap S (DiagHopf S M) s) * (r • AddMonoidAlgebra.single m (1 : S)) = _
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single,
    AddMonoidAlgebra.smul_single, smul_eq_mul, Algebra.smul_def, mul_one]

lemma diagHopfBaseChangeFrom_single (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (M : Type u) [AddCommGroup M] (m : M) (s : S) :
    diagHopfBaseChangeFrom R S M (AddMonoidAlgebra.single m s) =
      s ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R) := by
  change (AddMonoidAlgebra.lift S (S ⊗[R] DiagHopf R M) M _) (AddMonoidAlgebra.single m s) = _
  rw [AddMonoidAlgebra.lift_single]
  change s • ((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R)) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Canonical `S`-bialgebra equivalence `S ⊗[R] DiagHopf R M ≃ₐc[S] DiagHopf S M`. -/
noncomputable def diagHopfBaseChangeEquiv (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (M : Type u) [AddCommGroup M] :
    (S ⊗[R] DiagHopf R M) ≃ₐc[S] DiagHopf S M :=
  BialgEquiv.ofAlgEquiv
    (AlgEquiv.ofAlgHom (diagHopfBaseChangeTo R S M).toAlgHom
      (diagHopfBaseChangeFrom R S M).toAlgHom
      (by
        apply AddMonoidAlgebra.algHom_ext'
        · apply MonoidHom.ext; intro m
          change diagHopfBaseChangeTo R S M
            (diagHopfBaseChangeFrom R S M (AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : S))) = _
          rw [diagHopfBaseChangeFrom_single, diagHopfBaseChangeTo_single, map_one, one_mul]; rfl
        · apply AlgHom.ext; intro s
          change diagHopfBaseChangeTo R S M
            (diagHopfBaseChangeFrom R S M (AddMonoidAlgebra.single (0 : M) s)) =
            AddMonoidAlgebra.single (0 : M) s
          rw [diagHopfBaseChangeFrom_single, diagHopfBaseChangeTo_single, map_one, mul_one])
      (by
        apply Algebra.TensorProduct.ext'; intro s a
        induction a using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a₁ a₂ h₁ h₂ =>
          rw [TensorProduct.tmul_add]
          change diagHopfBaseChangeFrom R S M (diagHopfBaseChangeTo R S M
            (s ⊗ₜ[R] a₁ + s ⊗ₜ[R] a₂)) = s ⊗ₜ[R] a₁ + s ⊗ₜ[R] a₂
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) h₁ h₂
        | single m r =>
          change diagHopfBaseChangeFrom R S M
            (diagHopfBaseChangeTo R S M (s ⊗ₜ[R] AddMonoidAlgebra.single m r)) =
            s ⊗ₜ[R] AddMonoidAlgebra.single m r
          rw [diagHopfBaseChangeTo_single, diagHopfBaseChangeFrom_single]
          rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul,
            AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]))
    (by
      apply AlgHom.ext; intro x
      exact LinearMap.congr_fun (diagHopfBaseChangeTo R S M).counit_comp x)
    (by
      apply AlgHom.ext; intro x
      exact LinearMap.congr_fun (diagHopfBaseChangeTo R S M).map_comp_comul x)

/-- Canonical group-scheme isomorphism `extendScalars R S (DiagScheme R M) ≅ DiagScheme S M`. -/
noncomputable def diagSchemeBaseChangeIso (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (M : Type u) [AddCommGroup M] :
    extendScalars R S (DiagScheme R M) ≅ DiagScheme S M :=
  let eHopf : CommHopfAlgCat.of S (S ⊗[R] DiagHopf R M) ≅ CommHopfAlgCat.of S (DiagHopf S M) :=
    CommHopfAlgCat.isoMk (diagHopfBaseChangeEquiv R S M)
  affineBaseChangeIso R S (DiagHopf R M) ≪≫
    { hom := hopfSpecHom S eHopf.inv
      inv := hopfSpecHom S eHopf.hom
      hom_inv_id := by
        change ((hopfSpec ↧S).map eHopf.inv.op ≫ (hopfSpec ↧S).map eHopf.hom.op).hom.hom = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id,
          CategoryTheory.Functor.map_id]; rfl
      inv_hom_id := by
        change ((hopfSpec ↧S).map eHopf.hom.op ≫ (hopfSpec ↧S).map eHopf.inv.op).hom.hom = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id,
          CategoryTheory.Functor.map_id]; rfl }

instance instIsMonHomDiagSchemeBaseChangeIso (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (M : Type u) [AddCommGroup M] :
    IsMonHom (diagSchemeBaseChangeIso R S M).hom := by
  dsimp [diagSchemeBaseChangeIso]
  infer_instance

/-- Helper: round-trip base-change isomorphism along mutual inverse scheme morphisms. -/
private noncomputable def bcPairIso {S S' : Scheme.{u}} (f : S' ⟶ S) (g : S ⟶ S')
    (hgf : g ≫ f = 𝟙 S) (hfg : f ≫ g = 𝟙 S') (G : Over S) :
    baseChange g (baseChange f G) ≅ G where
  hom := Over.homMk (pullback.fst (pullback.snd G.hom f) g ≫ pullback.fst G.hom f)
    (by
      dsimp [baseChange]
      rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
        Category.assoc, hgf, Category.comp_id])
  inv := Over.homMk
    (pullback.lift (pullback.lift (𝟙 G.left) (G.hom ≫ g) (by simp [Category.assoc, hgf]))
      G.hom (by simp))
    (by simp [baseChange])
  hom_inv_id := by
    ext1
    simp only [Over.comp_left, Over.homMk_left, Over.id_left]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply pullback.hom_ext
      · simp
      · simp only [Category.assoc, pullback.lift_snd]
        dsimp only [baseChange]
        rw [pullback.condition_assoc, hfg, Category.comp_id]; rfl
    · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
      dsimp only [baseChange]
      rw [pullback.condition, ← Category.assoc, pullback.condition, Category.assoc,
        hgf, Category.comp_id]; rfl
  inv_hom_id := by
    ext1
    simp [baseChange]

private lemma isMonHom_bcPairIso {S S' : Scheme.{u}} (f : S' ⟶ S) (g : S ⟶ S')
    (hgf : g ≫ f = 𝟙 S) (hfg : f ≫ g = 𝟙 S') (G : Over S) [GrpObj G] :
    IsMonHom (bcPairIso f g hgf hfg G).hom := by
  let X := baseChange g (baseChange f G)
  let φ : X ⟶ G := (bcPairIso f g hgf hfg G).hom
  let ψ : ∀ T : Over S, Points X T →* Points G T := fun T =>
    let T' : Over S' := (Over.map g).obj T
    let eT : (Over.map f).obj T' ≅ T :=
      Over.isoMk (Iso.refl T.left) (by simp [T', Category.assoc, hgf])
    (mapPoints G eT.inv).comp
      ((baseChangePointsEquiv f G T').toMonoidHom.comp
        (baseChangePointsEquiv g (baseChange f G) T).toMonoidHom)
  have hψ : ∀ (T : Over S) (p : Points X T), ψ T p = p ≫ φ := fun T p => by
    ext1; simp [ψ, φ, bcPairIso, mapPoints, baseChangePointsEquiv, baseChangeFst]
  refine ⟨?_, ?_⟩
  · have h1 := map_one (ψ (𝟙_ (Over S)))
    rw [hψ] at h1
    have honeX : (1 : Points X (𝟙_ (Over S))) = η[X] := by
      change toUnit (𝟙_ (Over S)) ≫ η[X] = η[X]
      rw [show toUnit (𝟙_ (Over S)) = 𝟙 (𝟙_ (Over S)) from Subsingleton.elim _ _, Category.id_comp]
    have honeG : (1 : Points G (𝟙_ (Over S))) = η[G] := by
      change toUnit (𝟙_ (Over S)) ≫ η[G] = η[G]
      rw [show toUnit (𝟙_ (Over S)) = 𝟙 (𝟙_ (Over S)) from Subsingleton.elim _ _, Category.id_comp]
    rw [honeX, honeG] at h1; exact h1
  · have hm := map_mul (ψ (X ⊗ X)) (fst X X) (snd X X)
    rw [hψ, hψ, hψ] at hm
    have hmulX : ((fst X X : Points X (X ⊗ X)) * (snd X X : Points X (X ⊗ X))) = μ[X] := by
      change lift (fst X X) (snd X X) ≫ μ[X] = μ[X]
      rw [lift_fst_snd, Category.id_comp]
    have hmulG : ((fst X X ≫ φ : Points G (X ⊗ X)) * (snd X X ≫ φ : Points G (X ⊗ X))) =
        (φ ⊗ₘ φ) ≫ μ[G] := by
      change lift (fst X X ≫ φ) (snd X X ≫ φ) ≫ μ[G] = (φ ⊗ₘ φ) ≫ μ[G]
      have hlift : lift (fst X X ≫ φ) (snd X X ≫ φ) = φ ⊗ₘ φ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hlift]
    rw [hmulX, hmulG] at hm; exact hm

/-- The inverse of a group-scheme isomorphism is a monoid homomorphism. -/
lemma isMonHom_iso_inv_of_hom {S : Scheme.{u}} {G₁ G₂ : Over S} [GrpObj G₁] [GrpObj G₂]
    (e : G₁ ≅ G₂) [IsMonHom e.hom] : IsMonHom e.inv where
  one_hom := by
    rw [← cancel_mono e.hom, Category.assoc, e.inv_hom_id, Category.comp_id, IsMonHom.one_hom]
  mul_hom := by
    rw [← cancel_mono e.hom, Category.assoc, e.inv_hom_id, Category.comp_id,
      Category.assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      e.inv_hom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- Over an algebraically closed field `k`, every torus is a split torus: `IsTorus k G ↔ IsSplitTorus k G`. -/
theorem isTorus_iff_isSplitTorus_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k]
    (G : Over (Spec ↧k)) [GrpObj G] :
    IsTorus k G ↔ IsSplitTorus k G := by
  let L := AlgebraicClosure k
  have hbij : Function.Bijective (algebraMap k L) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let eKL : k ≃+* L := RingEquiv.ofBijective (algebraMap k L) hbij
  let f : Spec ↧L ⟶ Spec ↧k := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let g : Spec ↧k ⟶ Spec ↧L := Spec.map (CommRingCat.ofHom eKL.symm.toRingHom)
  have hfg : f ≫ g = 𝟙 (Spec ↧L) := by
    rw [← Spec.map_comp]
    have h1 : CommRingCat.ofHom eKL.symm.toRingHom ≫ CommRingCat.ofHom (algebraMap k L) = 𝟙 _ := by
      ext x; exact eKL.apply_symm_apply x
    rw [h1, Spec.map_id]
  have hgf : g ≫ f = 𝟙 (Spec ↧k) := by
    rw [← Spec.map_comp]
    have h1 : CommRingCat.ofHom (algebraMap k L) ≫ CommRingCat.ofHom eKL.symm.toRingHom = 𝟙 _ := by
      ext x; exact eKL.symm_apply_apply x
    rw [h1, Spec.map_id]
  constructor
  · rintro ⟨r, e, he⟩
    have : IsMonHom e.hom := he
    let e_back : baseChange g (geom k G) ≅ G := bcPairIso f g hgf hfg G
    have : IsMonHom e_back.hom := isMonHom_bcPairIso f g hgf hfg G
    have : IsMonHom e_back.inv := isMonHom_iso_inv_of_hom e_back
    let e_bc : baseChange g (geom k G) ≅ baseChange g (SplitTorus L r) :=
      (Over.pullback g).mapIso e
    have : IsMonHom e_bc.hom := instIsMonHomBaseChangeHom g e.hom
    let : Algebra L k := eKL.symm.toRingHom.toAlgebra
    let e_split : baseChange g (SplitTorus L r) ≅ SplitTorus k r :=
      diagSchemeBaseChangeIso L k (DiagM.{u} r)
    have : IsMonHom e_split.hom := instIsMonHomDiagSchemeBaseChangeIso L k (DiagM.{u} r)
    refine ⟨r, e_back.symm ≪≫ e_bc ≪≫ e_split, ?_⟩
    change IsMonHom ((e_back.inv ≫ e_bc.hom) ≫ e_split.hom)
    infer_instance
  · rintro ⟨r, e, he⟩
    have : IsMonHom e.hom := he
    let e_bc : geom k G ≅ extendScalars k L (SplitTorus k r) :=
      (Over.pullback f).mapIso e
    have : IsMonHom e_bc.hom := instIsMonHomBaseChangeHom f e.hom
    let e_split : extendScalars k L (SplitTorus k r) ≅ SplitTorus L r :=
      diagSchemeBaseChangeIso k L (DiagM.{u} r)
    have : IsMonHom e_split.hom := instIsMonHomDiagSchemeBaseChangeIso k L (DiagM.{u} r)
    refine ⟨r, e_bc ≪≫ e_split, ?_⟩
    change IsMonHom (e_bc.hom ≫ e_split.hom)
    infer_instance

/-- Over `k = k̄`, a closed subgroup scheme `T` is a torus iff it is a split torus. -/
theorem ClosedSubgroupScheme.isTorus_iff_isSplitTorus {k : Type u} [Field k] [IsAlgClosed k]
    {G : Over (Spec ↧k)} [GrpObj G] (T : ClosedSubgroupScheme G) :
    T.IsTorus k ↔ T.IsSplitTorus k :=
  isTorus_iff_isSplitTorus_of_isAlgClosed T.carrier

/-- Over `k = k̄`, a closed subgroup scheme `T` is a maximal torus iff it is a maximal split torus. -/
theorem ClosedSubgroupScheme.isMaximalTorus_iff_isMaximalSplitTorus {k : Type u} [Field k]
    [IsAlgClosed k] {G : Over (Spec ↧k)} [GrpObj G] (T : ClosedSubgroupScheme G) :
    T.IsMaximalTorus k ↔ T.IsMaximalSplitTorus k := by
  simp only [ClosedSubgroupScheme.IsMaximalTorus, ClosedSubgroupScheme.IsMaximalSplitTorus,
    ClosedSubgroupScheme.isTorus_iff_isSplitTorus]

/-- Every `k`-point of `DiagScheme k M = Spec k[M]` is semisimple! -/
theorem isSemisimplePoint_diagHopf {k M : Type u} [Field k] [IsAlgClosed k] [AddCommGroup M]
    (g : WithConv (DiagHopf k M →ₐ[k] k)) : IsSemisimplePoint g := by
  rw [isSemisimplePoint_iff_forall_subcomodule]
  intro W _
  -- Show `W.toComodule.toAutHom g` is semisimple because every `w ∈ W` is a finite sum of
  -- eigenvectors `single m 1` in `DiagHopf k M` (so `W` is spanned by eigenvectors of `R_g`)!
  -- Better: `rightTransAlgHom g` on `DiagHopf k M` sends `single m 1 ↦ g(single m 1) • single m 1`,
  -- so for any finite-dim `W`, find the finite support `S ⊆ M` of a basis of `W`; then
  -- `P = ∏ μ ∈ S', (X - μ)` is squarefree and kills `R_g|_W`!
  classical
  let b := Module.finBasis k W.toSubmodule
  let S : Finset M := Finset.univ.biUnion fun i => (b i).1.coeff.support
  let vals : Finset k := S.image fun m => g.ofConv (AddMonoidAlgebra.single m (1 : k))
  let P : Polynomial k := ∏ c ∈ vals, (Polynomial.X - Polynomial.C c)
  have hP_sep : ∀ T : Finset k, (∏ c ∈ T, (Polynomial.X - Polynomial.C c)).Separable := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      refine (Polynomial.separable_X_sub_C).mul ih ?_
      refine IsCoprime.prod_right fun c hc => ?_
      have hne : a ≠ c := fun h => ha (h ▸ hc)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr hne))
  have hP_sq : Squarefree P := (hP_sep vals).squarefree
  have hR_single : ∀ (m : M) (r : k),
      rightTransAlgHom g (AddMonoidAlgebra.single m r) =
        g.ofConv (AddMonoidAlgebra.single m (1 : k)) • AddMonoidAlgebra.single m r := fun m r => by
    change (rightTransAlgHom g).toLinearMap (AddMonoidAlgebra.single m r) = _
    rw [rightTransAlgHom_toLinearMap]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [AddMonoidAlgebra.comul_single]
    change (TensorProduct.rid k (DiagHopf k M))
      (AddMonoidAlgebra.single m (1 : k) ⊗ₜ[k] g.ofConv (AddMonoidAlgebra.single m r)) = _
    rw [TensorProduct.rid_tmul]
    have hsm : AddMonoidAlgebra.single m r = r • AddMonoidAlgebra.single m (1 : k) := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsm, map_smul, smul_eq_mul, AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single,
      AddMonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      mul_comm]
  have hpow_val : ∀ (Q : Polynomial k) (w : W.toSubmodule),
      ((Polynomial.aeval (W.toComodule.toAutHom g).toLinearMap Q w) : DiagHopf k M) =
        Polynomial.aeval (rightTransAlgHom g).toLinearMap Q w.1 := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      intro w; simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
    | monomial n c =>
      intro w
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
      rw [smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, LinearMap.smul_apply,
        LinearMap.smul_apply, Submodule.coe_smul]
      congr 1
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        change ((W.toComodule.toAutHom g (((W.toComodule.toAutHom g).toLinearMap ^ n) w)) : DiagHopf k M) = _
        rw [regularSubcomodule_toAutHom_apply, ih]; rfl
  have hP_single : ∀ (Q : Polynomial k) (m : M) (r : k),
      Polynomial.aeval (rightTransAlgHom g).toLinearMap Q (AddMonoidAlgebra.single m r) =
        Q.eval (g.ofConv (AddMonoidAlgebra.single m (1 : k))) • AddMonoidAlgebra.single m r := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      intro m r; simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, hp, hq]
    | monomial n c =>
      intro m r
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Polynomial.eval_monomial]
      rw [smul_mul_assoc, one_mul, LinearMap.smul_apply]
      have hpow : ∀ d : ℕ, ((rightTransAlgHom g).toLinearMap ^ d) (AddMonoidAlgebra.single m r) =
          (g.ofConv (AddMonoidAlgebra.single m (1 : k)) ^ d) • AddMonoidAlgebra.single m r := by
        intro d; induction d with
        | zero => simp
        | succ d ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, AlgHom.toLinearMap_apply, hR_single,
            smul_smul, pow_succ]
      rw [hpow n, smul_smul]
  have hP_kill : Polynomial.aeval (W.toComodule.toAutHom g).toLinearMap P = 0 := by
    apply b.ext; intro i
    rw [LinearMap.zero_apply]
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, hpow_val]
    have hbi : (b i).1 = ∑ m ∈ (b i).1.coeff.support, AddMonoidAlgebra.single m ((b i).1.coeff m) := by
      ext m
      rw [AddMonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
      by_cases hm : m ∈ (b i).1.coeff.support
      · rw [Finset.sum_eq_single m]
        · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        · intro m' _ hm'
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hm'.symm]
        · intro h; exact absurd hm h
      · rw [Finset.sum_eq_zero]
        · exact Finsupp.notMem_support_iff.mp hm
        · intro m' hm'
          have hne : m' ≠ m := fun h => hm (h ▸ hm')
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]
    rw [hbi, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [hP_single]
    have hmS : m ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩
    have hmval : g.ofConv (AddMonoidAlgebra.single m (1 : k)) ∈ vals :=
      Finset.mem_image_of_mem _ hmS
    have heval : P.eval (g.ofConv (AddMonoidAlgebra.single m (1 : k))) = 0 := by
      simp only [P, Polynomial.eval_prod]
      refine Finset.prod_eq_zero hmval ?_
      simp
    rw [heval, zero_smul]
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hP_sq hP_kill

/-- **Characterization of diagonalisable groups over `k = k̄`**: a smooth (reduced, finite-type)
commutative affine group scheme `G = Spec A` whose `k`-points are all semisimple is isomorphic to
`DiagScheme k Q` for a finitely generated abelian group `Q` (a quotient of `ℤ^m`). -/
theorem exists_diagHopf_bialgEquiv_of_comm_semisimple {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [_root_.IsReduced A]
    (hcomm : ∀ g h : WithConv (A →ₐ[k] k), g * h = h * g)
    (hss : ∀ g : WithConv (A →ₐ[k] k), IsSemisimplePoint g) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : AddGroup.FG Q),
      Nonempty (A ≃ₐc[k] DiagHopf k Q) := by
  classical
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨W, hWfin, hSW⟩ := (regularComodule k A).exists_fg_subcomodule_containing S
  let m : ℕ := Module.finrank k W.toSubmodule
  let SEnd : Set (Module.End k W.toSubmodule) :=
    Set.range fun g : WithConv (A →ₐ[k] k) => (W.toComodule.toAutHom g).toLinearMap
  have hSEnd_ss : ∀ f ∈ SEnd, f.IsSemisimple := by
    rintro _ ⟨g, rfl⟩
    exact (isSemisimplePoint_iff_forall_subcomodule g).mp (hss g) W
  have hSEnd_comm : ∀ f₁ ∈ SEnd, ∀ f₂ ∈ SEnd, Commute f₁ f₂ := by
    rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
    change (W.toComodule.toAutHom g₁).toLinearMap * (W.toComodule.toAutHom g₂).toLinearMap =
      (W.toComodule.toAutHom g₂).toLinearMap * (W.toComodule.toAutHom g₁).toLinearMap
    have hmul : W.toComodule.toAutHom g₁ * W.toComodule.toAutHom g₂ =
        W.toComodule.toAutHom g₂ * W.toComodule.toAutHom g₁ := by
      rw [← map_mul, ← map_mul, hcomm g₁ g₂]
    exact congrArg LinearEquiv.toLinearMap hmul
  obtain ⟨b, hb⟩ := exists_simultaneous_eigenbasis_of_commute SEnd hSEnd_ss hSEnd_comm
  let f : GLHopf k (Fin m) →ₐc[k] A := W.toComodule.glBialgHom b
  -- `f` is surjective onto `A`!
  have hf_surj : Function.Surjective f := by
    have hWmem : ∀ w : W.toSubmodule, w.1 ∈ f.toAlgHom.range := by
      intro w
      have hbj : ∀ j : Fin m, (b j).1 ∈ f.toAlgHom.range := by
        intro j
        have hco := W.toComodule_coact (b j)
        rw [W.toComodule.coact_basis b j, map_sum] at hco
        have hlc := congrArg (TensorProduct.lid k A).toLinearMap
          (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := A)) (b j).1)
        simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe,
          TensorProduct.lid_tmul, one_smul] at hlc
        have hco' : Coalgebra.comul (R := k) (b j).1 =
            ∑ i : Fin m, (b i).1 ⊗ₜ[k] W.toComodule.matrixCoeff b i j := by
          simpa [regularComodule] using hco.symm
        rw [hco', map_sum, map_sum] at hlc
        rw [← hlc]
        refine Subalgebra.sum_mem _ fun i _ => ?_
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
        refine Subalgebra.smul_mem _ ?_ _
        exact ⟨glX k (Fin m) i j, W.toComodule.glBialgHom_glX b i j⟩
      have hw1 : w.1 = ∑ j : Fin m, b.repr w j • (b j).1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (b.sum_repr w).symm
      rw [hw1]
      exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (hbj j) _
    have htop : (⊤ : Subalgebra k A) ≤ f.toAlgHom.range := by
      rw [← hS, Algebra.adjoin_le_iff]
      intro s hs; exact hWmem ⟨s, hSW _ hs⟩
    intro a; exact htop trivial
  -- `f` kills `diagIdeal k m` (off-diagonal `glX i j` vanish at every `g ∈ G(k)`, and `A` is reduced)!
  have hf_diag : ∀ x ∈ diagIdeal k m, f x = 0 := by
    have hkill : ∀ i j : Fin m, i ≠ j → f (glX k (Fin m) i j) = 0 := by
      intro i j hij
      apply (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A) (a := f (glX k (Fin m) i j)) ?_).eq_zero
      intro gAlg
      let g : WithConv (A →ₐ[k] k) := WithConv.toConv gAlg
      obtain ⟨lam, hlam⟩ := hb _ ⟨g, rfl⟩ j
      have hmat : g.ofConv (f (glX k (Fin m) i j)) =
          LinearMap.toMatrix b b (W.toComodule.toAutHom g).toLinearMap i j := by
        rw [W.toComodule.glBialgHom_glX, LinearMap.toMatrix_apply]
        change g.ofConv (W.toComodule.matrixCoeff b i j) =
          b.repr ((TensorProduct.rid k W.toSubmodule)
            (g.ofConv.toLinearMap.lTensor W.toSubmodule (W.toComodule.coact (b j)))) i
        rw [W.toComodule.coact_basis b j, map_sum, map_sum, map_sum]
        simp [TensorProduct.rid_tmul, b.repr_self, Finsupp.single_apply]
      change g.ofConv (f (glX k (Fin m) i j)) = 0
      rw [hmat, LinearMap.toMatrix_apply, hlam, map_smul, b.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hij, smul_zero]
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, j, hij, rfl⟩; exact hkill i j hij
    · exact map_zero f
    · intro x y _ _ hx' hy'; rw [map_add, hx', hy', add_zero]
    · intro r x _ hx'; rw [smul_eq_mul, map_mul, hx', mul_zero]
  -- Factor `f` through `DiagQ k m = GLHopf k (Fin m) ⧸ diagIdeal k m ≃ₐc[k] DiagHopf k (DiagM m)`!
  let fDAlg : DiagQ k m →ₐ[k] A := Ideal.Quotient.liftₐ (diagIdeal k m) f.toAlgHom hf_diag
  let fD : DiagQ k m →ₐc[k] A :=
    { __ := fDAlg
      map_smul' := fun r x => map_smul fDAlg r x
      counit_comp := by
        apply LinearMap.ext; intro x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Coalgebra.counit (R := k) (f y) = Coalgebra.counit (R := k) (Ideal.Quotient.mk _ y)
        rw [Bialgebra.Quotient.counit_mk]
        exact LinearMap.congr_fun f.counit_comp y
      map_comp_comul := by
        apply LinearMap.ext; intro x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        change (TensorProduct.map fDAlg.toLinearMap fDAlg.toLinearMap)
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk _ y)) =
          Coalgebra.comul (R := k) (f y)
        rw [Bialgebra.Quotient.comul_mk]
        have hm : (TensorProduct.map fDAlg.toLinearMap fDAlg.toLinearMap) ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k (diagIdeal k m)).toLinearMap
                (Ideal.Quotient.mkₐ k (diagIdeal k m)).toLinearMap =
            TensorProduct.map f.toAlgHom.toLinearMap f.toAlgHom.toLinearMap := by
          apply TensorProduct.ext'; intro a b; rfl
        have h1 := LinearMap.congr_fun hm (Coalgebra.comul (R := k) y)
        exact h1.trans (LinearMap.congr_fun f.map_comp_comul y) }
  let gB : DiagHopf k (DiagM.{u} m) →ₐc[k] A := fD.comp (diagBialgEquiv k m).symm.toBialgHom
  have hgB_surj : Function.Surjective gB := by
    intro a
    obtain ⟨y, rfl⟩ := hf_surj a
    refine ⟨diagBialgEquiv k m (Ideal.Quotient.mk (diagIdeal k m) y), ?_⟩
    change fD ((diagBialgEquiv k m).symm (diagBialgEquiv k m (Ideal.Quotient.mk _ y))) = f y
    rw [BialgEquiv.symm_apply_apply]; rfl
  let J : Ideal (DiagHopf k (DiagM.{u} m)) := RingHom.ker gB.toAlgHom.toRingHom
  have : J.IsHopfIdeal k := isHopfIdeal_ker_bialgHom gB
  let eQA : (DiagHopf k (DiagM.{u} m) ⧸ J) ≃ₐc[k] A := by
    let lAlg : (DiagHopf k (DiagM.{u} m) ⧸ J) →ₐ[k] A :=
      Ideal.Quotient.liftₐ J gB.toAlgHom (fun _ hx => hx)
    have hl_bij : Function.Bijective lAlg := by
      refine ⟨fun x y hxy => ?_, fun a => ?_⟩
      · obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply Ideal.Quotient.eq.mpr
        change gB (u - v) = 0
        rw [map_sub, sub_eq_zero]; exact hxy
      · obtain ⟨u, rfl⟩ := hgB_surj a
        exact ⟨Ideal.Quotient.mk J u, rfl⟩
    exact BialgEquiv.ofAlgEquiv (AlgEquiv.ofBijective lAlg hl_bij)
      (by
        apply Ideal.Quotient.algHom_ext k
        apply AlgHom.ext; intro x
        change Coalgebra.counit (R := k) (gB x) = Coalgebra.counit (R := k) (Ideal.Quotient.mk J x)
        rw [Bialgebra.Quotient.counit_mk]
        exact LinearMap.congr_fun gB.counit_comp x)
      (by
        apply Ideal.Quotient.algHom_ext k
        apply AlgHom.ext; intro x
        change (Algebra.TensorProduct.map lAlg lAlg)
            (Coalgebra.comul (R := k) (Ideal.Quotient.mk J x)) =
          Coalgebra.comul (R := k) (gB x)
        rw [Bialgebra.Quotient.comul_mk]
        have hm : (Algebra.TensorProduct.map lAlg lAlg).toLinearMap ∘ₗ
              TensorProduct.map (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ k J).toLinearMap =
            TensorProduct.map gB.toAlgHom.toLinearMap gB.toAlgHom.toLinearMap := by
          apply TensorProduct.ext'; intro a b; rfl
        exact (LinearMap.congr_fun hm (Coalgebra.comul (R := k) x)).trans
          (LinearMap.congr_fun gB.map_comp_comul x))
  let N := diagIdealSubgroup (k := k) J
  have hfgM : AddGroup.FG (DiagM.{u} m) :=
    AddGroup.fg_of_surjective (f := (AddEquiv.ulift : DiagM.{u} m ≃+ (Fin m → ℤ)).symm.toAddMonoidHom)
      (AddEquiv.ulift : DiagM.{u} m ≃+ (Fin m → ℤ)).symm.surjective
  have hfgQ : AddGroup.FG (DiagM.{u} m ⧸ N) :=
    AddGroup.fg_of_surjective (f := QuotientAddGroup.mk' N) QuotientAddGroup.mk_surjective
  exact ⟨DiagM.{u} m ⧸ N, inferInstance, hfgQ,
    ⟨eQA.symm.trans (diagHopf_quot_bialgEquiv J)⟩⟩

/-- **Characterization of split tori over `k = k̄`**: a connected smooth (`IsDomain`, `FiniteType`)
commutative affine group scheme over `k = k̄` whose `k`-points are all semisimple is a split torus! -/
theorem isSplitTorus_of_comm_connected_semisimple {k A : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    (hcomm : ∀ g h : WithConv (A →ₐ[k] k), g * h = h * g)
    (hss : ∀ g : WithConv (A →ₐ[k] k), IsSemisimplePoint g) :
    IsSplitTorus k ((Spec ↧A).asOver (Spec ↧k)) := by
  obtain ⟨Q, _, _, ⟨eB⟩⟩ := exists_diagHopf_bialgEquiv_of_comm_semisimple (k := k) (A := A) hcomm hss
  have : IsDomain (DiagHopf k Q) :=
    MulEquiv.isDomain A eB.toAlgEquiv.toRingEquiv.symm.toMulEquiv
  have : Module.IsTorsionFree ℤ Q := isTorsionFree_of_isDomain_diagHopf (k := k)
  obtain ⟨r, eT, hT⟩ := isSplitTorus_diagScheme_of_fg_torsionFree (k := k) (Q := Q)
  let eHopf : CommHopfAlgCat.of k A ≅ CommHopfAlgCat.of k (DiagHopf k Q) :=
    CommHopfAlgCat.isoMk eB
  let eA : ((Spec ↧A).asOver (Spec ↧k)) ≅ DiagScheme k Q :=
    { hom := hopfSpecHom k eHopf.inv
      inv := hopfSpecHom k eHopf.hom
      hom_inv_id := by
        change ((hopfSpec ↧k).map eHopf.inv.op ≫ (hopfSpec ↧k).map eHopf.hom.op).hom.hom = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id,
          CategoryTheory.Functor.map_id]; rfl
      inv_hom_id := by
        change ((hopfSpec ↧k).map eHopf.hom.op ≫ (hopfSpec ↧k).map eHopf.inv.op).hom.hom = 𝟙 _
        rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id,
          CategoryTheory.Functor.map_id]; rfl }
  have hAmon : IsMonHom eA.hom := by dsimp [eA]; infer_instance
  have hTmon : IsMonHom eT.hom := hT
  exact ⟨r, eA ≪≫ eT, by change IsMonHom (eA.hom ≫ eT.hom); infer_instance⟩

end ToriAndSplitTori

/-! ### 3. Jordan Decomposition of Smooth Commutative Algebraic Groups (`C ≅ C_s × C_u`) -/

section CommutativeDecomposition

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Jordan–Chevalley commutes with inversion: `(g⁻¹)_s = g_s⁻¹` and `(g⁻¹)_u = g_u⁻¹`. -/
theorem jordan_inv {A : Type u} [CommRing A] [HopfAlgebra k A]
    (g : WithConv (A →ₐ[k] k)) :
    jordanSemisimple g⁻¹ = (jordanSemisimple g)⁻¹ ∧
    jordanUnipotent g⁻¹ = (jordanUnipotent g)⁻¹ := by
  have h1 := jordan_mul_of_commute (Commute.inv_right (Commute.refl g))
  have hs1 : jordanSemisimple (1 : WithConv (A →ₐ[k] k)) = 1 := isSemisimplePoint_one.symm
  have hu1 : jordanUnipotent (1 : WithConv (A →ₐ[k] k)) = 1 := isUnipotentPoint_one.symm
  have hgs := h1.1
  have hgu := h1.2
  rw [mul_inv_cancel, hs1] at hgs
  rw [mul_inv_cancel, hu1] at hgu
  exact ⟨eq_inv_of_mul_eq_one_right hgs.symm, eq_inv_of_mul_eq_one_right hgu.symm⟩

/-- **Simultaneous diagonalization + Kolchin upper-unitriangularization**: given a commuting set
`S_ss` of semisimple automorphisms and a submonoid `S_u` of unipotent automorphisms commuting with
`S_ss` on a finite-dimensional vector space `V` over `k = k̄`, there is a basis `b` of `V` in which
every `s ∈ S_ss` is diagonal and every `u ∈ S_u` is upper unitriangular! -/
theorem exists_simultaneous_block_jordan_basis {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (S_ss : Set (V ≃ₗ[k] V)) (S_u : Set (V ≃ₗ[k] V))
    (hss : ∀ s ∈ S_ss, IsSemisimpleElem s)
    (hss_comm : ∀ s₁ ∈ S_ss, ∀ s₂ ∈ S_ss, Commute s₁ s₂)
    (hu_mul : ∀ u₁ ∈ S_u, ∀ u₂ ∈ S_u, u₁ * u₂ ∈ S_u)
    (hu_unip : ∀ u ∈ S_u, IsUnipotentElem u)
    (hsu_comm : ∀ s ∈ S_ss, ∀ u ∈ S_u, Commute s u) :
    ∃ b : Module.Basis (Fin (Module.finrank k V)) k V,
      (∀ s ∈ S_ss, ∀ i j, i ≠ j → LinearMap.toMatrix b b s.toLinearMap i j = 0) ∧
      (∀ u ∈ S_u, (∀ i, LinearMap.toMatrix b b u.toLinearMap i i = 1) ∧
        (∀ i j, j < i → LinearMap.toMatrix b b u.toLinearMap i j = 0)) := by
  classical
  suffices h : ∀ (d : ℕ) (V : Type _) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      Module.finrank k V = d →
      ∀ (S_ss S_u : Set (V ≃ₗ[k] V)),
        (∀ s ∈ S_ss, IsSemisimpleElem s) →
        (∀ s₁ ∈ S_ss, ∀ s₂ ∈ S_ss, Commute s₁ s₂) →
        (∀ u₁ ∈ S_u, ∀ u₂ ∈ S_u, u₁ * u₂ ∈ S_u) →
        (∀ u ∈ S_u, IsUnipotentElem u) →
        (∀ s ∈ S_ss, ∀ u ∈ S_u, Commute s u) →
        ∃ b : Module.Basis (Fin d) k V,
          (∀ s ∈ S_ss, ∀ i j, i ≠ j → LinearMap.toMatrix b b s.toLinearMap i j = 0) ∧
          (∀ u ∈ S_u, (∀ i, LinearMap.toMatrix b b u.toLinearMap i i = 1) ∧
            (∀ i j, j < i → LinearMap.toMatrix b b u.toLinearMap i j = 0)) by
    exact h (Module.finrank k V) V rfl S_ss S_u hss hss_comm hu_mul hu_unip hsu_comm
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd S_ss S_u hss hss_comm hu_mul hu_unip hsu_comm
    -- Case 1: every `s ∈ S_ss` acts as a scalar on `V`!
    by_cases hscal : ∀ s ∈ S_ss, ∃ c : k, ∀ v : V, s v = c • v
    · obtain ⟨b0, hb0⟩ := kolchin_upperUnitriangular_basis S_u hu_mul hu_unip
      let b : Module.Basis (Fin d) k V := b0.reindex (finCongr hd)
      refine ⟨b, ?_, ?_⟩
      · intro s hs i j hij
        obtain ⟨c, hc⟩ := hscal s hs
        rw [LinearMap.toMatrix_apply]
        change b.repr (s (b j)) i = 0
        rw [hc, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hij,
          smul_zero]
      · intro u hu
        have h1 := hb0 u hu
        have hmat : ∀ i j : Fin d, LinearMap.toMatrix b b u.toLinearMap i j =
            LinearMap.toMatrix b0 b0 u.toLinearMap ((finCongr hd).symm i) ((finCongr hd).symm j) := by
          intro i j
          simp [b, LinearMap.toMatrix_apply]
        refine ⟨fun i => by rw [hmat]; exact h1.1 _, fun i j hij => by
          rw [hmat]; exact h1.2 _ _ hij⟩
    -- Case 2: some `s₀ ∈ S_ss` is NOT a scalar → split `V = W₁ ⊕ W₂` into `s₀`-invariant pieces!
    · push Not at hscal
      obtain ⟨s₀, hs₀S, hs₀_not_scal⟩ := hscal
      have hnt : Nontrivial V := by
        by_contra hnot
        rw [not_nontrivial_iff_subsingleton] at hnot
        obtain ⟨v, hv⟩ := hs₀_not_scal 0
        exact hv (Subsingleton.elim _ _)
      let f₀ : Module.End k V := s₀.toLinearMap
      have hspan : (⨆ lam : k, f₀.eigenspace lam) = ⊤ := (hss s₀ hs₀S).iSup_eigenspace_eq_top
      obtain ⟨lam₀, hlam₀_bot⟩ : ∃ lam₀ : k, f₀.eigenspace lam₀ ≠ ⊥ := by
        by_contra hall; push Not at hall
        have htop : (⊤ : Submodule k V) = ⊥ := by
          rw [← hspan]; exact iSup_eq_bot.mpr hall
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        exact hv ((Submodule.mem_bot k).mp (htop ▸ Submodule.mem_top))
      have hlam₀_top : f₀.eigenspace lam₀ ≠ ⊤ := by
        intro htop
        obtain ⟨v, hv⟩ := hs₀_not_scal lam₀
        have hv_mem : v ∈ f₀.eigenspace lam₀ := htop.symm ▸ Submodule.mem_top
        exact hv (Module.End.mem_eigenspace_iff.mp hv_mem)
      let W₁ : Submodule k V := f₀.eigenspace lam₀
      let W₂ : Submodule k V := ⨆ (lam : k) (_ : lam ≠ lam₀), f₀.eigenspace lam
      have hcompl : IsCompl W₁ W₂ := by
        rw [isCompl_iff]
        refine ⟨?_, ?_⟩
        · rw [disjoint_iff, eq_bot_iff]
          intro v ⟨hv1, hv2⟩
          exact (f₀.eigenspaces_iSupIndep lam₀).le_bot ⟨hv1, hv2⟩
        · rw [codisjoint_iff, eq_top_iff, ← hspan]
          refine iSup_le fun lam => ?_
          by_cases hlam : lam = lam₀
          · subst hlam; exact le_sup_left
          · exact le_trans (le_iSup₂ (f := fun lam (_ : lam ≠ lam₀) => f₀.eigenspace lam) lam hlam) le_sup_right
      have hsum_dim : Module.finrank k W₁ + Module.finrank k W₂ = d := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
        rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hd] at h
        exact h.symm
      have hd₁_pos : 0 < Module.finrank k W₁ := by
        by_contra h0; push Not at h0
        exact hlam₀_bot ((Submodule.finrank_eq_zero).mp (Nat.eq_zero_of_le_zero h0))
      have hW₂_bot : W₂ ≠ ⊥ := by
        intro hbot
        have htop : W₁ = ⊤ := by rw [← sup_bot_eq W₁, ← hbot, hcompl.sup_eq_top]
        exact hlam₀_top htop
      have hd₂_pos : 0 < Module.finrank k W₂ := by
        by_contra h0; push Not at h0
        exact hW₂_bot ((Submodule.finrank_eq_zero).mp (Nat.eq_zero_of_le_zero h0))
      -- Helper: any `g : V ≃ₗ[k] V` commuting with `s₀` restricts to `W₁` and `W₂`!
      have hinv_W₁ : ∀ g : V ≃ₗ[k] V, Commute s₀ g → ∀ v ∈ W₁, g v ∈ W₁ := by
        intro g hcg v hv
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        have hc := LinearEquiv.congr_fun hcg v
        simp only [mul_apply_eq_comp] at hc
        change s₀ (g v) = lam₀ • g v
        rw [hc]
        change g (f₀ v) = lam₀ • g v
        rw [hv, map_smul]
      have hinv_W₂ : ∀ g : V ≃ₗ[k] V, Commute s₀ g → ∀ v ∈ W₂, g v ∈ W₂ := by
        intro g hcg v hv
        have hle : W₂ ≤ W₂.comap g.toLinearMap := by
          refine iSup₂_le fun lam hlam => ?_
          intro x hx
          change g x ∈ W₂
          refine Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem hlam ?_)
          rw [Module.End.mem_eigenspace_iff] at hx ⊢
          have hc := LinearEquiv.congr_fun hcg x
          simp only [mul_apply_eq_comp] at hc
          change s₀ (g x) = lam • g x
          rw [hc]
          change g (f₀ x) = lam • g x
          rw [hx, map_smul]
        exact hle hv
      let resW (W : Submodule k V) (g : V ≃ₗ[k] V) (h1 : ∀ v ∈ W, g v ∈ W)
          (h2 : ∀ v ∈ W, g.symm v ∈ W) : W ≃ₗ[k] W :=
        LinearEquiv.ofLinearMap
          (g.toLinearMap.restrict h1) (g.symm.toLinearMap.restrict h2)
          (by ext ⟨v, hv⟩; simp) (by ext ⟨v, hv⟩; simp)
      have hres_ss : ∀ (W : Submodule k V) (g : V ≃ₗ[k] V) h1 h2,
          IsSemisimpleElem g → IsSemisimpleElem (resW W g h1 h2) := by
        intro W g h1 h2 hg
        exact hg.restrict (fun x hx => h1 x hx)
      have hres_unip : ∀ (W : Submodule k V) (g : V ≃ₗ[k] V) h1 h2,
          IsUnipotentElem g → IsUnipotentElem (resW W g h1 h2) := by
        intro W g h1 h2 ⟨m, hm⟩
        refine ⟨m, ?_⟩
        ext ⟨w, hw⟩
        have hpow : ∀ r : ℕ, ((((resW W g h1 h2).toLinearMap - 1) ^ r) ⟨w, hw⟩ : V) =
            ((g.toLinearMap - 1) ^ r) w := by
          intro r; induction r with
          | zero => rfl
          | succ r ihr =>
            rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
            change g (((((resW W g h1 h2).toLinearMap - 1) ^ r) ⟨w, hw⟩ : V)) -
                ((((resW W g h1 h2).toLinearMap - 1) ^ r) ⟨w, hw⟩ : V) =
              g (((g.toLinearMap - 1) ^ r) w) - ((g.toLinearMap - 1) ^ r) w
            rw [ihr]
        change ((((resW W g h1 h2).toLinearMap - 1) ^ m) ⟨w, hw⟩ : V) = 0
        rw [hpow, hm, LinearMap.zero_apply]
      let S₁_ss : Set (W₁ ≃ₗ[k] W₁) := {f | ∃ (s : V ≃ₗ[k] V) (hs : s ∈ S_ss),
        f = resW W₁ s (hinv_W₁ s (hss_comm s₀ hs₀S s hs))
          (hinv_W₁ s⁻¹ (hss_comm s₀ hs₀S s hs).inv_right)}
      let S₁_u : Set (W₁ ≃ₗ[k] W₁) := {f | ∃ (u : V ≃ₗ[k] V) (hu : u ∈ S_u),
        f = resW W₁ u (hinv_W₁ u (hsu_comm s₀ hs₀S u hu))
          (hinv_W₁ u⁻¹ (hsu_comm s₀ hs₀S u hu).inv_right)}
      let S₂_ss : Set (W₂ ≃ₗ[k] W₂) := {f | ∃ (s : V ≃ₗ[k] V) (hs : s ∈ S_ss),
        f = resW W₂ s (hinv_W₂ s (hss_comm s₀ hs₀S s hs))
          (hinv_W₂ s⁻¹ (hss_comm s₀ hs₀S s hs).inv_right)}
      let S₂_u : Set (W₂ ≃ₗ[k] W₂) := {f | ∃ (u : V ≃ₗ[k] V) (hu : u ∈ S_u),
        f = resW W₂ u (hinv_W₂ u (hsu_comm s₀ hs₀S u hu))
          (hinv_W₂ u⁻¹ (hsu_comm s₀ hs₀S u hu).inv_right)}
      obtain ⟨b₁, hb₁_ss, hb₁_u⟩ := ih (Module.finrank k W₁) (by omega) W₁ rfl S₁_ss S₁_u
        (by rintro _ ⟨s, hs, rfl⟩; exact hres_ss W₁ s _ _ (hss s hs))
        (by rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩; ext ⟨v, hv⟩
            exact LinearEquiv.congr_fun (hss_comm s₁ hs₁ s₂ hs₂) v)
        (by rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
            exact ⟨u₁ * u₂, hu_mul u₁ hu₁ u₂ hu₂, by ext ⟨v, hv⟩; rfl⟩)
        (by rintro _ ⟨u, hu, rfl⟩; exact hres_unip W₁ u _ _ (hu_unip u hu))
        (by rintro _ ⟨s, hs, rfl⟩ _ ⟨u, hu, rfl⟩; ext ⟨v, hv⟩
            exact LinearEquiv.congr_fun (hsu_comm s hs u hu) v)
      obtain ⟨b₂, hb₂_ss, hb₂_u⟩ := ih (Module.finrank k W₂) (by omega) W₂ rfl S₂_ss S₂_u
        (by rintro _ ⟨s, hs, rfl⟩; exact hres_ss W₂ s _ _ (hss s hs))
        (by rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩; ext ⟨v, hv⟩
            exact LinearEquiv.congr_fun (hss_comm s₁ hs₁ s₂ hs₂) v)
        (by rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
            exact ⟨u₁ * u₂, hu_mul u₁ hu₁ u₂ hu₂, by ext ⟨v, hv⟩; rfl⟩)
        (by rintro _ ⟨u, hu, rfl⟩; exact hres_unip W₂ u _ _ (hu_unip u hu))
        (by rintro _ ⟨s, hs, rfl⟩ _ ⟨u, hu, rfl⟩; ext ⟨v, hv⟩
            exact LinearEquiv.congr_fun (hsu_comm s hs u hu) v)
      -- Concatenate `b₁` (on `W₁`) and `b₂` (on `W₂`) via `W₁ × W₂ ≃ₗ[k] V`!
      let eProd : (W₁ × W₂) ≃ₗ[k] V := Submodule.prodEquivOfIsCompl W₁ W₂ hcompl
      let eIdx : Fin (Module.finrank k W₁) ⊕ Fin (Module.finrank k W₂) ≃ Fin d :=
        finSumFinEquiv.trans (finCongr hsum_dim)
      let b : Module.Basis (Fin d) k V := ((b₁.prod b₂).map eProd).reindex eIdx
      have hb_inl : ∀ i : Fin (Module.finrank k W₁), b (eIdx (Sum.inl i)) = (b₁ i : V) := by
        intro i; simp [b, eProd]
      have hb_inr : ∀ j : Fin (Module.finrank k W₂), b (eIdx (Sum.inr j)) = (b₂ j : V) := by
        intro j; simp [b, eProd]
      have hrepr_inl : ∀ (x : W₁) (idx : Fin d), b.repr (x : V) idx =
          match eIdx.symm idx with
          | Sum.inl i => b₁.repr x i
          | Sum.inr _ => 0 := by
        intro x idx
        have hx : eProd (x, (0 : W₂)) = (x : V) := by simp [eProd]
        rw [← hx]
        simp only [b, Module.Basis.repr_reindex_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
          LinearEquiv.symm_apply_apply]
        cases h : eIdx.symm idx with
        | inl i => simp [Module.Basis.prod_repr_inl]
        | inr j => simp [Module.Basis.prod_repr_inr]
      have hrepr_inr : ∀ (y : W₂) (idx : Fin d), b.repr (y : V) idx =
          match eIdx.symm idx with
          | Sum.inl _ => 0
          | Sum.inr j => b₂.repr y j := by
        intro y idx
        have hy : eProd ((0 : W₁), y) = (y : V) := by simp [eProd]
        rw [← hy]
        simp only [b, Module.Basis.repr_reindex_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
          LinearEquiv.symm_apply_apply]
        cases h : eIdx.symm idx with
        | inl i => simp [Module.Basis.prod_repr_inl]
        | inr j => simp [Module.Basis.prod_repr_inr]
      refine ⟨b, ?_, ?_⟩
      · intro s hs i j hij
        rw [LinearMap.toMatrix_apply]
        cases hj : eIdx.symm j with
        | inl j₁ =>
          have hj' : j = eIdx (Sum.inl j₁) := (Equiv.symm_apply_eq eIdx).mp hj
          rw [hj', hb_inl]
          let s₁ := resW W₁ s (hinv_W₁ s (hss_comm s₀ hs₀S s hs))
            (hinv_W₁ s⁻¹ (hss_comm s₀ hs₀S s hs).inv_right)
          have hval : s (b₁ j₁ : V) = (s₁ (b₁ j₁) : V) := rfl
          change b.repr (s (b₁ j₁ : V)) i = 0
          rw [hval, hrepr_inl]
          cases hi : eIdx.symm i with
          | inl i₁ =>
            have hne : i₁ ≠ j₁ := fun h => hij (by
              have hi' : i = eIdx (Sum.inl i₁) := (Equiv.symm_apply_eq eIdx).mp hi
              rw [hi', hj', h])
            have := hb₁_ss s₁ ⟨s, hs, rfl⟩ i₁ j₁ hne
            rwa [LinearMap.toMatrix_apply] at this
          | inr _ => rfl
        | inr j₂ =>
          have hj' : j = eIdx (Sum.inr j₂) := (Equiv.symm_apply_eq eIdx).mp hj
          rw [hj', hb_inr]
          let s₂ := resW W₂ s (hinv_W₂ s (hss_comm s₀ hs₀S s hs))
            (hinv_W₂ s⁻¹ (hss_comm s₀ hs₀S s hs).inv_right)
          have hval : s (b₂ j₂ : V) = (s₂ (b₂ j₂) : V) := rfl
          change b.repr (s (b₂ j₂ : V)) i = 0
          rw [hval, hrepr_inr]
          cases hi : eIdx.symm i with
          | inl _ => rfl
          | inr i₂ =>
            have hne : i₂ ≠ j₂ := fun h => hij (by
              have hi' : i = eIdx (Sum.inr i₂) := (Equiv.symm_apply_eq eIdx).mp hi
              rw [hi', hj', h])
            have := hb₂_ss s₂ ⟨s, hs, rfl⟩ i₂ j₂ hne
            rwa [LinearMap.toMatrix_apply] at this
      · intro u hu
        let u₁ := resW W₁ u (hinv_W₁ u (hsu_comm s₀ hs₀S u hu))
          (hinv_W₁ u⁻¹ (hsu_comm s₀ hs₀S u hu).inv_right)
        let u₂ := resW W₂ u (hinv_W₂ u (hsu_comm s₀ hs₀S u hu))
          (hinv_W₂ u⁻¹ (hsu_comm s₀ hs₀S u hu).inv_right)
        have h1 := hb₁_u u₁ ⟨u, hu, rfl⟩
        have h2 := hb₂_u u₂ ⟨u, hu, rfl⟩
        constructor
        · intro i
          rw [LinearMap.toMatrix_apply]
          cases hi : eIdx.symm i with
          | inl i₁ =>
            have hi' : i = eIdx (Sum.inl i₁) := (Equiv.symm_apply_eq eIdx).mp hi
            change b.repr (u (b i)) i = 1
            rw [hi', hb_inl]
            have hval : u (b₁ i₁ : V) = (u₁ (b₁ i₁) : V) := rfl
            rw [hval, hrepr_inl, ← hi', hi]
            have := h1.1 i₁; rwa [LinearMap.toMatrix_apply] at this
          | inr i₂ =>
            have hi' : i = eIdx (Sum.inr i₂) := (Equiv.symm_apply_eq eIdx).mp hi
            change b.repr (u (b i)) i = 1
            rw [hi', hb_inr]
            have hval : u (b₂ i₂ : V) = (u₂ (b₂ i₂) : V) := rfl
            rw [hval, hrepr_inr, ← hi', hi]
            have := h2.1 i₂; rwa [LinearMap.toMatrix_apply] at this
        · intro i j hij
          rw [LinearMap.toMatrix_apply]
          cases hj : eIdx.symm j with
          | inl j₁ =>
            have hj' : j = eIdx (Sum.inl j₁) := (Equiv.symm_apply_eq eIdx).mp hj
            change b.repr (u (b j)) i = 0
            rw [hj', hb_inl]
            have hval : u (b₁ j₁ : V) = (u₁ (b₁ j₁) : V) := rfl
            rw [hval, hrepr_inl]
            cases hi : eIdx.symm i with
            | inl i₁ =>
              have hi' : i = eIdx (Sum.inl i₁) := (Equiv.symm_apply_eq eIdx).mp hi
              have hlt : j₁ < i₁ := by
                have hvi : i.1 = i₁.1 := by simp [hi', eIdx]
                have hvj : j.1 = j₁.1 := by simp [hj', eIdx]
                exact Fin.lt_def.mpr (by omega)
              have := h1.2 i₁ j₁ hlt; rwa [LinearMap.toMatrix_apply] at this
            | inr _ => rfl
          | inr j₂ =>
            have hj' : j = eIdx (Sum.inr j₂) := (Equiv.symm_apply_eq eIdx).mp hj
            change b.repr (u (b j)) i = 0
            rw [hj', hb_inr]
            have hval : u (b₂ j₂ : V) = (u₂ (b₂ j₂) : V) := rfl
            rw [hval, hrepr_inr]
            cases hi : eIdx.symm i with
            | inl _ => rfl
            | inr i₂ =>
              have hi' : i = eIdx (Sum.inr i₂) := (Equiv.symm_apply_eq eIdx).mp hi
              have hlt : j₂ < i₂ := by
                have hvi : i.1 = Module.finrank k W₁ + i₂.1 := by simp [hi', eIdx]
                have hvj : j.1 = Module.finrank k W₁ + j₂.1 := by simp [hj', eIdx]
                exact Fin.lt_def.mpr (by omega)
              have := h2.2 i₂ j₂ hlt; rwa [LinearMap.toMatrix_apply] at this

/-- **Jordan decomposition of smooth commutative affine algebraic groups**: for any smooth
(reduced, finite-type) commutative affine group scheme `G = Spec A` over `k = k̄`, there exists
a `k`-bialgebra endomorphism `π_s : A →ₐc[k] A` inducing `g ↦ g_s` on `G(k)`, and:
- `G_s = zariskiClosure {g | IsSemisimplePoint g}` is smooth diagonalisable (a split torus if
  `IsDomain A`),
- `G_u = zariskiClosure {g | IsUnipotentPoint g}` is smooth unipotent (connected if `IsDomain A`),
- `G(k) = G_s(k) × G_u(k)` and `A ≃ₐc[k] (A / I_s) ⊗[k] (A / I_u)`! -/
theorem comm_semisimple_unipotent_decomp {A : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [_root_.IsReduced A]
    (hcomm : ∀ g h : WithConv (A →ₐ[k] k), g * h = h * g) :
    ∃ (πs πu : A →ₐc[k] A),
      (∀ g : WithConv (A →ₐ[k] k), WithConv.toConv (g.ofConv.comp πs.toAlgHom) = jordanSemisimple g) ∧
      (∀ g : WithConv (A →ₐ[k] k), WithConv.toConv (g.ofConv.comp πu.toAlgHom) = jordanUnipotent g) ∧
      let Is := RingHom.ker πs.toAlgHom.toRingHom
      let Iu := RingHom.ker πu.toAlgHom.toRingHom
      have : Is.IsHopfIdeal k := isHopfIdeal_ker_bialgHom πs
      have : Iu.IsHopfIdeal k := isHopfIdeal_ker_bialgHom πu
      _root_.IsReduced (A ⧸ Is) ∧ _root_.IsReduced (A ⧸ Iu) ∧
      (∃ (Q : Type u) (_ : AddCommGroup Q) (_ : AddGroup.FG Q),
        Nonempty ((A ⧸ Is) ≃ₐc[k] DiagHopf k Q)) ∧
      IsUnipotent k ((Spec ↧(A ⧸ Iu)).asOver (Spec ↧k)) ∧
      Nonempty (A ≃ₐc[k] (A ⧸ Is) ⊗[k] (A ⧸ Iu)) := by
  classical
  -- Step 1: Embed `G = Spec A` into `GL_m` in a simultaneous block-Jordan basis!
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨W, hWfin, hSW⟩ := (regularComodule k A).exists_fg_subcomodule_containing S
  let m : ℕ := Module.finrank k W.toSubmodule
  let S_ss : Set (W.toSubmodule ≃ₗ[k] W.toSubmodule) :=
    Set.range fun g : WithConv (A →ₐ[k] k) => W.toComodule.toAutHom (jordanSemisimple g)
  let S_u : Set (W.toSubmodule ≃ₗ[k] W.toSubmodule) :=
    Set.range fun g : WithConv (A →ₐ[k] k) => W.toComodule.toAutHom (jordanUnipotent g)
  obtain ⟨b, hb_ss, hb_u⟩ := exists_simultaneous_block_jordan_basis (k := k) S_ss S_u
    (by rintro _ ⟨g, rfl⟩; exact (jordan_comodule W.toComodule g).1)
    (by rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
        have hc := (jordan_commute_of_commute (jordan_commute_of_commute (hcomm g₁ g₂)).1.symm).1.symm
        rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hc.eq])
    (by rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
        exact ⟨g₁ * g₂, by dsimp only; rw [← map_mul, (jordan_mul_of_commute (hcomm g₁ g₂)).2]⟩)
    (by rintro _ ⟨g, rfl⟩; exact (jordan_comodule W.toComodule g).2.1)
    (by rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
        have hc := (jordan_commute_of_commute (jordan_commute_of_commute (hcomm g₁ g₂)).1.symm).2.symm
        rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hc.eq])
  let f : GLHopf k (Fin m) →ₐc[k] A := W.toComodule.glBialgHom b
  have hf_surj : Function.Surjective f := by
    have hWmem : ∀ w : W.toSubmodule, w.1 ∈ f.toAlgHom.range := by
      intro w
      have hbj : ∀ j : Fin m, (b j).1 ∈ f.toAlgHom.range := by
        intro j
        have hco := W.toComodule_coact (b j)
        rw [W.toComodule.coact_basis b j, map_sum] at hco
        have hlc := congrArg (TensorProduct.lid k A).toLinearMap
          (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := A)) (b j).1)
        simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe,
          TensorProduct.lid_tmul, one_smul] at hlc
        have hco' : Coalgebra.comul (R := k) (b j).1 =
            ∑ i : Fin m, (b i).1 ⊗ₜ[k] W.toComodule.matrixCoeff b i j := by
          simpa [regularComodule] using hco.symm
        rw [hco', map_sum, map_sum] at hlc
        rw [← hlc]
        refine Subalgebra.sum_mem _ fun i _ => ?_
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
        refine Subalgebra.smul_mem _ ?_ _
        exact ⟨glX k (Fin m) i j, W.toComodule.glBialgHom_glX b i j⟩
      have hw1 : w.1 = ∑ j : Fin m, b.repr w j • (b j).1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (b.sum_repr w).symm
      rw [hw1]
      exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (hbj j) _
    have htop : (⊤ : Subalgebra k A) ≤ f.toAlgHom.range := by
      rw [← hS, Algebra.adjoin_le_iff]
      intro s hs; exact hWmem ⟨s, hSW _ hs⟩
    intro a; exact htop trivial
  have hmat : ∀ (g : WithConv (A →ₐ[k] k)) (i j : Fin m),
      g.ofConv (f (glX k (Fin m) i j)) =
        LinearMap.toMatrix b b (W.toComodule.toAutHom g).toLinearMap i j := by
    intro g i j
    rw [W.toComodule.glBialgHom_glX, LinearMap.toMatrix_apply]
    change g.ofConv (W.toComodule.matrixCoeff b i j) =
      b.repr ((TensorProduct.rid k W.toSubmodule)
        (g.ofConv.toLinearMap.lTensor W.toSubmodule (W.toComodule.coact (b j)))) i
    rw [W.toComodule.coact_basis b j, map_sum, map_sum, map_sum]
    simp [TensorProduct.rid_tmul, b.repr_self, Finsupp.single_apply]
  -- Every `ρ(g) = ρ(g_s) * ρ(g_u)` is upper triangular with diagonal `ρ(g_s)`!
  have hmat_mul : ∀ (g : WithConv (A →ₐ[k] k)) (i j : Fin m),
      g.ofConv (f (glX k (Fin m) i j)) =
        (jordanSemisimple g).ofConv (f (glX k (Fin m) i i)) *
          (jordanUnipotent g).ofConv (f (glX k (Fin m) i j)) := by
    intro g i j
    have heq := (jordan_comodule W.toComodule g).2.2.2
    have hM := congrArg (fun E => LinearMap.toMatrixAlgEquiv b E.toLinearMap i j) heq
    change LinearMap.toMatrixAlgEquiv b (W.toComodule.toAutHom g).toLinearMap i j =
      LinearMap.toMatrixAlgEquiv b
        ((W.toComodule.toAutHom (jordanSemisimple g)).toLinearMap *
          (W.toComodule.toAutHom (jordanUnipotent g)).toLinearMap) i j at hM
    rw [map_mul] at hM
    change LinearMap.toMatrix b b (W.toComodule.toAutHom g).toLinearMap i j =
      (LinearMap.toMatrix b b (W.toComodule.toAutHom (jordanSemisimple g)).toLinearMap *
        LinearMap.toMatrix b b (W.toComodule.toAutHom (jordanUnipotent g)).toLinearMap) i j at hM
    rw [hmat, hM, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [← hmat, ← hmat]
    · intro l _ hli
      rw [hb_ss _ ⟨g, rfl⟩ i l (Ne.symm hli), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Hence `f (glX i j) = 0` for `j < i`, and `g (f (glX i i)) = g_s (f (glX i i))`!
  have hf_low : ∀ i j : Fin m, j < i → f (glX k (Fin m) i j) = 0 := by
    intro i j hij
    apply (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A) (a := f (glX k (Fin m) i j)) ?_).eq_zero
    intro gAlg
    let g : WithConv (A →ₐ[k] k) := WithConv.toConv gAlg
    change g.ofConv (f (glX k (Fin m) i j)) = 0
    rw [hmat_mul g i j, hmat (jordanUnipotent g) i j, (hb_u _ ⟨g, rfl⟩).2 i j hij, mul_zero]
  have hgs_diag : ∀ (g : WithConv (A →ₐ[k] k)) (i j : Fin m),
      (jordanSemisimple g).ofConv (f (glX k (Fin m) i j)) =
        if i = j then g.ofConv (f (glX k (Fin m) i i)) else 0 := by
    intro g i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [hmat_mul g i i, hmat (jordanUnipotent g) i i, (hb_u _ ⟨g, rfl⟩).1 i, mul_one]
    · simp only [hij, ↓reduceIte]
      rw [hmat (jordanSemisimple g) i j, hb_ss _ ⟨g, rfl⟩ i j hij]
  -- Step 2: Prove `A` is cocommutative (since `G(k)` is abelian and `A` is reduced over `k = k̄`)!
  have hreduced_tensor : ∀ z : A ⊗[k] A,
      (∀ (g h : A →ₐ[k] k), (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _)) z = 0) →
      z = 0 := by
    intro z hz
    let bA := Module.Basis.ofVectorSpace k A
    obtain ⟨s, hs⟩ := eq_sum_tensorBasisCoord bA z
    rw [hs]
    refine Finset.sum_eq_zero fun i hi_mem => ?_
    have hcoeff0 : tensorBasisCoord bA i z = 0 := by
      apply (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A) (a := tensorBasisCoord bA i z) ?_).eq_zero
      intro g
      -- Apply `(TensorProduct.lid k A) ∘ (g.toLinearMap.rTensor A)` to `z`!
      let evG : A ⊗[k] A →ₗ[k] A := (TensorProduct.lid k A).toLinearMap ∘ₗ g.toLinearMap.rTensor A
      have hevG0 : evG z = 0 := by
        apply (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A) (a := evG z) ?_).eq_zero
        intro h
        have hcomp : h.toLinearMap ∘ₗ evG =
            (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _)).toLinearMap := by
          apply TensorProduct.ext'; intro a₁ a₂
          simp [evG, TensorProduct.lid_tmul, Algebra.TensorProduct.lift_tmul]
        have := LinearMap.congr_fun hcomp z
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at this
        rw [this, hz g h]
      have hsumG : ∑ j ∈ s, g (tensorBasisCoord bA j z) • bA j = 0 := by
        have h1 := congrArg evG hs
        rw [hevG0, map_sum] at h1
        simpa [evG, TensorProduct.lid_tmul] using h1.symm
      exact (linearIndependent_iff'.mp bA.linearIndependent) s (fun j => g (tensorBasisCoord bA j z))
        hsumG i hi_mem
    rw [hcoeff0, TensorProduct.zero_tmul]
  have hcocomm : Coalgebra.IsCocomm k A := by
    refine ⟨by
      apply LinearMap.ext; intro a
      have hdiff : TensorProduct.comm k A A (Coalgebra.comul (R := k) a) - Coalgebra.comul (R := k) a = 0 := by
        apply hreduced_tensor
        intro g h
        rw [map_sub, sub_eq_zero]
        have hgh := AlgHom.congr_fun (congrArg WithConv.ofConv (hcomm (WithConv.toConv g) (WithConv.toConv h))) a
        have hL : (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _))
            (TensorProduct.comm k A A (Coalgebra.comul (R := k) a)) =
            (WithConv.toConv h * WithConv.toConv g).ofConv a := by
          rw [AlgHom.convMul_def]
          have hm : (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _)).toLinearMap ∘ₗ
                (TensorProduct.comm k A A).toLinearMap =
              (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                (Algebra.TensorProduct.map h g).toLinearMap := by
            apply TensorProduct.ext'; intro x y
            simp [Algebra.TensorProduct.lift_tmul, mul_comm]
          exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)
        have hR : (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _))
            (Coalgebra.comul (R := k) a) =
            (WithConv.toConv g * WithConv.toConv h).ofConv a := by
          rw [AlgHom.convMul_def]
          have hm : (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _)).toLinearMap =
              (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                (Algebra.TensorProduct.map g h).toLinearMap := by
            apply TensorProduct.ext'; intro x y
            simp [Algebra.TensorProduct.lift_tmul]
          exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)
        rw [hL, hR, hgh]
      exact sub_eq_zero.mp hdiff⟩
  -- Step 3: Build `dHom : GLHopf k (Fin m) →ₐc[k] A` sending `glX i j ↦ δ_{ij} f(glX i i)`!
  let dMat : MatBialg k (Fin m) →ₐ[k] A :=
    MvPolynomial.aeval fun p : Fin m × Fin m => if p.1 = p.2 then f (glX k (Fin m) p.1 p.1) else 0
  have hdMat_det_eq : dMat (detPoly k (Fin m)) = ∏ i : Fin m, f (glX k (Fin m) i i) := by
    calc dMat (detPoly k (Fin m))
        = (dMat.toRingHom.mapMatrix (genericMatrix k (Fin m))).det := RingHom.map_det dMat.toRingHom _
      _ = (Matrix.diagonal fun i : Fin m => f (glX k (Fin m) i i)).det := by
          congr 1; ext i j; simp [genericMatrix, Matrix.diagonal_apply, dMat]
      _ = ∏ i : Fin m, f (glX k (Fin m) i i) := Matrix.det_diagonal
  have hf_det_eq : f (algebraMap (MatBialg k (Fin m)) (GLHopf k (Fin m)) (detPoly k (Fin m))) =
      ∏ i : Fin m, f (glX k (Fin m) i i) := by
    let fMat : MatBialg k (Fin m) →ₐ[k] A := f.toAlgHom.comp (IsScalarTower.toAlgHom k (MatBialg k (Fin m)) (GLHopf k (Fin m)))
    calc f (algebraMap (MatBialg k (Fin m)) (GLHopf k (Fin m)) (detPoly k (Fin m)))
        = fMat (detPoly k (Fin m)) := rfl
      _ = (fMat.toRingHom.mapMatrix (genericMatrix k (Fin m))).det := RingHom.map_det fMat.toRingHom _
      _ = ∏ i : Fin m, (fMat.toRingHom.mapMatrix (genericMatrix k (Fin m))) i i := by
          apply Matrix.det_of_isUpperTriangular
          intro i j hij
          change f (glX k (Fin m) i j) = 0
          exact hf_low i j hij
      _ = ∏ i : Fin m, f (glX k (Fin m) i i) := rfl
  have hdMat_unit : IsUnit (dMat (detPoly k (Fin m))) := by
    rw [hdMat_det_eq, ← hf_det_eq]
    exact (IsLocalization.Away.algebraMap_isUnit (S := GLHopf k (Fin m)) (detPoly k (Fin m))).map f.toAlgHom.toRingHom
  let dAlg : GLHopf k (Fin m) →ₐ[k] A := glLift k (Fin m) dMat hdMat_unit
  have hdAlg_glX : ∀ i j : Fin m, dAlg (glX k (Fin m) i j) =
      if i = j then f (glX k (Fin m) i i) else 0 := fun i j => by
    simp [dAlg, glX, dMat]
  -- Each diagonal entry `f (glX i i)` is group-like in `A` because `f (glX r c) = 0` for `c < r`!
  have hf_diag_comul : ∀ i : Fin m,
      Coalgebra.comul (R := k) (f (glX k (Fin m) i i)) =
        f (glX k (Fin m) i i) ⊗ₜ[k] f (glX k (Fin m) i i) := by
    intro i
    have hcom : TensorProduct.map f.toLinearMap f.toLinearMap
        (Coalgebra.comul (R := k) (glX k (Fin m) i i)) =
        Coalgebra.comul (R := k) (f (glX k (Fin m) i i)) :=
      LinearMap.congr_fun f.map_comp_comul (glX k (Fin m) i i)
    rw [← hcom]
    change (TensorProduct.map f.toAlgHom.toLinearMap f.toAlgHom.toLinearMap) (glComul k (Fin m) (glX k (Fin m) i i)) = _
    rw [glComul_glX, map_sum, Finset.sum_eq_single i]
    · simp
    · intro l _ hli
      rw [TensorProduct.map_tmul]
      rcases lt_or_gt_of_ne hli with hlt | hgt
      · rw [show f.toAlgHom.toLinearMap (glX k (Fin m) i l) = 0 from hf_low i l hlt,
          TensorProduct.zero_tmul]
      · rw [show f.toAlgHom.toLinearMap (glX k (Fin m) l i) = 0 from hf_low l i hgt,
          TensorProduct.tmul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let dHom : GLHopf k (Fin m) →ₐc[k] A :=
    { __ := dAlg
      map_smul' := fun r x => map_smul dAlg r x
      counit_comp := by
        have h : (Bialgebra.counitAlgHom k A).comp dAlg = Bialgebra.counitAlgHom k (GLHopf k (Fin m)) := by
          apply glHopf_algHom_ext k (Fin m); intro i j
          simp only [AlgHom.comp_apply, hdAlg_glX, Bialgebra.counitAlgHom_apply]
          change Coalgebra.counit (R := k) (if i = j then f (glX k (Fin m) i i) else 0) =
            glCounit k (Fin m) (glX k (Fin m) i j)
          rw [glCounit_glX]
          split_ifs with hij
          · subst hij
            have hc := LinearMap.congr_fun f.counit_comp (glX k (Fin m) i i)
            change Coalgebra.counit (R := k) (f (glX k (Fin m) i i)) = glCounit k (Fin m) (glX k (Fin m) i i) at hc
            rw [hc, glCounit_glX]; simp
          · simp
        exact congrArg AlgHom.toLinearMap h
      map_comp_comul := by
        have h : (Bialgebra.comulAlgHom k A).comp dAlg =
            (Algebra.TensorProduct.map dAlg dAlg).comp (Bialgebra.comulAlgHom k (GLHopf k (Fin m))) := by
          apply glHopf_algHom_ext k (Fin m); intro i j
          simp only [AlgHom.comp_apply, hdAlg_glX, Bialgebra.comulAlgHom_apply]
          change Coalgebra.comul (R := k) (if i = j then f (glX k (Fin m) i i) else 0) =
            Algebra.TensorProduct.map dAlg dAlg (glComul k (Fin m) (glX k (Fin m) i j))
          rw [glComul_glX, map_sum]
          split_ifs with hij
          · subst hij
            rw [hf_diag_comul i, Finset.sum_eq_single i]
            · simp [hdAlg_glX]
            · intro l _ hli; simp [hdAlg_glX, Ne.symm hli]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · rw [map_zero]; symm
            refine Finset.sum_eq_zero fun l _ => ?_
            rw [Algebra.TensorProduct.map_tmul, hdAlg_glX, hdAlg_glX]
            by_cases hil : i = l
            · subst hil; simp [hij]
            · simp [hil]
        apply LinearMap.ext; intro x
        exact (AlgHom.congr_fun h x).symm }
  -- Step 4: `dHom` kills `ker f`, so it descends to `πs : A →ₐc[k] A` with `g ∘ πs = g_s`!
  have hd_g : ∀ g : WithConv (A →ₐ[k] k),
      g.ofConv.comp dAlg = (jordanSemisimple g).ofConv.comp f.toAlgHom := by
    intro g
    apply glHopf_algHom_ext k (Fin m); intro i j
    simp only [AlgHom.comp_apply, hdAlg_glX]
    change g.ofConv (if i = j then f (glX k (Fin m) i i) else 0) =
      (jordanSemisimple g).ofConv (f (glX k (Fin m) i j))
    rw [hgs_diag g i j]
    split_ifs <;> simp
  have hd_ker : ∀ x ∈ RingHom.ker f.toAlgHom.toRingHom, dAlg x = 0 := by
    intro x hx
    apply (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A) (a := dAlg x) ?_).eq_zero
    intro gAlg
    let g : WithConv (A →ₐ[k] k) := WithConv.toConv gAlg
    have h1 := AlgHom.congr_fun (hd_g g) x
    change gAlg (dAlg x) = (jordanSemisimple g).ofConv (f x) at h1
    rw [h1, show f x = 0 from hx, map_zero]
  let fQuot : (GLHopf k (Fin m) ⧸ RingHom.ker f.toAlgHom.toRingHom) ≃ₐ[k] A :=
    AlgEquiv.ofBijective (Ideal.Quotient.liftₐ _ f.toAlgHom (fun _ h => h))
      ⟨fun x y hxy => by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply Ideal.Quotient.eq.mpr
        change f (u - v) = 0; rw [map_sub, sub_eq_zero]; exact hxy,
       fun a => let ⟨u, hu⟩ := hf_surj a; ⟨Ideal.Quotient.mk _ u, hu⟩⟩
  let πsAlg : A →ₐ[k] A := (Ideal.Quotient.liftₐ _ dAlg hd_ker).comp fQuot.symm.toAlgHom
  have hπs_f : ∀ x : GLHopf k (Fin m), πsAlg (f x) = dAlg x := fun x => by
    have hinv : fQuot.symm (f x) = Ideal.Quotient.mk _ x :=
      fQuot.injective (by rw [fQuot.apply_symm_apply]; rfl)
    change (Ideal.Quotient.liftₐ _ dAlg hd_ker) (fQuot.symm (f x)) = dAlg x
    rw [hinv]; rfl
  let πs : A →ₐc[k] A :=
    { __ := πsAlg
      map_smul' := fun r x => map_smul πsAlg r x
      counit_comp := by
        apply LinearMap.ext; intro a
        obtain ⟨x, rfl⟩ := hf_surj a
        change Coalgebra.counit (R := k) (πsAlg (f x)) = Coalgebra.counit (R := k) (f x)
        rw [hπs_f]
        exact (LinearMap.congr_fun dHom.counit_comp x).trans (LinearMap.congr_fun f.counit_comp x).symm
      map_comp_comul := by
        apply LinearMap.ext; intro a
        obtain ⟨x, rfl⟩ := hf_surj a
        have hm : TensorProduct.map πsAlg.toLinearMap πsAlg.toLinearMap ∘ₗ
              TensorProduct.map f.toLinearMap f.toLinearMap =
            TensorProduct.map dAlg.toLinearMap dAlg.toLinearMap := by
          apply TensorProduct.ext'; intro u v
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
          exact congrArg₂ (· ⊗ₜ[k] ·) (hπs_f u) (hπs_f v)
        change (TensorProduct.map πsAlg.toLinearMap πsAlg.toLinearMap) (Coalgebra.comul (R := k) (f x)) =
          Coalgebra.comul (R := k) (πsAlg (f x))
        have hcom : TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := k) x) =
            Coalgebra.comul (R := k) (f x) :=
          LinearMap.congr_fun f.map_comp_comul x
        rw [← hcom, ← LinearMap.comp_apply, hm, hπs_f]
        exact LinearMap.congr_fun dHom.map_comp_comul x }
  have hπs_pt : ∀ g : WithConv (A →ₐ[k] k),
      WithConv.toConv (g.ofConv.comp πs.toAlgHom) = jordanSemisimple g := by
    intro g; apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    obtain ⟨x, rfl⟩ := hf_surj a
    change g.ofConv (πsAlg (f x)) = (jordanSemisimple g).ofConv (f x)
    rw [hπs_f]
    exact AlgHom.congr_fun (hd_g g) x
  -- Step 5: Construct `πu = (πs ∘ S) * id : A →ₐc[k] A` using cocommutativity of `A`!
  -- Notice `S : A →ₐc[k] A` is a bialgebra hom because `A` is commutative AND cocommutative!
  have hconv_bialg : ∀ (φ₁ φ₂ : A →ₐc[k] A),
      ∃ ψ : A →ₐc[k] A, ψ.toAlgHom =
        (Algebra.TensorProduct.lmul' k).comp
          ((Algebra.TensorProduct.map φ₁.toAlgHom φ₂.toAlgHom).comp (Bialgebra.comulAlgHom k A)) := by
    intro φ₁ φ₂
    let ψAlg : A →ₐ[k] A :=
      (Algebra.TensorProduct.lmul' k).comp
        ((Algebra.TensorProduct.map φ₁.toAlgHom φ₂.toAlgHom).comp (Bialgebra.comulAlgHom k A))
    -- Check `counit` and `comul` on `k`-points via `hreduced_tensor`!
    have hψ_pt : ∀ g : WithConv (A →ₐ[k] k),
        WithConv.toConv (g.ofConv.comp ψAlg) =
          WithConv.toConv (g.ofConv.comp φ₁.toAlgHom) * WithConv.toConv (g.ofConv.comp φ₂.toAlgHom) := by
      intro g; apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rw [AlgHom.convMul_def]
      have hm : (g.ofConv.comp (Algebra.TensorProduct.lmul' k)).toLinearMap ∘ₗ
            (Algebra.TensorProduct.map φ₁.toAlgHom φ₂.toAlgHom).toLinearMap =
          (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
            (Algebra.TensorProduct.map (g.ofConv.comp φ₁.toAlgHom) (g.ofConv.comp φ₂.toAlgHom)).toLinearMap := by
        apply TensorProduct.ext'; intro x y; simp
      exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)
    refine ⟨{
      __ := ψAlg
      map_smul' := fun r x => map_smul ψAlg r x
      counit_comp := by
        apply LinearMap.ext; intro a
        have h1 := AlgHom.congr_fun (congrArg WithConv.ofConv (hψ_pt 1)) a
        have h1φ₁ : WithConv.toConv ((1 : WithConv (A →ₐ[k] k)).ofConv.comp φ₁.toAlgHom) = 1 := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
          exact LinearMap.congr_fun φ₁.counit_comp x
        have h1φ₂ : WithConv.toConv ((1 : WithConv (A →ₐ[k] k)).ofConv.comp φ₂.toAlgHom) = 1 := by
          apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
          exact LinearMap.congr_fun φ₂.counit_comp x
        rw [h1φ₁, h1φ₂, mul_one] at h1
        exact h1
      map_comp_comul := by
        apply LinearMap.ext; intro a
        have hdiff : TensorProduct.map ψAlg.toLinearMap ψAlg.toLinearMap (Coalgebra.comul (R := k) a) -
            Coalgebra.comul (R := k) (ψAlg a) = 0 := by
          apply hreduced_tensor; intro g h
          rw [map_sub, sub_eq_zero]
          -- Direct computation on `(g, h)`: both sides evaluate to `((g*h) ∘ φ₁) * ((g*h) ∘ φ₂)`!
          have hL : (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _))
              (TensorProduct.map ψAlg.toLinearMap ψAlg.toLinearMap (Coalgebra.comul (R := k) a)) =
              (WithConv.toConv (g.comp ψAlg) * WithConv.toConv (h.comp ψAlg)).ofConv a := by
            rw [AlgHom.convMul_def]
            have hm : (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _)).toLinearMap ∘ₗ
                  TensorProduct.map ψAlg.toLinearMap ψAlg.toLinearMap =
                (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                  (Algebra.TensorProduct.map (g.comp ψAlg) (h.comp ψAlg)).toLinearMap := by
              apply TensorProduct.ext'; intro x y; simp [Algebra.TensorProduct.lift_tmul]
            exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)
          have hR : (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _))
              (Coalgebra.comul (R := k) (ψAlg a)) =
              (WithConv.toConv ((WithConv.toConv g * WithConv.toConv h).ofConv.comp ψAlg)).ofConv a := by
            change _ = (WithConv.toConv g * WithConv.toConv h).ofConv (ψAlg a)
            rw [AlgHom.convMul_def]
            have hm : (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _)).toLinearMap =
                (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                  (Algebra.TensorProduct.map g h).toLinearMap := by
              apply TensorProduct.ext'; intro x y; simp [Algebra.TensorProduct.lift_tmul]
            exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) (ψAlg a))
          have hφ_mul : ∀ (φ : A →ₐc[k] A),
              WithConv.toConv ((WithConv.toConv g * WithConv.toConv h).ofConv.comp φ.toAlgHom) =
              WithConv.toConv (g.comp φ.toAlgHom) * WithConv.toConv (h.comp φ.toAlgHom) := by
            intro φ; apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
            rw [AlgHom.convMul_def, AlgHom.convMul_def]
            change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map g h) (Coalgebra.comul (R := k) (φ x))) = _
            have hcom : TensorProduct.map φ.toLinearMap φ.toLinearMap (Coalgebra.comul (R := k) x) =
                Coalgebra.comul (R := k) (φ x) :=
              LinearMap.congr_fun φ.map_comp_comul x
            rw [← hcom]
            have hm : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                  (Algebra.TensorProduct.map g h).toLinearMap ∘ₗ
                  TensorProduct.map φ.toAlgHom.toLinearMap φ.toAlgHom.toLinearMap =
                (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                  (Algebra.TensorProduct.map (g.comp φ.toAlgHom) (h.comp φ.toAlgHom)).toLinearMap := by
              apply TensorProduct.ext'; intro x₁ x₂; simp
            exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) x)
          rw [hL, hR, hψ_pt (WithConv.toConv g), hψ_pt (WithConv.toConv h),
            hψ_pt (WithConv.toConv g * WithConv.toConv h), hφ_mul φ₁, hφ_mul φ₂]
          apply congrArg (fun x : WithConv (A →ₐ[k] k) => x.ofConv a)
          have hc12 : Commute (WithConv.toConv (g.comp φ₂.toAlgHom)) (WithConv.toConv (h.comp φ₁.toAlgHom)) :=
            hcomm _ _
          calc (WithConv.toConv (g.comp φ₁.toAlgHom) * WithConv.toConv (g.comp φ₂.toAlgHom)) *
                (WithConv.toConv (h.comp φ₁.toAlgHom) * WithConv.toConv (h.comp φ₂.toAlgHom))
              = WithConv.toConv (g.comp φ₁.toAlgHom) *
                  (WithConv.toConv (g.comp φ₂.toAlgHom) * WithConv.toConv (h.comp φ₁.toAlgHom)) *
                  WithConv.toConv (h.comp φ₂.toAlgHom) := by group
            _ = WithConv.toConv (g.comp φ₁.toAlgHom) *
                  (WithConv.toConv (h.comp φ₁.toAlgHom) * WithConv.toConv (g.comp φ₂.toAlgHom)) *
                  WithConv.toConv (h.comp φ₂.toAlgHom) := by rw [hc12.eq]
            _ = (WithConv.toConv (g.comp φ₁.toAlgHom) * WithConv.toConv (h.comp φ₁.toAlgHom)) *
                  (WithConv.toConv (g.comp φ₂.toAlgHom) * WithConv.toConv (h.comp φ₂.toAlgHom)) := by group
        exact sub_eq_zero.mp hdiff }, rfl⟩
  let S_bialg : A →ₐc[k] A :=
    { __ := HopfAlgebra.antipodeAlgHom k A
      map_smul' := fun r x => map_smul (HopfAlgebra.antipodeAlgHom k A) r x
      counit_comp := by
        apply LinearMap.ext; intro a
        change Coalgebra.counit (R := k) (HopfAlgebra.antipode k a) = Coalgebra.counit (R := k) a
        exact LinearMap.congr_fun (HopfAlgebra.counit_comp_antipode (R := k) (A := A)) a
      map_comp_comul := by
        apply LinearMap.ext; intro a
        have hdiff : TensorProduct.map (HopfAlgebra.antipodeAlgHom k A).toLinearMap
              (HopfAlgebra.antipodeAlgHom k A).toLinearMap (Coalgebra.comul (R := k) a) -
            Coalgebra.comul (R := k) (HopfAlgebra.antipode k a) = 0 := by
          apply hreduced_tensor; intro g h
          rw [map_sub, sub_eq_zero]
          have hL : (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _))
              (TensorProduct.map (HopfAlgebra.antipodeAlgHom k A).toLinearMap
                (HopfAlgebra.antipodeAlgHom k A).toLinearMap (Coalgebra.comul (R := k) a)) =
              ((WithConv.toConv g)⁻¹ * (WithConv.toConv h)⁻¹).ofConv a := by
            rw [AlgHom.convMul_def]
            have hm : (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _)).toLinearMap ∘ₗ
                  TensorProduct.map (HopfAlgebra.antipodeAlgHom k A).toLinearMap
                    (HopfAlgebra.antipodeAlgHom k A).toLinearMap =
                (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                  (Algebra.TensorProduct.map ((WithConv.toConv g)⁻¹).ofConv ((WithConv.toConv h)⁻¹).ofConv).toLinearMap := by
              apply TensorProduct.ext'; intro x y; simp [Algebra.TensorProduct.lift_tmul]; rfl
            exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)
          have hR : (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _))
              (Coalgebra.comul (R := k) (HopfAlgebra.antipode k a)) =
              ((WithConv.toConv g * WithConv.toConv h)⁻¹).ofConv a := by
            change _ = (WithConv.toConv g * WithConv.toConv h).ofConv (HopfAlgebra.antipode k a)
            rw [AlgHom.convMul_def]
            have hm : (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _)).toLinearMap =
                (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
                  (Algebra.TensorProduct.map g h).toLinearMap := by
              apply TensorProduct.ext'; intro x y; simp [Algebra.TensorProduct.lift_tmul]
            exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) (HopfAlgebra.antipode k a))
          rw [hL, hR, mul_inv_rev, hcomm (WithConv.toConv g)⁻¹ (WithConv.toConv h)⁻¹]
        exact sub_eq_zero.mp hdiff }
  obtain ⟨πu, hπu_eq⟩ := hconv_bialg (S_bialg.comp πs) (BialgHom.id k A)
  have hπu_pt : ∀ g : WithConv (A →ₐ[k] k),
      WithConv.toConv (g.ofConv.comp πu.toAlgHom) = jordanUnipotent g := by
    intro g
    have h1 : WithConv.toConv (g.ofConv.comp πu.toAlgHom) =
        (WithConv.toConv (g.ofConv.comp (S_bialg.comp πs).toAlgHom)) * g := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rw [AlgHom.convMul_def]
      change g.ofConv (πu.toAlgHom a) = _
      rw [hπu_eq]
      have hm : (g.ofConv.comp (Algebra.TensorProduct.lmul' k)).toLinearMap ∘ₗ
            (Algebra.TensorProduct.map (S_bialg.comp πs).toAlgHom (BialgHom.id k A).toAlgHom).toLinearMap =
          (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
            (Algebra.TensorProduct.map (g.ofConv.comp (S_bialg.comp πs).toAlgHom) g.ofConv).toLinearMap := by
        apply TensorProduct.ext'; intro x y; simp
      exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)
    have h2 : WithConv.toConv (g.ofConv.comp (S_bialg.comp πs).toAlgHom) = (jordanSemisimple g)⁻¹ := by
      have hs := hπs_pt g⁻¹
      rw [(jordan_inv g).1] at hs
      have hcomm_S : ∀ a : A, g.ofConv (HopfAlgebra.antipode k (πs a)) = g⁻¹.ofConv (πs a) := fun a => rfl
      -- Wait: `S_bialg.comp πs` applies `S` AFTER `πs`, so `g (S (πs a)) = (g⁻¹) (πs a) = (g⁻¹)_s a = g_s⁻¹ a`!
      rw [← hs]
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      exact hcomm_S a
    rw [h1, h2]
    have hm := jordan_mul g
    exact inv_mul_eq_of_eq_mul hm
  -- Step 6: Deduce `A ≃ₐc[k] (A / Is) ⊗[k] (A / Iu)`, `A / Is ≃ DiagHopf k Q`, and `Spec (A / Iu)` unipotent!
  let Is := RingHom.ker πs.toAlgHom.toRingHom
  let Iu := RingHom.ker πu.toAlgHom.toRingHom
  have hIs : Is.IsHopfIdeal k := isHopfIdeal_ker_bialgHom πs
  have hIu : Iu.IsHopfIdeal k := isHopfIdeal_ker_bialgHom πu
  have hred_s : _root_.IsReduced (A ⧸ Is) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (hx.map (Ideal.Quotient.liftₐ Is πs.toAlgHom (fun _ h => h))).eq_zero
  have hred_u : _root_.IsReduced (A ⧸ Iu) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (hx.map (Ideal.Quotient.liftₐ Iu πu.toAlgHom (fun _ h => h))).eq_zero
  -- Every `k`-point of `A ⧸ Is` is semisimple and `A ⧸ Is` is commutative!
  have hIs_comm : ∀ g₁ g₂ : WithConv ((A ⧸ Is) →ₐ[k] k), g₁ * g₂ = g₂ * g₁ := by
    intro g₁ g₂; apply WithConv.ofConv_injective; apply Ideal.Quotient.algHom_ext k
    have h1 := hcomm (WithConv.toConv (g₁.ofConv.comp (Ideal.Quotient.mkₐ k Is)))
      (WithConv.toConv (g₂.ofConv.comp (Ideal.Quotient.mkₐ k Is)))
    have hmap : ∀ x y : WithConv ((A ⧸ Is) →ₐ[k] k),
        WithConv.toConv ((x * y).ofConv.comp (Ideal.Quotient.mkₐ k Is)) =
          WithConv.toConv (x.ofConv.comp (Ideal.Quotient.mkₐ k Is)) *
          WithConv.toConv (y.ofConv.comp (Ideal.Quotient.mkₐ k Is)) := fun x y => by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rw [AlgHom.convMul_def, AlgHom.convMul_def]
      change (Algebra.TensorProduct.lmul' k) ((Algebra.TensorProduct.map x.ofConv y.ofConv)
        (Coalgebra.comul (R := k) (Ideal.Quotient.mk Is a))) = _
      rw [Bialgebra.Quotient.comul_mk]
      have hm : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
            (Algebra.TensorProduct.map x.ofConv y.ofConv).toLinearMap ∘ₗ
            TensorProduct.map (Ideal.Quotient.mkₐ k Is).toLinearMap (Ideal.Quotient.mkₐ k Is).toLinearMap =
          (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
            (Algebra.TensorProduct.map (x.ofConv.comp (Ideal.Quotient.mkₐ k Is))
              (y.ofConv.comp (Ideal.Quotient.mkₐ k Is))).toLinearMap := by
        apply TensorProduct.ext'; intro u v; simp
      exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)
    rw [← hmap, ← hmap] at h1
    exact congrArg WithConv.ofConv h1
  -- Idempotence & orthogonality of `πs` and `πu` (checked on `k`-points, hence on reduced `A`)!
  have h_eq_of_pts : ∀ φ₁ φ₂ : A →ₐ[k] A,
      (∀ g : WithConv (A →ₐ[k] k), WithConv.toConv (g.ofConv.comp φ₁) = WithConv.toConv (g.ofConv.comp φ₂)) →
      φ₁ = φ₂ := by
    intro φ₁ φ₂ hpts
    apply AlgHom.ext; intro a
    apply sub_eq_zero.mp
    apply (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A) (a := φ₁ a - φ₂ a) ?_).eq_zero
    intro g
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun (congrArg WithConv.ofConv (hpts (WithConv.toConv g))) a
  have hπs_idem : πs.toAlgHom.comp πs.toAlgHom = πs.toAlgHom := by
    apply h_eq_of_pts; intro g
    have h1 := hπs_pt (WithConv.toConv (g.ofConv.comp πs.toAlgHom))
    change WithConv.toConv ((g.ofConv.comp πs.toAlgHom).comp πs.toAlgHom) = _ at h1
    change WithConv.toConv ((g.ofConv.comp πs.toAlgHom).comp πs.toAlgHom) = _
    rw [h1, hπs_pt g]
    exact (isSemisimplePoint_jordanSemisimple g).symm
  have hπu_idem : πu.toAlgHom.comp πu.toAlgHom = πu.toAlgHom := by
    apply h_eq_of_pts; intro g
    have h1 := hπu_pt (WithConv.toConv (g.ofConv.comp πu.toAlgHom))
    change WithConv.toConv ((g.ofConv.comp πu.toAlgHom).comp πu.toAlgHom) = _ at h1
    change WithConv.toConv ((g.ofConv.comp πu.toAlgHom).comp πu.toAlgHom) = _
    rw [h1, hπu_pt g]
    exact (isUnipotentPoint_jordanUnipotent g).symm
  have hπu_πs : πs.toAlgHom.comp πu.toAlgHom = (Algebra.ofId k A).comp (Bialgebra.counitAlgHom k A) := by
    apply h_eq_of_pts; intro g
    have h1 := hπu_pt (WithConv.toConv (g.ofConv.comp πs.toAlgHom))
    change WithConv.toConv ((g.ofConv.comp πs.toAlgHom).comp πu.toAlgHom) = _ at h1
    change WithConv.toConv ((g.ofConv.comp πs.toAlgHom).comp πu.toAlgHom) = _
    have hsu1 : jordanUnipotent (jordanSemisimple g) = 1 :=
      (jordan_unique (isSemisimplePoint_jordanSemisimple g) isUnipotentPoint_one
        (Commute.one_right _) (mul_one _).symm).2.symm
    rw [h1, hπs_pt g, hsu1]
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; simp
  have hπs_πu : πu.toAlgHom.comp πs.toAlgHom = (Algebra.ofId k A).comp (Bialgebra.counitAlgHom k A) := by
    apply h_eq_of_pts; intro g
    have h1 := hπs_pt (WithConv.toConv (g.ofConv.comp πu.toAlgHom))
    change WithConv.toConv ((g.ofConv.comp πu.toAlgHom).comp πs.toAlgHom) = _ at h1
    change WithConv.toConv ((g.ofConv.comp πu.toAlgHom).comp πs.toAlgHom) = _
    have hus1 : jordanSemisimple (jordanUnipotent g) = 1 :=
      (jordan_unique isSemisimplePoint_one (isUnipotentPoint_jordanUnipotent g)
        (Commute.one_left _) (one_mul _).symm).1.symm
    rw [h1, hπu_pt g, hus1]
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; simp
  -- Every `k`-point of `A / Is` is semisimple, and every `k`-point of `A / Iu` is unipotent!
  have hIs_ss : ∀ y : WithConv ((A ⧸ Is) →ₐ[k] k), IsSemisimplePoint y := by
    intro y
    let liftS : (A ⧸ Is) →ₐ[k] A := Ideal.Quotient.liftₐ Is πs.toAlgHom (fun _ h => h)
    have hliftS_mk : liftS.comp (Ideal.Quotient.mkₐ k Is) = πs.toAlgHom := rfl
    -- Pull back `y` to `g : A → k` via `mk_Is`; wait: `y` factors through `liftS`? Better:
    -- `πs ∘ πs = πs` means `mk_Is ∘ liftS = id` on `A ⧸ Is`!
    have hsect : (Ideal.Quotient.mkₐ k Is).comp liftS = AlgHom.id k (A ⧸ Is) := by
      apply Ideal.Quotient.algHom_ext k; apply AlgHom.ext; intro a
      change Ideal.Quotient.mk Is (πs a) = Ideal.Quotient.mk Is a
      apply Ideal.Quotient.eq.mpr
      change πs (πs a - a) = 0
      rw [map_sub, sub_eq_zero]
      exact AlgHom.congr_fun hπs_idem a
    let g : WithConv (A →ₐ[k] k) := WithConv.toConv (y.ofConv.comp (Ideal.Quotient.mkₐ k Is))
    have hg_eq : g = jordanSemisimple g := by
      rw [← hπs_pt g]
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      change y.ofConv (Ideal.Quotient.mk Is a) = y.ofConv (Ideal.Quotient.mk Is (πs a))
      have := AlgHom.congr_fun hsect (Ideal.Quotient.mk Is a)
      exact congrArg y.ofConv this.symm
    have hmap := (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom (R := k) Is) y).1
    have hmap' : jordanSemisimple g = WithConv.toConv ((jordanSemisimple y).ofConv.comp (Ideal.Quotient.mkₐ k Is)) :=
      hmap
    have hEq : WithConv.toConv ((jordanSemisimple y).ofConv.comp (Ideal.Quotient.mkₐ k Is)) = g :=
      hmap'.symm.trans hg_eq.symm
    apply WithConv.ofConv_injective; apply Ideal.Quotient.algHom_ext k
    exact (congrArg WithConv.ofConv hEq).symm
  have hIu_unip : IsUnipotent k ((Spec ↧(A ⧸ Iu)).asOver (Spec ↧k)) := by
    rw [isUnipotent_iff_forall_isUnipotentPoint]
    intro y
    let liftU : (A ⧸ Iu) →ₐ[k] A := Ideal.Quotient.liftₐ Iu πu.toAlgHom (fun _ h => h)
    have hsect : (Ideal.Quotient.mkₐ k Iu).comp liftU = AlgHom.id k (A ⧸ Iu) := by
      apply Ideal.Quotient.algHom_ext k; apply AlgHom.ext; intro a
      change Ideal.Quotient.mk Iu (πu a) = Ideal.Quotient.mk Iu a
      apply Ideal.Quotient.eq.mpr
      change πu (πu a - a) = 0
      rw [map_sub, sub_eq_zero]
      exact AlgHom.congr_fun hπu_idem a
    let g : WithConv (A →ₐ[k] k) := WithConv.toConv (y.ofConv.comp (Ideal.Quotient.mkₐ k Iu))
    have hg_eq : g = jordanUnipotent g := by
      rw [← hπu_pt g]
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      change y.ofConv (Ideal.Quotient.mk Iu a) = y.ofConv (Ideal.Quotient.mk Iu (πu a))
      have := AlgHom.congr_fun hsect (Ideal.Quotient.mk Iu a)
      exact congrArg y.ofConv this.symm
    have hmap2 : jordanUnipotent g = WithConv.toConv ((jordanUnipotent y).ofConv.comp (Ideal.Quotient.mkₐ k Iu)) :=
      (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom (R := k) Iu) y).2
    have hEq : WithConv.toConv ((jordanUnipotent y).ofConv.comp (Ideal.Quotient.mkₐ k Iu)) = g :=
      hmap2.symm.trans hg_eq.symm
    apply WithConv.ofConv_injective; apply Ideal.Quotient.algHom_ext k
    exact (congrArg WithConv.ofConv hEq).symm
  -- Build the bialgebra equivalence `A ≃ₐc[k] (A / Is) ⊗[k] (A / Iu)`!
  let Φ : A →ₐ[k] (A ⧸ Is) ⊗[k] (A ⧸ Iu) :=
    (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k Is) (Ideal.Quotient.mkₐ k Iu)).comp
      (Bialgebra.comulAlgHom k A)
  let liftS : (A ⧸ Is) →ₐ[k] A := Ideal.Quotient.liftₐ Is πs.toAlgHom (fun _ h => h)
  let liftU : (A ⧸ Iu) →ₐ[k] A := Ideal.Quotient.liftₐ Iu πu.toAlgHom (fun _ h => h)
  let Ψ : (A ⧸ Is) ⊗[k] (A ⧸ Iu) →ₐ[k] A :=
    Algebra.TensorProduct.lift liftS liftU (fun _ _ => Commute.all _ _)
  have hΨΦ : Ψ.comp Φ = AlgHom.id k A := by
    apply h_eq_of_pts; intro g
    have h1 : WithConv.toConv (g.ofConv.comp (Ψ.comp Φ)) =
        WithConv.toConv (g.ofConv.comp πs.toAlgHom) * WithConv.toConv (g.ofConv.comp πu.toAlgHom) := by
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
      rw [AlgHom.convMul_def]
      have hm : (g.ofConv.comp Ψ).toLinearMap ∘ₗ
            (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k Is) (Ideal.Quotient.mkₐ k Iu)).toLinearMap =
          (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
            (Algebra.TensorProduct.map (g.ofConv.comp πs.toAlgHom) (g.ofConv.comp πu.toAlgHom)).toLinearMap := by
        apply TensorProduct.ext'; intro x y
        simp [Ψ, liftS, liftU, Algebra.TensorProduct.lift_tmul]; rfl
      exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)
    rw [h1, hπs_pt g, hπu_pt g, ← jordan_mul g]
    rfl
  have hΦΨ : Φ.comp Ψ = AlgHom.id k ((A ⧸ Is) ⊗[k] (A ⧸ Iu)) := by
    apply Algebra.TensorProduct.ext'
    intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have htmul : Ideal.Quotient.mk Is a ⊗ₜ[k] Ideal.Quotient.mk Iu b =
        (Ideal.Quotient.mk Is a ⊗ₜ[k] (1 : A ⧸ Iu)) * ((1 : A ⧸ Is) ⊗ₜ[k] Ideal.Quotient.mk Iu b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [htmul, map_mul]
    have hleft : Φ (Ψ (Ideal.Quotient.mk Is a ⊗ₜ[k] (1 : A ⧸ Iu))) =
        Ideal.Quotient.mk Is a ⊗ₜ[k] (1 : A ⧸ Iu) := by
      have hΨ1 : Ψ (Ideal.Quotient.mk Is a ⊗ₜ[k] (1 : A ⧸ Iu)) = πs a := by
        simp [Ψ, liftS, liftU, Algebra.TensorProduct.lift_tmul]; rfl
      rw [hΨ1]
      change (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k Is) (Ideal.Quotient.mkₐ k Iu))
        (Coalgebra.comul (R := k) (πs a)) = _
      have hcom : TensorProduct.map πs.toLinearMap πs.toLinearMap (Coalgebra.comul (R := k) a) =
          Coalgebra.comul (R := k) (πs a) :=
        LinearMap.congr_fun πs.map_comp_comul a
      rw [← hcom]
      have hmkS_πs : (Ideal.Quotient.mkₐ k Is).comp πs.toAlgHom = Ideal.Quotient.mkₐ k Is := by
        apply AlgHom.ext; intro z; apply Ideal.Quotient.eq.mpr
        change πs (πs z - z) = 0; rw [map_sub, sub_eq_zero]; exact AlgHom.congr_fun hπs_idem z
      have hmkU_πs : (Ideal.Quotient.mkₐ k Iu).comp πs.toAlgHom =
          (Algebra.ofId k (A ⧸ Iu)).comp (Bialgebra.counitAlgHom k A) := by
        apply AlgHom.ext; intro z; apply Ideal.Quotient.eq.mpr
        change πu.toAlgHom (πs z - algebraMap k A (Coalgebra.counit (R := k) z)) = 0
        rw [map_sub, πu.toAlgHom.commutes, sub_eq_zero]
        exact AlgHom.congr_fun hπs_πu z
      have hm : (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k Is) (Ideal.Quotient.mkₐ k Iu)).toLinearMap ∘ₗ
            TensorProduct.map πs.toLinearMap πs.toLinearMap =
          (TensorProduct.mk k (A ⧸ Is) (A ⧸ Iu)).flip (1 : A ⧸ Iu) ∘ₗ
            (Ideal.Quotient.mkₐ k Is).toLinearMap ∘ₗ
            (TensorProduct.rid k A).toLinearMap ∘ₗ
            (Coalgebra.counit (R := k) (A := A)).lTensor A := by
        apply TensorProduct.ext'; intro u v
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
          Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
          TensorProduct.rid_tmul, LinearMap.flip_apply, TensorProduct.mk_apply]
        have hu : Ideal.Quotient.mk Is (πs u) = Ideal.Quotient.mk Is u := AlgHom.congr_fun hmkS_πs u
        have hv : Ideal.Quotient.mk Iu (πs v) = algebraMap k (A ⧸ Iu) (Coalgebra.counit (R := k) v) :=
          AlgHom.congr_fun hmkU_πs v
        change Ideal.Quotient.mk Is (πs u) ⊗ₜ[k] Ideal.Quotient.mk Iu (πs v) = _
        rw [hu, hv, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          map_smul]; rfl
      have h1 := LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h1
      rw [h1]
      have hc := LinearMap.congr_fun (regularComodule k A).counit a
      simp only [LinearMap.comp_apply, LinearMap.id_apply, regularComodule] at hc
      rw [hc]; rfl
    have hright : Φ (Ψ ((1 : A ⧸ Is) ⊗ₜ[k] Ideal.Quotient.mk Iu b)) =
        (1 : A ⧸ Is) ⊗ₜ[k] Ideal.Quotient.mk Iu b := by
      have hΨ2 : Ψ ((1 : A ⧸ Is) ⊗ₜ[k] Ideal.Quotient.mk Iu b) = πu b := by
        simp [Ψ, liftS, liftU, Algebra.TensorProduct.lift_tmul]; rfl
      rw [hΨ2]
      change (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k Is) (Ideal.Quotient.mkₐ k Iu))
        (Coalgebra.comul (R := k) (πu b)) = _
      have hcom : TensorProduct.map πu.toLinearMap πu.toLinearMap (Coalgebra.comul (R := k) b) =
          Coalgebra.comul (R := k) (πu b) :=
        LinearMap.congr_fun πu.map_comp_comul b
      rw [← hcom]
      have hmkU_πu : (Ideal.Quotient.mkₐ k Iu).comp πu.toAlgHom = Ideal.Quotient.mkₐ k Iu := by
        apply AlgHom.ext; intro z; apply Ideal.Quotient.eq.mpr
        change πu (πu z - z) = 0; rw [map_sub, sub_eq_zero]; exact AlgHom.congr_fun hπu_idem z
      have hmkS_πu : (Ideal.Quotient.mkₐ k Is).comp πu.toAlgHom =
          (Algebra.ofId k (A ⧸ Is)).comp (Bialgebra.counitAlgHom k A) := by
        apply AlgHom.ext; intro z; apply Ideal.Quotient.eq.mpr
        change πs.toAlgHom (πu z - algebraMap k A (Coalgebra.counit (R := k) z)) = 0
        rw [map_sub, πs.toAlgHom.commutes, sub_eq_zero]
        exact AlgHom.congr_fun hπu_πs z
      have hm : (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k Is) (Ideal.Quotient.mkₐ k Iu)).toLinearMap ∘ₗ
            TensorProduct.map πu.toLinearMap πu.toLinearMap =
          (TensorProduct.mk k (A ⧸ Is) (A ⧸ Iu)) (1 : A ⧸ Is) ∘ₗ
            (Ideal.Quotient.mkₐ k Iu).toLinearMap ∘ₗ
            (TensorProduct.lid k A).toLinearMap ∘ₗ
            (Coalgebra.counit (R := k) (A := A)).rTensor A := by
        apply TensorProduct.ext'; intro u v
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
          Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
          TensorProduct.lid_tmul, TensorProduct.mk_apply]
        have hu : Ideal.Quotient.mk Is (πu u) = algebraMap k (A ⧸ Is) (Coalgebra.counit (R := k) u) :=
          AlgHom.congr_fun hmkS_πu u
        have hv : Ideal.Quotient.mk Iu (πu v) = Ideal.Quotient.mk Iu v := AlgHom.congr_fun hmkU_πu v
        change Ideal.Quotient.mk Is (πu u) ⊗ₜ[k] Ideal.Quotient.mk Iu (πu v) = _
        rw [hu, hv, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, map_smul]; rfl
      have h1 := LinearMap.congr_fun hm (Coalgebra.comul (R := k) b)
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe] at h1
      rw [h1]
      have hc := congrArg (TensorProduct.lid k A).toLinearMap
        (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := A)) b)
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul, one_smul] at hc
      rw [hc]; rfl
    change Φ (Ψ (Ideal.Quotient.mk Is a ⊗ₜ[k] (1 : A ⧸ Iu))) *
        Φ (Ψ ((1 : A ⧸ Is) ⊗ₜ[k] Ideal.Quotient.mk Iu b)) = _
    rw [hleft, hright]; rfl
  let eAlg : A ≃ₐ[k] (A ⧸ Is) ⊗[k] (A ⧸ Iu) := AlgEquiv.ofAlgHom Φ Ψ hΦΨ hΨΦ
  let eBialg : A ≃ₐc[k] (A ⧸ Is) ⊗[k] (A ⧸ Iu) :=
    BialgEquiv.ofAlgEquiv eAlg
      (by
        apply AlgHom.ext; intro a
        change Coalgebra.counit (R := k) (Φ a) = Coalgebra.counit (R := k) a
        have hm : (Coalgebra.counit (R := k) (A := (A ⧸ Is) ⊗[k] (A ⧸ Iu))) ∘ₗ
              (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k Is) (Ideal.Quotient.mkₐ k Iu)).toLinearMap =
            (Coalgebra.counit (R := k) (A := A)) ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ
              (Coalgebra.counit (R := k) (A := A)).lTensor A := by
          apply TensorProduct.ext'; intro x y
          simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
            TensorProduct.rid_tmul, map_smul, smul_eq_mul]
          change Coalgebra.counit (R := k) (Ideal.Quotient.mk Is x ⊗ₜ[k] Ideal.Quotient.mk Iu y) = _
          rw [TensorProduct.counit_tmul,
            show Coalgebra.counit (R := k) (Ideal.Quotient.mk Is x) = Coalgebra.counit (R := k) x from
              Bialgebra.Quotient.counit_mk Is x,
            show Coalgebra.counit (R := k) (Ideal.Quotient.mk Iu y) = Coalgebra.counit (R := k) y from
              Bialgebra.Quotient.counit_mk Iu y, smul_eq_mul, mul_comm]
        have h1 := LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)
        simp only [LinearMap.comp_apply] at h1
        have hc := LinearMap.congr_fun (regularComodule k A).counit a
        simp only [LinearMap.comp_apply, LinearMap.id_apply, regularComodule] at hc
        rw [hc] at h1
        exact h1)
      (by
        -- Check `comul` via `Ψ` (or directly on `eAlg.symm = Ψ`!): simpler, check `(Φ ⊗ Φ) ∘ Δ_A = Δ_{⊗} ∘ Φ`
        -- by composing with `Ψ ⊗ Ψ`? Even simpler: `liftS` and `liftU` are `BialgHom`s, so `Ψ` is a `BialgHom`!
        have hΨ_comul : ∀ z : (A ⧸ Is) ⊗[k] (A ⧸ Iu),
            (TensorProduct.map Ψ.toLinearMap Ψ.toLinearMap) (Coalgebra.comul (R := k) z) =
              Coalgebra.comul (R := k) (Ψ z) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul x y =>
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
            have hΔs : Coalgebra.comul (R := k) (πs a) =
                TensorProduct.map liftS.toLinearMap liftS.toLinearMap
                  (Coalgebra.comul (R := k) (Ideal.Quotient.mk Is a)) := by
              rw [Bialgebra.Quotient.comul_mk]
              have hm : TensorProduct.map liftS.toLinearMap liftS.toLinearMap ∘ₗ
                    TensorProduct.map (Ideal.Quotient.mkₐ k Is).toLinearMap (Ideal.Quotient.mkₐ k Is).toLinearMap =
                  TensorProduct.map πs.toAlgHom.toLinearMap πs.toAlgHom.toLinearMap := by
                apply TensorProduct.ext'; intro u v; rfl
              rw [← LinearMap.comp_apply, hm]
              have hcom := LinearMap.congr_fun πs.map_comp_comul a
              simp only [LinearMap.comp_apply] at hcom
              exact hcom.symm
            have hΔu : Coalgebra.comul (R := k) (πu b) =
                TensorProduct.map liftU.toLinearMap liftU.toLinearMap
                  (Coalgebra.comul (R := k) (Ideal.Quotient.mk Iu b)) := by
              rw [Bialgebra.Quotient.comul_mk]
              have hm : TensorProduct.map liftU.toLinearMap liftU.toLinearMap ∘ₗ
                    TensorProduct.map (Ideal.Quotient.mkₐ k Iu).toLinearMap (Ideal.Quotient.mkₐ k Iu).toLinearMap =
                  TensorProduct.map πu.toAlgHom.toLinearMap πu.toAlgHom.toLinearMap := by
                apply TensorProduct.ext'; intro u v; rfl
              rw [← LinearMap.comp_apply, hm]
              have hcom := LinearMap.congr_fun πu.map_comp_comul b
              simp only [LinearMap.comp_apply] at hcom
              exact hcom.symm
            change (TensorProduct.map Ψ.toLinearMap Ψ.toLinearMap)
                (Coalgebra.comul (R := k) (Ideal.Quotient.mk Is a ⊗ₜ[k] Ideal.Quotient.mk Iu b)) =
              Bialgebra.comulAlgHom k A (πs a * πu b)
            rw [map_mul, Bialgebra.comulAlgHom_apply, Bialgebra.comulAlgHom_apply, hΔs, hΔu,
              TensorProduct.comul_tmul]
            generalize Coalgebra.comul (R := k) (Ideal.Quotient.mk Is a) = za
            generalize Coalgebra.comul (R := k) (Ideal.Quotient.mk Iu b) = zb
            induction za using TensorProduct.inductionOn with
            | tmul a₁ a₂ =>
              induction zb using TensorProduct.inductionOn with
              | tmul b₁ b₂ =>
                simp [Ψ, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.tmul_mul_tmul]
              | add u v hu hv =>
                simp only [TensorProduct.tmul_add, map_add, mul_add, hu, hv]
            | add u v hu hv =>
              simp only [TensorProduct.add_tmul, map_add, add_mul, hu, hv]
          | add u v hu hv =>
            simp only [map_add, hu, hv]
        apply AlgHom.ext; intro a
        have h1 := hΨ_comul (Φ a)
        have h2 : Ψ (Φ a) = a := AlgHom.congr_fun hΨΦ a
        rw [h2] at h1
        have hcomp : (Algebra.TensorProduct.map Φ Φ).toLinearMap ∘ₗ
              (TensorProduct.map Ψ.toLinearMap Ψ.toLinearMap) = LinearMap.id := by
          apply TensorProduct.ext'; intro u v
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
            LinearMap.id_apply]
          change Φ (Ψ u) ⊗ₜ[k] Φ (Ψ v) = u ⊗ₜ[k] v
          rw [show Φ (Ψ u) = u from AlgHom.congr_fun hΦΨ u,
            show Φ (Ψ v) = v from AlgHom.congr_fun hΦΨ v]
        have h3 := congrArg (Algebra.TensorProduct.map Φ Φ) h1
        rw [← LinearMap.comp_apply] at h3
        change ((Algebra.TensorProduct.map Φ Φ).toLinearMap ∘ₗ
            TensorProduct.map Ψ.toLinearMap Ψ.toLinearMap) (Coalgebra.comul (R := k) (Φ a)) = _ at h3
        rw [hcomp, LinearMap.id_apply] at h3
        exact h3.symm)
  refine ⟨πs, πu, hπs_pt, hπu_pt, hred_s, hred_u,
    exists_diagHopf_bialgEquiv_of_comm_semisimple (k := k) (A := A ⧸ Is) hIs_comm hIs_ss,
    hIu_unip, ⟨eBialg⟩⟩

end CommutativeDecomposition

/-! ### 4. Scheme-Theoretic Centralizers, Normalizers, and Center -/

section CentralizerNormalizerCenter

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- The **conjugation coaction** `conjCoact : A →ₐ[R] A ⊗[R] A`, sending
`a ↦ ∑ (a_{(1)} * S(a_{(3)})) ⊗ₜ a_{(2)}`, dual to `(g, h) ↦ g * h * g⁻¹`. -/
noncomputable def conjCoact : A →ₐ[R] A ⊗[R] A :=
  let Δ₂ : A →ₐ[R] (A ⊗[R] A) ⊗[R] A :=
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R A) (AlgHom.id R A)).comp
      (Bialgebra.comulAlgHom R A)
  let comb : (A ⊗[R] A) ⊗[R] A →ₐ[R] A ⊗[R] A :=
    Algebra.TensorProduct.lift (AlgHom.id R (A ⊗[R] A))
      ((Algebra.TensorProduct.includeLeft (R := R) (A := A) (B := A)).comp
        (HopfAlgebra.antipodeAlgHom R A))
      (fun _ _ => Commute.all _ _)
  comb.comp Δ₂

/-- The **inverse conjugation coaction** `invConjCoact : A →ₐ[R] A ⊗[R] A`, sending
`a ↦ ∑ (S(a_{(1)}) * a_{(3)}) ⊗ₜ a_{(2)}`, dual to `(g, h) ↦ g⁻¹ * h * g`. -/
noncomputable def invConjCoact : A →ₐ[R] A ⊗[R] A :=
  let Δ₂ : A →ₐ[R] (A ⊗[R] A) ⊗[R] A :=
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R A) (AlgHom.id R A)).comp
      (Bialgebra.comulAlgHom R A)
  let comb : (A ⊗[R] A) ⊗[R] A →ₐ[R] A ⊗[R] A :=
    Algebra.TensorProduct.lift
      (Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R A) (AlgHom.id R A))
      (Algebra.TensorProduct.includeLeft (R := R) (A := A) (B := A))
      (fun _ _ => Commute.all _ _)
  comb.comp Δ₂

/-- Universal property of `conjCoact`: for any `R`-algebra `T` and `g, h ∈ G(T)`,
`(g * h * g⁻¹)(a) = (lift g h) (conjCoact a)`. -/
lemma lift_conjCoact {T : Type u} [CommRing T] [Algebra R T]
    (g h : WithConv (A →ₐ[R] T)) (a : A) :
    (Algebra.TensorProduct.lift g.ofConv h.ofConv (fun _ _ => Commute.all _ _)) (conjCoact R A a) =
      (g * h * g⁻¹).ofConv a := by
  have hm : (Algebra.TensorProduct.lift g.ofConv h.ofConv (fun _ _ => Commute.all _ _)).toLinearMap ∘ₗ
      (Algebra.TensorProduct.lift (AlgHom.id R (A ⊗[R] A))
        ((Algebra.TensorProduct.includeLeft (R := R) (A := A) (B := A)).comp
          (HopfAlgebra.antipodeAlgHom R A))
        (fun _ _ => Commute.all _ _)).toLinearMap =
      (Algebra.TensorProduct.lmul' R).toLinearMap ∘ₗ
        (Algebra.TensorProduct.map
          ((Algebra.TensorProduct.lmul' R).comp (Algebra.TensorProduct.map g.ofConv h.ofConv))
          (g.ofConv.comp (HopfAlgebra.antipodeAlgHom R A))).toLinearMap := by
    apply TensorProduct.ext'; intro x a₃
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul,
        AlgHom.id_apply, AlgHom.coe_comp, Function.comp_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        map_mul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
      ring
    | add u v hu hv =>
      simp only [TensorProduct.add_tmul, map_add, hu, hv]
  have h1 := LinearMap.congr_fun hm
    ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R A) (AlgHom.id R A))
      (Bialgebra.comulAlgHom R A a))
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h1
  rw [show (Algebra.TensorProduct.lift g.ofConv h.ofConv (fun _ _ => Commute.all _ _)) (conjCoact R A a) =
      _ from h1]
  rw [AlgHom.convMul_def, AlgHom.convMul_def]
  have h2 : (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.lmul' R).comp
          ((Algebra.TensorProduct.map g.ofConv h.ofConv).comp (Bialgebra.comulAlgHom R A)))
        (g.ofConv.comp (HopfAlgebra.antipodeAlgHom R A))) (Bialgebra.comulAlgHom R A a) =
      (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.lmul' R).comp (Algebra.TensorProduct.map g.ofConv h.ofConv))
        (g.ofConv.comp (HopfAlgebra.antipodeAlgHom R A)))
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R A) (AlgHom.id R A))
          (Bialgebra.comulAlgHom R A a)) := by
    have hmap_eq : Algebra.TensorProduct.map
          (((Algebra.TensorProduct.lmul' R).comp (Algebra.TensorProduct.map g.ofConv h.ofConv)).comp
            (Bialgebra.comulAlgHom R A))
          ((g.ofConv.comp (HopfAlgebra.antipodeAlgHom R A)).comp (AlgHom.id R A)) =
        (Algebra.TensorProduct.map
          ((Algebra.TensorProduct.lmul' R).comp (Algebra.TensorProduct.map g.ofConv h.ofConv))
          (g.ofConv.comp (HopfAlgebra.antipodeAlgHom R A))).comp
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R A) (AlgHom.id R A)) :=
      Algebra.TensorProduct.map_comp _ _ _ _
    exact AlgHom.congr_fun hmap_eq (Bialgebra.comulAlgHom R A a)
  rw [← h2]; rfl

/-- Universal property of `invConjCoact`: for any `R`-algebra `T` and `g, h ∈ G(T)`,
`(g⁻¹ * h * g)(a) = (lift g h) (invConjCoact a)`. -/
lemma lift_invConjCoact {T : Type u} [CommRing T] [Algebra R T]
    (g h : WithConv (A →ₐ[R] T)) (a : A) :
    (Algebra.TensorProduct.lift g.ofConv h.ofConv (fun _ _ => Commute.all _ _)) (invConjCoact R A a) =
      (g⁻¹ * h * g).ofConv a := by
  have hm : (Algebra.TensorProduct.lift g.ofConv h.ofConv (fun _ _ => Commute.all _ _)).toLinearMap ∘ₗ
      (Algebra.TensorProduct.lift
        (Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R A) (AlgHom.id R A))
        (Algebra.TensorProduct.includeLeft (R := R) (A := A) (B := A))
        (fun _ _ => Commute.all _ _)).toLinearMap =
      (Algebra.TensorProduct.lmul' R).toLinearMap ∘ₗ
        (Algebra.TensorProduct.map
          ((Algebra.TensorProduct.lmul' R).comp
            (Algebra.TensorProduct.map (g.ofConv.comp (HopfAlgebra.antipodeAlgHom R A)) h.ofConv))
          g.ofConv).toLinearMap := by
    apply TensorProduct.ext'; intro x a₃
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.coe_comp, Function.comp_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        map_mul, Algebra.TensorProduct.lmul'_apply_tmul]
      ring
    | add u v hu hv =>
      simp only [TensorProduct.add_tmul, map_add, hu, hv]
  have h1 := LinearMap.congr_fun hm
    ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R A) (AlgHom.id R A))
      (Bialgebra.comulAlgHom R A a))
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h1
  rw [show (Algebra.TensorProduct.lift g.ofConv h.ofConv (fun _ _ => Commute.all _ _)) (invConjCoact R A a) =
      _ from h1]
  rw [AlgHom.convMul_def, AlgHom.convMul_def]
  have h2 : (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.lmul' R).comp
          ((Algebra.TensorProduct.map (g.ofConv.comp (HopfAlgebra.antipodeAlgHom R A)) h.ofConv).comp
            (Bialgebra.comulAlgHom R A)))
        g.ofConv) (Bialgebra.comulAlgHom R A a) =
      (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.lmul' R).comp
          (Algebra.TensorProduct.map (g.ofConv.comp (HopfAlgebra.antipodeAlgHom R A)) h.ofConv))
        g.ofConv)
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R A) (AlgHom.id R A))
          (Bialgebra.comulAlgHom R A a)) := by
    have hmap_eq : Algebra.TensorProduct.map
          (((Algebra.TensorProduct.lmul' R).comp
              (Algebra.TensorProduct.map (g.ofConv.comp (HopfAlgebra.antipodeAlgHom R A)) h.ofConv)).comp
            (Bialgebra.comulAlgHom R A))
          (g.ofConv.comp (AlgHom.id R A)) =
        (Algebra.TensorProduct.map
          ((Algebra.TensorProduct.lmul' R).comp
            (Algebra.TensorProduct.map (g.ofConv.comp (HopfAlgebra.antipodeAlgHom R A)) h.ofConv))
          g.ofConv).comp
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R A) (AlgHom.id R A)) :=
      Algebra.TensorProduct.map_comp _ _ _ _
    exact AlgHom.congr_fun hmap_eq (Bialgebra.comulAlgHom R A a)
  rw [← h2]; rfl

/-- Helper over a field `k`: an element `z ∈ T ⊗[k] V` is zero iff `(rid) ((φ.lTensor T) z) = 0`
for every `k`-linear functional `φ : V →ₗ[k] k`. -/
private lemma tensor_eq_zero_of_forall_lTensor_eq_zero {k : Type u} [Field k]
    {T V : Type*} [AddCommGroup T] [Module k T] [AddCommGroup V] [Module k V]
    (z : T ⊗[k] V)
    (hz : ∀ φ : V →ₗ[k] k, (TensorProduct.rid k T) (φ.lTensor T z) = 0) :
    z = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  obtain ⟨s, hs⟩ := eq_sum_tensorBasisCoord b z
  rw [hs]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 := hz (b.coord i)
  have hcoord : (TensorProduct.rid k T) ((b.coord i).lTensor T z) = tensorBasisCoord b i z := rfl
  rw [hcoord] at h0
  rw [h0, TensorProduct.zero_tmul]

section FieldCentralizers

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]

/-- The **centralizer Hopf ideal** cutting out the scheme-theoretic centralizer `C_G(H)` of
`H = Spec (A ⧸ J)` inside `G = Spec A`. -/
noncomputable def centralizerIdeal (J : Ideal A) : Ideal A :=
  Ideal.span {x : A | ∃ (a : A) (φ : (A ⧸ J) →ₗ[k] k),
    x = (TensorProduct.rid k A)
      ((φ ∘ₗ (Ideal.Quotient.mkₐ k J).toLinearMap).lTensor A
        (conjCoact k A a - (1 : A) ⊗ₜ[k] a))}

/-- Functor-of-points characterization of `centralizerIdeal k A J`. -/
lemma killsIdeal_centralizerIdeal_iff (J : Ideal A) {T : Type u} [CommRing T] [Algebra k T]
    (g : WithConv (A →ₐ[k] T)) :
    KillsIdeal k A (centralizerIdeal k A J) g ↔
      ∀ (T' : Type u) [CommRing T'] [Algebra k T'] (ψ : T →ₐ[k] T')
        (h : WithConv (A →ₐ[k] T')), KillsIdeal k A J h →
        WithConv.toConv (ψ.comp g.ofConv) * h * (WithConv.toConv (ψ.comp g.ofConv))⁻¹ = h := by
  -- First translate `KillsIdeal (centralizerIdeal k A J) g` into vanishing in `T ⊗[k] (A ⧸ J)`!
  have hmid : KillsIdeal k A (centralizerIdeal k A J) g ↔
      ∀ a : A, (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J))
        (conjCoact k A a - (1 : A) ⊗ₜ[k] a) = 0 := by
    have hcomm_ev : ∀ (φ : (A ⧸ J) →ₗ[k] k) (z : A ⊗[k] A),
        g.ofConv ((TensorProduct.rid k A) ((φ ∘ₗ (Ideal.Quotient.mkₐ k J).toLinearMap).lTensor A z)) =
          (TensorProduct.rid k T) (φ.lTensor T ((Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) z)) := by
      intro φ z
      induction z using TensorProduct.inductionOn with
      | tmul a₁ a₂ =>
        simp [TensorProduct.rid_tmul, Algebra.smul_def]
      | add u v hu hv =>
        simp only [map_add, hu, hv]
    constructor
    · intro hkill a
      apply tensor_eq_zero_of_forall_lTensor_eq_zero
      intro φ
      rw [← hcomm_ev φ]
      exact hkill _ (Ideal.subset_span ⟨a, φ, rfl⟩)
    · intro hzero x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, φ, rfl⟩
        rw [hcomm_ev φ, hzero a, map_zero, map_zero]
      · exact map_zero g.ofConv
      · intro x y _ _ hx' hy'; rw [map_add, hx', hy', add_zero]
      · intro r x _ hx'; rw [smul_eq_mul, map_mul, hx', mul_zero]
  rw [hmid]
  constructor
  · intro hzero T' _ _ ψ h hh
    let hQ : (A ⧸ J) →ₐ[k] T' := Ideal.Quotient.liftₐ J h.ofConv hh
    let liftMap : (T ⊗[k] (A ⧸ J)) →ₐ[k] T' :=
      Algebra.TensorProduct.lift ψ hQ (fun _ _ => Commute.all _ _)
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    rw [← lift_conjCoact k A]
    have hcomp : liftMap.comp (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) =
        Algebra.TensorProduct.lift (ψ.comp g.ofConv) h.ofConv (fun _ _ => Commute.all _ _) := by
      apply Algebra.TensorProduct.ext'
      intro a₁ a₂
      simp [liftMap, hQ, Algebra.TensorProduct.lift_tmul]; rfl
    have h0 := congrArg liftMap (hzero a)
    rw [map_zero, ← AlgHom.comp_apply, hcomp, map_sub, Algebra.TensorProduct.lift_tmul,
      map_one, one_mul] at h0
    exact sub_eq_zero.mp h0
  · intro hall a
    let T' := T ⊗[k] (A ⧸ J)
    let ψ : T →ₐ[k] T' := Algebra.TensorProduct.includeLeft
    let h : WithConv (A →ₐ[k] T') :=
      WithConv.toConv (Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ k J))
    have hh : KillsIdeal k A J h := fun x hx => by
      change (1 : T) ⊗ₜ[k] Ideal.Quotient.mk J x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.tmul_zero]
    have heq := AlgHom.congr_fun (congrArg WithConv.ofConv (hall T' ψ h hh)) a
    rw [← lift_conjCoact k A] at heq
    have hlift : Algebra.TensorProduct.lift (ψ.comp g.ofConv) h.ofConv (fun _ _ => Commute.all _ _) =
        Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J) := by
      apply Algebra.TensorProduct.ext'; intro a₁ a₂
      change (g.ofConv a₁ ⊗ₜ[k] (1 : A ⧸ J)) * ((1 : T) ⊗ₜ[k] Ideal.Quotient.mk J a₂) =
        g.ofConv a₁ ⊗ₜ[k] Ideal.Quotient.mk J a₂
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hlift] at heq
    rw [map_sub, sub_eq_zero]
    simpa [h] using heq

instance isHopfIdeal_centralizerIdeal (J : Ideal A) : (centralizerIdeal k A J).IsHopfIdeal k := by
  apply isHopfIdeal_of_forall_subgroup k A
  intro T _ _
  refine ⟨{
    carrier := {g | ∀ (T' : Type u) [CommRing T'] [Algebra k T'] (ψ : T →ₐ[k] T')
      (h : WithConv (A →ₐ[k] T')), KillsIdeal k A J h →
      WithConv.toConv (ψ.comp g.ofConv) * h * (WithConv.toConv (ψ.comp g.ofConv))⁻¹ = h}
    one_mem' := fun T' _ _ ψ h _ => by
      have h1 : WithConv.toConv (ψ.comp (1 : WithConv (A →ₐ[k] T)).ofConv) = 1 := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        change ψ (algebraMap k T (Coalgebra.counit (R := k) a)) = algebraMap k T' (Coalgebra.counit (R := k) a)
        exact ψ.commutes _
      rw [h1]; group
    mul_mem' := fun {g₁ g₂} h₁ h₂ T' _ _ ψ h hh => by
      have hcomp : WithConv.toConv (ψ.comp (g₁ * g₂).ofConv) =
          WithConv.toConv (ψ.comp g₁.ofConv) * WithConv.toConv (ψ.comp g₂.ofConv) := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        rw [AlgHom.convMul_def, AlgHom.convMul_def]
        have hm : (ψ.comp (Algebra.TensorProduct.lmul' k)).toLinearMap ∘ₗ
              (Algebra.TensorProduct.map g₁.ofConv g₂.ofConv).toLinearMap =
            (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
              (Algebra.TensorProduct.map (ψ.comp g₁.ofConv) (ψ.comp g₂.ofConv)).toLinearMap := by
          apply TensorProduct.ext'; intro x y; simp
        exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)
      rw [hcomp, mul_inv_rev]
      calc WithConv.toConv (ψ.comp g₁.ofConv) * WithConv.toConv (ψ.comp g₂.ofConv) * h *
            ((WithConv.toConv (ψ.comp g₂.ofConv))⁻¹ * (WithConv.toConv (ψ.comp g₁.ofConv))⁻¹)
          = WithConv.toConv (ψ.comp g₁.ofConv) *
              (WithConv.toConv (ψ.comp g₂.ofConv) * h * (WithConv.toConv (ψ.comp g₂.ofConv))⁻¹) *
              (WithConv.toConv (ψ.comp g₁.ofConv))⁻¹ := by group
        _ = WithConv.toConv (ψ.comp g₁.ofConv) * h * (WithConv.toConv (ψ.comp g₁.ofConv))⁻¹ := by
            rw [h₂ T' ψ h hh]
        _ = h := h₁ T' ψ h hh
    inv_mem' := fun {g} hg T' _ _ ψ h hh => by
      have hinv : WithConv.toConv (ψ.comp g⁻¹.ofConv) = (WithConv.toConv (ψ.comp g.ofConv))⁻¹ := rfl
      rw [hinv, inv_inv]
      have h1 := hg T' ψ h hh
      calc (WithConv.toConv (ψ.comp g.ofConv))⁻¹ * h * WithConv.toConv (ψ.comp g.ofConv)
          = (WithConv.toConv (ψ.comp g.ofConv))⁻¹ *
              (WithConv.toConv (ψ.comp g.ofConv) * h * (WithConv.toConv (ψ.comp g.ofConv))⁻¹) *
              WithConv.toConv (ψ.comp g.ofConv) := by rw [h1]
        _ = h := by group },
    fun g => (killsIdeal_centralizerIdeal_iff k A J g).symm⟩

/-- The **scheme-theoretic centralizer** `C_G(H)` of `H = Spec (A ⧸ J)` inside `G = Spec A`. -/
noncomputable def centralizerScheme (J : Ideal A) :
    ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
  ClosedSubgroupScheme.ofHopfIdeal k A (centralizerIdeal k A J)

/-- The **center Hopf ideal** `centerIdeal k A := centralizerIdeal k A ⊥` cutting out `Z(G)`. -/
noncomputable def centerIdeal : Ideal A := centralizerIdeal k A ⊥

instance isHopfIdeal_centerIdeal : (centerIdeal k A).IsHopfIdeal k :=
  isHopfIdeal_centralizerIdeal k A ⊥

/-- The **scheme-theoretic center** `Z(G)` of `G = Spec A`. -/
noncomputable def centerScheme : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
  centralizerScheme k A ⊥

/-- The **normalizer Hopf ideal** cutting out the scheme-theoretic normalizer `N_G(H)` of
`H = Spec (A ⧸ J)` inside `G = Spec A`. -/
noncomputable def normalizerIdeal (J : Ideal A) : Ideal A :=
  Ideal.span
    ({x : A | ∃ a ∈ J, ∃ φ : (A ⧸ J) →ₗ[k] k,
        x = (TensorProduct.rid k A)
          ((φ ∘ₗ (Ideal.Quotient.mkₐ k J).toLinearMap).lTensor A (conjCoact k A a))} ∪
     {x : A | ∃ a ∈ J, ∃ φ : (A ⧸ J) →ₗ[k] k,
        x = (TensorProduct.rid k A)
          ((φ ∘ₗ (Ideal.Quotient.mkₐ k J).toLinearMap).lTensor A (invConjCoact k A a))})

/-- Functor-of-points characterization of `normalizerIdeal k A J`. -/
lemma killsIdeal_normalizerIdeal_iff (J : Ideal A) {T : Type u} [CommRing T] [Algebra k T]
    (g : WithConv (A →ₐ[k] T)) :
    KillsIdeal k A (normalizerIdeal k A J) g ↔
      ∀ (T' : Type u) [CommRing T'] [Algebra k T'] (ψ : T →ₐ[k] T')
        (h : WithConv (A →ₐ[k] T')), KillsIdeal k A J h →
        KillsIdeal k A J (WithConv.toConv (ψ.comp g.ofConv) * h * (WithConv.toConv (ψ.comp g.ofConv))⁻¹) ∧
        KillsIdeal k A J ((WithConv.toConv (ψ.comp g.ofConv))⁻¹ * h * WithConv.toConv (ψ.comp g.ofConv)) := by
  have hmid : KillsIdeal k A (normalizerIdeal k A J) g ↔
      (∀ a ∈ J, (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) (conjCoact k A a) = 0) ∧
      (∀ a ∈ J, (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) (invConjCoact k A a) = 0) := by
    have hcomm_ev : ∀ (φ : (A ⧸ J) →ₗ[k] k) (z : A ⊗[k] A),
        g.ofConv ((TensorProduct.rid k A) ((φ ∘ₗ (Ideal.Quotient.mkₐ k J).toLinearMap).lTensor A z)) =
          (TensorProduct.rid k T) (φ.lTensor T ((Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) z)) := by
      intro φ z
      induction z using TensorProduct.inductionOn with
      | tmul a₁ a₂ => simp [TensorProduct.rid_tmul, Algebra.smul_def]
      | add u v hu hv => simp only [map_add, hu, hv]
    constructor
    · intro hkill
      refine ⟨fun a ha => tensor_eq_zero_of_forall_lTensor_eq_zero _ fun φ => ?_,
              fun a ha => tensor_eq_zero_of_forall_lTensor_eq_zero _ fun φ => ?_⟩
      · rw [← hcomm_ev φ]; exact hkill _ (Ideal.subset_span (Or.inl ⟨a, ha, φ, rfl⟩))
      · rw [← hcomm_ev φ]; exact hkill _ (Ideal.subset_span (Or.inr ⟨a, ha, φ, rfl⟩))
    · rintro ⟨h1, h2⟩ x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ (⟨a, ha, φ, rfl⟩ | ⟨a, ha, φ, rfl⟩)
        · rw [hcomm_ev φ, h1 a ha, map_zero, map_zero]
        · rw [hcomm_ev φ, h2 a ha, map_zero, map_zero]
      · exact map_zero g.ofConv
      · intro x y _ _ hx' hy'; rw [map_add, hx', hy', add_zero]
      · intro r x _ hx'; rw [smul_eq_mul, map_mul, hx', mul_zero]
  rw [hmid]
  constructor
  · rintro ⟨h1, h2⟩ T' _ _ ψ h hh
    let hQ : (A ⧸ J) →ₐ[k] T' := Ideal.Quotient.liftₐ J h.ofConv hh
    let liftMap : (T ⊗[k] (A ⧸ J)) →ₐ[k] T' :=
      Algebra.TensorProduct.lift ψ hQ (fun _ _ => Commute.all _ _)
    have hcomp : liftMap.comp (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) =
        Algebra.TensorProduct.lift (ψ.comp g.ofConv) h.ofConv (fun _ _ => Commute.all _ _) := by
      apply Algebra.TensorProduct.ext'; intro a₁ a₂
      simp [liftMap, hQ, Algebra.TensorProduct.lift_tmul]; rfl
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [← lift_conjCoact k A, ← hcomp]
      change liftMap ((Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) (conjCoact k A a)) = 0
      rw [h1 a ha, map_zero]
    · rw [← lift_invConjCoact k A, ← hcomp]
      change liftMap ((Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) (invConjCoact k A a)) = 0
      rw [h2 a ha, map_zero]
  · intro hall
    let T' := T ⊗[k] (A ⧸ J)
    let ψ : T →ₐ[k] T' := Algebra.TensorProduct.includeLeft
    let h : WithConv (A →ₐ[k] T') :=
      WithConv.toConv (Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ k J))
    have hh : KillsIdeal k A J h := fun x hx => by
      change (1 : T) ⊗ₜ[k] Ideal.Quotient.mk J x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.tmul_zero]
    have hlift : Algebra.TensorProduct.lift (ψ.comp g.ofConv) h.ofConv (fun _ _ => Commute.all _ _) =
        Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J) := by
      apply Algebra.TensorProduct.ext'; intro a₁ a₂
      change (g.ofConv a₁ ⊗ₜ[k] (1 : A ⧸ J)) * ((1 : T) ⊗ₜ[k] Ideal.Quotient.mk J a₂) =
        g.ofConv a₁ ⊗ₜ[k] Ideal.Quotient.mk J a₂
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hboth := hall T' ψ h hh
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [← hlift, lift_conjCoact k A]; exact hboth.1 a ha
    · rw [← hlift, lift_invConjCoact k A]; exact hboth.2 a ha

instance isHopfIdeal_normalizerIdeal (J : Ideal A) : (normalizerIdeal k A J).IsHopfIdeal k := by
  apply isHopfIdeal_of_forall_subgroup k A
  intro T _ _
  refine ⟨{
    carrier := {g | ∀ (T' : Type u) [CommRing T'] [Algebra k T'] (ψ : T →ₐ[k] T')
      (h : WithConv (A →ₐ[k] T')), KillsIdeal k A J h →
      KillsIdeal k A J (WithConv.toConv (ψ.comp g.ofConv) * h * (WithConv.toConv (ψ.comp g.ofConv))⁻¹) ∧
      KillsIdeal k A J ((WithConv.toConv (ψ.comp g.ofConv))⁻¹ * h * WithConv.toConv (ψ.comp g.ofConv))}
    one_mem' := fun T' _ _ ψ h hh => by
      have h1 : WithConv.toConv (ψ.comp (1 : WithConv (A →ₐ[k] T)).ofConv) = 1 := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        exact ψ.commutes _
      rw [h1, one_mul, inv_one, mul_one, one_mul, mul_one]; exact ⟨hh, hh⟩
    mul_mem' := fun {g₁ g₂} h₁ h₂ T' _ _ ψ h hh => by
      have hcomp : WithConv.toConv (ψ.comp (g₁ * g₂).ofConv) =
          WithConv.toConv (ψ.comp g₁.ofConv) * WithConv.toConv (ψ.comp g₂.ofConv) := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
        rw [AlgHom.convMul_def, AlgHom.convMul_def]
        have hm : (ψ.comp (Algebra.TensorProduct.lmul' k)).toLinearMap ∘ₗ
              (Algebra.TensorProduct.map g₁.ofConv g₂.ofConv).toLinearMap =
            (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
              (Algebra.TensorProduct.map (ψ.comp g₁.ofConv) (ψ.comp g₂.ofConv)).toLinearMap := by
          apply TensorProduct.ext'; intro x y; simp
        exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)
      rw [hcomp, mul_inv_rev]
      refine ⟨?_, ?_⟩
      · have hstep := (h₁ T' ψ _ (h₂ T' ψ h hh).1).1
        simpa [mul_assoc] using hstep
      · have hstep := (h₂ T' ψ _ (h₁ T' ψ h hh).2).2
        simpa [mul_assoc] using hstep
    inv_mem' := fun {g} hg T' _ _ ψ h hh => by
      have hinv : WithConv.toConv (ψ.comp g⁻¹.ofConv) = (WithConv.toConv (ψ.comp g.ofConv))⁻¹ := rfl
      rw [hinv, inv_inv]
      exact ⟨(hg T' ψ h hh).2, (hg T' ψ h hh).1⟩ },
    fun g => (killsIdeal_normalizerIdeal_iff k A J g).symm⟩

/-- The **scheme-theoretic normalizer** `N_G(H)` of `H = Spec (A ⧸ J)` inside `G = Spec A`. -/
noncomputable def normalizerScheme (J : Ideal A) :
    ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
  ClosedSubgroupScheme.ofHopfIdeal k A (normalizerIdeal k A J)

/-- Scheme-theoretic containment `C_G(H) ≤ N_G(H)` (`normalizerIdeal ≤ centralizerIdeal`). -/
lemma normalizerIdeal_le_centralizerIdeal (J : Ideal A) :
    normalizerIdeal k A J ≤ centralizerIdeal k A J := by
  let B := A ⧸ centralizerIdeal k A J
  let π : WithConv (A →ₐ[k] B) := WithConv.toConv (Ideal.Quotient.mkₐ k (centralizerIdeal k A J))
  have hkillC : KillsIdeal k A (centralizerIdeal k A J) π := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hkillN : KillsIdeal k A (normalizerIdeal k A J) π := by
    rw [killsIdeal_normalizerIdeal_iff]
    intro T' _ _ ψ h hh
    have hcomm := (killsIdeal_centralizerIdeal_iff k A J π).mp hkillC T' ψ h hh
    refine ⟨hcomm.symm ▸ hh, ?_⟩
    have hcomm' : (WithConv.toConv (ψ.comp π.ofConv))⁻¹ * h * WithConv.toConv (ψ.comp π.ofConv) = h := by
      calc (WithConv.toConv (ψ.comp π.ofConv))⁻¹ * h * WithConv.toConv (ψ.comp π.ofConv)
          = (WithConv.toConv (ψ.comp π.ofConv))⁻¹ *
              (WithConv.toConv (ψ.comp π.ofConv) * h * (WithConv.toConv (ψ.comp π.ofConv))⁻¹) *
              WithConv.toConv (ψ.comp π.ofConv) := by rw [hcomm]
        _ = h := by group
    exact hcomm'.symm ▸ hh
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hkillN x hx)

/-- The **centralizer Hopf ideal of a set of `k`-points** `S ⊆ G(k)`: cuts out `C_G(S)`. -/
noncomputable def centralizerSetIdeal (S : Set (WithConv (A →ₐ[k] k))) : Ideal A :=
  Ideal.span {x : A | ∃ s ∈ S, ∃ a : A,
    x = (TensorProduct.rid k A) (s.ofConv.toLinearMap.lTensor A (conjCoact k A a)) -
      algebraMap k A (s.ofConv a)}

lemma killsIdeal_centralizerSetIdeal_iff (S : Set (WithConv (A →ₐ[k] k)))
    {T : Type u} [CommRing T] [Algebra k T] (g : WithConv (A →ₐ[k] T)) :
    KillsIdeal k A (centralizerSetIdeal k A S) g ↔
      ∀ s ∈ S, g * WithConv.toConv ((Algebra.ofId k T).comp s.ofConv) * g⁻¹ =
        WithConv.toConv ((Algebra.ofId k T).comp s.ofConv) := by
  have hval : ∀ (s : WithConv (A →ₐ[k] k)) (a : A),
      g.ofConv ((TensorProduct.rid k A) (s.ofConv.toLinearMap.lTensor A (conjCoact k A a)) -
        algebraMap k A (s.ofConv a)) =
        (g * WithConv.toConv ((Algebra.ofId k T).comp s.ofConv) * g⁻¹).ofConv a -
          algebraMap k T (s.ofConv a) := by
    intro s a
    rw [map_sub, AlgHom.commutes, ← lift_conjCoact k A]
    congr 1
    have hm : g.ofConv.toLinearMap ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ s.ofConv.toLinearMap.lTensor A =
        (Algebra.TensorProduct.lift g.ofConv ((Algebra.ofId k T).comp s.ofConv)
          (fun _ _ => Commute.all _ _)).toLinearMap := by
      apply TensorProduct.ext'; intro a₁ a₂
      simp [TensorProduct.rid_tmul, Algebra.TensorProduct.lift_tmul, Algebra.smul_def, mul_comm]
    exact LinearMap.congr_fun hm (conjCoact k A a)
  constructor
  · intro hkill s hs
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    have h0 := hkill _ (Ideal.subset_span ⟨s, hs, a, rfl⟩)
    rw [hval] at h0
    exact sub_eq_zero.mp h0
  · intro hall x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨s, hs, a, rfl⟩
      rw [hval, hall s hs]
      exact sub_self _
    · exact map_zero g.ofConv
    · intro x y _ _ hx' hy'; rw [map_add, hx', hy', add_zero]
    · intro r x _ hx'; rw [smul_eq_mul, map_mul, hx', mul_zero]

instance isHopfIdeal_centralizerSetIdeal (S : Set (WithConv (A →ₐ[k] k))) :
    (centralizerSetIdeal k A S).IsHopfIdeal k := by
  apply isHopfIdeal_of_forall_subgroup k A
  intro T _ _
  refine ⟨{
    carrier := {g | ∀ s ∈ S, g * WithConv.toConv ((Algebra.ofId k T).comp s.ofConv) * g⁻¹ =
      WithConv.toConv ((Algebra.ofId k T).comp s.ofConv)}
    one_mem' := fun s _ => by group
    mul_mem' := fun {g₁ g₂} h₁ h₂ s hs => by
      rw [mul_inv_rev]
      calc g₁ * g₂ * WithConv.toConv ((Algebra.ofId k T).comp s.ofConv) * (g₂⁻¹ * g₁⁻¹)
          = g₁ * (g₂ * WithConv.toConv ((Algebra.ofId k T).comp s.ofConv) * g₂⁻¹) * g₁⁻¹ := by group
        _ = g₁ * WithConv.toConv ((Algebra.ofId k T).comp s.ofConv) * g₁⁻¹ := by rw [h₂ s hs]
        _ = WithConv.toConv ((Algebra.ofId k T).comp s.ofConv) := h₁ s hs
    inv_mem' := fun {g} hg s hs => by
      rw [inv_inv]
      calc g⁻¹ * WithConv.toConv ((Algebra.ofId k T).comp s.ofConv) * g
          = g⁻¹ * (g * WithConv.toConv ((Algebra.ofId k T).comp s.ofConv) * g⁻¹) * g := by rw [hg s hs]
        _ = WithConv.toConv ((Algebra.ofId k T).comp s.ofConv) := by group },
    fun g => (killsIdeal_centralizerSetIdeal_iff k A S g).symm⟩

/-- The **scheme-theoretic centralizer** `C_G(S)` of any subset `S ⊆ G(k)`. -/
noncomputable def centralizerSetScheme (S : Set (WithConv (A →ₐ[k] k))) :
    ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
  ClosedSubgroupScheme.ofHopfIdeal k A (centralizerSetIdeal k A S)

/-- Over `k = k̄`, if `A ⧸ J` is reduced and finitely generated, a `k`-point `g ∈ G(k)` lies in
`C_G(H)(k)` iff `g` commutes with every `h ∈ H(k)`! -/
theorem killsIdeal_centralizerIdeal_kPoints_iff [IsAlgClosed k] [Algebra.FiniteType k A]
    (J : Ideal A) [_root_.IsReduced (A ⧸ J)] (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (centralizerIdeal k A J) g ↔
      ∀ h : WithConv (A →ₐ[k] k), KillsIdeal k A J h → g * h * g⁻¹ = h := by
  constructor
  · intro hkill h hh
    have h1 := (killsIdeal_centralizerIdeal_iff k A J g).mp hkill k (AlgHom.id k k) h hh
    simpa using h1
  · intro hall
    -- Check `(g ⊗ mk_J) (conjCoact a - 1 ⊗ a) = 0` in `k ⊗[k] (A ⧸ J) ≃ A ⧸ J` using reducedness of `A ⧸ J`!
    rw [killsIdeal_centralizerIdeal_iff]
    have hzero : ∀ a : A, (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J))
        (conjCoact k A a - (1 : A) ⊗ₜ[k] a) = 0 := by
      intro a
      let eL : (k ⊗[k] (A ⧸ J)) ≃ₐ[k] (A ⧸ J) := Algebra.TensorProduct.lid k (A ⧸ J)
      apply eL.injective; rw [map_zero]
      apply (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A ⧸ J) (a := _) ?_).eq_zero
      intro hQ
      let h : WithConv (A →ₐ[k] k) := WithConv.toConv (hQ.comp (Ideal.Quotient.mkₐ k J))
      have hh : KillsIdeal k A J h := fun x hx => by
        change hQ (Ideal.Quotient.mk J x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      have hcomp : (hQ.comp eL.toAlgHom).comp (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) =
          Algebra.TensorProduct.lift g.ofConv h.ofConv (fun _ _ => Commute.all _ _) := by
        apply Algebra.TensorProduct.ext'; intro a₁ a₂
        simp [eL, h, Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
      change ((hQ.comp eL.toAlgHom).comp (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)))
        (conjCoact k A a - (1 : A) ⊗ₜ[k] a) = 0
      rw [hcomp, map_sub, lift_conjCoact k A, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
        hall h hh, sub_self]
    intro T' _ _ ψ h hh
    let hQ : (A ⧸ J) →ₐ[k] T' := Ideal.Quotient.liftₐ J h.ofConv hh
    let liftMap : (k ⊗[k] (A ⧸ J)) →ₐ[k] T' :=
      Algebra.TensorProduct.lift ψ hQ (fun _ _ => Commute.all _ _)
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
    rw [← lift_conjCoact k A]
    have hcomp : liftMap.comp (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) =
        Algebra.TensorProduct.lift (ψ.comp g.ofConv) h.ofConv (fun _ _ => Commute.all _ _) := by
      apply Algebra.TensorProduct.ext'; intro a₁ a₂
      simp [liftMap, hQ, Algebra.TensorProduct.lift_tmul]; rfl
    have h0 := congrArg liftMap (hzero a)
    rw [map_zero, ← AlgHom.comp_apply, hcomp, map_sub, Algebra.TensorProduct.lift_tmul,
      map_one, one_mul] at h0
    exact sub_eq_zero.mp h0

/-- Over `k = k̄`, if `A ⧸ J` is reduced and finitely generated, a `k`-point `g ∈ G(k)` lies in
`N_G(H)(k)` iff `g H(k) g⁻¹ = H(k)`! -/
theorem killsIdeal_normalizerIdeal_kPoints_iff [IsAlgClosed k] [Algebra.FiniteType k A]
    (J : Ideal A) [_root_.IsReduced (A ⧸ J)] (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (normalizerIdeal k A J) g ↔
      ∀ h : WithConv (A →ₐ[k] k), KillsIdeal k A J h →
        KillsIdeal k A J (g * h * g⁻¹) ∧ KillsIdeal k A J (g⁻¹ * h * g) := by
  constructor
  · intro hkill h hh
    have h1 := (killsIdeal_normalizerIdeal_iff k A J g).mp hkill k (AlgHom.id k k) h hh
    simpa using h1
  · intro hall
    rw [killsIdeal_normalizerIdeal_iff]
    have hzero1 : ∀ a ∈ J, (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) (conjCoact k A a) = 0 := by
      intro a ha
      let eL : (k ⊗[k] (A ⧸ J)) ≃ₐ[k] (A ⧸ J) := Algebra.TensorProduct.lid k (A ⧸ J)
      apply eL.injective; rw [map_zero]
      apply (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A ⧸ J) (a := _) ?_).eq_zero
      intro hQ
      let h : WithConv (A →ₐ[k] k) := WithConv.toConv (hQ.comp (Ideal.Quotient.mkₐ k J))
      have hh : KillsIdeal k A J h := fun x hx => by
        change hQ (Ideal.Quotient.mk J x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      have hcomp : (hQ.comp eL.toAlgHom).comp (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) =
          Algebra.TensorProduct.lift g.ofConv h.ofConv (fun _ _ => Commute.all _ _) := by
        apply Algebra.TensorProduct.ext'; intro a₁ a₂
        simp [eL, h, Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
      change ((hQ.comp eL.toAlgHom).comp (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)))
        (conjCoact k A a) = 0
      rw [hcomp, lift_conjCoact k A]
      exact (hall h hh).1 a ha
    have hzero2 : ∀ a ∈ J, (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) (invConjCoact k A a) = 0 := by
      intro a ha
      let eL : (k ⊗[k] (A ⧸ J)) ≃ₐ[k] (A ⧸ J) := Algebra.TensorProduct.lid k (A ⧸ J)
      apply eL.injective; rw [map_zero]
      apply (isNilpotent_of_forall_algHom_eq_zero (k := k) (A := A ⧸ J) (a := _) ?_).eq_zero
      intro hQ
      let h : WithConv (A →ₐ[k] k) := WithConv.toConv (hQ.comp (Ideal.Quotient.mkₐ k J))
      have hh : KillsIdeal k A J h := fun x hx => by
        change hQ (Ideal.Quotient.mk J x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      have hcomp : (hQ.comp eL.toAlgHom).comp (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) =
          Algebra.TensorProduct.lift g.ofConv h.ofConv (fun _ _ => Commute.all _ _) := by
        apply Algebra.TensorProduct.ext'; intro a₁ a₂
        simp [eL, h, Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
      change ((hQ.comp eL.toAlgHom).comp (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)))
        (invConjCoact k A a) = 0
      rw [hcomp, lift_invConjCoact k A]
      exact (hall h hh).2 a ha
    intro T' _ _ ψ h hh
    let hQ : (A ⧸ J) →ₐ[k] T' := Ideal.Quotient.liftₐ J h.ofConv hh
    let liftMap : (k ⊗[k] (A ⧸ J)) →ₐ[k] T' :=
      Algebra.TensorProduct.lift ψ hQ (fun _ _ => Commute.all _ _)
    have hcomp : liftMap.comp (Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) =
        Algebra.TensorProduct.lift (ψ.comp g.ofConv) h.ofConv (fun _ _ => Commute.all _ _) := by
      apply Algebra.TensorProduct.ext'; intro a₁ a₂
      simp [liftMap, hQ, Algebra.TensorProduct.lift_tmul]; rfl
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [← lift_conjCoact k A, ← hcomp]
      change liftMap ((Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) (conjCoact k A a)) = 0
      rw [hzero1 a ha, map_zero]
    · rw [← lift_invConjCoact k A, ← hcomp]
      change liftMap ((Algebra.TensorProduct.map g.ofConv (Ideal.Quotient.mkₐ k J)) (invConjCoact k A a)) = 0
      rw [hzero2 a ha, map_zero]

end FieldCentralizers

end CentralizerNormalizerCenter

/-! ### 5. Rigidity of Tori (`N_G(D)° ≤ C_G(D)`) and Finiteness of the Weyl Group -/

section RigidityOfTori

open scoped CategoryTheory.MonObj

/-- Abstract convolution-group conjugation identity for `rigidity_of_diagonalizable`:
separated over an abstract `[CommRing T₂] [Algebra k T₂]` so Lean never unfolds nested tensor
product instances when matching `WithConv` multiplication. -/
private lemma rigidity_comul_aux {k A T₂ : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing T₂] [Algebra k T₂]
    (g₂ h₁ h₂ : WithConv (A →ₐ[k] T₂)) (a : A) :
    (Algebra.TensorProduct.lift g₂.ofConv
        ((Algebra.TensorProduct.lift h₁.ofConv h₂.ofConv (fun _ _ => Commute.all _ _)).comp
          (Bialgebra.comulAlgHom k A))
        (fun _ _ => Commute.all _ _))
        (conjCoact k A a) =
      (Algebra.TensorProduct.lift
          ((Algebra.TensorProduct.lift g₂.ofConv h₁.ofConv (fun _ _ => Commute.all _ _)).comp
            (conjCoact k A))
          ((Algebra.TensorProduct.lift g₂.ofConv h₂.ofConv (fun _ _ => Commute.all _ _)).comp
            (conjCoact k A))
          (fun _ _ => Commute.all _ _))
        (Coalgebra.comul (R := k) a) := by
  have h12 : (Algebra.TensorProduct.lift h₁.ofConv h₂.ofConv (fun _ _ => Commute.all _ _)).comp
      (Bialgebra.comulAlgHom k A) = (h₁ * h₂).ofConv := by
    apply AlgHom.ext; intro x
    rw [AlgHom.convMul_def]
    have hm : (Algebra.TensorProduct.lift h₁.ofConv h₂.ofConv (fun _ _ => Commute.all _ _)).toLinearMap =
        (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
          (Algebra.TensorProduct.map h₁.ofConv h₂.ofConv).toLinearMap := by
      apply TensorProduct.ext'; intro u v; simp [Algebra.TensorProduct.lift_tmul]
    exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) x)
  rw [h12, lift_conjCoact k A]
  have hgrp : g₂ * (h₁ * h₂) * g₂⁻¹ = (g₂ * h₁ * g₂⁻¹) * (g₂ * h₂ * g₂⁻¹) := by group
  rw [hgrp, AlgHom.convMul_def]
  have hm : (Algebra.TensorProduct.lmul' k).toLinearMap ∘ₗ
        (Algebra.TensorProduct.map (g₂ * h₁ * g₂⁻¹).ofConv (g₂ * h₂ * g₂⁻¹).ofConv).toLinearMap =
      (Algebra.TensorProduct.lift
          ((Algebra.TensorProduct.lift g₂.ofConv h₁.ofConv (fun _ _ => Commute.all _ _)).comp
            (conjCoact k A))
          ((Algebra.TensorProduct.lift g₂.ofConv h₂.ofConv (fun _ _ => Commute.all _ _)).comp
            (conjCoact k A))
          (fun _ _ => Commute.all _ _)).toLinearMap := by
    apply TensorProduct.ext'; intro u v
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lift_tmul,
      AlgHom.comp_apply, lift_conjCoact k A]
  exact LinearMap.congr_fun hm (Coalgebra.comul (R := k) a)

/-- Abstract `hα₀_comul` helper over `T₂ = (B ⊗[k] (A ⧸ I)) ⊗[B] (B ⊗[k] (A ⧸ I))`:
proves `αB` commutes with `Coalgebra.comul (R := B)` on `1 ⊗ₜ y` without nested `WithConv` diamonds. -/
private lemma rigidity_comul_tmul {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing B] [Algebra k B] (I : Ideal A) [I.IsHopfIdeal k]
    (π : A →ₐ[k] B)
    (hkill_I : ∀ a ∈ I, (Algebra.TensorProduct.map π (Ideal.Quotient.mkₐ k I)) (conjCoact k A a) = 0)
    (a : A) :
    let α₀ : (A ⧸ I) →ₐ[k] (B ⊗[k] (A ⧸ I)) :=
      Ideal.Quotient.liftₐ I
        ((Algebra.TensorProduct.map π (Ideal.Quotient.mkₐ k I)).comp (conjCoact k A)) hkill_I
    let αB : (B ⊗[k] (A ⧸ I)) →ₐ[B] (B ⊗[k] (A ⧸ I)) :=
      Algebra.TensorProduct.lift (Algebra.ofId B (B ⊗[k] (A ⧸ I))) α₀ (fun _ _ => Commute.all _ _)
    Coalgebra.comul (R := B) (α₀ (Ideal.Quotient.mk I a)) =
      (TensorProduct.map αB.toLinearMap αB.toLinearMap)
        (Coalgebra.comul (R := B) ((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I a)) := by
  intro α₀ αB
  let T₂ := (B ⊗[k] (A ⧸ I)) ⊗[B] (B ⊗[k] (A ⧸ I))
  have hcomm_T₂ : ∀ x y : T₂, Commute x y := fun x y => mul_comm x y
  have hαB_one : ∀ y : A ⧸ I, αB ((1 : B) ⊗ₜ[k] y) = α₀ y := fun y => by
    simp [αB, Algebra.TensorProduct.lift_tmul, show (1 : B) ⊗ₜ[k] (1 : A ⧸ I) = 1 from rfl]
  let inclL : (B ⊗[k] (A ⧸ I)) →ₐ[B] T₂ := Algebra.TensorProduct.includeLeft
  let inclR : (B ⊗[k] (A ⧸ I)) →ₐ[B] T₂ := Algebra.TensorProduct.includeRight
  let g₂ : WithConv (A →ₐ[k] T₂) :=
    WithConv.toConv ((inclL.restrictScalars k).comp (Algebra.TensorProduct.includeLeft.comp π))
  let h₁ : WithConv (A →ₐ[k] T₂) :=
    WithConv.toConv ((inclL.restrictScalars k).comp
      (Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ k I)))
  let h₂ : WithConv (A →ₐ[k] T₂) :=
    WithConv.toConv ((inclR.restrictScalars k).comp
      (Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ k I)))
  let h₁₂ :=
    (Algebra.TensorProduct.lift h₁.ofConv h₂.ofConv (fun _ _ => hcomm_T₂ _ _)).comp
      (Bialgebra.comulAlgHom k A)
  have hL : Coalgebra.comul (R := B) (α₀ (Ideal.Quotient.mk I a)) =
      (Algebra.TensorProduct.lift g₂.ofConv h₁₂ (fun _ _ => hcomm_T₂ _ _)) (conjCoact k A a) := by
    have hcom_map : ((Bialgebra.comulAlgHom B (B ⊗[k] (A ⧸ I))).restrictScalars k).comp
          (Algebra.TensorProduct.map π (Ideal.Quotient.mkₐ k I)) =
        Algebra.TensorProduct.lift g₂.ofConv h₁₂ (fun _ _ => hcomm_T₂ _ _) := by
      apply Algebra.TensorProduct.ext'; intro a₁ a₂
      change Coalgebra.comul (R := B) (π a₁ ⊗ₜ[k] Ideal.Quotient.mk I a₂) =
        g₂.ofConv a₁ * h₁₂ a₂
      have hcom_tmul : Coalgebra.comul (R := B) (π a₁ ⊗ₜ[k] Ideal.Quotient.mk I a₂) =
          (π a₁ ⊗ₜ[k] (1 : A ⧸ I)) ⊗ₜ[B] ((1 : B) ⊗ₜ[k] (1 : A ⧸ I)) *
            Coalgebra.comul (R := B) ((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I a₂) := by
        have hmul : π a₁ ⊗ₜ[k] Ideal.Quotient.mk I a₂ =
            algebraMap B (B ⊗[k] (A ⧸ I)) (π a₁) * ((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I a₂) := by
          change π a₁ ⊗ₜ[k] Ideal.Quotient.mk I a₂ =
            (π a₁ ⊗ₜ[k] (1 : A ⧸ I)) * ((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I a₂)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        change Bialgebra.comulAlgHom B (B ⊗[k] (A ⧸ I)) (π a₁ ⊗ₜ[k] Ideal.Quotient.mk I a₂) = _
        rw [hmul, map_mul, AlgHom.commutes]; rfl
      rw [hcom_tmul]
      congr 1
      change Coalgebra.comul (R := B) ((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I a₂) =
        (Algebra.TensorProduct.lift h₁.ofConv h₂.ofConv (fun _ _ => hcomm_T₂ _ _))
          (Coalgebra.comul (R := k) a₂)
      rw [TensorProduct.comul_tmul, Bialgebra.Quotient.comul_mk]
      generalize Coalgebra.comul (R := k) a₂ = za
      induction za using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
          Algebra.TensorProduct.lift_tmul]
        change ((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I u) ⊗ₜ[B] ((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I v) =
          (((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I u) ⊗ₜ[B] (1 : B ⊗[k] (A ⧸ I))) *
            ((1 : B ⊗[k] (A ⧸ I)) ⊗ₜ[B] ((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I v))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add u v hu hv => simp only [map_add, TensorProduct.tmul_add, hu, hv]
    exact AlgHom.congr_fun hcom_map (conjCoact k A a)
  have hm1 : (inclL.restrictScalars k).comp
        (Algebra.TensorProduct.map π (Ideal.Quotient.mkₐ k I)) =
      Algebra.TensorProduct.lift g₂.ofConv h₁.ofConv (fun _ _ => hcomm_T₂ _ _) := by
    apply Algebra.TensorProduct.ext'; intro a₁ a₂
    change (π a₁ ⊗ₜ[k] Ideal.Quotient.mk I a₂) ⊗ₜ[B] (1 : B ⊗[k] (A ⧸ I)) =
      ((π a₁ ⊗ₜ[k] (1 : A ⧸ I)) ⊗ₜ[B] (1 : B ⊗[k] (A ⧸ I))) *
        (((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I a₂) ⊗ₜ[B] (1 : B ⊗[k] (A ⧸ I)))
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  have hm2 : (inclR.restrictScalars k).comp
        (Algebra.TensorProduct.map π (Ideal.Quotient.mkₐ k I)) =
      Algebra.TensorProduct.lift g₂.ofConv h₂.ofConv (fun _ _ => hcomm_T₂ _ _) := by
    apply Algebra.TensorProduct.ext'; intro a₁ a₂
    change (1 : B ⊗[k] (A ⧸ I)) ⊗ₜ[B] (π a₁ ⊗ₜ[k] Ideal.Quotient.mk I a₂) =
      ((π a₁ ⊗ₜ[k] (1 : A ⧸ I)) ⊗ₜ[B] (1 : B ⊗[k] (A ⧸ I))) *
        ((1 : B ⊗[k] (A ⧸ I)) ⊗ₜ[B] ((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I a₂))
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hsm : π a₁ ⊗ₜ[k] Ideal.Quotient.mk I a₂ =
        π a₁ • ((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I a₂) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hsm1 : π a₁ ⊗ₜ[k] (1 : A ⧸ I) = π a₁ • (1 : B ⊗[k] (A ⧸ I)) := by
      change π a₁ ⊗ₜ[k] (1 : A ⧸ I) = π a₁ • ((1 : B) ⊗ₜ[k] (1 : A ⧸ I))
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsm, hsm1, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have hR : (TensorProduct.map αB.toLinearMap αB.toLinearMap)
        (Coalgebra.comul (R := B) ((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I a)) =
      (Algebra.TensorProduct.lift
          ((Algebra.TensorProduct.lift g₂.ofConv h₁.ofConv (fun _ _ => hcomm_T₂ _ _)).comp
            (conjCoact k A))
          ((Algebra.TensorProduct.lift g₂.ofConv h₂.ofConv (fun _ _ => hcomm_T₂ _ _)).comp
            (conjCoact k A))
          (fun _ _ => hcomm_T₂ _ _))
        (Coalgebra.comul (R := k) a) := by
    rw [TensorProduct.comul_tmul, Bialgebra.Quotient.comul_mk]
    generalize Coalgebra.comul (R := k) a = za
    induction za using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply]
      have hu : (Algebra.TensorProduct.lift g₂.ofConv h₁.ofConv (fun _ _ => hcomm_T₂ _ _))
          (conjCoact k A u) = inclL (α₀ (Ideal.Quotient.mk I u)) :=
        (AlgHom.congr_fun hm1 (conjCoact k A u)).symm
      have hv : (Algebra.TensorProduct.lift g₂.ofConv h₂.ofConv (fun _ _ => hcomm_T₂ _ _))
          (conjCoact k A v) = inclR (α₀ (Ideal.Quotient.mk I v)) :=
        (AlgHom.congr_fun hm2 (conjCoact k A v)).symm
      rw [hu, hv]
      change αB ((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I u) ⊗ₜ[B]
          αB ((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I v) =
        inclL (α₀ (Ideal.Quotient.mk I u)) * inclR (α₀ (Ideal.Quotient.mk I v))
      rw [hαB_one, hαB_one]
      change α₀ (Ideal.Quotient.mk I u) ⊗ₜ[B] α₀ (Ideal.Quotient.mk I v) =
        (α₀ (Ideal.Quotient.mk I u) ⊗ₜ[B] (1 : B ⊗[k] (A ⧸ I))) *
          ((1 : B ⊗[k] (A ⧸ I)) ⊗ₜ[B] α₀ (Ideal.Quotient.mk I v))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add u v hu hv => simp only [map_add, TensorProduct.tmul_add, hu, hv]
  exact hL.trans ((@rigidity_comul_aux k A T₂ _ _ _ inferInstance inferInstance g₂ h₁ h₂ a).trans hR.symm)

/-- **Rigidity of Diagonalisable Subgroups (and Tori)**: let `G = Spec A` be an affine group
scheme over a field `k`, `I` a Hopf ideal with `A ⧸ I ≃ₐc[k] DiagHopf k M` (so `D = Spec (A ⧸ I)`
is diagonalisable — in particular any split torus), and `π : A →ₐ[k] B` a `k`-algebra hom into an
integral domain `B` such that:
1. `π` factors through `N_G(D)` (`KillsIdeal k A (normalizerIdeal k A I) (WithConv.toConv π)`), and
2. `B` has a `k`-point `εB : B →ₐ[k] k` lying over the identity (`εB ∘ π = ε_A`).
Then `π` factors through `C_G(D)` (`KillsIdeal k A (centralizerIdeal k A I) (WithConv.toConv π)`),
i.e. **every connected reduced scheme inside `N_G(D)` containing `1` centralizes `D` scheme-theoretically**! -/
theorem rigidity_of_diagonalizable {k A B M : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    [CommRing B] [Algebra k B] [IsDomain B] [AddCommGroup M]
    (I : Ideal A) [I.IsHopfIdeal k] (eD : (A ⧸ I) ≃ₐc[k] DiagHopf k M)
    (π : A →ₐ[k] B) (hN : KillsIdeal k A (normalizerIdeal k A I) (WithConv.toConv π))
    (εB : B →ₐ[k] k) (hεB : εB.comp π = Bialgebra.counitAlgHom k A) :
    KillsIdeal k A (centralizerIdeal k A I) (WithConv.toConv π) := by
  -- Step 1: The conjugation coaction descends to `α₀ : (A ⧸ I) →ₐ[k] B ⊗[k] (A ⧸ I)`!
  have hkill_I : ∀ a ∈ I,
      (Algebra.TensorProduct.map π (Ideal.Quotient.mkₐ k I)) (conjCoact k A a) = 0 := by
    intro a ha
    let T' := B ⊗[k] (A ⧸ I)
    let ψ : B →ₐ[k] T' := Algebra.TensorProduct.includeLeft
    let h : WithConv (A →ₐ[k] T') :=
      WithConv.toConv (Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ k I))
    have hh : KillsIdeal k A I h := fun x hx => by
      change (1 : B) ⊗ₜ[k] Ideal.Quotient.mk I x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.tmul_zero]
    have hlift : Algebra.TensorProduct.lift (ψ.comp π) h.ofConv (fun _ _ => Commute.all _ _) =
        Algebra.TensorProduct.map π (Ideal.Quotient.mkₐ k I) := by
      apply Algebra.TensorProduct.ext'; intro a₁ a₂
      change (π a₁ ⊗ₜ[k] (1 : A ⧸ I)) * ((1 : B) ⊗ₜ[k] Ideal.Quotient.mk I a₂) =
        π a₁ ⊗ₜ[k] Ideal.Quotient.mk I a₂
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← hlift, lift_conjCoact k A]
    exact ((killsIdeal_normalizerIdeal_iff k A I (WithConv.toConv π)).mp hN T' ψ h hh).1 a ha
  let α₀ : (A ⧸ I) →ₐ[k] (B ⊗[k] (A ⧸ I)) :=
    Ideal.Quotient.liftₐ I
      ((Algebra.TensorProduct.map π (Ideal.Quotient.mkₐ k I)).comp (conjCoact k A)) hkill_I
  -- Step 2: `α₀` extends to a `B`-algebra endomorphism `αB` of `B ⊗[k] (A ⧸ I)` which is a `B`-bialgebra hom!
  let αB : (B ⊗[k] (A ⧸ I)) →ₐ[B] (B ⊗[k] (A ⧸ I)) :=
    Algebra.TensorProduct.lift (Algebra.ofId B (B ⊗[k] (A ⧸ I))) α₀ (fun _ _ => Commute.all _ _)
  have hαB_tmul : ∀ (b : B) (y : A ⧸ I), αB (b ⊗ₜ[k] y) = (b ⊗ₜ[k] (1 : A ⧸ I)) * α₀ y := fun b y => by
    simp [αB, Algebra.TensorProduct.lift_tmul]
  -- Check `αB` preserves `counit` and `comul` over `B` via the convolution group identities!
  have hα₀_counit : ∀ y : A ⧸ I,
      Coalgebra.counit (R := B) (α₀ y) = algebraMap k B (Coalgebra.counit (R := k) y) := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    let cB : (B ⊗[k] (A ⧸ I)) →ₐ[k] B :=
      Algebra.TensorProduct.lift (AlgHom.id k B)
        ((Algebra.ofId k B).comp (Bialgebra.counitAlgHom k (A ⧸ I))) (fun _ _ => Commute.all _ _)
    have hcB_eq : ∀ z : B ⊗[k] (A ⧸ I), Coalgebra.counit (R := B) z = cB z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul b u =>
        simp [cB, Algebra.TensorProduct.lift_tmul, TensorProduct.counit_tmul, Algebra.smul_def, mul_comm]
      | add u v hu hv => simp only [map_add, hu, hv]
    rw [hcB_eq]
    have hcomp : cB.comp (Algebra.TensorProduct.map π (Ideal.Quotient.mkₐ k I)) =
        Algebra.TensorProduct.lift π ((Algebra.ofId k B).comp (Bialgebra.counitAlgHom k A))
          (fun _ _ => Commute.all _ _) := by
      apply Algebra.TensorProduct.ext'; intro a₁ a₂
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, cB,
        Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, Algebra.ofId_apply,
        Bialgebra.counitAlgHom_apply]
      exact congrArg (fun c => π a₁ * algebraMap k B c) (Bialgebra.Quotient.counit_mk I a₂)
    change (cB.comp (Algebra.TensorProduct.map π (Ideal.Quotient.mkₐ k I))) (conjCoact k A a) = _
    rw [hcomp, lift_conjCoact k A]
    have h1 : WithConv.toConv ((Algebra.ofId k B).comp (Bialgebra.counitAlgHom k A)) =
        (1 : WithConv (A →ₐ[k] B)) := rfl
    rw [h1, mul_one, mul_inv_cancel]
    change algebraMap k B (Coalgebra.counit (R := k) a) =
      algebraMap k B (Coalgebra.counit (R := k) (Ideal.Quotient.mk I a))
    rw [Bialgebra.Quotient.counit_mk]
  have hα₀_comul : ∀ y : A ⧸ I,
      Coalgebra.comul (R := B) (α₀ y) =
        (TensorProduct.map αB.toLinearMap αB.toLinearMap)
          (Coalgebra.comul (R := B) ((1 : B) ⊗ₜ[k] y)) := fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact rigidity_comul_tmul I π hkill_I a
  -- Step 3: Conjugate `αB` by `eD : A ⧸ I ≃ₐc[k] DiagHopf k M` and `B ⊗[k] k[M] ≃ₐc[B] B[M]`!
  let eB_D : (B ⊗[k] (A ⧸ I)) ≃ₐc[B] DiagHopf B M :=
    (BialgEquiv.ofAlgEquiv
      (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B) eD.toAlgEquiv)
      (by
        apply Algebra.TensorProduct.ext'; intro b y
        change Coalgebra.counit (R := B) (b ⊗ₜ[k] eD y) = Coalgebra.counit (R := B) (b ⊗ₜ[k] y)
        rw [TensorProduct.counit_tmul, TensorProduct.counit_tmul]
        change (Coalgebra.counit (R := k) (eD y)) • b = (Coalgebra.counit (R := k) y) • b
        have hc : Coalgebra.counit (R := k) (eD y) = Coalgebra.counit (R := k) y :=
          LinearMap.congr_fun eD.toBialgHom.counit_comp y
        rw [hc])
      (by
        apply Algebra.TensorProduct.ext'; intro b y
        change (Algebra.TensorProduct.map
            (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B) eD.toAlgEquiv).toAlgHom
            (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B) eD.toAlgEquiv).toAlgHom)
            (Coalgebra.comul (R := B) (b ⊗ₜ[k] y)) =
          Coalgebra.comul (R := B) (b ⊗ₜ[k] eD y)
        rw [TensorProduct.comul_tmul, TensorProduct.comul_tmul]
        have hc : TensorProduct.map eD.toBialgHom.toLinearMap eD.toBialgHom.toLinearMap
            (Coalgebra.comul (R := k) y) = Coalgebra.comul (R := k) (eD y) :=
          LinearMap.congr_fun eD.toBialgHom.map_comp_comul y
        rw [← hc]
        generalize Coalgebra.comul (R := k) y = zy
        induction zy using TensorProduct.inductionOn with
        | tmul y₁ y₂ => rfl
        | add u v hu hv => simp only [map_add, TensorProduct.tmul_add, hu, hv])).trans
      (diagHopfBaseChangeEquiv k B M)
  let β : DiagHopf B M →ₐ[B] DiagHopf B M :=
    eB_D.toAlgEquiv.toAlgHom.comp (αB.comp eB_D.symm.toAlgEquiv.toAlgHom)
  -- For EVERY `m : M`, `β (single m 1)` is group-like in `DiagHopf B M`, hence `single m' 1`!
  have hβ_single : ∀ m : M, β (AddMonoidAlgebra.single m (1 : B)) = AddMonoidAlgebra.single m (1 : B) := by
    intro m
    let y : A ⧸ I := eD.symm (AddMonoidAlgebra.single m (1 : k))
    have hy_gl : IsGroupLikeElem k y := by
      have hm : IsGroupLikeElem k (AddMonoidAlgebra.single m (1 : k)) :=
        ⟨by simp, by rw [AddMonoidAlgebra.comul_single]; simp⟩
      exact hm.map eD.symm.toBialgHom
    have heBD_y : eB_D ((1 : B) ⊗ₜ[k] y) = AddMonoidAlgebra.single m (1 : B) := by
      change diagHopfBaseChangeEquiv k B M ((1 : B) ⊗ₜ[k] eD y) = _
      have : eD y = AddMonoidAlgebra.single m (1 : k) := eD.apply_symm_apply _
      rw [this]
      change diagHopfBaseChangeTo k B M ((1 : B) ⊗ₜ[k] AddMonoidAlgebra.single m (1 : k)) = _
      rw [diagHopfBaseChangeTo_single, map_one, one_mul]
    have hαy_gl : IsGroupLikeElem B (α₀ y) := by
      refine ⟨?_, ?_⟩
      · rw [hα₀_counit y, hy_gl.counit_eq_one, map_one]
      · rw [hα₀_comul y, TensorProduct.comul_tmul, hy_gl.comul_eq_tmul_self]
        change αB ((1 : B) ⊗ₜ[k] y) ⊗ₜ[B] αB ((1 : B) ⊗ₜ[k] y) = α₀ y ⊗ₜ[B] α₀ y
        rw [hαB_tmul, show (1 : B) ⊗ₜ[k] (1 : A ⧸ I) = 1 from rfl, one_mul]
    have hβ_eq : β (AddMonoidAlgebra.single m (1 : B)) = eB_D (α₀ y) := by
      have hinv : eB_D.symm (AddMonoidAlgebra.single m (1 : B)) = (1 : B) ⊗ₜ[k] y := by
        apply eB_D.toAlgEquiv.injective
        change eB_D (eB_D.symm (AddMonoidAlgebra.single m (1 : B))) = eB_D ((1 : B) ⊗ₜ[k] y)
        rw [eB_D.apply_symm_apply, heBD_y]
      change eB_D (αB (eB_D.symm (AddMonoidAlgebra.single m (1 : B)))) = eB_D (α₀ y)
      rw [hinv, hαB_tmul, show (1 : B) ⊗ₜ[k] (1 : A ⧸ I) = 1 from rfl, one_mul]
    have hβ_gl : IsGroupLikeElem B (β (AddMonoidAlgebra.single m (1 : B))) := by
      rw [hβ_eq]; exact hαy_gl.map eB_D.toBialgHom
    -- By `eq_single_one_of_isGroupLikeElem B` (since `IsDomain B`!), `β (e_m) = e_{m'}` for some `m'`!
    obtain ⟨m', hm'⟩ := eq_single_one_of_isGroupLikeElem B _ hβ_gl
    -- Apply `εB : B →ₐ[k] k` on the `B`-factor to show `m' = m`!
    let evε : (B ⊗[k] (A ⧸ I)) →ₐ[k] (A ⧸ I) :=
      Algebra.TensorProduct.lift ((Algebra.ofId k (A ⧸ I)).comp εB) (AlgHom.id k (A ⧸ I))
        (fun _ _ => Commute.all _ _)
    have hev_α₀ : evε.comp α₀ = AlgHom.id k (A ⧸ I) := by
      apply Ideal.Quotient.algHom_ext k; apply AlgHom.ext; intro a
      have hcomp : evε.comp (Algebra.TensorProduct.map π (Ideal.Quotient.mkₐ k I)) =
          Algebra.TensorProduct.lift ((Algebra.ofId k (A ⧸ I)).comp (Bialgebra.counitAlgHom k A))
            (Ideal.Quotient.mkₐ k I) (fun _ _ => Commute.all _ _) := by
        apply Algebra.TensorProduct.ext'; intro a₁ a₂
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, evε,
          Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, Algebra.ofId_apply]
        have hε : εB (π a₁) = Bialgebra.counitAlgHom k A a₁ := AlgHom.congr_fun hεB a₁
        change algebraMap k (A ⧸ I) (εB (π a₁)) * Ideal.Quotient.mk I a₂ =
          algebraMap k (A ⧸ I) (Bialgebra.counitAlgHom k A a₁) * Ideal.Quotient.mk I a₂
        rw [hε]
      change (evε.comp (Algebra.TensorProduct.map π (Ideal.Quotient.mkₐ k I))) (conjCoact k A a) =
        Ideal.Quotient.mk I a
      rw [hcomp, lift_conjCoact k A]
      have h1 : WithConv.toConv ((Algebra.ofId k (A ⧸ I)).comp (Bialgebra.counitAlgHom k A)) =
          (1 : WithConv (A →ₐ[k] (A ⧸ I))) := rfl
      rw [h1, one_mul, inv_one, mul_one]; rfl
    -- Compare `evε (α₀ y) = y` with `evε (eB_D.symm (single m' 1)) = eD.symm (single m' 1)`!
    have hα₀_eq : α₀ y = (1 : B) ⊗ₜ[k] eD.symm (AddMonoidAlgebra.single m' (1 : k)) := by
      apply eB_D.toAlgEquiv.injective
      change eB_D (α₀ y) = eB_D ((1 : B) ⊗ₜ[k] eD.symm (AddMonoidAlgebra.single m' (1 : k)))
      rw [← hβ_eq, hm']
      change AddMonoidAlgebra.single m' (1 : B) =
        diagHopfBaseChangeTo k B M ((1 : B) ⊗ₜ[k] eD (eD.symm (AddMonoidAlgebra.single m' (1 : k))))
      rw [eD.apply_symm_apply, diagHopfBaseChangeTo_single, map_one, one_mul]
    have hεy := AlgHom.congr_fun hev_α₀ y
    change evε (α₀ y) = y at hεy
    rw [hα₀_eq] at hεy
    have hev1 : evε ((1 : B) ⊗ₜ[k] eD.symm (AddMonoidAlgebra.single m' (1 : k))) =
        eD.symm (AddMonoidAlgebra.single m' (1 : k)) := by
      simp [evε, Algebra.TensorProduct.lift_tmul]
    rw [hev1] at hεy
    have hm_eq : AddMonoidAlgebra.single m' (1 : k) = AddMonoidAlgebra.single m (1 : k) :=
      eD.symm.injective hεy
    have hmm' : m' = m := by
      by_contra hne
      have := congrArg (fun f : DiagHopf k M => f.coeff m') hm_eq
      simp [hne] at this
    rw [hm', hmm']
  -- Step 4: Since `β = id`, `α₀ y = 1 ⊗ₜ y` for all `y : A ⧸ I`, hence `π` kills `centralizerIdeal k A I`!
  have hβ_id : β = AlgHom.id B (DiagHopf B M) := by
    apply AddMonoidAlgebra.algHom_ext'
    · apply MonoidHom.ext; intro m
      exact hβ_single (Multiplicative.toAdd m)
    · apply AlgHom.ext; intro b
      change β (AddMonoidAlgebra.single (0 : M) b) = AddMonoidAlgebra.single (0 : M) b
      have hb : AddMonoidAlgebra.single (0 : M) b = b • AddMonoidAlgebra.single (0 : M) (1 : B) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hb, map_smul, hβ_single]
  have hα₀_triv : ∀ y : A ⧸ I, α₀ y = (1 : B) ⊗ₜ[k] y := by
    intro y
    apply eB_D.toAlgEquiv.injective
    have h1 := AlgHom.congr_fun hβ_id (eB_D ((1 : B) ⊗ₜ[k] y))
    change eB_D (αB (eB_D.symm (eB_D ((1 : B) ⊗ₜ[k] y)))) = eB_D ((1 : B) ⊗ₜ[k] y) at h1
    rw [eB_D.symm_apply_apply, hαB_tmul, show (1 : B) ⊗ₜ[k] (1 : A ⧸ I) = 1 from rfl, one_mul] at h1
    exact h1
  -- Deduce `KillsIdeal k A (centralizerIdeal k A I) (WithConv.toConv π)`!
  have hzero : ∀ a : A, (Algebra.TensorProduct.map π (Ideal.Quotient.mkₐ k I))
      (conjCoact k A a - (1 : A) ⊗ₜ[k] a) = 0 := by
    intro a
    rw [map_sub, sub_eq_zero, Algebra.TensorProduct.map_tmul, map_one]
    exact hα₀_triv (Ideal.Quotient.mk I a)
  rw [killsIdeal_centralizerIdeal_iff]
  intro T' _ _ ψ h hh
  let hQ : (A ⧸ I) →ₐ[k] T' := Ideal.Quotient.liftₐ I h.ofConv hh
  let liftMap : (B ⊗[k] (A ⧸ I)) →ₐ[k] T' :=
    Algebra.TensorProduct.lift ψ hQ (fun _ _ => Commute.all _ _)
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  rw [← lift_conjCoact k A]
  have hcomp : liftMap.comp (Algebra.TensorProduct.map π (Ideal.Quotient.mkₐ k I)) =
      Algebra.TensorProduct.lift (ψ.comp π) h.ofConv (fun _ _ => Commute.all _ _) := by
    apply Algebra.TensorProduct.ext'; intro a₁ a₂
    simp [liftMap, hQ, Algebra.TensorProduct.lift_tmul]; rfl
  have h0 := congrArg liftMap (hzero a)
  rw [map_zero, ← AlgHom.comp_apply, hcomp, map_sub, Algebra.TensorProduct.lift_tmul,
    map_one, one_mul] at h0
  exact sub_eq_zero.mp h0

/-- **Rigidity of Tori (Identity Component of the Normalizer)**: over `k = k̄`, for any
diagonalisable closed subgroup `D = Spec (A ⧸ I)` (`A ⧸ I ≃ₐc[k] DiagHopf k M`) of a finite-type
group scheme `G = Spec A`, the identity component `N_G(D)°` of the normalizer is contained in the
centralizer `C_G(D)` scheme-theoretically! -/
theorem identityComponent_normalizer_le_centralizer {k A M : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [AddCommGroup M]
    (I : Ideal A) [I.IsHopfIdeal k] (eD : (A ⧸ I) ≃ₐc[k] DiagHopf k M) :
    let AN := A ⧸ normalizerIdeal k A I
    let p₀ := identityComponentIdeal k AN
    let K : Ideal A := Ideal.comap (Ideal.Quotient.mk (normalizerIdeal k A I)) p₀
    centralizerIdeal k A I ≤ K := by
  intro AN p₀ K
  let B := AN ⧸ p₀
  have : IsDomain B := inferInstance
  let π : A →ₐ[k] B := (Ideal.Quotient.mkₐ k p₀).comp (Ideal.Quotient.mkₐ k (normalizerIdeal k A I))
  have hN : KillsIdeal k A (normalizerIdeal k A I) (WithConv.toConv π) := fun x hx => by
    change Ideal.Quotient.mk p₀ (Ideal.Quotient.mk (normalizerIdeal k A I) x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  let εB : B →ₐ[k] k := Bialgebra.counitAlgHom k B
  have hεB : εB.comp π = Bialgebra.counitAlgHom k A := by
    apply AlgHom.ext; intro a
    change Coalgebra.counit (R := k) (Ideal.Quotient.mk p₀ (Ideal.Quotient.mk (normalizerIdeal k A I) a)) =
      Coalgebra.counit (R := k) a
    rw [Bialgebra.Quotient.counit_mk, Bialgebra.Quotient.counit_mk]
  have hC := rigidity_of_diagonalizable I eD π hN εB hεB
  intro x hx
  exact (Ideal.Quotient.eq_zero_iff_mem (I := p₀)).mp (hC x hx)

/-- **Finiteness of the Weyl Group `N_G(D)(k) / C_G(D)(k)`**: for any diagonalisable closed
subgroup `D = Spec (A ⧸ I)` (in particular any torus `T`) of a finite-type affine group scheme
`G = Spec A` over `k = k̄`, `C_G(D)(k)` has finite index in `N_G(D)(k)`! -/
theorem finite_normalizer_quot_centralizer {k A M : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [AddCommGroup M]
    (I : Ideal A) [I.IsHopfIdeal k] (eD : (A ⧸ I) ≃ₐc[k] DiagHopf k M) :
    let Npts := (normalizerScheme k A I).pointsSubgroup (baseSpec k)
    let Cpts := (centralizerScheme k A I).pointsSubgroup (baseSpec k)
    let Csub : Subgroup Npts := Cpts.subgroupOf Npts
    Finite (Npts ⧸ Csub) := by
  intro Npts Cpts Csub
  let AN := A ⧸ normalizerIdeal k A I
  -- `N_G(D)(k) ≃* Points (Spec AN) (baseSpec k)`!
  let eN : Points ((Spec ↧AN).asOver (Spec ↧k)) (baseSpec k) ≃* Npts :=
    MulEquiv.ofBijective
      ((normalizerScheme k A I).pointsHom (baseSpec k) |>.codRestrict Npts fun x => ⟨x, rfl⟩)
      ⟨fun x y hxy => by
        have h1 : x ≫ (normalizerScheme k A I).incl = y ≫ (normalizerScheme k A I).incl :=
          congrArg Subtype.val hxy
        exact (cancel_mono (normalizerScheme k A I).incl).mp h1,
       fun ⟨p, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  -- Under `eN`, `(identityComponent k AN)(k)` maps INTO `Csub` by `identityComponent_normalizer_le_centralizer`!
  let G0 : Subgroup (Points ((Spec ↧AN).asOver (Spec ↧k)) (baseSpec k)) :=
    (identityComponent k AN).pointsSubgroup (baseSpec k)
  have hle : G0.map eN.toMonoidHom ≤ Csub := by
    rintro ⟨p, hp⟩ ⟨x, hx, hpx⟩
    rw [← hpx]
    change (normalizerScheme k A I).pointsHom (baseSpec k) x ∈ Cpts
    dsimp only [Cpts, centralizerScheme]
    rw [ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff]
    intro a ha
    have haK := identityComponent_normalizer_le_centralizer I eD ha
    let xAN := (affinePointsEquiv (R := k) (A := AN) (T := k)).symm x
    have hx_eq : x = affinePointsEquiv xAN := by simp [xAN]
    have hx' := (ClosedSubgroupScheme.mem_ofHopfIdeal_pointsSubgroup_baseSpec_iff
      (identityComponentIdeal k AN) x).mp hx (Ideal.Quotient.mk (normalizerIdeal k A I) a) haK
    rw [hx_eq] at hx'
    change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv xAN)).ofConv)
      (Ideal.Quotient.mk (normalizerIdeal k A I) a) = 0 at hx'
    rw [MulEquiv.symm_apply_apply] at hx'
    have hmap_eq : (normalizerScheme k A I).pointsHom (baseSpec k) x =
        affinePointsEquiv (WithConv.toConv
          (xAN.ofConv.comp (Ideal.Quotient.mkₐ k (normalizerIdeal k A I)))) := by
      rw [hx_eq]
      ext1
      change Spec.map (CommRingCat.ofHom xAN.ofConv.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (normalizerIdeal k A I))) =
        Spec.map (CommRingCat.ofHom (xAN.ofConv.comp (Ideal.Quotient.mkₐ k (normalizerIdeal k A I))).toRingHom)
      rw [← Spec.map_comp]
      rfl
    rw [hmap_eq]
    change ((Spec.mapMulEquiv.symm (Spec.mapMulEquiv
      (WithConv.toConv (xAN.ofConv.comp (Ideal.Quotient.mkₐ k (normalizerIdeal k A I)))))).ofConv) a = 0
    rw [MulEquiv.symm_apply_apply]
    exact hx'
  have hfin_G0 : Finite (Points ((Spec ↧AN).asOver (Spec ↧k)) (baseSpec k) ⧸ G0) :=
    finite_quotient_identityComponent k AN
  -- Surjection `Points (Spec AN) (baseSpec k) ⧸ G0 → Npts ⧸ Csub`!
  let qMap : (Points ((Spec ↧AN).asOver (Spec ↧k)) (baseSpec k) ⧸ G0) → (Npts ⧸ Csub) :=
    fun q => Quotient.liftOn' q (fun x => QuotientGroup.mk (eN x)) fun x y hxy => by
      apply QuotientGroup.eq.mpr
      have hmem : x⁻¹ * y ∈ G0 := QuotientGroup.leftRel_apply.mp hxy
      have hmap : (eN x)⁻¹ * eN y = eN (x⁻¹ * y) := by rw [map_mul, map_inv]
      rw [hmap]
      exact hle ⟨x⁻¹ * y, hmem, rfl⟩
  have hqSurj : Function.Surjective qMap := by
    intro y
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨QuotientGroup.mk (eN.symm n), ?_⟩
    change QuotientGroup.mk (eN (eN.symm n)) = QuotientGroup.mk n
    rw [eN.apply_symm_apply]
  exact Finite.of_surjective qMap hqSurj

end RigidityOfTori

end GroupScheme

end AlgebraicGeometry
