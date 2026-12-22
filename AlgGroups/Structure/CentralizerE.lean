import AlgGroups.Structure.SemisimpleAut
import AlgGroups.Structure.InvariantEigenReps

/-!
# Centralizers of finite commutative subgroups of order prime to the characteristic

Let `G = Spec A` be a connected reductive group over an algebraically closed field `k`.

* `isReductive_commonFixedPoints_identityComponent`: if `S` is a finite set of pairwise commuting
  bialgebra endomorphisms of `A`, each of finite order prime to the characteristic, then the
  identity component of the common fixed-point subgroup `G^S` is connected reductive.
* `isReductive_fixedPoints_action`: the same for a finite commutative group `Γ` of order prime to
  the characteristic acting on `A` by bialgebra endomorphisms.
* `isReductive_centralizer_identityComponent_of_finite`: `C_G(E)°` is connected reductive for a
  finite commutative subgroup `E ≤ G(k)` of order prime to the characteristic.
* `isReductive_centralizer_of_elementaryAbelian`, `isReductive_centralizer_of_pow_eq_one`: the
  cases of an elementary abelian `r`-subgroup (`r ≠ char k`, not assumed to lie in a torus) and of
  a single element of finite order prime to the characteristic.
* `centralizerIdentityComponent`: `C_G(E)°` as a closed subgroup scheme of `G`, with its
  `k`-points, its maximality among connected closed subgroups centralising `E`, and its
  reductivity.

The case of one automorphism `σ` of finite order prime to the characteristic (Steinberg 1968, §9)
is `isReductive_fixedPoints_identityComponent_of_isReductive`.

The passage from one automorphism to a finite commutative group of automorphisms is by induction:
if `σ` and `τ` commute then `τ` stabilises `H = (G^σ)°`, and `(G^{σ,τ})° = (H^τ)°`; see
Richardson 1988 (*Conjugacy classes of n-tuples in Lie algebras and algebraic groups*, §6) and
Steinberg 1968 (*Endomorphisms of linear algebraic groups*, §9).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Matrix MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

attribute [local instance] finiteType_quotient

/-! ### Reductivity is invariant under isomorphisms -/

section Transport

omit [IsAlgClosed k] in
/-- The identity `k`-point kills every Hopf ideal. -/
lemma killsIdeal_one {A : Type u} [CommRing A] [HopfAlgebra k A] (I : Ideal A)
    [I.IsHopfIdeal k] : KillsIdeal k A I (1 : WithConv (A →ₐ[k] k)) :=
  (mem_killSubgroup_iff _ _).mp (one_mem _)

omit [IsAlgClosed k] in
/-- The identity of `(G/I)(k)` evaluates on `A ⧸ I` as the identity of `G(k)` does on `A`. -/
lemma one_ofConv_mk {A : Type u} [CommRing A] [HopfAlgebra k A] (I : Ideal A)
    [I.IsHopfIdeal k] (a : A) :
    (1 : WithConv ((A ⧸ I) →ₐ[k] k)).ofConv (Ideal.Quotient.mk I a) =
      (1 : WithConv (A →ₐ[k] k)).ofConv a :=
  AlgHom.congr_fun (congrArg WithConv.ofConv
    (map_one (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)))) a

/-- For a bialgebra isomorphism `ε : C ≃ D`, the unipotent radical ideal of `D` is contained in
the image under `ε` of the unipotent radical ideal of `C`. -/
lemma unipotentRadicalIdeal_le_comap_symm {C D : Type u} [CommRing C] [HopfAlgebra k C]
    [Algebra.FiniteType k C] [_root_.IsReduced C] [CommRing D] [HopfAlgebra k D]
    [Algebra.FiniteType k D] [_root_.IsReduced D] (ε : C ≃ₐc[k] D) :
    unipotentRadicalIdeal k D ≤ Ideal.comap (ε.symm : D →+* C) (unipotentRadicalIdeal k C) := by
  obtain ⟨hdom, hnorm, hunip, -⟩ := unipotentRadical_spec (k := k) (A := C)
  obtain ⟨-, -, -, hmax⟩ := unipotentRadical_spec (k := k) (A := D)
  let φ : D →ₐc[k] (C ⧸ unipotentRadicalIdeal k C) :=
    (Bialgebra.Quotient.mkBialgHom (unipotentRadicalIdeal k C)).comp ε.symm.toBialgHom
  have hker : RingHom.ker φ.toAlgHom.toRingHom =
      Ideal.comap (ε.symm : D →+* C) (unipotentRadicalIdeal k C) := by
    ext a; exact Ideal.Quotient.eq_zero_iff_mem
  have hhopf : (Ideal.comap (ε.symm : D →+* C) (unipotentRadicalIdeal k C)).IsHopfIdeal k :=
    hker ▸ isHopfIdeal_ker_bialgHom φ
  let eq : (D ⧸ Ideal.comap (ε.symm : D →+* C) (unipotentRadicalIdeal k C)) ≃ₐc[k]
      (C ⧸ unipotentRadicalIdeal k C) :=
    quotBialgEquivOfKerEq φ (Ideal.Quotient.mk_surjective.comp ε.symm.surjective) _ hker
  have hdomJ : IsDomain (D ⧸ Ideal.comap (ε.symm : D →+* C) (unipotentRadicalIdeal k C)) :=
    Function.Injective.isDomain eq.toAlgEquiv.toRingEquiv.toRingHom eq.toAlgEquiv.injective
  have hnormJ : (ClosedSubgroupScheme.ofHopfIdeal k D
      (Ideal.comap (ε.symm : D →+* C) (unipotentRadicalIdeal k C))).IsNormal := by
    apply isNormal_ofHopfIdeal_of_conj
    intro g x hx
    have hx' : KillsIdeal k C (unipotentRadicalIdeal k C) (pullPts ε.toBialgHom k x) := by
      intro c hc
      refine hx (ε c) ?_
      change ε.symm (ε c) ∈ unipotentRadicalIdeal k C
      rwa [ε.symm_apply_apply]
    have h := killsIdeal_conj_of_isNormal (unipotentRadicalIdeal k C) hnorm
      (pullPts ε.toBialgHom k g) hx'
    rw [← map_inv, ← map_mul, ← map_mul] at h
    intro d hd
    have h2 : (g * x * g⁻¹).ofConv (ε (ε.symm d)) = 0 := h (ε.symm d) hd
    rwa [ε.apply_symm_apply] at h2
  have hunipJ : IsUnipotent k (ClosedSubgroupScheme.ofHopfIdeal k D
      (Ideal.comap (ε.symm : D →+* C) (unipotentRadicalIdeal k C))).carrier := by
    have hV : IsUnipotent k ((Spec ↧(C ⧸ unipotentRadicalIdeal k C)).asOver (Spec ↧k)) := hunip
    have : IsClosedImmersion (ofBialgHom eq.symm.toBialgHom).left :=
      isClosedImmersion_ofBialgHom_of_surjective _ eq.symm.surjective
    have hW : IsUnipotent k ((Spec ↧(D ⧸ Ideal.comap (ε.symm : D →+* C)
        (unipotentRadicalIdeal k C))).asOver (Spec ↧k)) :=
      isUnipotent_of_closedImmersion (ofBialgHom eq.symm.toBialgHom) hV
    exact hW
  have hle := hmax (Ideal.comap (ε.symm : D →+* C) (unipotentRadicalIdeal k C)) hdomJ hnormJ hunipJ
  exact (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mp hle

/-- **Reductivity is invariant under isomorphism**: if `C ≃ D` as bialgebras and `Spec D` is
reductive, then so is `Spec C`. -/
theorem isReductive_of_bialgEquiv {C D : Type u} [CommRing C] [HopfAlgebra k C]
    [Algebra.FiniteType k C] [_root_.IsReduced C] [CommRing D] [HopfAlgebra k D]
    [Algebra.FiniteType k D] [_root_.IsReduced D] (ε : C ≃ₐc[k] D)
    (hD : IsReductive k ((Spec ↧D).asOver (Spec ↧k))) :
    IsReductive k ((Spec ↧C).asOver (Spec ↧k)) := by
  rw [isReductive_iff_unipotentRadical_trivial] at hD ⊢
  apply le_antisymm
  · intro a ha
    exact killsIdeal_one (unipotentRadicalIdeal k C) a ha
  · intro a ha
    have h1 : ε a ∈ unipotentRadicalIdeal k D := by
      rw [hD]
      change Coalgebra.counit (R := k) (ε a) = 0
      have h2 := LinearMap.congr_fun ε.toBialgHom.counit_comp a
      exact h2.trans ha
    have h3 : ε.symm (ε a) ∈ unipotentRadicalIdeal k C := unipotentRadicalIdeal_le_comap_symm ε h1
    rwa [ε.symm_apply_apply] at h3

end Transport

/-! ### The identity component of the closure of a subgroup of `G(k)` -/

section Component

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **Minimality of the identity component.** Let `I` be a Hopf ideal of `A` and `P ⊇ I` a prime
ideal vanishing at the identity. Then `P` contains the ideal of the identity component of
`Spec (A ⧸ I)`: an irreducible closed subset of a group through the identity lies in the identity
component. -/
theorem comap_identityComponentIdeal_le (I : Ideal A) [I.IsHopfIdeal k] (P : Ideal A)
    [P.IsPrime] (hIP : I ≤ P) (h1 : KillsIdeal k A P (1 : WithConv (A →ₐ[k] k))) :
    Ideal.comap (Ideal.Quotient.mk I) (identityComponentIdeal k (A ⧸ I)) ≤ P := by
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ P := by rw [Ideal.mk_ker]; exact hIP
  have hPbar : (P.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le
    (show (⊥ : Ideal (A ⧸ I)) ≤ P.map (Ideal.Quotient.mk I) from bot_le)
  have hq0 : q = identityComponentIdeal k (A ⧸ I) := by
    apply eq_identityComponentIdeal_of_mem_minimalPrimes k (A ⧸ I) hq
    intro z hz
    obtain ⟨b, hb, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hqle hz)
    change Coalgebra.counit (R := k) (Ideal.Quotient.mk I b) = 0
    rw [Bialgebra.Quotient.counit_mk]
    exact h1 b hb
  intro a ha
  have ha' : Ideal.Quotient.mk I a ∈ P.map (Ideal.Quotient.mk I) := hqle (hq0 ▸ ha)
  obtain ⟨b, hb, hab⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp ha'
  have h2 : a - b ∈ I := Ideal.Quotient.eq.mp hab.symm
  have h3 := P.add_mem (hIP h2) hb
  rwa [sub_add_cancel] at h3

/-- The ideal of the identity component of the Zariski closure of a subgroup `Γ ≤ G(k)`. -/
noncomputable def closureIdentityIdeal (Γ : Subgroup (WithConv (A →ₐ[k] k))) : Ideal A :=
  Ideal.comap (Ideal.Quotient.mk (vanishingIdeal k A Γ))
    (identityComponentIdeal k (A ⧸ vanishingIdeal k A Γ))

instance isHopfIdeal_closureIdentityIdeal (Γ : Subgroup (WithConv (A →ₐ[k] k))) :
    (closureIdentityIdeal Γ).IsHopfIdeal k :=
  isHopfIdeal_comap_mk (k := k) _ _

instance isPrime_closureIdentityIdeal (Γ : Subgroup (WithConv (A →ₐ[k] k))) :
    (closureIdentityIdeal Γ).IsPrime :=
  Ideal.comap_isPrime _ _

instance isDomain_closureIdentityIdeal (Γ : Subgroup (WithConv (A →ₐ[k] k))) :
    IsDomain (A ⧸ closureIdentityIdeal Γ) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr inferInstance

lemma vanishingIdeal_le_closureIdentityIdeal (Γ : Subgroup (WithConv (A →ₐ[k] k))) :
    vanishingIdeal k A Γ ≤ closureIdentityIdeal Γ := by
  intro a ha
  change Ideal.Quotient.mk (vanishingIdeal k A Γ) a ∈
    identityComponentIdeal k (A ⧸ vanishingIdeal k A Γ)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact zero_mem _

/-- Minimality of `closureIdentityIdeal Γ` among the prime ideals containing the vanishing ideal
of `Γ` and vanishing at the identity. -/
lemma closureIdentityIdeal_le (Γ : Subgroup (WithConv (A →ₐ[k] k))) (P : Ideal A) [P.IsPrime]
    (hV : vanishingIdeal k A Γ ≤ P) (h1 : KillsIdeal k A P (1 : WithConv (A →ₐ[k] k))) :
    closureIdentityIdeal Γ ≤ P :=
  comap_identityComponentIdeal_le _ P hV h1

lemma fixedIdentityIdeal_eq_closureIdentityIdeal (σ : A →ₐc[k] A) :
    fixedIdentityIdeal σ = closureIdentityIdeal (fixedPoints σ) := rfl

end Component

/-! ### Common fixed points of a set of endomorphisms -/

section CommonFixed

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- The subgroup `G(k)^S` of `k`-points fixed by every `σ ∈ S`. -/
noncomputable def commonFixedPoints (S : Set (A →ₐc[k] A)) : Subgroup (WithConv (A →ₐ[k] k)) :=
  ⨅ σ ∈ S, fixedPoints σ

omit [IsAlgClosed k] in
lemma mem_commonFixedPoints_iff (S : Set (A →ₐc[k] A)) (g : WithConv (A →ₐ[k] k)) :
    g ∈ commonFixedPoints S ↔ ∀ σ ∈ S, pullPts σ k g = g := by
  simp only [commonFixedPoints, Subgroup.mem_iInf, mem_fixedPoints_iff]

omit [IsAlgClosed k] in
lemma commonFixedPoints_le_fixedPoints {S : Set (A →ₐc[k] A)} {σ : A →ₐc[k] A} (hσ : σ ∈ S) :
    commonFixedPoints S ≤ fixedPoints σ :=
  fun g hg => (mem_commonFixedPoints_iff S g).mp hg σ hσ

omit [IsAlgClosed k] in
lemma commonFixedPoints_singleton (σ : A →ₐc[k] A) :
    commonFixedPoints {σ} = fixedPoints σ := by
  ext g
  rw [mem_commonFixedPoints_iff, mem_fixedPoints_iff]
  simp only [Set.mem_singleton_iff, forall_eq]

omit [IsAlgClosed k] in
/-- `G(k)^S` is Zariski closed: a `k`-point killing its vanishing ideal is fixed by `S`. -/
lemma mem_commonFixedPoints_of_killsIdeal (S : Set (A →ₐc[k] A)) {g : WithConv (A →ₐ[k] k)}
    (hg : KillsIdeal k A (vanishingIdeal k A (commonFixedPoints S)) g) :
    g ∈ commonFixedPoints S := by
  rw [mem_commonFixedPoints_iff]
  intro σ hσ
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  have hmem : σ a - a ∈ vanishingIdeal k A (commonFixedPoints S) := by
    intro x hx
    have hx' := AlgHom.congr_fun
      (congrArg WithConv.ofConv ((mem_commonFixedPoints_iff S x).mp hx σ hσ)) a
    rw [pullPts_ofConv] at hx'
    rw [map_sub, hx', sub_self]
  have h := hg _ hmem
  rw [map_sub, sub_eq_zero] at h
  rw [pullPts_ofConv]; exact h

variable [Algebra.FiniteType k A]

/-- The ideal of the identity component `(G^S)°` of the common fixed-point subgroup of a set `S`
of bialgebra endomorphisms. -/
noncomputable def commonFixedIdentityIdeal (S : Set (A →ₐc[k] A)) : Ideal A :=
  closureIdentityIdeal (commonFixedPoints S)

instance isHopfIdeal_commonFixedIdentityIdeal (S : Set (A →ₐc[k] A)) :
    (commonFixedIdentityIdeal S).IsHopfIdeal k :=
  isHopfIdeal_closureIdentityIdeal _

instance isPrime_commonFixedIdentityIdeal (S : Set (A →ₐc[k] A)) :
    (commonFixedIdentityIdeal S).IsPrime :=
  isPrime_closureIdentityIdeal _

instance isDomain_commonFixedIdentityIdeal (S : Set (A →ₐc[k] A)) :
    IsDomain (A ⧸ commonFixedIdentityIdeal S) :=
  isDomain_closureIdentityIdeal _

/-- Every `k`-point of `(G^S)°` is fixed by `S`. -/
lemma mem_commonFixedPoints_of_killsIdeal_identity {S : Set (A →ₐc[k] A)}
    {g : WithConv (A →ₐ[k] k)} (hg : KillsIdeal k A (commonFixedIdentityIdeal S) g) :
    g ∈ commonFixedPoints S :=
  mem_commonFixedPoints_of_killsIdeal S fun a ha =>
    hg a (vanishingIdeal_le_closureIdentityIdeal _ ha)

lemma commonFixedIdentityIdeal_singleton (σ : A →ₐc[k] A) :
    commonFixedIdentityIdeal {σ} = fixedIdentityIdeal σ := by
  rw [commonFixedIdentityIdeal, commonFixedPoints_singleton]
  rfl

/-- An endomorphism `τ` commuting with `σ` stabilises the ideal of `(G^σ)°`. -/
lemma map_mem_fixedIdentityIdeal_of_commute (σ τ : A →ₐc[k] A)
    (hc : ∀ a, σ (τ a) = τ (σ a)) {a : A} (ha : a ∈ fixedIdentityIdeal σ) :
    τ a ∈ fixedIdentityIdeal σ := by
  have hP : (Ideal.comap (τ : A →+* A) (fixedIdentityIdeal σ)).IsPrime := Ideal.comap_isPrime _ _
  refine closureIdentityIdeal_le (fixedPoints σ) (Ideal.comap (τ : A →+* A) (fixedIdentityIdeal σ)) ?_ ?_ ha
  · intro b hb
    apply fixedPointsIdeal_le_fixedIdentityIdeal σ
    intro g hg
    change (pullPts τ k g).ofConv b = 0
    apply hb
    rw [mem_fixedPoints_iff] at hg ⊢
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro c
    have h := AlgHom.congr_fun (congrArg WithConv.ofConv hg) (τ c)
    change g.ofConv (σ (τ c)) = g.ofConv (τ c) at h
    change g.ofConv (τ (σ c)) = g.ofConv (τ c)
    rw [← hc]; exact h
  · intro b hb
    have h := killsIdeal_one (k := k) (fixedIdentityIdeal σ) (τ b) hb
    rw [← pullPts_ofConv τ k 1 b, map_one] at h
    exact h

/-! ### Descent of an endomorphism to a quotient -/

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
open Classical in
/-- The endomorphism of `A ⧸ I` induced by a bialgebra endomorphism `τ` of `A` stabilising the
Hopf ideal `I` (and the identity if `τ` does not stabilise `I`). -/
noncomputable def quotEnd (I : Ideal A) [I.IsHopfIdeal k] (τ : A →ₐc[k] A) :
    (A ⧸ I) →ₐc[k] (A ⧸ I) :=
  if h : ∀ a ∈ I, τ a ∈ I then
    quotLiftBialgHom I ((Bialgebra.Quotient.mkBialgHom (R := k) I).comp τ)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (h a ha))
  else BialgHom.id k (A ⧸ I)

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma quotEnd_mk (I : Ideal A) [I.IsHopfIdeal k] (τ : A →ₐc[k] A) (h : ∀ a ∈ I, τ a ∈ I)
    (a : A) : quotEnd I τ (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (τ a) := by
  unfold quotEnd
  split_ifs
  rfl

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma quotEnd_iterate_mk (I : Ideal A) [I.IsHopfIdeal k] (τ : A →ₐc[k] A)
    (h : ∀ a ∈ I, τ a ∈ I) (n : ℕ) (a : A) :
    (quotEnd I τ)^[n] (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (τ^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, quotEnd_mk I τ h, ← Function.iterate_succ_apply' τ]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- Pulling a `k`-point of `Spec (A ⧸ I)` back along the induced endomorphism. -/
lemma pullPts_kPointsPullHom_mk (I : Ideal A) [I.IsHopfIdeal k] (τ : A →ₐc[k] A)
    (h : ∀ a ∈ I, τ a ∈ I) (x : WithConv ((A ⧸ I) →ₐ[k] k)) :
    pullPts τ k (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) x) =
      kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
        (pullPts (quotEnd I τ) k x) := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  change x.ofConv (Ideal.Quotient.mk I (τ a)) = x.ofConv (quotEnd I τ (Ideal.Quotient.mk I a))
  rw [quotEnd_mk I τ h]

/-- A `k`-point of `H = (G^σ)°` is fixed by the endomorphisms induced by `S` if and only if, as a
`k`-point of `G`, it is fixed by `σ` and by `S`. -/
lemma mem_commonFixedPoints_quotEnd_iff (σ : A →ₐc[k] A) (S : Set (A →ₐc[k] A))
    (hS : ∀ τ ∈ S, ∀ a, σ (τ a) = τ (σ a))
    (x : WithConv ((A ⧸ fixedIdentityIdeal σ) →ₐ[k] k)) :
    x ∈ commonFixedPoints (quotEnd (fixedIdentityIdeal σ) '' S) ↔
      kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdentityIdeal σ)) x ∈
        commonFixedPoints (insert σ S) := by
  rw [mem_commonFixedPoints_iff, mem_commonFixedPoints_iff]
  constructor
  · intro h ρ hρ
    rcases hρ with rfl | hρ
    · exact pullPts_eq_of_killsIdeal_fixedIdentityIdeal ρ (killsIdeal_kPointsPullHom_mk _ x)
    · rw [pullPts_kPointsPullHom_mk _ ρ
        (fun a ha => map_mem_fixedIdentityIdeal_of_commute σ ρ (hS ρ hρ) ha),
        h _ ⟨ρ, hρ, rfl⟩]
  · rintro h _ ⟨τ, hτ, rfl⟩
    apply kPointsPullHom_mk_injective (fixedIdentityIdeal σ)
    rw [← pullPts_kPointsPullHom_mk _ τ
      (fun a ha => map_mem_fixedIdentityIdeal_of_commute σ τ (hS τ hτ) ha)]
    exact h τ (Set.mem_insert_of_mem _ hτ)

/-- **Inductive step.** If every `τ ∈ S` commutes with `σ`, then `(G^{σ,S})° = (H^S)°`, where
`H = (G^σ)°` and `S` acts on `H` by restriction. -/
theorem comap_commonFixedIdentityIdeal_quotEnd (σ : A →ₐc[k] A) (S : Set (A →ₐc[k] A))
    (hS : ∀ τ ∈ S, ∀ a, σ (τ a) = τ (σ a)) :
    Ideal.comap (Ideal.Quotient.mk (fixedIdentityIdeal σ))
        (commonFixedIdentityIdeal (quotEnd (fixedIdentityIdeal σ) '' S)) =
      commonFixedIdentityIdeal (insert σ S) := by
  have hI₁C : fixedIdentityIdeal σ ≤ commonFixedIdentityIdeal (insert σ S) := by
    refine closureIdentityIdeal_le (fixedPoints σ) _ ?_ (killsIdeal_one _)
    intro a ha
    apply vanishingIdeal_le_closureIdentityIdeal
    intro g hg
    exact ha g (commonFixedPoints_le_fixedPoints (Set.mem_insert _ _) hg)
  apply le_antisymm
  · have hker : RingHom.ker (Ideal.Quotient.mk (fixedIdentityIdeal σ)) ≤
        commonFixedIdentityIdeal (insert σ S) := by rw [Ideal.mk_ker]; exact hI₁C
    have hPbar : ((commonFixedIdentityIdeal (insert σ S)).map
        (Ideal.Quotient.mk (fixedIdentityIdeal σ))).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
    have hK : commonFixedIdentityIdeal (quotEnd (fixedIdentityIdeal σ) '' S) ≤
        (commonFixedIdentityIdeal (insert σ S)).map
          (Ideal.Quotient.mk (fixedIdentityIdeal σ)) := by
      refine closureIdentityIdeal_le _ _ ?_ ?_
      · intro z hz
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        apply Ideal.mem_map_of_mem
        refine mem_of_forall_killsIdeal (k := k) _ fun g hg => ?_
        have hgΓ := mem_commonFixedPoints_of_killsIdeal_identity hg
        obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq (fixedIdentityIdeal σ)
          (fun b hb => hg b (hI₁C hb))
        exact hz x ((mem_commonFixedPoints_quotEnd_iff σ S hS x).mpr hgΓ)
      · intro z hz
        obtain ⟨c, hc, rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
        rw [one_ofConv_mk]
        exact killsIdeal_one (k := k) (commonFixedIdentityIdeal (insert σ S)) c hc
    intro a ha
    obtain ⟨c, hc, hca⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hK ha)
    have h2 : a - c ∈ fixedIdentityIdeal σ := Ideal.Quotient.eq.mp hca.symm
    have h3 := (commonFixedIdentityIdeal (insert σ S)).add_mem (hI₁C h2) hc
    rwa [sub_add_cancel] at h3
  · have hP : (Ideal.comap (Ideal.Quotient.mk (fixedIdentityIdeal σ))
        (commonFixedIdentityIdeal (quotEnd (fixedIdentityIdeal σ) '' S))).IsPrime :=
      Ideal.comap_isPrime _ _
    refine closureIdentityIdeal_le _ _ ?_ ?_
    · intro a ha
      change Ideal.Quotient.mk (fixedIdentityIdeal σ) a ∈
        closureIdentityIdeal (commonFixedPoints (quotEnd (fixedIdentityIdeal σ) '' S))
      apply vanishingIdeal_le_closureIdentityIdeal
      intro x hx
      exact ha _ ((mem_commonFixedPoints_quotEnd_iff σ S hS x).mp hx)
    · intro a ha
      rw [← one_ofConv_mk (fixedIdentityIdeal σ)]
      exact killsIdeal_one (k := k)
        (commonFixedIdentityIdeal (quotEnd (fixedIdentityIdeal σ) '' S))
        (Ideal.Quotient.mk (fixedIdentityIdeal σ) a) ha

end CommonFixed

/-! ### Reductivity of `(G^S)°` for commuting endomorphisms of finite order -/

section Main

/-- Auxiliary form of `isReductive_commonFixedPoints_identityComponent`, for the set of entries
of a list, by induction on its length. -/
theorem isReductive_commonFixedPoints_list (m : ℕ) :
    ∀ (A : Type u) [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
      (L : List (A →ₐc[k] A)), L.length = m →
      IsReductive k ((Spec ↧A).asOver (Spec ↧k)) →
      (∀ σ ∈ L, ∃ n : ℕ, 0 < n ∧ (n : k) ≠ 0 ∧ ∀ a, σ^[n] a = a) →
      (∀ σ ∈ L, ∀ τ ∈ L, ∀ a, σ (τ a) = τ (σ a)) →
      IsDomain (A ⧸ commonFixedIdentityIdeal {σ | σ ∈ L}) ∧
        IsReductive k ((Spec ↧(A ⧸ commonFixedIdentityIdeal {σ | σ ∈ L})).asOver (Spec ↧k)) := by
  induction m with
  | zero =>
    intro A _ _ _ _ L hL hred _ _
    obtain rfl := List.length_eq_zero_iff.mp hL
    have h0 := isReductive_fixedPoints_identityComponent_of_isReductive hred
      (BialgHom.id k A) one_pos (by simp) (fun a => rfl)
    have hpts : commonFixedPoints {σ : A →ₐc[k] A | σ ∈ ([] : List (A →ₐc[k] A))} =
        fixedPoints (BialgHom.id k A) := by
      ext g
      rw [mem_commonFixedPoints_iff, mem_fixedPoints_iff]
      constructor
      · intro _
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
      · intro _ σ hσ
        simp at hσ
    refine isReductive_quotient_of_eq (fixedIdentityIdeal (BialgHom.id k A)) _ ?_ h0
    rw [commonFixedIdentityIdeal, hpts]
    rfl
  | succ m ih =>
    intro A _ _ _ _ L hL hred hord hcomm
    obtain ⟨σ, L', rfl⟩ := List.exists_cons_of_length_eq_add_one hL
    obtain ⟨n, hn, hnk, hσ⟩ := hord σ List.mem_cons_self
    obtain ⟨_, hred₁⟩ := isReductive_fixedPoints_identityComponent_of_isReductive hred σ hn hnk hσ
    have hstab : ∀ τ ∈ L', ∀ a ∈ fixedIdentityIdeal σ, τ a ∈ fixedIdentityIdeal σ :=
      fun τ hτ a ha => map_mem_fixedIdentityIdeal_of_commute σ τ
        (hcomm σ List.mem_cons_self τ (List.mem_cons_of_mem _ hτ)) ha
    obtain ⟨hdom₂, hred₂⟩ := ih (A ⧸ fixedIdentityIdeal σ)
      (L'.map (quotEnd (fixedIdentityIdeal σ)))
      (by rw [List.length_map]; simpa using hL) hred₁
      (by
        intro τ' hτ'
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
        obtain ⟨n', hn', hnk', hτn⟩ := hord τ (List.mem_cons_of_mem _ hτ)
        refine ⟨n', hn', hnk', fun z => ?_⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [quotEnd_iterate_mk _ τ (hstab τ hτ), hτn])
      (by
        intro τ₁' hτ₁' τ₂' hτ₂' z
        obtain ⟨τ₁, hτ₁, rfl⟩ := List.mem_map.mp hτ₁'
        obtain ⟨τ₂, hτ₂, rfl⟩ := List.mem_map.mp hτ₂'
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [quotEnd_mk _ τ₂ (hstab τ₂ hτ₂), quotEnd_mk _ τ₁ (hstab τ₁ hτ₁),
          quotEnd_mk _ τ₁ (hstab τ₁ hτ₁), quotEnd_mk _ τ₂ (hstab τ₂ hτ₂),
          hcomm τ₁ (List.mem_cons_of_mem _ hτ₁) τ₂ (List.mem_cons_of_mem _ hτ₂)])
    have hset : {ρ | ρ ∈ L'.map (quotEnd (fixedIdentityIdeal σ))} =
        quotEnd (fixedIdentityIdeal σ) '' {ρ | ρ ∈ L'} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
    have hset' : {ρ | ρ ∈ σ :: L'} = insert σ {ρ | ρ ∈ L'} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
    rw [hset] at hdom₂ hred₂
    rw [hset']
    have hHopf : (Ideal.comap (Ideal.Quotient.mk (fixedIdentityIdeal σ))
        (commonFixedIdentityIdeal (quotEnd (fixedIdentityIdeal σ) '' {ρ | ρ ∈ L'}))).IsHopfIdeal k :=
      isHopfIdeal_comap_mk (k := k) _ _
    let e := quotComapBialgEquiv (k := k) (fixedIdentityIdeal σ)
      (commonFixedIdentityIdeal (quotEnd (fixedIdentityIdeal σ) '' {ρ | ρ ∈ L'}))
    have hdom₃ : IsDomain (A ⧸ Ideal.comap (Ideal.Quotient.mk (fixedIdentityIdeal σ))
        (commonFixedIdentityIdeal (quotEnd (fixedIdentityIdeal σ) '' {ρ | ρ ∈ L'}))) :=
      Function.Injective.isDomain e.toAlgEquiv.toRingEquiv.toRingHom e.toAlgEquiv.injective
    refine isReductive_quotient_of_eq _ _ (comap_commonFixedIdentityIdeal_quotEnd σ _
      (fun τ hτ => hcomm σ List.mem_cons_self τ (List.mem_cons_of_mem _ hτ)))
      ⟨hdom₃, isReductive_of_bialgEquiv e hred₂⟩

/-- **`(G^S)°` is connected reductive** for a finite set `S` of pairwise commuting automorphisms
of finite order prime to the characteristic (Steinberg 1968, §9; Richardson 1988, §6).
Let `G = Spec A` be connected reductive over `k = k̄` and `S` a finite set of pairwise commuting bialgebra endomorphisms of `A`, each satisfying `σⁿ = id` for some
`n ≥ 1` with `(n : k) ≠ 0`. Then `Spec (A ⧸ commonFixedIdentityIdeal S)`, the identity component
of the common fixed-point subgroup, is connected and reductive. -/
theorem isReductive_commonFixedPoints_identityComponent
    {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (S : Set (A →ₐc[k] A)) (hfin : S.Finite)
    (hord : ∀ σ ∈ S, ∃ n : ℕ, 0 < n ∧ (n : k) ≠ 0 ∧ ∀ a, σ^[n] a = a)
    (hcomm : ∀ σ ∈ S, ∀ τ ∈ S, ∀ a, σ (τ a) = τ (σ a)) :
    IsDomain (A ⧸ commonFixedIdentityIdeal S) ∧
      IsReductive k ((Spec ↧(A ⧸ commonFixedIdentityIdeal S)).asOver (Spec ↧k)) := by
  have hmem : ∀ σ, σ ∈ hfin.toFinset.toList ↔ σ ∈ S := fun σ => by
    rw [Finset.mem_toList, Set.Finite.mem_toFinset]
  have hset : {σ | σ ∈ hfin.toFinset.toList} = S := Set.ext hmem
  have h := isReductive_commonFixedPoints_list _ A hfin.toFinset.toList rfl hred
    (fun σ hσ => hord σ ((hmem σ).mp hσ))
    (fun σ hσ τ hτ => hcomm σ ((hmem σ).mp hσ) τ ((hmem τ).mp hτ))
  rwa [hset] at h

/-- **`(G^Γ)°` is connected reductive** for a finite commutative group `Γ` of order prime to the
characteristic acting on the connected reductive group `G = Spec A` by automorphisms (Steinberg
1968, §9; Richardson 1988, §6). The action is given by bialgebra
endomorphisms `ρ γ` of `A` with `ρ 1 = id` and `ρ (γ δ) = ρ γ ∘ ρ δ`. -/
theorem isReductive_fixedPoints_action
    {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {Γ : Type*} [CommGroup Γ] [Finite Γ] (hΓ : (Nat.card Γ : k) ≠ 0)
    (ρ : Γ → A →ₐc[k] A) (hone : ∀ a, ρ 1 a = a)
    (hmul : ∀ γ δ a, ρ (γ * δ) a = ρ γ (ρ δ a)) :
    IsDomain (A ⧸ commonFixedIdentityIdeal (Set.range ρ)) ∧
      IsReductive k ((Spec ↧(A ⧸ commonFixedIdentityIdeal (Set.range ρ))).asOver (Spec ↧k)) := by
  refine isReductive_commonFixedPoints_identityComponent hred _ (Set.finite_range ρ) ?_ ?_
  · rintro _ ⟨γ, rfl⟩
    refine ⟨Nat.card Γ, Nat.card_pos, hΓ, fun a => ?_⟩
    have hpow : ∀ j : ℕ, ∀ a, (ρ γ)^[j] a = ρ (γ ^ j) a := by
      intro j
      induction j with
      | zero => intro a; rw [pow_zero, hone]; rfl
      | succ j ih => intro a; rw [Function.iterate_succ_apply', ih, pow_succ', hmul]
    rw [hpow, pow_card_eq_one', hone]
  · rintro _ ⟨γ, rfl⟩ _ ⟨δ, rfl⟩ a
    rw [← hmul, ← hmul, mul_comm]

end Main

/-! ### The identity component of the centralizer of a set of `k`-points -/

section Centralizer

variable (k) (A : Type u) [CommRing A] [HopfAlgebra k A]

omit [IsAlgClosed k] in
/-- The `k`-points of the scheme-theoretic centralizer `C_G(S)` are the elements of `G(k)`
commuting with `S`. -/
lemma killsIdeal_centralizerSetIdeal_kPoints_iff (S : Set (WithConv (A →ₐ[k] k)))
    (g : WithConv (A →ₐ[k] k)) :
    KillsIdeal k A (centralizerSetIdeal k A S) g ↔ g ∈ Subgroup.centralizer S := by
  rw [killsIdeal_centralizerSetIdeal_iff, Subgroup.mem_centralizer_iff]
  have hs : ∀ s : WithConv (A →ₐ[k] k),
      WithConv.toConv ((Algebra.ofId k k).comp s.ofConv) = s := fun s => by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro a; rfl
  refine forall₂_congr fun s _ => ?_
  rw [hs, mul_inv_eq_iff_eq_mul, eq_comm]

omit [IsAlgClosed k] in
lemma ofHopfIdeal_congr {I J : Ideal A} [I.IsHopfIdeal k] [J.IsHopfIdeal k] (h : I = J) :
    ClosedSubgroupScheme.ofHopfIdeal k A I = ClosedSubgroupScheme.ofHopfIdeal k A J := by
  subst h; rfl

variable [Algebra.FiniteType k A]

/-- The ideal of `C_G(S)°`, the identity component of the centralizer of a set `S ⊆ G(k)`: the
preimage in `A` of the identity component ideal of `A ⧸ centralizerSetIdeal k A S`. -/
noncomputable def centralizerIdentityIdeal (S : Set (WithConv (A →ₐ[k] k))) : Ideal A :=
  Ideal.comap (Ideal.Quotient.mk (centralizerSetIdeal k A S))
    (identityComponentIdeal k (A ⧸ centralizerSetIdeal k A S))

instance isHopfIdeal_centralizerIdentityIdeal (S : Set (WithConv (A →ₐ[k] k))) :
    (centralizerIdentityIdeal k A S).IsHopfIdeal k :=
  isHopfIdeal_comap_mk (k := k) _ _

instance isPrime_centralizerIdentityIdeal (S : Set (WithConv (A →ₐ[k] k))) :
    (centralizerIdentityIdeal k A S).IsPrime :=
  Ideal.comap_isPrime _ _

instance isDomain_centralizerIdentityIdeal (S : Set (WithConv (A →ₐ[k] k))) :
    IsDomain (A ⧸ centralizerIdentityIdeal k A S) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr inferInstance

lemma centralizerSetIdeal_le_centralizerIdentityIdeal (S : Set (WithConv (A →ₐ[k] k))) :
    centralizerSetIdeal k A S ≤ centralizerIdentityIdeal k A S := by
  intro a ha
  change Ideal.Quotient.mk (centralizerSetIdeal k A S) a ∈
    identityComponentIdeal k (A ⧸ centralizerSetIdeal k A S)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact zero_mem _

variable {k A} in
/-- **The `k`-points of `C_G(S)°` centralise `S`.** -/
lemma mem_centralizer_of_killsIdeal_centralizerIdentityIdeal {S : Set (WithConv (A →ₐ[k] k))}
    {g : WithConv (A →ₐ[k] k)} (hg : KillsIdeal k A (centralizerIdentityIdeal k A S) g) :
    g ∈ Subgroup.centralizer S :=
  (killsIdeal_centralizerSetIdeal_kPoints_iff k A S g).mp fun b hb =>
    hg b (centralizerSetIdeal_le_centralizerIdentityIdeal k A S hb)

/-- **Maximality of `C_G(S)°`** (ideal form): a connected reduced closed subgroup `Spec (A ⧸ J)`
of `G` whose `k`-points centralise `S` is contained in `C_G(S)°`. -/
theorem centralizerIdentityIdeal_le (S : Set (WithConv (A →ₐ[k] k))) (J : Ideal A)
    [J.IsHopfIdeal k] [J.IsPrime]
    (hJ : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A J g → g ∈ Subgroup.centralizer S) :
    centralizerIdentityIdeal k A S ≤ J := by
  have hdom : IsDomain (A ⧸ J) := (Ideal.Quotient.isDomain_iff_prime _).mpr inferInstance
  refine comap_identityComponentIdeal_le _ J ?_ (killsIdeal_one (k := k) J)
  exact le_of_forall_killsIdeal (k := k) _ _ fun g hg =>
    (killsIdeal_centralizerSetIdeal_kPoints_iff k A S g).mpr (hJ g hg)

/-- `C_G(S)°` is the identity component of the Zariski closed subgroup `C_{G(k)}(S)` of `G(k)`. -/
theorem centralizerIdentityIdeal_eq_closureIdentityIdeal (S : Set (WithConv (A →ₐ[k] k))) :
    centralizerIdentityIdeal k A S = closureIdentityIdeal (Subgroup.centralizer S) := by
  apply le_antisymm
  · refine comap_identityComponentIdeal_le _ _ ?_ (killsIdeal_one (k := k) _)
    intro a ha
    apply vanishingIdeal_le_closureIdentityIdeal
    intro g hg
    exact (killsIdeal_centralizerSetIdeal_kPoints_iff k A S g).mpr hg a ha
  · refine closureIdentityIdeal_le _ _ ?_ (killsIdeal_one (k := k) _)
    refine le_of_forall_killsIdeal (k := k) _ _ fun g hg a ha => ?_
    exact ha g (mem_centralizer_of_killsIdeal_centralizerIdentityIdeal hg)

/-- **The identity component `C_G(S)°` of the centralizer** of a set `S ⊆ G(k)`, as a closed
subgroup scheme of `G = Spec A`. -/
noncomputable def centralizerIdentityComponent (S : Set (WithConv (A →ₐ[k] k))) :
    ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)) :=
  ClosedSubgroupScheme.ofHopfIdeal k A (centralizerIdentityIdeal k A S)

/-- `C_G(S)°` is the identity component of the scheme-theoretic centralizer `C_G(S)`. -/
theorem centralizerIdentityComponent_eq (S : Set (WithConv (A →ₐ[k] k))) :
    centralizerIdentityComponent k A S = (centralizerSetScheme k A S).identityComponent k A := by
  have h1 : (centralizerSetScheme k A S).identityComponentIdeal k A =
      closureIdentityIdeal (killSubgroup (k := k) (centralizerSetIdeal k A S)) := rfl
  have h2 : killSubgroup (k := k) (centralizerSetIdeal k A S) = Subgroup.centralizer S := by
    ext g
    rw [mem_killSubgroup_iff]
    exact killsIdeal_centralizerSetIdeal_kPoints_iff k A S g
  have h3 : centralizerIdentityIdeal k A S =
      (centralizerSetScheme k A S).identityComponentIdeal k A := by
    rw [h1, h2, centralizerIdentityIdeal_eq_closureIdentityIdeal]
  exact ofHopfIdeal_congr k A h3

instance connectedSpace_centralizerIdentityComponent (S : Set (WithConv (A →ₐ[k] k))) :
    ConnectedSpace (centralizerIdentityComponent k A S).carrier.left := by
  rw [centralizerIdentityComponent_eq]
  infer_instance

instance isReduced_centralizerIdentityComponent (S : Set (WithConv (A →ₐ[k] k))) :
    IsReduced (centralizerIdentityComponent k A S).carrier.left := by
  rw [centralizerIdentityComponent_eq]
  infer_instance

/-- `C_G(S)° ≤ C_G(S)`. -/
theorem centralizerIdentityComponent_le (S : Set (WithConv (A →ₐ[k] k))) :
    centralizerIdentityComponent k A S ≤ centralizerSetScheme k A S := by
  rw [centralizerIdentityComponent_eq]
  exact ClosedSubgroupScheme.identityComponent_le k A _

/-- The `k`-points of `C_G(S)°` lie in the centralizer of `S` in `G(k)`. -/
theorem centralizerIdentityComponent_points_le (S : Set (WithConv (A →ₐ[k] k))) :
    ((centralizerIdentityComponent k A S).pointsSubgroup (baseSpec k)).comap
      (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom ≤ Subgroup.centralizer S := by
  intro g hg
  exact mem_centralizer_of_killsIdeal_centralizerIdentityIdeal
    ((mem_killSubgroup_iff (k := k) (centralizerIdentityIdeal k A S) g).mp hg)

/-- **`C_G(S)°` is the largest connected closed subgroup of `G` centralising `S`**: every
reduced connected closed subgroup scheme `K ≤ C_G(S)` of finite type lies in `C_G(S)°`. -/
theorem le_centralizerIdentityComponent_of_connected (S : Set (WithConv (A →ₐ[k] k)))
    {K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k))}
    [IsReduced K.carrier.left] [LocallyOfFiniteType K.carrier.hom]
    [ConnectedSpace K.carrier.left] (hK : K ≤ centralizerSetScheme k A S) :
    K ≤ centralizerIdentityComponent k A S := by
  rw [centralizerIdentityComponent_eq]
  exact ClosedSubgroupScheme.le_identityComponent_of_connected k A hK

end Centralizer

/-! ### Reductivity of `C_G(E)°` -/

section CentralizerReductive

variable {A : Type u} [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- The common fixed points of the inner automorphisms defined by `E ⊆ G(k)` form the centralizer
of `E` in `G(k)`. -/
lemma commonFixedPoints_conj_eq_centralizer (E : Set (WithConv (A →ₐ[k] k))) :
    commonFixedPoints ((fun x : WithConv (A →ₐ[k] k) =>
      (conjBialgEquiv x : A ≃ₐc[k] A).toBialgHom) '' E) = Subgroup.centralizer E := by
  ext g
  rw [mem_commonFixedPoints_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h x hx
    have h1 : pullPts (conjBialgEquiv x : A ≃ₐc[k] A).toBialgHom k g = g :=
      h _ ⟨x, hx, rfl⟩
    rw [pullPts_conjBialgEquiv] at h1
    exact mul_inv_eq_iff_eq_mul.mp h1
  · rintro h _ ⟨x, hx, rfl⟩
    change pullPts (conjBialgEquiv x : A ≃ₐc[k] A).toBialgHom k g = g
    rw [pullPts_conjBialgEquiv]
    exact mul_inv_eq_iff_eq_mul.mpr (h x hx)

/-- **`C_G(E)°` is connected reductive** for a finite commutative subgroup `E ≤ G(k)` of order
prime to the characteristic, `G = Spec A` connected reductive over `k = k̄` (Steinberg 1968, §9;
Richardson 1988, §6). No assumption that `E` lies in a torus is
made. Here `C_G(E)° = Spec (A ⧸ centralizerIdentityIdeal k A E)`. -/
theorem isReductive_centralizer_identityComponent_of_finite
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hE : (Nat.card E : k) ≠ 0) :
    IsDomain (A ⧸ centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) ∧
      IsReductive k ((Spec ↧(A ⧸ centralizerIdentityIdeal k A
        (E : Set (WithConv (A →ₐ[k] k))))).asOver (Spec ↧k)) := by
  have h := isReductive_commonFixedPoints_identityComponent hred
    ((fun x : WithConv (A →ₐ[k] k) => (conjBialgEquiv x : A ≃ₐc[k] A).toBialgHom) ''
      (E : Set (WithConv (A →ₐ[k] k))))
    ((Set.toFinite (E : Set (WithConv (A →ₐ[k] k)))).image _)
    (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨Nat.card E, Nat.card_pos, hE, fun a => ?_⟩
      have hx1 : x ^ Nat.card E = 1 := by
        have h1 := congrArg Subtype.val (pow_card_eq_one' (G := E) (x := ⟨x, hx⟩))
        rwa [Subgroup.coe_pow, Subgroup.coe_one] at h1
      change (⇑(conjBialgEquiv x : A ≃ₐc[k] A).toBialgHom)^[Nat.card E] a = a
      rw [conjBialgEquiv_iterate, hx1, conjAlgEquiv_one])
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a
      change conjAlgEquiv x (conjAlgEquiv y a) = conjAlgEquiv y (conjAlgEquiv x a)
      rw [← conjAlgEquiv_mul, ← conjAlgEquiv_mul, hcomm x hx y hy])
  refine isReductive_quotient_of_eq _ _ ?_ h
  rw [commonFixedIdentityIdeal, commonFixedPoints_conj_eq_centralizer,
    centralizerIdentityIdeal_eq_closureIdentityIdeal]

/-- **Centralizers of elementary abelian subgroups.** Let `r` be a prime different from the
characteristic of `k` and `E ≤ G(k)` a finite commutative subgroup of exponent `r`, not assumed
to lie in a torus. Then `C_G(E)°` is connected reductive. -/
theorem isReductive_centralizer_of_elementaryAbelian
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {r : ℕ} (hr : r.Prime)
    (hrk : (r : k) ≠ 0) (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hexp : ∀ x ∈ E, x ^ r = 1) :
    IsDomain (A ⧸ centralizerIdentityIdeal k A (E : Set (WithConv (A →ₐ[k] k)))) ∧
      IsReductive k ((Spec ↧(A ⧸ centralizerIdentityIdeal k A
        (E : Set (WithConv (A →ₐ[k] k))))).asOver (Spec ↧k)) := by
  have : Fact r.Prime := ⟨hr⟩
  have hp : IsPGroup r E := fun g => ⟨1, by
    rw [pow_one]
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    exact hexp g.1 g.2⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hp
  refine isReductive_centralizer_identityComponent_of_finite hred E hcomm ?_
  rw [hn, Nat.cast_pow]
  exact pow_ne_zero _ hrk

omit [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A] in
lemma centralizer_zpowers_eq (s : WithConv (A →ₐ[k] k)) :
    Subgroup.centralizer ((Subgroup.zpowers s : Subgroup (WithConv (A →ₐ[k] k))) :
      Set (WithConv (A →ₐ[k] k))) = Subgroup.centralizer {s} := by
  ext g
  simp only [Subgroup.mem_centralizer_iff]
  constructor
  · intro h x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact h s (Subgroup.mem_zpowers s)
  · rintro h _ ⟨i, rfl⟩
    have hc : Commute s g := h s rfl
    exact (hc.zpow_left i).eq

/-- **Centralizers of semisimple elements of finite order.** For `s ∈ G(k)` with `sⁿ = 1`, where
`n ≥ 1` and `(n : k) ≠ 0`, the group `C_G(s)°` is connected reductive (Steinberg 1968, 9.4). -/
theorem isReductive_centralizer_of_pow_eq_one
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (s : WithConv (A →ₐ[k] k)) {n : ℕ} (hn : 0 < n) (hnk : (n : k) ≠ 0) (hs : s ^ n = 1) :
    IsDomain (A ⧸ centralizerIdentityIdeal k A {s}) ∧
      IsReductive k ((Spec ↧(A ⧸ centralizerIdentityIdeal k A {s})).asOver (Spec ↧k)) := by
  have hfo : IsOfFinOrder s := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hs⟩
  have : Finite (Subgroup.zpowers s) := Nat.finite_of_card_ne_zero (by
    rw [Nat.card_zpowers]; exact (orderOf_pos_iff.mpr hfo).ne')
  have hcard : (Nat.card (Subgroup.zpowers s) : k) ≠ 0 := by
    rw [Nat.card_zpowers]
    intro h0
    obtain ⟨m, hm⟩ := orderOf_dvd_of_pow_eq_one hs
    apply hnk
    rw [hm, Nat.cast_mul, h0, zero_mul]
  have h := isReductive_centralizer_identityComponent_of_finite hred (Subgroup.zpowers s)
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ((Commute.refl s).zpow_zpow i j).eq) hcard
  refine isReductive_quotient_of_eq _ _ ?_ h
  rw [centralizerIdentityIdeal_eq_closureIdentityIdeal,
    centralizerIdentityIdeal_eq_closureIdentityIdeal, centralizer_zpowers_eq]

/-- **`C_G(E)°` as a closed subgroup scheme is reductive**, for a finite commutative subgroup
`E ≤ G(k)` of order prime to the characteristic. -/
theorem isReductive_centralizerIdentityComponent
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (E : Subgroup (WithConv (A →ₐ[k] k))) [Finite E]
    (hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x) (hE : (Nat.card E : k) ≠ 0) :
    IsReductive k (centralizerIdentityComponent k A (E : Set (WithConv (A →ₐ[k] k)))).carrier :=
  (isReductive_centralizer_identityComponent_of_finite hred E hcomm hE).2

end CentralizerReductive


end GroupScheme
end AlgebraicGeometry
