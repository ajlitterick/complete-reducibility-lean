import AlgGroups.Structure.Dynamic.ParabolicIntersection
import AlgGroups.Structure.Lie.Fixed

/-!
# The image of a cocharacter, and moving a cocharacter into a maximal torus

Throughout, `k` is an algebraically closed field and `G = Spec A` for a commutative Hopf algebra
`A` over `k`.

## Main definitions

* `cocharImageIdeal c`: the kernel of the comorphism `c^* : A → k[t, t⁻¹]` of a cocharacter `c`.
  Its zero set `Spec (A ⧸ cocharImageIdeal c)` is the image `c(𝔾ₘ)`, the Zariski closure of the
  points `c(λ)`, `λ ∈ kˣ`.

## Main results

* `cocharImageIdeal` is a Hopf ideal with `A ⧸ cocharImageIdeal c` a domain: the image of a
  cocharacter is a **connected closed subgroup** (`instIsHopfIdeal_cocharImageIdeal`,
  `instIsDomain_cocharImageIdeal`).
* `mem_cocharImageIdeal_iff`: `a` vanishes on the image iff `a(c(λ)) = 0` for every `λ ∈ kˣ`, so the
  image is reduced and is the closure of the `c(λ)`.
* `cocharFactorsThrough_iff_le_cocharImageIdeal`: `c` factors through a closed subscheme
  `Spec (A ⧸ I)` iff `Spec (A ⧸ I)` contains the image of `c`.
* `isTorusIdeal_cocharImageIdeal`: for `G` connected, the image of `c` is a torus.
* `centralizerPtsIdeal_le_cocharImageIdeal`: if every `c(λ)` centralises a set `X` of `k`-points,
  then the image of `c` lies in `C_G(X)`; with `cocharFactorsThrough_of_forall_isDomain`, a
  cocharacter centralising `X` factors through any closed subgroup containing `C_G(X)°`.
* `exists_cocharFactorsThrough_cocharConj`: in a connected group `G`, every cocharacter is
  `G(k)`-conjugate to a cocharacter of any given maximal torus.
* `exists_cocharFactorsThrough_cocharConj_of_le`: the same inside a connected closed subgroup
  `K = Spec (A ⧸ J)`: a cocharacter of `G` factoring through `K` is conjugate, by a `k`-point of
  `K`, to one factoring through a given maximal torus of `K`.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-! ### The image of a cocharacter -/

section Image

omit [IsAlgClosed k] in
variable (k) in
/-- The ideal of the image `c(𝔾ₘ)` of a cocharacter `c` of `G = Spec A`: the kernel of the
comorphism `c^* : A → k[t, t⁻¹]`. -/
noncomputable def cocharImageIdeal (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) : Ideal A :=
  RingHom.ker (cocharAlg k c : A →+* GmHopf k)

omit [IsAlgClosed k] in
lemma mem_cocharImageIdeal (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (a : A) :
    a ∈ cocharImageIdeal k c ↔ cocharAlg k c a = 0 :=
  RingHom.mem_ker

/-- The image of a cocharacter is a closed subgroup scheme. -/
instance instIsHopfIdeal_cocharImageIdeal (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    (cocharImageIdeal k c).IsHopfIdeal k := by
  have h := isHopfIdeal_ker_bialgHom (cocharBialgHom c)
  rwa [cocharBialgHom_toAlgHom] at h

omit [IsAlgClosed k] in
/-- The image of a cocharacter is connected (and reduced): `A ⧸ cocharImageIdeal c` embeds in the
domain `k[t, t⁻¹]`. -/
instance instIsDomain_cocharImageIdeal (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    IsDomain (A ⧸ cocharImageIdeal k c) := by
  have : (cocharImageIdeal k c).IsPrime := RingHom.ker_isPrime _
  exact Ideal.Quotient.isDomain _

/-- `a` vanishes on the image of `c` iff it vanishes at every point `c(λ)`, `λ ∈ kˣ`: the image of
`c` is the Zariski closure of `{c(λ)}`. -/
lemma mem_cocharImageIdeal_iff (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (a : A) :
    a ∈ cocharImageIdeal k c ↔ ∀ lam : kˣ, (cocharEval (k := k) c lam).ofConv a = 0 := by
  rw [mem_cocharImageIdeal]
  refine ⟨fun h lam => by rw [cocharEval_apply, h, map_zero], fun h => ?_⟩
  exact eq_zero_of_forall_laurentEvalT_eq_zero _ fun lam => (cocharEval_apply c lam a) ▸ h lam

omit [IsAlgClosed k] in
/-- `c` factors through `Spec (A ⧸ I)` iff `I` vanishes on the image of `c`. -/
lemma cocharFactorsThrough_iff_le_cocharImageIdeal (I : Ideal A)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    CocharFactorsThrough I c ↔ I ≤ cocharImageIdeal k c :=
  Iff.rfl

omit [IsAlgClosed k] in
/-- `c` factors through its image. -/
lemma cocharFactorsThrough_cocharImageIdeal (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    CocharFactorsThrough (cocharImageIdeal k c) c :=
  (cocharFactorsThrough_iff_le_cocharImageIdeal _ c).2 le_rfl

/-- Every point `c(λ)` lies in the image of `c`. -/
lemma killsIdeal_cocharImageIdeal_cocharEval (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (lam : kˣ) : KillsIdeal k A (cocharImageIdeal k c) (cocharEval (k := k) c lam) :=
  fun a ha => (mem_cocharImageIdeal_iff c a).1 ha lam

/-- **The image of a cocharacter of a connected group is a torus.** -/
theorem isTorusIdeal_cocharImageIdeal [IsDomain A] [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    IsTorusIdeal k A (cocharImageIdeal k c) :=
  ⟨inferInstance, inferInstance,
    (isTorus_and_centralizerIdeal_eq_dynamicLeviIdeal c (cocharImageIdeal k c)
      (mem_cocharImageIdeal c)).1⟩

/-- If every `c(λ)` commutes with every element of `X`, then the image of `c` lies in the
centraliser `C_G(X)` (`centralizerPtsIdeal X`). -/
theorem centralizerPtsIdeal_le_cocharImageIdeal (X : Subgroup (WithConv (A →ₐ[k] k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hX : ∀ lam : kˣ, ∀ x ∈ X, Commute x (cocharEval (k := k) c lam)) :
    centralizerPtsIdeal X ≤ cocharImageIdeal k c := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨g, hg, a, rfl⟩
  rw [SetLike.mem_coe, mem_cocharImageIdeal_iff]
  intro lam
  have h1 := AlgHom.congr_fun (comp_conjAlgEquiv (cocharEval (k := k) c lam) g) a
  change (cocharEval (k := k) c lam).ofConv (conjAlgEquiv g a) = _ at h1
  rw [map_sub, h1, (hX lam g hg).eq, mul_inv_cancel_right, sub_self]

/-- **A cocharacter centralising `X` is a cocharacter of every closed subgroup containing
`C_G(X)°`.** Here "`Spec (A ⧸ J)` contains `C_G(X)°`" is expressed as: `J ≤ I` for every Hopf
ideal `I` with `A ⧸ I` a domain (a connected reduced closed subgroup) lying inside `C_G(X)`. -/
theorem cocharFactorsThrough_of_forall_isDomain (X : Subgroup (WithConv (A →ₐ[k] k)))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hX : ∀ lam : kˣ, ∀ x ∈ X, Commute x (cocharEval (k := k) c lam)) (J : Ideal A)
    (hJ : ∀ I : Ideal A, I.IsHopfIdeal k → IsDomain (A ⧸ I) → centralizerPtsIdeal X ≤ I → J ≤ I) :
    CocharFactorsThrough J c :=
  (cocharFactorsThrough_iff_le_cocharImageIdeal J c).2
    (hJ _ inferInstance inferInstance (centralizerPtsIdeal_le_cocharImageIdeal X c hX))

end Image

/-! ### Conjugating a cocharacter into a maximal torus -/

section Conj

/-- For `g ∈ G(k)`: `c` factors through `Spec (A ⧸ I)` iff `g c g⁻¹` factors through the
conjugate `g · Spec (A ⧸ I) · g⁻¹`, whose ideal is the preimage of `I` under `conj_g`. -/
lemma cocharFactorsThrough_cocharConj_iff [_root_.IsReduced A] [Algebra.FiniteType k A]
    (g : WithConv (A →ₐ[k] k)) (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    CocharFactorsThrough (Ideal.comap (conjAlgEquiv g).toRingHom I) (cocharConj g c) ↔
      CocharFactorsThrough I c := by
  obtain ⟨_, _, _, hk, _, _⟩ := conj_hopfIdeal_properties g I
  rw [cocharFactorsThrough_iff_forall_cocharEval, cocharFactorsThrough_iff_forall_cocharEval]
  refine forall_congr' fun lam => ?_
  rw [hk, cocharEval_cocharConj]
  group

/-- **Every cocharacter of a connected group is conjugate into any given maximal torus.** For a
maximal torus `T = Spec (A ⧸ I)` of the connected group `G = Spec A`, every cocharacter `c` has a
conjugate `g c g⁻¹`, `g ∈ G(k)`, which factors through `T`. -/
theorem exists_cocharFactorsThrough_cocharConj [IsDomain A] [Algebra.FiniteType k A]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {I : Ideal A} (hT : IsMaxTorusIdeal k A I) :
    ∃ g : WithConv (A →ₐ[k] k), CocharFactorsThrough I (cocharConj g c) := by
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨I', hT', hle⟩ := exists_isMaxTorusIdeal_dynamicLeviIdeal_le (k := k) c
  have _ := hT'.isHopfIdeal
  have _ := hT'.isDomain
  have hc := cocharFactorsThrough_of_dynamicLeviIdeal_le c hT' hle
  obtain ⟨g, hg⟩ := maximalTori_conjugate I hT.isTorus hT.forall_eq I' hT'.isTorus hT'.forall_eq
  refine ⟨g, ?_⟩
  have h := (cocharFactorsThrough_cocharConj_iff g I' c).2 hc
  rwa [hg] at h

omit [IsAlgClosed k] in
/-- `c(λ)` is the image of `c|_K(λ)` under `K(k) → G(k)`, for `c` factoring through
`K = Spec (A ⧸ J)`. -/
lemma pointsPullHom_cocharEval_cocharRestrict (J : Ideal A) [J.IsHopfIdeal k]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough J c) (lam : kˣ) :
    pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) k
      (cocharEval (k := k) (cocharRestrict J c hc) lam) = cocharEval (k := k) c lam := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  rw [pointsPullHom_ofConv_apply]
  change laurentEvalT (k := k) k lam (cocharAlg k (cocharRestrict J c hc)
    (Ideal.Quotient.mk J a)) = laurentEvalT (k := k) k lam (cocharAlg k c a)
  rw [cocharAlg_cocharRestrict]

/-- **Conjugating a cocharacter of a closed subgroup into a maximal torus of the subgroup.** Let
`K = Spec (A ⧸ J)` be a connected closed subgroup of `G = Spec A` and `T_K = Spec ((A ⧸ J) ⧸ I)`
a maximal torus of `K`. If the cocharacter `c` of `G` factors through `K`, then for some
`g ∈ K(k)` the conjugate `g c g⁻¹` (by the image of `g` in `G(k)`) factors through `T_K`. -/
theorem exists_cocharFactorsThrough_cocharConj_of_le [Algebra.FiniteType k A] (J : Ideal A)
    [J.IsHopfIdeal k] [IsDomain (A ⧸ J)] (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : CocharFactorsThrough J c) {I : Ideal (A ⧸ J)} (hT : IsMaxTorusIdeal k (A ⧸ J) I) :
    ∃ g : WithConv ((A ⧸ J) →ₐ[k] k),
      CocharFactorsThrough (I.comap (Ideal.Quotient.mk J))
        (cocharConj (pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) k g) c) := by
  have _ : Algebra.FiniteType k (A ⧸ J) := finiteType_quotient J
  obtain ⟨g, hg⟩ := exists_cocharFactorsThrough_cocharConj (k := k) (A := A ⧸ J)
    (cocharRestrict J c hc) hT
  refine ⟨g, ?_⟩
  rw [cocharFactorsThrough_iff_forall_cocharEval] at hg ⊢
  intro lam a ha
  have h := hg lam (Ideal.Quotient.mk J a) ha
  rw [cocharEval_cocharConj, ← pointsPullHom_cocharEval_cocharRestrict J c hc, ← map_inv,
    ← map_mul, ← map_mul, pointsPullHom_ofConv_apply]
  rw [cocharEval_cocharConj] at h
  exact h

end Conj

/-! ### Dynamic subgroups of a conjugate cocharacter -/

section ConjDynamic

omit [IsAlgClosed k]

lemma conjAlgEquiv_inv_conjAlgEquiv (g : WithConv (A →ₐ[k] k)) (a : A) :
    conjAlgEquiv g⁻¹ (conjAlgEquiv g a) = a := by
  have h := conjAlgEquiv_mul_eq_trans g g⁻¹
  rw [mul_inv_cancel] at h
  rw [← AlgEquiv.trans_apply, ← h, conjAlgEquiv_one']

lemma conjAlgEquiv_conjAlgEquiv_inv (g : WithConv (A →ₐ[k] k)) (a : A) :
    conjAlgEquiv g (conjAlgEquiv g⁻¹ a) = a := by
  simpa using conjAlgEquiv_inv_conjAlgEquiv g⁻¹ a

/-- Two `k`-algebra maps out of `k` agree. -/
private lemma algHom_from_base_eq {T : Type u} [CommRing T] [Algebra k T] (φ ψ : k →ₐ[k] T) :
    φ = ψ :=
  AlgHom.ext fun r => (φ.commutes r).trans (ψ.commutes r).symm

/-- `cocharT` over `T` is obtained from `cocharT` over `k` by extending scalars. -/
lemma cocharT_eq_convPost (T : Type u) [CommRing T] [Algebra k T]
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    cocharT k T c = convPost k A (laurentMap k (Algebra.ofId k T)) (cocharT k k c) := by
  rw [cocharT_self, convPost_apply]
  rfl

/-- The comorphism of `g c g⁻¹` over `T`, as a product of `T[t, t⁻¹]`-points. -/
lemma cocharT_cocharConj' (T : Type u) [CommRing T] [Algebra k T] (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    cocharT k T (cocharConj g c) =
      convPost k A (Algebra.ofId k (GmHopf T)) g * cocharT k T c *
        (convPost k A (Algebra.ofId k (GmHopf T)) g)⁻¹ := by
  rw [cocharT_eq_convPost, cocharT_cocharConj, map_mul, map_mul, map_inv, convPost_comp,
    ← cocharT_eq_convPost, algHom_from_base_eq ((laurentMap k (Algebra.ofId k T)).comp
      (laurentConst k k)) (Algebra.ofId k (GmHopf T))]

/-- The orbit map of `g c g⁻¹`: `(g c(t) g⁻¹) u (g c(t) g⁻¹)⁻¹ = g (c(t) (g⁻¹ u g) c(t)⁻¹) g⁻¹`. -/
lemma orbitHom_cocharConj (T : Type u) [CommRing T] [Algebra k T] (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (u : WithConv (A →ₐ[k] T)) :
    orbitHom k T (cocharConj g c) u =
      convPost k A (Algebra.ofId k (GmHopf T)) g *
        orbitHom k T c ((convPost k A (Algebra.ofId k T) g)⁻¹ * u *
          convPost k A (Algebra.ofId k T) g) *
        (convPost k A (Algebra.ofId k (GmHopf T)) g)⁻¹ := by
  have hG : convPost k A (laurentConst k T) (convPost k A (Algebra.ofId k T) g) =
      convPost k A (Algebra.ofId k (GmHopf T)) g := by
    rw [convPost_comp, algHom_from_base_eq ((laurentConst k T).comp (Algebra.ofId k T))]
  change cocharT k T (cocharConj g c) * convPost k A (laurentConst k T) u *
      (cocharT k T (cocharConj g c))⁻¹ =
    _ * (cocharT k T c * convPost k A (laurentConst k T) _ * (cocharT k T c)⁻¹) * _
  rw [cocharT_cocharConj', map_mul, map_mul, map_inv, hG]
  group

/-- **The universal orbit of a conjugate cocharacter**:
`(g c g⁻¹)^♯ = conj_{g⁻¹} ∘ c^♯ ∘ conj_g` coefficientwise. -/
lemma univOrbit_cocharConj (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (a : A) :
    univOrbit k (cocharConj g c) a =
      laurentMap k (conjAlgEquiv g⁻¹).toAlgHom (univOrbit k c (conjAlgEquiv g a)) := by
  set u : WithConv (A →ₐ[k] A) := WithConv.toConv (AlgHom.id k A)
  have h1 : (convPost k A (Algebra.ofId k A) g)⁻¹ * u * convPost k A (Algebra.ofId k A) g =
      WithConv.toConv (conjAlgEquiv g⁻¹).toAlgHom := by
    have := comp_conjAlgEquiv_of_algebra u g⁻¹
    apply WithConv.ofConv_injective
    rw [← map_inv, ← inv_inv (convPost k A (Algebra.ofId k A) g), ← map_inv, ← this]
    rfl
  have h2 := comp_conjAlgEquiv_of_algebra
    (orbitHom k A c (WithConv.toConv (conjAlgEquiv g⁻¹).toAlgHom)) g
  change (orbitHom k A (cocharConj g c) u).ofConv a = _
  rw [orbitHom_cocharConj, h1, ← h2, AlgHom.comp_apply, orbitHom_eq_convPost k A c,
    convPost_ofConv_apply]
  rfl

/-- `γₙ` for `g c g⁻¹`: `γₙ^{gcg⁻¹}(a) = conj_{g⁻¹}(γₙ^c(conj_g a))`. -/
lemma dynCoeff_cocharConj (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (n : ℤ) (a : A) :
    dynCoeff k (cocharConj g c) n a = conjAlgEquiv g⁻¹ (dynCoeff k c n (conjAlgEquiv g a)) := by
  rw [dynCoeff, univOrbit_cocharConj, laurentMap_coeff]
  rfl

/-- Transport of a generating set: `conj_g` maps the generators for `g c g⁻¹` onto those for `c`. -/
private lemma comap_conj_span_eq (g : WithConv (A →ₐ[k] k)) (S S' : Set A)
    (h : ∀ x, x ∈ S' ↔ conjAlgEquiv g x ∈ S) :
    Ideal.span S' = Ideal.comap (conjAlgEquiv g).toRingHom (Ideal.span S) := by
  apply le_antisymm
  · exact Ideal.span_le.2 fun x hx => Ideal.subset_span ((h x).1 hx)
  · intro x hx
    have hx' : conjAlgEquiv g x ∈ Ideal.span S := hx
    have hS : Ideal.span S ≤ Ideal.comap (conjAlgEquiv g⁻¹).toRingHom (Ideal.span S') := by
      refine Ideal.span_le.2 fun y hy => Ideal.subset_span ((h _).2 ?_)
      change conjAlgEquiv g (conjAlgEquiv g⁻¹ y) ∈ S
      rwa [conjAlgEquiv_conjAlgEquiv_inv]
    have h3 : conjAlgEquiv g⁻¹ (conjAlgEquiv g x) ∈ Ideal.span S' := hS hx'
    rwa [conjAlgEquiv_inv_conjAlgEquiv] at h3

/-- **`U_G(g c g⁻¹) = g U_G(c) g⁻¹`** as closed subgroup schemes. -/
theorem dynamicUnipotentIdeal_cocharConj (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    dynamicUnipotentIdeal k A (cocharConj g c) =
      Ideal.comap (conjAlgEquiv g).toRingHom (dynamicUnipotentIdeal k A c) := by
  refine comap_conj_span_eq g _ _ fun x => ?_
  constructor
  · rintro (⟨a, n, hn, rfl⟩ | ⟨a, rfl⟩)
    · refine Or.inl ⟨conjAlgEquiv g a, n, hn, ?_⟩
      rw [dynCoeff_cocharConj, conjAlgEquiv_conjAlgEquiv_inv]
    · refine Or.inr ⟨conjAlgEquiv g a, ?_⟩
      change conjAlgEquiv g (dynCoeff k (cocharConj g c) 0 a -
        algebraMap k A (Coalgebra.counit (R := k) a)) = _
      rw [map_sub, AlgEquiv.commutes, dynCoeff_cocharConj, conjAlgEquiv_conjAlgEquiv_inv,
        counit_conjAlgEquiv]
  · rintro (⟨a, n, hn, ha⟩ | ⟨a, ha⟩)
    · refine Or.inl ⟨conjAlgEquiv g⁻¹ a, n, hn, ?_⟩
      rw [dynCoeff_cocharConj, conjAlgEquiv_conjAlgEquiv_inv, ← ha,
        conjAlgEquiv_inv_conjAlgEquiv]
    · refine Or.inr ⟨conjAlgEquiv g⁻¹ a, ?_⟩
      rw [dynCoeff_cocharConj, conjAlgEquiv_conjAlgEquiv_inv, counit_conjAlgEquiv,
        ← AlgEquiv.commutes (conjAlgEquiv g⁻¹), ← map_sub, ← ha, conjAlgEquiv_inv_conjAlgEquiv]

/-- **`L_G(g c g⁻¹) = g L_G(c) g⁻¹`** as closed subgroup schemes, for any `G` (compare
`dynamicLeviIdeal_cocharConj`, which assumes `G` connected of finite type). -/
theorem dynamicLeviIdeal_cocharConj' (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    dynamicLeviIdeal k A (cocharConj g c) =
      Ideal.comap (conjAlgEquiv g).toRingHom (dynamicLeviIdeal k A c) := by
  refine comap_conj_span_eq g _ _ fun x => ?_
  constructor
  · rintro ⟨a, n, hn, rfl⟩
    refine ⟨conjAlgEquiv g a, n, hn, ?_⟩
    rw [dynCoeff_cocharConj, conjAlgEquiv_conjAlgEquiv_inv]
  · rintro ⟨a, n, hn, ha⟩
    refine ⟨conjAlgEquiv g⁻¹ a, n, hn, ?_⟩
    rw [dynCoeff_cocharConj, conjAlgEquiv_conjAlgEquiv_inv, ← ha, conjAlgEquiv_inv_conjAlgEquiv]

/-- **`P_G(g c g⁻¹) = g P_G(c) g⁻¹`** as closed subgroup schemes, for any `G` (compare
`dynamicParabolicIdeal_cocharConj`, which assumes `G` connected of finite type). -/
theorem dynamicParabolicIdeal_cocharConj' (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    dynamicParabolicIdeal k A (cocharConj g c) =
      Ideal.comap (conjAlgEquiv g).toRingHom (dynamicParabolicIdeal k A c) := by
  refine comap_conj_span_eq g _ _ fun x => ?_
  constructor
  · rintro ⟨a, n, hn, rfl⟩
    refine ⟨conjAlgEquiv g a, n, hn, ?_⟩
    rw [dynCoeff_cocharConj, conjAlgEquiv_conjAlgEquiv_inv]
  · rintro ⟨a, n, hn, ha⟩
    refine ⟨conjAlgEquiv g⁻¹ a, n, hn, ?_⟩
    rw [dynCoeff_cocharConj, conjAlgEquiv_conjAlgEquiv_inv, ← ha, conjAlgEquiv_inv_conjAlgEquiv]

/-- **`Ad g` carries `Lie H` onto `Lie (g H g⁻¹)`**: for any ideal `I` of `A`,
`Ad g D` kills `conj_g⁻¹(I)` iff `D` kills `I`. -/
lemma Ad_mem_pointDerivationKill_comap_iff (g : WithConv (A →ₐ[k] k)) (I : Ideal A)
    (D : PointDerivation k A) :
    Ad g D ∈ pointDerivationKill (k := k) (Ideal.comap (conjAlgEquiv g).toRingHom I) ↔
      D ∈ pointDerivationKill (k := k) I := by
  constructor
  · intro h x hx
    have h1 := h (conjAlgEquiv g⁻¹ x)
      (show conjAlgEquiv g (conjAlgEquiv g⁻¹ x) ∈ I by rwa [conjAlgEquiv_conjAlgEquiv_inv])
    rwa [Ad_apply, conjAlgEquiv_conjAlgEquiv_inv] at h1
  · intro h x hx
    exact h _ hx

/-- `Lie (g H g⁻¹) = Ad g (Lie H)`. -/
theorem map_Ad_pointDerivationKill (g : WithConv (A →ₐ[k] k)) (I : Ideal A) :
    (pointDerivationKill (k := k) I).map (Ad g).toLinearMap =
      pointDerivationKill (k := k) (Ideal.comap (conjAlgEquiv g).toRingHom I) := by
  ext D
  constructor
  · rintro ⟨E, hE, rfl⟩
    exact (Ad_mem_pointDerivationKill_comap_iff g I E).2 hE
  · intro hD
    have hgg : Ad g (Ad g⁻¹ D) = D := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    refine ⟨Ad g⁻¹ D, ?_, hgg⟩
    have h := (Ad_mem_pointDerivationKill_comap_iff g I (Ad g⁻¹ D)).1 (by rwa [hgg])
    exact h

/-- `Lie U_G(g c g⁻¹) = Ad g (Lie U_G(c))`. -/
theorem pointDerivationKill_dynamicUnipotentIdeal_cocharConj (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    pointDerivationKill (k := k) (dynamicUnipotentIdeal k A (cocharConj g c)) =
      (pointDerivationKill (k := k) (dynamicUnipotentIdeal k A c)).map (Ad g).toLinearMap := by
  rw [map_Ad_pointDerivationKill, dynamicUnipotentIdeal_cocharConj]

end ConjDynamic

end GroupScheme
end AlgebraicGeometry
