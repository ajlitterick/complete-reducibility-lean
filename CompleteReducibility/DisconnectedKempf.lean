import CompleteReducibility.KempfConsequences

/-!
# Normal subgroups, centralisers and identity components of completely reducible subgroups, for disconnected `G`

`G = Spec A` is a reductive group over `k = k̄`, not assumed connected, and subgroups of `G(k)` are abstract subgroups. `G`-complete reducibility is
defined by the R-parabolic subgroups `P_λ` and R-Levi subgroups `L_λ` of `G`. The results are due to Bate, Martin and Röhrle, Invent. Math. 161 (2005),
Sections 3 and 6. `CompleteReducibility/KempfConsequences.lean` treats connected `G`; here no connectedness and no other hypothesis is assumed.

* `exists_rationalRep_boundary_disc`: orbits of `G(k)` on tuples are open in their closure, in the form needed for Kempf's theorem.
* `exists_commute_cocharConj`: for cocharacters `γ`, `δ` some `P_γ`-conjugate of `γ` commutes with some `P_δ`-conjugate of `δ`.
* `isGCompletelyReducible_of_levi_disc`, `isGCompletelyReducible_levi_iff_disc`: `L_c`-completely reducible iff `G`-completely reducible, for `X ≤ L_c(k)`.
* `exists_cochar_of_normalizes_disc`: the optimal parabolic of a subgroup.
* `isGCompletelyReducible_of_forall_limit_eq_conj_disc`: complete reducibility from the limit maps.
* `isGCompletelyReducible_of_normalizes_disc`, `normalSubgroupGCROfGCR_disc`: normal subgroups of completely reducible subgroups.
* `isReductive_closureIdentity_of_isGCompletelyReducible_disc`, `identityComponentReductiveOfGCR_disc`: the identity component is reductive.
* `isGCompletelyReducible_normalizer_disc`, `isGCompletelyReducible_centralizer_disc`, `centralizerGCROfGCR_disc`: normalisers and centralisers.

## Outline

Kempf's theorem is applied to `G°`, acting on the representation of `G` given by the orbit map, with a length function on the cocharacters which is
invariant under all of `G(k)`. For `h ∈ G(k)` normalising `N` the conjugate by `h` of an optimal cocharacter `γ` is optimal of the same length, hence equal
to `p · γ` with `p ∈ P_γ(k) ∩ G°(k)`, and `h ∈ p L_γ ≤ P_γ`.

`L`-cr ⟹ `G`-cr is proved without fixed points on `G/P_λ`. Let `X ≤ L_c ∩ P_λ`. After replacing `λ` by a `P_λ`-conjugate there is `u ∈ U_c` such that
`c' = u · c` commutes with `λ`. The limit of `x ∈ X` along `c'` is `u x u⁻¹`, so `u X u⁻¹ ≤ P_λ`; as `X` is `L_c`-cr, we may assume `u X u⁻¹ ≤ L_λ`. Now
`u⁻¹ = q s` with `q ∈ P_λ` and `s ∈ U_{-λ}` since `c'` and `λ` commute, and `q⁻¹ X q ≤ P_λ ∩ P_{-λ} = L_λ`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u v

namespace AlgebraicGeometry
namespace GroupScheme
namespace DisconnectedKempf
attribute [local instance] finiteType_quotient
variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

section Boundary
variable {Q : Type v}

/-- `x` lies in the closure of the orbit of `v` under the subgroup `Γ ≤ G(k)`, for simultaneous conjugation. -/
def InClosure (Γ : Subgroup (WithConv (A →ₐ[k] k))) (v x : Q → WithConv (A →ₐ[k] k)) : Prop :=
  ∀ f ∈ tupleFun k A Q, (∀ g ∈ Γ, f (conjTuples Q g v) = 0) → f x = 0

variable {Γ : Subgroup (WithConv (A →ₐ[k] k))}

lemma InClosure.trans {v x y : Q → WithConv (A →ₐ[k] k)} (h : InClosure Γ v x) (h' : InClosure Γ x y) : InClosure Γ v y := fun f hf h0 =>
  h' f hf fun g hg => h _ (tupleFun_conj_mem hf g) fun g' hg' => by
    have := h0 (g * g') (mul_mem hg hg')
    rwa [map_mul] at this

lemma inClosure_of_mem {g : WithConv (A →ₐ[k] k)} (hg : g ∈ Γ) (v : Q → WithConv (A →ₐ[k] k)) : InClosure Γ v (conjTuples Q g v) := fun _ _ h => h g hg

lemma InClosure.conj [Γ.Normal] {v x : Q → WithConv (A →ₐ[k] k)} (h : InClosure Γ v x) (g : WithConv (A →ₐ[k] k)) :
    InClosure Γ (conjTuples Q g v) (conjTuples Q g x) := fun f hf h0 =>
  h _ (tupleFun_conj_mem hf g) fun γ hγ => by
    have := h0 (g * γ * g⁻¹) ((inferInstance : Γ.Normal).conj_mem γ hγ g)
    rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul] at this

/-- If `Γ` is normal of finite index and `v` lies in the closure of the `Γ`-orbit of `g v`, then `g v` lies in the closure of the `Γ`-orbit of `v`. -/
lemma InClosure.symm_of_conj [Γ.Normal] (hΓ : Γ.index ≠ 0) {v : Q → WithConv (A →ₐ[k] k)} {g : WithConv (A →ₐ[k] k)} (h : InClosure Γ (conjTuples Q g v) v) :
    InClosure Γ v (conjTuples Q g v) := by
  have h1 : ∀ n : ℕ, InClosure Γ (conjTuples Q (g ^ (n + 1)) v) (conjTuples Q g v) := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one]; have := inClosure_of_mem (Γ := Γ) (one_mem Γ) (conjTuples Q g v); rwa [map_one] at this
    | succ n ih =>
      refine InClosure.trans ?_ ih
      have := h.conj (g ^ (n + 1))
      rwa [← Equiv.Perm.mul_apply, ← map_mul, ← pow_succ] at this
  have h2 := h1 (Γ.index - 1)
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hΓ)] at h2
  exact (inClosure_of_mem (Subgroup.pow_index_mem Γ g) v).trans h2

variable [IsAlgClosed k] [Algebra.FiniteType k A]

omit [Algebra.FiniteType k A] in
private lemma eq_zero_of_forall_ofConv {E : Type u} [CommRing E] [HopfAlgebra k E] [Algebra.FiniteType k E] [_root_.IsReduced E] {a : E}
    (h : ∀ g : WithConv (E →ₐ[k] k), g.ofConv a = 0) : a = 0 := by
  have : _root_.IsReduced (E ⧸ (⊥ : Ideal E)) := isReduced_of_injective (RingEquiv.quotientBot E) (RingEquiv.quotientBot E).injective
  have h1 : Ideal.span {a} ≤ (⊥ : Ideal E) := le_of_forall_killsIdeal (k := k) _ _ fun g _ => (killsIdeal_span_iff _ _).2 fun x hx => by
    rw [Set.mem_singleton_iff.1 hx]; exact h g
  exact (Submodule.mem_bot E).1 (h1 (Ideal.mem_span_singleton_self a))

omit [Algebra.FiniteType k A] in
/-- **Orbits of connected groups are open in their closure**, for the action of `E(k)`, `E` a domain, through a homomorphism `Spec E → Spec A`. -/
theorem exists_tupleFun_boundary_hom {E : Type u} [CommRing E] [HopfAlgebra k E] [Algebra.FiniteType k E] [IsDomain E] (φ : A →ₐc[k] E)
    (v : Q → WithConv (A →ₐ[k] k)) :
    ∃ f ∈ tupleFun k A Q, f v ≠ 0 ∧ ∀ x, InClosure (kPointsPullHom (k := k) φ).range v x →
      (∀ g ∈ (kPointsPullHom (k := k) φ).range, x ≠ conjTuples Q g v) → f x = 0 := by
  classical
  set π := kPointsPullHom (k := k) φ
  have hπ : ∀ (g : WithConv (E →ₐ[k] k)) (a : A), (π g).ofConv a = g.ofConv (φ a) := fun g a => rfl
  let B : Subalgebra k E :=
    { carrier := {a | ∃ f ∈ tupleFun k A Q, ∀ g : WithConv (E →ₐ[k] k), f (conjTuples Q (π g) v) = g.ofConv a}
      mul_mem' := by
        rintro a b ⟨f, hf, h⟩ ⟨f', hf', h'⟩
        exact ⟨f * f', (tupleFun k A Q).mul_mem hf hf', fun g => by rw [map_mul, ← h, ← h']; rfl⟩
      add_mem' := by
        rintro a b ⟨f, hf, h⟩ ⟨f', hf', h'⟩
        exact ⟨f + f', (tupleFun k A Q).add_mem hf hf', fun g => by rw [map_add, ← h, ← h']; rfl⟩
      algebraMap_mem' := fun r => ⟨algebraMap k _ r, (tupleFun k A Q).algebraMap_mem r, fun g => by rw [AlgHom.commutes]; rfl⟩ }
  have : Algebra.FiniteType B E := Algebra.FiniteType.of_restrictScalars_finiteType k B E
  obtain ⟨b, hb0, hb⟩ := exists_ne_zero_forall_map_ne_top (B := B) (C := E) Subtype.val_injective
  obtain ⟨f, hf, hfb⟩ := b.2
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : WithConv (E →ₐ[k] k), g₀.ofConv b.1 ≠ 0 := by
    by_contra! h
    exact hb0 (Subtype.ext (eq_zero_of_forall_ofConv h))
  have key : ∀ x, InClosure π.range v x → (∀ g ∈ π.range, x ≠ conjTuples Q g v) → f x = 0 := by
    intro x hx hne
    by_contra hfx
    choose F hF hFa using fun a : B => a.2
    have hwd : ∀ f ∈ tupleFun k A Q, ∀ a : B, (∀ g : WithConv (E →ₐ[k] k), f (conjTuples Q (π g) v) = g.ofConv a.1) → f x = F a x := fun f hf a h => by
      have := hx (f - F a) ((tupleFun k A Q).sub_mem hf (hF a)) (by rintro _ ⟨g, rfl⟩; rw [Pi.sub_apply, h, hFa, sub_self])
      exact sub_eq_zero.1 this
    let ψ : B →ₐ[k] k := AlgHom.ofLinearMap
      { toFun := fun a => F a x
        map_add' := fun a a' => (hwd (F a + F a') ((tupleFun k A Q).add_mem (hF a) (hF a')) (a + a') fun g => by
          rw [Pi.add_apply, hFa, hFa]; exact (map_add _ _ _).symm).symm
        map_smul' := fun c a => (hwd (c • F a) ((tupleFun k A Q).smul_mem (hF a) c) (c • a) fun g => by
          rw [Pi.smul_apply, hFa]; exact (map_smul _ _ _).symm).symm }
      ((hwd 1 (one_mem _) 1 fun g => (map_one g.ofConv).symm).symm)
      (fun a a' => (hwd (F a * F a') ((tupleFun k A Q).mul_mem (hF a) (hF a')) (a * a') fun g => by
          rw [Pi.mul_apply, hFa, hFa]; exact (map_mul _ _ _).symm).symm)
    have hψ : ∀ a, ψ a = F a x := fun a => rfl
    have hbψ : b ∉ RingHom.ker ψ.toRingHom := fun h => hfx <| by
      rw [hwd f hf b hfb]; exact (RingHom.mem_ker.1 h : ψ b = 0)
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (hb (RingHom.ker ψ.toRingHom) (RingHom.ker_isPrime _) hbψ)
    let _ : Field (E ⧸ M) := Ideal.Quotient.field M
    have : Module.Finite k (E ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (E ⧸ M)
    have hbij : Function.Bijective (algebraMap k (E ⧸ M)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
    let e : k ≃ₐ[k] (E ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId k (E ⧸ M)) hbij
    let g : WithConv (E →ₐ[k] k) := toConv (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M))
    have hg : ∀ a : B, g.ofConv a.1 = ψ a := fun a => by
      have h1 : (a.1 - algebraMap k E (ψ a)) ∈ M := hle (Ideal.mem_map_of_mem _ (show a - algebraMap k B (ψ a) ∈ RingHom.ker ψ.toRingHom by
        rw [RingHom.mem_ker]
        change ψ _ = 0
        rw [map_sub, AlgHom.commutes]; exact sub_self _))
      have h2 : g.ofConv (a.1 - algebraMap k E (ψ a)) = 0 := by
        change e.symm (Ideal.Quotient.mk M _) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.2 h1, map_zero]
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h2
      exact h2
    refine hne (π g) ⟨g, rfl⟩ ?_
    funext i
    apply WithConv.ofConv_injective
    ext a
    obtain ⟨a', ha'⟩ := exists_regular_orbitMap (coord_mem_tupleFun i a) v
    have ha'' : ∀ g : WithConv (E →ₐ[k] k), (conjTuples Q (π g) v i).ofConv a = g.ofConv (φ a') := fun g => (ha' (π g)).trans (hπ g a')
    have h1 := hwd _ (coord_mem_tupleFun i a) ⟨φ a', _, coord_mem_tupleFun i a, ha''⟩ ha''
    rw [← hψ, ← hg] at h1
    exact h1.trans (ha'' g).symm
  refine ⟨fun x => f (conjTuples Q (π g₀) x), tupleFun_conj_mem hf _, (hfb g₀).trans_ne hg₀, fun x hx hne => key _ ?_ ?_⟩
  · exact hx.trans (inClosure_of_mem (MonoidHom.mem_range.2 ⟨g₀, rfl⟩) x)
  · rintro _ ⟨g, rfl⟩ h
    refine hne (π (g₀⁻¹ * g)) ⟨_, rfl⟩ ?_
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, ← h, ← Equiv.Perm.mul_apply, ← map_mul, map_inv, inv_mul_cancel, map_one]; rfl

/-- **Orbits are open in their closure**, for `G` not necessarily connected. -/
theorem exists_tupleFun_boundary_disc (v : Q → WithConv (A →ₐ[k] k)) :
    ∃ f ∈ tupleFun k A Q, f v ≠ 0 ∧ ∀ x, InOrbitClosure v x → (∀ g, x ≠ conjTuples Q g v) → f x = 0 := by
  classical
  let Γ := killSubgroup (k := k) (identityComponentIdeal k A)
  have hdom : IsDomain (A ⧸ identityComponentIdeal k A) := (Ideal.Quotient.isDomain_iff_prime _).2 (identityComponentIdeal_mem_minimalPrimes k A).1.1
  have hidx : Γ.index ≠ 0 := index_killSubgroup_identityComponentIdeal_ne_zero
  have hΓ : (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (identityComponentIdeal k A))).range = Γ := by
    ext x
    rw [mem_killSubgroup_iff]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ killsIdeal_kPointsPullHom_mk _ y, fun hx => exists_kPointsPullHom_mk_eq _ hx⟩
  obtain ⟨f, hf, hfv, hf0⟩ := exists_tupleFun_boundary_hom (Bialgebra.Quotient.mkBialgHom (R := k) (identityComponentIdeal k A)) v
  rw [hΓ] at hf0
  have : Γ.FiniteIndex := ⟨hidx⟩
  have : Fintype (WithConv (A →ₐ[k] k) ⧸ Γ) := Fintype.ofFinite _
  let r : WithConv (A →ₐ[k] k) ⧸ Γ → WithConv (A →ₐ[k] k) := Quotient.out
  have hr : ∀ g, ∃ i, ∃ γ ∈ Γ, g = γ * r i := fun g => by
    refine ⟨(g : WithConv (A →ₐ[k] k) ⧸ Γ), g * (r g)⁻¹, ?_, by group⟩
    have h1 : (r g)⁻¹ * g ∈ Γ := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have h2 := (inferInstance : Γ.Normal).conj_mem _ h1 (r g)
    rwa [mul_inv_cancel_left] at h2
  have he : ∀ i, ∃ e ∈ tupleFun k A Q, e v ≠ 0 ∧ (¬ InClosure Γ (conjTuples Q (r i) v) v → ∀ x, InClosure Γ (conjTuples Q (r i) v) x → e x = 0) := fun i => by
    by_cases h : InClosure Γ (conjTuples Q (r i) v) v
    · exact ⟨1, one_mem _, one_ne_zero, fun h' => absurd h h'⟩
    · have h' := h
      unfold InClosure at h
      push Not at h
      obtain ⟨e, he, h0, hv⟩ := h
      exact ⟨e, he, hv, fun _ x hx => hx e he h0⟩
  choose e heF hev he0 using he
  refine ⟨f * ∏ i, e i, (tupleFun k A Q).mul_mem hf ((tupleFun k A Q).prod_mem fun i _ => heF i), ?_, fun x hx hne => ?_⟩
  · rw [Pi.mul_apply, Finset.prod_apply]
    exact mul_ne_zero hfv (Finset.prod_ne_zero_iff.2 fun i _ => hev i)
  · obtain ⟨i, hi⟩ : ∃ i, InClosure Γ (conjTuples Q (r i) v) x := by
      by_contra! h
      unfold InClosure at h
      push Not at h
      choose d hdF hd0 hdx using h
      refine Finset.prod_ne_zero_iff.2 (fun i (_ : i ∈ Finset.univ) => hdx i) ?_
      rw [← Finset.prod_apply]
      refine hx _ ((tupleFun k A Q).prod_mem fun i _ => hdF i) fun g => ?_
      obtain ⟨i, γ, hγ, rfl⟩ := hr g
      rw [Finset.prod_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [map_mul]
      exact hd0 i γ hγ
    rw [Pi.mul_apply, Finset.prod_apply]
    by_cases h : InClosure Γ (conjTuples Q (r i) v) v
    · rw [hf0 x ((h.symm_of_conj hidx).trans hi) fun g _ => hne g, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_univ i) (he0 i h x hi), mul_zero]

/-- A rational representation `ρ` with an equivariant map `ev` such that `ev v ≠ 0` and `ev` vanishes on the boundary of the orbit of `v`; `G` need not
be connected. -/
theorem exists_rationalRep_boundary_disc (v : Q → WithConv (A →ₐ[k] k)) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V) (ρ : Representation k (WithConv (A →ₐ[k] k)) V)
      (ev : (Q → WithConv (A →ₐ[k] k)) → V), IsRationalRep ρ ∧ (∀ g x, ρ g (ev x) = ev (conjTuples Q g x)) ∧
      (∀ Λ : Module.Dual k V, (fun x => Λ (ev x)) ∈ tupleFun k A Q) ∧ ev v ≠ 0 ∧
      ∀ x, InOrbitClosure v x → (∀ g, x ≠ conjTuples Q g v) → ev x = 0 := by
  obtain ⟨f, hf, hfv, hf0⟩ := exists_tupleFun_boundary_disc v
  let F := Submodule.span k (Set.range fun g : WithConv (A →ₐ[k] k) => fun x => f (conjTuples Q g x))
  have : FiniteDimensional k F := finiteDimensional_span_conj hf
  have hF : F ≤ Subalgebra.toSubmodule (tupleFun k A Q) := Submodule.span_le.2 <| by
    rintro _ ⟨g, rfl⟩
    exact tupleFun_conj_mem hf g
  have hstab : ∀ g, ∀ f' ∈ F, (fun x => f' (conjTuples Q g x)) ∈ F := by
    intro g f' hf'
    induction hf' using Submodule.span_induction with
    | mem f' h =>
      obtain ⟨h, rfl⟩ := h
      refine Submodule.subset_span ⟨h * g, ?_⟩
      funext x
      change f (conjTuples Q (h * g) x) = f (conjTuples Q h (conjTuples Q g x))
      rw [map_mul]; rfl
    | zero => exact F.zero_mem
    | add f₁ f₂ _ _ h₁ h₂ => exact F.add_mem h₁ h₂
    | smul c f₁ _ h₁ => exact F.smul_mem c h₁
  obtain ⟨ρ, ev, h1, h2, h3, h4⟩ := exists_rationalRep_dual (conjTuples Q) F hstab fun f' hf' x => exists_regular_orbitMap (hF hf') x
  have hfF : f ∈ F := Submodule.subset_span ⟨1, by funext x; change f (conjTuples Q 1 x) = f x; rw [map_one]; rfl⟩
  refine ⟨Module.Dual k F, inferInstance, inferInstance, inferInstance, ρ, ev, h1, h2, fun Λ => ?_, fun h => hfv ?_, fun x hx hne => ?_⟩
  · obtain ⟨f', hf'⟩ := h4 Λ
    simp only [hf', h3]
    exact hF f'.2
  · exact (h3 v ⟨f, hfF⟩).symm.trans (by rw [h]; rfl)
  · ext f'
    rw [h3]
    change f'.1 x = 0
    have : ∀ f' ∈ F, f' x = 0 := by
      intro f' hf'
      induction hf' using Submodule.span_induction with
      | mem f' h =>
        obtain ⟨g₀, rfl⟩ := h
        refine hf0 _ (hx.conj g₀) fun g h => hne (g₀⁻¹ * g) ?_
        rw [map_mul, Equiv.Perm.mul_apply, ← h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      | zero => rfl
      | add f₁ f₂ _ _ h₁ h₂ => rw [Pi.add_apply, h₁, h₂, add_zero]
      | smul c f₁ _ h₁ => rw [Pi.smul_apply, h₁, smul_zero]
    exact this f'.1 f'.2

end Boundary

end DisconnectedKempf

open DisconnectedKempf

section Main

attribute [local instance] finiteType_quotient

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-! ### Cocharacters of `G` and of `G°` -/

local notation "J₀" => identityComponentIdeal k A
local notation "π₀" => Bialgebra.Quotient.mkBialgHom (R := k) (identityComponentIdeal k A)

private lemma cocharEval_push (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) (t : kˣ) :
    cocharEval (k := k) (cocharPush π₀ τ) t = kPointsPullHom (k := k) π₀ (cocharEval (k := k) τ t) := by
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  rw [cocharEval_apply, cocharAlg_cocharPush]; rfl

private lemma push_injective : Function.Injective (cocharPush (k := k) π₀) := fun τ τ' h =>
  cocharacter_ext_cocharEval fun t => kPointsPullHom_mk_injective J₀ (by rw [← cocharEval_push, ← cocharEval_push, h])

private lemma exists_push_eq (γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) : ∃ τ, cocharPush π₀ τ = γ :=
  ⟨cocharRestrict J₀ γ (cocharFactorsThrough_identityComponentIdeal' γ), cocharacter_ext_cocharEval fun t => by
    rw [cocharEval_push, kPointsPullHom_cocharEval_cocharRestrict]⟩

private lemma push_cocharConj (g : WithConv ((A ⧸ J₀) →ₐ[k] k)) (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) :
    cocharPush π₀ (cocharConj g τ) = cocharConj (kPointsPullHom (k := k) π₀ g) (cocharPush π₀ τ) :=
  cocharacter_ext_cocharEval fun t => by
    have h1 := cocharEval_push (k := k) (A := A) (cocharConj g τ) t
    have h2 := cocharEval_cocharConj g τ t
    have h3 := cocharEval_cocharConj (kPointsPullHom (k := k) π₀ g) (cocharPush π₀ τ) t
    have h4 := cocharEval_push τ t
    rw [h2, map_mul, map_mul, map_inv, ← h4] at h1
    exact h1.trans h3.symm

private lemma push_eq_trivial_iff (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) :
    cocharPush π₀ τ = trivialCocharacter k _ ↔ τ = trivialCocharacter k _ := by
  have h0 : cocharPush π₀ (trivialCocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) = trivialCocharacter k _ :=
    cocharacter_ext_cocharEval fun t => by
      rw [cocharEval_push, cocharEval_trivialCocharacter, cocharEval_trivialCocharacter, map_one]
  exact ⟨fun h => push_injective (h.trans h0.symm), fun h => h ▸ h0⟩

/-- **Commuting conjugates.** For cocharacters `γ`, `δ` of the reductive group `G`, possibly disconnected, some `P_γ(k)`-conjugate of `γ` commutes with some
`P_δ(k)`-conjugate of `δ`. -/
theorem exists_commute_cocharConj (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (γ δ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    ∃ p ∈ parSubgroup k k γ, ∃ q ∈ parSubgroup k k δ, ∀ s t : kˣ,
      cocharEval (k := k) (cocharConj p γ) s * cocharEval (k := k) (cocharConj q δ) t =
        cocharEval (k := k) (cocharConj q δ) t * cocharEval (k := k) (cocharConj p γ) s := by
  have _ := isReduced_of_isReductive hred
  have hdom : IsDomain (A ⧸ J₀) := (Ideal.Quotient.isDomain_iff_prime _).2 (identityComponentIdeal_mem_minimalPrimes k A).1.1
  have hred₀ := isReductive_quotient_identityComponentIdeal hred
  obtain ⟨γ, rfl⟩ := exists_push_eq γ
  obtain ⟨δ, rfl⟩ := exists_push_eq δ
  obtain ⟨I, hT⟩ := exists_isMaxTorusIdeal (k := k) (A ⧸ J₀)
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨g, p, hp, q, hq, h1, h2⟩ := exists_common_maxTorus I hred₀ hT γ δ
  refine ⟨_, kPointsPullHom_mem_parSubgroup_cocharPush π₀ γ hp, _, kPointsPullHom_mem_parSubgroup_cocharPush π₀ δ hq, fun s t => ?_⟩
  have h3 := mul_comm_of_killsIdeal_isTorus I hT.isTorus ((cocharFactorsThrough_iff_forall_cocharEval I _).1 h1 s)
    ((cocharFactorsThrough_iff_forall_cocharEval I _).1 h2 t)
  rw [cocharEval_cocharConj g (cocharConj p γ), cocharEval_cocharConj g (cocharConj q δ)] at h3
  have h4 : cocharEval (k := k) (cocharConj p γ) s * cocharEval (k := k) (cocharConj q δ) t =
      cocharEval (k := k) (cocharConj q δ) t * cocharEval (k := k) (cocharConj p γ) s := by
    have h2 := congrArg (fun x => g⁻¹ * x * g) h3
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h2
  rw [← push_cocharConj, ← push_cocharConj, cocharEval_push, cocharEval_push, ← map_mul, h4, map_mul]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
private lemma mem_par_conj [IsAlgClosed k] (h x : WithConv (A →ₐ[k] k)) (l : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    x ∈ parSubgroup k k (cocharConj h l) ↔ h⁻¹ * x * h ∈ parSubgroup k k l := by
  rw [← killsIdeal_parabolic_iff, killsIdeal_dynamicParabolicIdeal_cocharConj_iff, killsIdeal_parabolic_iff]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
private lemma mem_uni_conj (h x : WithConv (A →ₐ[k] k)) (l : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    x ∈ uniSubgroup k k (cocharConj h l) ↔ h⁻¹ * x * h ∈ uniSubgroup k k l := by
  rw [← killsIdeal_unipotent_iff, dynamicUnipotentIdeal_cocharConj, killsIdeal_comap_conjAlgEquiv_iff, killsIdeal_unipotent_iff]

omit [Algebra.FiniteType k A] in
private lemma eq_one_of_par_neg {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {x : WithConv (A →ₐ[k] k)} (h : x ∈ parSubgroup k k c)
    (h' : x ∈ uniSubgroup k k c.neg) : x = 1 := by
  have h1 := mem_leviSubgroup_of_mem_parSubgroup_neg c h (mem_parSubgroup_of_mem_uniSubgroup h')
  exact eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c.neg (by rw [leviSubgroup_neg]; exact h1) h'

/-! ### Levi subgroups -/

local notation "pullL" c => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (dynamicLeviIdeal k A c))

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- Every `p ∈ P_c` is `u l` with `u ∈ U_c` and `l ∈ L_c`. -/
private lemma exists_uni_mul_levi (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {p : WithConv (A →ₐ[k] k)} (hp : p ∈ parSubgroup k k c) :
    ∃ u ∈ uniSubgroup k k c, ∃ l ∈ leviSubgroup k k c, p = u * l := by
  obtain ⟨l, u, hl, hu, rfl⟩ := exists_levi_mul_unipotent c ((killsIdeal_parabolic_iff k p).2 hp)
  rw [killsIdeal_levi_iff] at hl
  rw [killsIdeal_unipotent_iff] at hu
  exact ⟨l * u * l⁻¹, conj_mem_uniSubgroup_of_mem_parSubgroup _ (leviSubgroup_le_parSubgroup c k hl) hu, l, hl, by group⟩

/-- **`L`-completely reducible subgroups are `G`-completely reducible** (compare Bate–Martin–Röhrle, Invent. Math. 161 (2005), Corollary 3.22 and
Section 6). Here `G` is reductive, possibly disconnected, `L = L_c` is an R-Levi subgroup and `X ≤ L(k)` is any abstract subgroup. -/
theorem isGCompletelyReducible_of_levi_disc (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (X : Subgroup (WithConv ((A ⧸ dynamicLeviIdeal k A c) →ₐ[k] k)))
    (hX : IsGCompletelyReducible k (A ⧸ dynamicLeviIdeal k A c)
      (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ dynamicLeviIdeal k A c) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A ((X.map (pullL c)).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  have _ := isReduced_of_isReductive hred
  have hXL := map_pull_le_leviSubgroup c X
  refine isGCompletelyReducible_of_forall_conj fun l hXl => ?_
  obtain ⟨p, hp, q, hq, hcomm⟩ := exists_commute_cocharConj hred c l
  obtain ⟨u, hu, l₀, hl₀, rfl⟩ := exists_uni_mul_levi c hp
  have hc' : cocharConj (u * l₀) c = cocharConj u c := cocharacter_ext_cocharEval fun t => by
    rw [cocharEval_cocharConj, cocharEval_cocharConj]
    have := (mem_leviSubgroup_iff_commute c l₀).1 hl₀ t
    rw [show u * l₀ * cocharEval (k := k) c t * (u * l₀)⁻¹ = u * (l₀ * cocharEval (k := k) c t) * l₀⁻¹ * u⁻¹ by group, ← this]; group
  rw [hc'] at hcomm
  set c' := cocharConj u c with hc'def
  set m := cocharConj q l with hm
  have hPm : parSubgroup k k m = parSubgroup k k l := parSubgroup_cocharConj_of_mem hq
  have hc'm : ∀ t, cocharEval (k := k) c' t ∈ leviSubgroup k k m := fun t => (mem_leviSubgroup_iff_commute _ _).2 fun s => (hcomm t s).symm
  have huc' : ∀ {y}, y ∈ uniSubgroup k k c → y ∈ uniSubgroup k k c' := fun {y} hy => by
    rw [hc'def, mem_uni_conj]; exact mul_mem (mul_mem (inv_mem hu) hy) hu
  -- `u X u⁻¹ ≤ P_m`
  have hX1 : ∀ x ∈ X.map (pullL c), u * x * u⁻¹ ∈ parSubgroup k k m := fun x hx => by
    have hxL := hXL hx
    have hxL' : u * x * u⁻¹ ∈ leviSubgroup k k c' := by
      rw [hc'def, mem_leviSubgroup_cocharConj_iff']; rwa [show u⁻¹ * (u * x * u⁻¹) * u = x by group]
    have hx' : x⁻¹ * u * x * u⁻¹ ∈ uniSubgroup k k c' := huc' (by
      have := conj_mem_uniSubgroup_of_mem_parSubgroup _ (leviSubgroup_le_parSubgroup c k (inv_mem hxL)) hu
      rw [inv_inv] at this
      exact mul_mem this (inv_mem hu))
    have hxP : x ∈ parSubgroup k k c' := by
      have h1 := mul_mem (leviSubgroup_le_parSubgroup c' k hxL') (inv_mem (mem_parSubgroup_of_mem_uniSubgroup hx'))
      rwa [show u * x * u⁻¹ * (x⁻¹ * u * x * u⁻¹)⁻¹ = x by group] at h1
    obtain ⟨y, hy, hym, hyu⟩ := BMR.exists_limit_mem c' (dynamicParabolicIdeal k A m) ((killsIdeal_parabolic_iff k x).2 hxP) fun s =>
      (killsIdeal_parabolic_iff k _).2 (mul_mem (mul_mem (leviSubgroup_le_parSubgroup m k (hc'm s)) (by rw [hPm]; exact hXl hx))
        (inv_mem (leviSubgroup_le_parSubgroup m k (hc'm s))))
    rw [killsIdeal_levi_iff] at hy
    rw [killsIdeal_unipotent_iff] at hyu
    have h1 : y⁻¹ * (u * x * u⁻¹) = 1 := by
      refine eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c' (mul_mem (inv_mem hy) hxL') ?_
      rw [show y⁻¹ * (u * x * u⁻¹) = (y⁻¹ * x) * (x⁻¹ * u * x * u⁻¹) by group]
      exact mul_mem hyu hx'
    rw [← inv_mul_eq_one.1 h1]
    exact (killsIdeal_parabolic_iff k y).1 hym
  -- a conjugate of `m` which is centralised by `u X u⁻¹`
  have hdc : ∀ t, cocharEval (k := k) c t ∈ leviSubgroup k k (cocharConj u⁻¹ m) := fun t => by
    rw [mem_leviSubgroup_cocharConj_iff', inv_inv, ← cocharEval_cocharConj]; exact hc'm t
  have hfac : CocharFactorsThrough (dynamicLeviIdeal k A c) (cocharConj u⁻¹ m) := by
    rw [cocharFactorsThrough_iff_forall_cocharEval]
    intro t
    rw [killsIdeal_levi_iff, mem_leviSubgroup_iff_commute]
    exact fun s => ((mem_leviSubgroup_iff_commute _ _).mp (hdc s) t).symm
  obtain ⟨v, hvL, hvU, hv⟩ := exists_conj_le_leviSubgroup_of_quotient (dynamicLeviIdeal k A c) (isReductive_dynamicLevi_of_isReductive hred c) X hX
    (cocharConj u⁻¹ m) hfac fun x hx => by rw [mem_par_conj, inv_inv]; exact hX1 x hx
  rw [killsIdeal_levi_iff] at hvL
  rw [mem_uni_conj, inv_inv] at hvU
  have hw := mem_parSubgroup_of_mem_uniSubgroup hvU
  set w := u * v * u⁻¹ with hwdef
  have hPn : parSubgroup k k (cocharConj w m) = parSubgroup k k l := (parSubgroup_cocharConj_of_mem hw).trans hPm
  have hX2 : ∀ x ∈ X.map (pullL c), u * x * u⁻¹ ∈ leviSubgroup k k (cocharConj w m) := fun x hx => by
    have h1 := hv x hx
    rw [mem_leviSubgroup_cocharConj_iff', inv_inv] at h1
    rw [mem_leviSubgroup_cocharConj_iff', hwdef]
    rwa [show (u * v * u⁻¹)⁻¹ * (u * x * u⁻¹) * (u * v * u⁻¹) = u * (v⁻¹ * x * v) * u⁻¹ by group]
  have hc'n : ∀ t, cocharEval (k := k) c' t ∈ leviSubgroup k k (cocharConj w m) := fun t => by
    rw [mem_leviSubgroup_cocharConj_iff']
    have h1 := (mem_leviSubgroup_iff_commute c v).1 hvL t
    have h2 : w⁻¹ * cocharEval (k := k) c' t * w = cocharEval (k := k) c' t := by
      rw [hc'def, cocharEval_cocharConj, hwdef,
        show (u * v * u⁻¹)⁻¹ * (u * cocharEval (k := k) c t * u⁻¹) * (u * v * u⁻¹) = u * v⁻¹ * (cocharEval (k := k) c t * v) * u⁻¹ by group, h1]
      group
    rw [h2]; exact hc'm t
  -- the open cell
  obtain ⟨q', hq', s, hs, hqs⟩ := exists_mul_of_mem_uniSubgroup hc'n (huc' (inv_mem hu))
  have hX3 : ∀ x ∈ X.map (pullL c), q'⁻¹ * x * q' ∈ leviSubgroup k k (cocharConj w m) := fun x hx => by
    refine mem_leviSubgroup_of_mem_parSubgroup_neg _ (mul_mem (mul_mem (inv_mem hq') (by rw [hPn]; exact hXl hx)) hq') ?_
    have h1 : q'⁻¹ * x * q' = s * (u * x * u⁻¹) * s⁻¹ := by
      rw [show u = (q' * s)⁻¹ by rw [← hqs, inv_inv]]; group
    have hs' := mem_parSubgroup_of_mem_uniSubgroup hs
    rw [h1]
    exact mul_mem (mul_mem hs' (leviSubgroup_le_parSubgroup _ k (by rw [leviSubgroup_neg]; exact hX2 x hx))) (inv_mem hs')
  rw [hPn] at hq'
  rw [hPm] at hw
  obtain ⟨r, hr, l₁, hl₁, hrl⟩ := exists_uni_mul_levi l (mul_mem (mul_mem hq' hw) hq)
  refine ⟨r, hr, fun x hx => ?_⟩
  have h1 := hX3 x hx
  rw [hm, mem_leviSubgroup_cocharConj_iff', mem_leviSubgroup_cocharConj_iff'] at h1
  have h2 := mul_mem (mul_mem hl₁ h1) (inv_mem hl₁)
  have h3 : r = q' * w * q * l₁⁻¹ := by rw [hrl]; group
  rw [h3]
  convert h2 using 1
  group

/-- For `X ≤ L_c(k)`: `X` is `L_c`-completely reducible iff it is `G`-completely reducible; `G` reductive, possibly disconnected. -/
theorem isGCompletelyReducible_levi_iff_disc (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (X : Subgroup (WithConv ((A ⧸ dynamicLeviIdeal k A c) →ₐ[k] k))) :
    IsGCompletelyReducible k (A ⧸ dynamicLeviIdeal k A c)
      (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ dynamicLeviIdeal k A c) (T := k)).toMonoidHom) ↔
    IsGCompletelyReducible k A ((X.map (pullL c)).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) :=
  ⟨isGCompletelyReducible_of_levi_disc c hred X, isGCompletelyReducible_levi_of_isGCompletelyReducible c hred X⟩

/-! ### The optimal parabolic, and normal subgroups -/

/-- **Complete reducibility from the limit maps.** If for every cocharacter `c` with `N ≤ P_c(k)` the limit map `n ↦ lim_{t → 0} c(t) n c(t)⁻¹` on `N` is
conjugation by an element of `G(k)`, then `N` is `G`-completely reducible. -/
theorem isGCompletelyReducible_of_forall_limit_eq_conj_disc (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {N : Subgroup (WithConv (A →ₐ[k] k))}
    (h : ∀ (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hNc : N ≤ parSubgroup k k c),
      ∃ g : WithConv (A →ₐ[k] k), ∀ n (hn : n ∈ N), limitMapPoints c ⟨n, hNc hn⟩ = g * n * g⁻¹) :
    IsGCompletelyReducible k A (N.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  classical
  have _ := isReduced_of_isReductive hred
  have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  -- a minimal parabolic subgroup containing `N`
  obtain ⟨_, ⟨c, rfl, hNc⟩, hmin⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : _root_.IsNoetherian A A)
    {J : Ideal A | ∃ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), J = dynamicParabolicIdeal k A c ∧ N ≤ parSubgroup k k c}
    ⟨_, trivialCocharacter k _, rfl, fun n _ => by
      rw [← mem_dynamicParabolic_mapMulEquiv_iff, dynamicParabolic_trivial]; trivial⟩
  obtain ⟨g, hg⟩ := h c hNc
  have hN₀ : conjSubgroup g N = limitImage c N := by
    ext j
    rw [mem_limitImage_iff c hNc, conjSubgroup, Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [hg x hx]; simp [MulAut.conj_apply]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [hg x hx]; simp [MulAut.conj_apply]⟩
  rw [← isGCompletelyReducible_conj_iff k A (Spec.mapMulEquiv g) _, ← map_conjSubgroup_mapMulEquiv, hN₀]
  -- the limit is irreducible in `L_c`
  let J := dynamicLeviIdeal k A c
  let X : Subgroup (WithConv ((A ⧸ J) →ₐ[k] k)) := (limitImage c N).comap (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J))
  have hX : X.map (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J)) = limitImage c N := by
    refine Subgroup.map_comap_eq_self fun x hx => ?_
    exact exists_kPointsPullHom_mk_eq J ((killsIdeal_levi_iff k x).2 (limitImage_le_leviSubgroup c N hx))
  rw [← hX]
  refine isGCompletelyReducible_of_levi_disc c hred X (isGCompletelyReducible_of_isGIrreducible k _ fun d₀ hd₀ => ?_)
  obtain ⟨d, hd, rfl⟩ : ∃ d hd, cocharRestrict J d hd = d₀ :=
    ⟨_, _, cocharRestrict_cocharOfQuotient J d₀ (cocharFactorsThrough_cocharOfQuotient_self J d₀)⟩
  have hiff : ∀ y : WithConv ((A ⧸ J) →ₐ[k] k), Spec.mapMulEquiv y ∈ dynamicParabolic k (A ⧸ J) (cocharRestrict J d hd) ↔
      kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) y ∈ parSubgroup k k d := fun y => by
    rw [mem_dynamicParabolic_mapMulEquiv_iff, ← killsIdeal_parabolic_iff, ← map_mk_dynamicParabolicIdeal (J := J) d hd, killsIdeal_map_mk_iff_pull,
      killsIdeal_parabolic_iff]
  have hcd : ∀ s t : kˣ, cocharEval (k := k) c s * cocharEval (k := k) d t = cocharEval (k := k) d t * cocharEval (k := k) c s := fun s t =>
    (mem_leviSubgroup_iff_commute c _).mp ((killsIdeal_levi_iff k _).mp ((cocharFactorsThrough_iff_forall_cocharEval _ d).mp hd t)) s
  obtain ⟨T, hT, c', d', -, -, m, hm⟩ := BMR.exists_dynamicParabolic_nsmul_add_eq_of_commute c d hcd
  obtain ⟨hσ, hPσ, -, hle⟩ := hm m le_rfl
  set σ := T.cocharacter k (m • c' + d')
  have hNσ : N ≤ parSubgroup k k σ := fun n hn => by
    have h1 : limitMapPoints c ⟨n, hNc hn⟩ ∈ limitImage c N := (mem_limitImage_iff c hNc _).2 ⟨n, hn, rfl⟩
    have h2 := limitMapPoints_mem_leviSubgroup c ⟨n, hNc hn⟩
    have h3 := limitMapPoints_inv_mul_mem_uniSubgroup c (hNc hn)
    have h4 : limitMapPoints c ⟨n, hNc hn⟩ ∈ parSubgroup k k d := by
      rw [← hX] at h1
      obtain ⟨y, hy, hy'⟩ := h1
      rw [← hy']
      exact (hiff y).1 (hd₀ ⟨y, hy, rfl⟩)
    rw [← mem_dynamicParabolic_mapMulEquiv_iff, hPσ, ← mul_inv_cancel_left (limitMapPoints c ⟨n, hNc hn⟩) n, map_mul]
    exact mul_mem (Subgroup.mem_sup_left ⟨(mem_dynamicParabolic_mapMulEquiv_iff k A d _).2 h4, (mem_dynamicLevi_mapMulEquiv_iff k A c _).2 h2⟩)
      (Subgroup.mem_sup_right ((mem_dynamicUnipotent_mapMulEquiv_iff k A c _).2 h3))
  have hJ : dynamicParabolicIdeal k A c = dynamicParabolicIdeal k A σ := by
    have _ : _root_.IsReduced (A ⧸ dynamicParabolicIdeal k A σ) := isReduced_dynamicParabolic σ
    have h1 : dynamicParabolicIdeal k A c ≤ dynamicParabolicIdeal k A σ := le_of_forall_killsIdeal (k := k) _ _ fun g hg => by
      rw [killsIdeal_parabolic_iff_mem] at hg ⊢
      exact hle hg
    exact h1.eq_of_not_lt (hmin _ ⟨σ, rfl, hNσ⟩)
  rw [eq_top_iff]
  intro y _
  obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := k)).surjective y
  have hyL := (killsIdeal_levi_iff k _).1 (killsIdeal_kPointsPullHom_mk J y)
  rw [hiff, ← mem_parSubgroup_iff_of_commute hσ hcd hyL, ← killsIdeal_parabolic_iff, ← hJ, killsIdeal_parabolic_iff]
  exact leviSubgroup_le_parSubgroup c k hyL

/-- **The optimal parabolic of a subgroup**, for `G` reductive and possibly disconnected. Let `N ≤ P_c(k)` be such that the limit map
`n ↦ lim_{t → 0} c(t) n c(t)⁻¹` on `N` is not conjugation by an element of `G(k)`, and let `H` normalise `N`. Then for some cocharacter `γ` we have
`H ≤ P_γ`, and no `U_γ`-conjugate of `γ` centralises `N`. -/
theorem exists_cochar_of_normalizes_disc (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (N H : Subgroup (WithConv (A →ₐ[k] k)))
    (hHN : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hNc : N ≤ parSubgroup k k c)
    (hlim : ¬ ∃ g : WithConv (A →ₐ[k] k), ∀ n (hn : n ∈ N), limitMapPoints c ⟨n, hNc hn⟩ = g * n * g⁻¹) :
    ∃ γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), H ≤ parSubgroup k k γ ∧
      ∀ p ∈ uniSubgroup k k γ, ¬ N ≤ leviSubgroup k k (cocharConj p γ) := by
  classical
  have _ := isReduced_of_isReductive hred
  have hdom : IsDomain (A ⧸ J₀) := (Ideal.Quotient.isDomain_iff_prime _).2 (identityComponentIdeal_mem_minimalPrimes k A).1.1
  have hred₀ := isReductive_quotient_identityComponentIdeal hred
  obtain ⟨c₀, hc₀⟩ := exists_push_eq c
  obtain ⟨I₀, hT₀, hcI₀⟩ := exists_isMaxTorusIdeal_cocharFactorsThrough c₀
  have _ := hT₀.isHopfIdeal
  have _ := hT₀.isDomain
  -- the length
  have hT := hT₀.comap_identityComponentIdeal
  set I := I₀.comap (Ideal.Quotient.mk J₀) with hI
  have _ := hT.isHopfIdeal
  have _ := hT.isDomain
  obtain ⟨b, B, Nl, hB, hBb, hN, hNb⟩ := exists_length hred hT
  have hle : I ≤ I₀.comap π₀ := fun a ha => ha
  let r : CocharLattice k I₀ →ₗ[ℤ] CocharLattice k I := (AddMonoidHom.compHom' (charLatticeRes π₀ I I₀ hle)).toIntLinearMap
  let b₀ : LinearMap.BilinForm ℤ (CocharLattice k I₀) := b.compl₁₂ r r
  let N₀ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k)) → ℝ := fun τ => Nl (cocharPush π₀ τ)
  have hNb₀ : ∀ (τ : Cocharacter k ((Spec ↧(A ⧸ J₀)).asOver (Spec ↧k))) (hg : CocharFactorsThrough I₀ τ),
      N₀ τ ^ 2 = ((b₀ (cocharLatticeOf I₀ τ hg) (cocharLatticeOf I₀ τ hg) : ℤ) : ℝ) := fun τ hτ => by
    have h1 := hNb _ (cocharFactorsThrough_map hle hτ)
    rw [cocharLatticeOf_map hle hτ] at h1
    exact h1
  have hN₀ : IsConjInvariantLength k (A ⧸ J₀) N₀ := by
    refine ⟨?_, fun τ hτ => hN.2.1 _ ((push_eq_trivial_iff τ).not.mpr hτ), fun p τ => ?_⟩
    · change Nl (cocharPush π₀ _) = 0
      rw [(push_eq_trivial_iff _).mpr rfl, hN.1]
    · obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ J₀) (T := k)).surjective p
      change Nl (cocharPush π₀ (cocharConj g τ)) = Nl (cocharPush π₀ τ)
      rw [push_cocharConj]
      exact hN.2.2 _ _
  have hbs : ∀ y z, b₀ y z = b₀ z y := fun y z => by
    have h1 := hB.symm (toQ (r y)) (toQ (r z))
    rw [hBb, hBb] at h1
    exact_mod_cast h1
  have hb₀ : ∀ y, y ≠ 0 → 0 < b₀ y y := fun y hy => by
    obtain ⟨τ, hτ, rfl⟩ := exists_cocharLatticeOf_eq I₀ hT₀.isTorus y
    have h1 : τ ≠ trivialCocharacter k _ := by
      rintro rfl
      exact hy (cocharLatticeOf_trivialCocharacter I₀)
    have h2 := pow_pos (hN₀.2.1 τ h1) 2
    rw [hNb₀ τ hτ] at h2
    exact_mod_cast h2
  -- the representation
  let v : N → WithConv (A →ₐ[k] k) := Subtype.val
  obtain ⟨V, _, _, _, ρ, ev, hρ, hev, hreg, hev0, hbd⟩ := exists_rationalRep_boundary_disc v
  let Y : Set V := (fun h => ev (conjTuples N h v)) '' (H : Set (WithConv (A →ₐ[k] k)))
  have h1 : ev (conjTuples N 1 v) = ev v := by rw [map_one]; rfl
  have hY : ∃ y ∈ Y, y ≠ 0 := ⟨ev v, ⟨1, one_mem H, h1⟩, hev0⟩
  let ρ₀ : Representation k (WithConv ((A ⧸ J₀) →ₐ[k] k)) V := MonoidHom.comp ρ (kPointsPullHom (k := k) π₀)
  have hρ₀ : IsRationalRep ρ₀ := fun f w => by
    obtain ⟨a, ha⟩ := hρ f w
    exact ⟨π₀ a, fun g => ha _⟩
  have hW : ∀ τ n y, WeightGE ρ₀ τ n y ↔ WeightGE ρ (cocharPush π₀ τ) n y := fun τ n y => by
    unfold WeightGE
    simp only [cocharEval_push]
    rfl
  have hlw : ∀ τ, leastWeightSet ρ₀ τ Y = leastWeightSet ρ (cocharPush π₀ τ) Y := fun τ => by
    unfold leastWeightSet
    simp only [hW]
  have hm := isStateFunction_leastWeightSet I₀ hT₀.isTorus hρ₀ hY
  -- `H`-invariance
  have hinv : ∀ h ∈ H, ∀ γ, leastWeightSet ρ (cocharConj h γ) Y = leastWeightSet ρ γ Y := by
    intro h hh γ
    have : Y = ρ h '' Y := by
      ext y
      constructor
      · rintro ⟨h', hh', rfl⟩
        refine ⟨_, ⟨h⁻¹ * h', mul_mem (inv_mem hh) hh', rfl⟩, ?_⟩
        change ρ h (ev _) = ev _
        rw [hev, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left]
      · rintro ⟨_, ⟨h', hh', rfl⟩, rfl⟩
        refine ⟨h * h', mul_mem hh hh', ?_⟩
        change ev _ = ρ h (ev _)
        rw [hev, ← Equiv.Perm.mul_apply, ← map_mul]
    conv_lhs => rw [this]
    unfold leastWeightSet
    simp only [Set.forall_mem_image, weightGE_cocharConj_iff]
  -- `c` is destabilising
  have hpos : ∃ δ₀, 0 < leastWeightSet ρ₀ δ₀ Y := by
    refine ⟨c₀, Int.lt_iff_add_one_le.2 ((weightGE_leastWeightSet_iff I₀ hT₀.isTorus hρ₀ hY c₀ hcI₀ _).2 fun y hy => (hW _ _ _).2 ?_)⟩
    rw [hc₀]
    obtain ⟨h, hh, rfl⟩ := hy
    intro Λ
    have hx : ∀ i : N, conjTuples N h v i ∈ parSubgroup k k c := fun i => hNc (hHN h hh _ i.2)
    obtain ⟨q, hq1, hq2⟩ := exists_polynomial_tupleFun c (hreg Λ) _ hx
    have hq0 : q.eval 0 = 0 := by
      rw [← hq2]
      rw [hbd _ (inOrbitClosure_limit c v h hx) (fun g hg => hlim ⟨g * h⁻¹, fun n hn => ?_⟩), map_zero]
      have hn' : h⁻¹ * n * h ∈ N := by
        have := hHN h⁻¹ (inv_mem hh) n hn
        rwa [inv_inv] at this
      have h2 := congrFun hg ⟨_, hn'⟩
      have h3 : conjTuples N h v ⟨_, hn'⟩ = n := by
        rw [conjTuples_apply]
        change h * (h⁻¹ * n * h) * h⁻¹ = n
        group
      have h4 : limitMapPoints c ⟨n, hNc hn⟩ = limitMapPoints c ⟨conjTuples N h v ⟨_, hn'⟩, hx _⟩ := by
        congr 1; exact Subtype.ext h3.symm
      rw [h4]
      refine h2.trans ?_
      rw [conjTuples_apply]
      change g * (h⁻¹ * n * h) * g⁻¹ = _
      group
    obtain ⟨q', rfl⟩ : Polynomial.X ∣ q := Polynomial.X_dvd_iff.2 (by rw [Polynomial.coeff_zero_eq_eval_zero, hq0])
    refine ⟨q', fun t => ?_⟩
    change Λ (ρ _ (ev _)) = _
    rw [hev]
    exact (hq1 t).trans (by simp)
  obtain ⟨γ₀, hγ⟩ := hm.exists_isOptimalFor hT₀ hbs hb₀ hN₀ hNb₀ hpos
  refine ⟨cocharPush π₀ γ₀, fun h hh => ?_, fun p hp hle => ?_⟩
  · -- `h γ h⁻¹` is optimal, of the same length as `γ`
    obtain ⟨τ, hτ⟩ := exists_push_eq (cocharConj h (cocharPush π₀ γ₀))
    have hNτ : N₀ τ = N₀ γ₀ := (congrArg Nl hτ).trans (hN.2.2 _ _)
    have hmτ : leastWeightSet ρ₀ τ Y = leastWeightSet ρ₀ γ₀ Y := by rw [hlw, hlw, hτ, hinv h hh]
    have ho : IsOptimalFor N₀ (fun γ => leastWeightSet ρ₀ γ Y) τ := by
      refine ⟨fun h0 => hγ.1 ?_, fun γ' hγ' => ?_⟩
      · rw [h0, (push_eq_trivial_iff _).2 rfl] at hτ
        exact (push_eq_trivial_iff _).1 (eq_trivialCocharacter_of_cocharConj_eq h hτ.symm)
      · have := hγ.2 γ' hγ'
        change _ ≤ ((leastWeightSet ρ₀ τ Y : ℤ) : ℝ) / N₀ τ
        rw [hmτ, hNτ]
        exact this
    obtain ⟨p₀, hp₀, hpγ⟩ := (hm.parSubgroup_eq_of_isOptimalFor hred₀ hT₀ hb₀ hN₀ hNb₀ hpos hγ ho).2 hNτ.symm
    set γ := cocharPush π₀ γ₀
    set p := kPointsPullHom (k := k) π₀ p₀
    have hp : p ∈ parSubgroup k k γ := kPointsPullHom_mem_parSubgroup_cocharPush π₀ γ₀ hp₀
    have hpγ' : cocharConj p γ = cocharConj h γ := by rw [← hτ, ← hpγ, push_cocharConj]
    have hl : p⁻¹ * h ∈ leviSubgroup k k γ := by
      rw [mem_leviSubgroup_iff_commute]
      intro s
      have h2 := congrArg (fun c => cocharEval (k := k) c s) hpγ'
      simp only [cocharEval_cocharConj] at h2
      have h3 := congrArg (fun x => p⁻¹ * x * h) h2
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h3
      simp only [mul_assoc]
      exact h3
    have := mul_mem hp (leviSubgroup_le_parSubgroup γ k hl)
    rwa [mul_inv_cancel_left] at this
  · -- an optimal cocharacter does not centralise `N`
    obtain ⟨p₀, rfl⟩ : ∃ p₀, kPointsPullHom (k := k) π₀ p₀ = p := by
      have _ : IsDomain (A ⧸ dynamicUnipotentIdeal k A (cocharPush π₀ γ₀)) := isDomain_dynamicUnipotent _
      have _ : (dynamicUnipotentIdeal k A (cocharPush π₀ γ₀)).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
      exact exists_kPointsPullHom_mk_eq J₀ fun a ha =>
        (killsIdeal_unipotent_iff k p).2 hp a (identityComponentIdeal_le_of_isPrime _ ha)
    have hp₀ : p₀ ∈ parSubgroup k k γ₀ :=
      (kPointsPullHom_mem_parSubgroup_cocharPush_iff π₀ Ideal.Quotient.mk_surjective γ₀ p₀).1 (mem_parSubgroup_of_mem_uniSubgroup hp)
    have ho := hm.isOptimalFor_cocharConj hN₀ hγ hp₀
    obtain ⟨δ₀, hδ₀⟩ := hpos
    have hδ₀0 : δ₀ ≠ trivialCocharacter k _ := hm.ne_trivial hδ₀
    have h2 := ho.2 δ₀ hδ₀0
    have h3 : leastWeightSet ρ₀ (cocharConj p₀ γ₀) Y ≤ 0 := by
      rw [hlw, push_cocharConj]
      set δ := cocharConj (kPointsPullHom (k := k) π₀ p₀) (cocharPush π₀ γ₀)
      have hs : {n | ∀ y ∈ Y, WeightGE ρ δ n y} ⊆ Set.Iic 0 := by
        intro n hn
        obtain ⟨f, hf⟩ : ∃ f : Module.Dual k V, f (ev v) ≠ 0 := by
          by_contra! h0
          exact hev0 ((Module.forall_dual_apply_eq_zero_iff k _).1 h0)
        obtain ⟨q, hq⟩ := hn (ev v) ⟨1, one_mem H, h1⟩ f
        refine le_of_forall_mul_zpow_eq (m := 0) hf (q := q) fun t => ?_
        rw [zpow_zero, mul_one, ← hq t, hev]
        congr 2
        funext n
        rw [conjTuples_apply, (mem_leviSubgroup_iff_commute _ _).1 (hle n.2) t, mul_inv_cancel_right]
      unfold leastWeightSet
      rcases Set.eq_empty_or_nonempty {n | ∀ y ∈ Y, WeightGE ρ δ n y} with h | h
      · rw [h, Int.csSup_empty]
      · exact csSup_le h hs
    have h4 : (0 : ℝ) < leastWeightSet ρ₀ δ₀ Y / N₀ δ₀ := div_pos (by exact_mod_cast hδ₀) (hN₀.2.1 δ₀ hδ₀0)
    have h5 : ((leastWeightSet ρ₀ (cocharConj p₀ γ₀) Y : ℤ) : ℝ) / N₀ (cocharConj p₀ γ₀) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h3) (hN₀.2.1 _ ho.1).le
    exact absurd (h4.trans_le h2) (not_lt.2 h5)

omit [Algebra.FiniteType k A] in
/-- A `G`-completely reducible subgroup of `P_c(k)` centralises some `U_c`-conjugate of `c`. -/
private lemma exists_le_leviSubgroup_cocharConj_disc (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {H : Subgroup (WithConv (A →ₐ[k] k))}
    (hH : IsGCompletelyReducible k A (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hc : H ≤ parSubgroup k k c) :
    ∃ u ∈ uniSubgroup k k c, H ≤ leviSubgroup k k (cocharConj u c) := by
  obtain ⟨u, hu, hH'⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred c hc hH
  exact ⟨u, hu, fun h hh => (mem_leviSubgroup_cocharConj_iff' u h c).2 (hH' h hh)⟩

/-- **Normal subgroups of `G`-completely reducible subgroups** (Bate–Martin–Röhrle, Invent. Math. 161 (2005), Theorem 3.10 and Section 6). Let `G` be
reductive, possibly disconnected, `H ≤ G(k)` a `G`-completely reducible subgroup and `N` a normal subgroup of `H`. Then `N` is `G`-completely reducible.
The subgroups are abstract; `N` need not be closed. -/
theorem isGCompletelyReducible_of_normalizes_disc (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {N H : Subgroup (WithConv (A →ₐ[k] k))}
    (hNH : N ≤ H) (hHN : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N)
    (hH : IsGCompletelyReducible k A (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A (N.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_forall_limit_eq_conj_disc hred fun c hNc => ?_
  by_contra hlim
  obtain ⟨γ, hHγ, hγ⟩ := exists_cochar_of_normalizes_disc hred N H hHN c hNc hlim
  obtain ⟨u, hu, hH'⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred γ hHγ hH
  exact hγ u hu fun n hn => (mem_leviSubgroup_cocharConj_iff' u n γ).2 (hH' n (hNH hn))

/-- **The named proposition `NormalSubgroupGCROfGCR k A` holds** for `G = Spec A`, connected or not. -/
theorem normalSubgroupGCROfGCR_disc : NormalSubgroupGCROfGCR k A := fun hred _ _ _ _ hNH hHN hH =>
  isGCompletelyReducible_of_normalizes_disc hred hNH hHN hH

/-! ### The identity component of a completely reducible subgroup -/

omit [Algebra.FiniteType k A] in
/-- A connected unipotent closed subgroup of `G` contained in `Spec (A ⧸ J)`, as a closed subgroup of `Spec (A ⧸ J)`. -/
private lemma exists_isUnipotent_map_pull_eq (J R : Ideal A) [J.IsHopfIdeal k] [R.IsHopfIdeal k] [IsDomain (A ⧸ R)] (hJR : J ≤ R)
    (hU : IsUnipotent k ((Spec ↧(A ⧸ R)).asOver (Spec ↧k))) :
    ∃ (R₀ : Ideal (A ⧸ J)) (_ : R₀.IsHopfIdeal k) (_ : IsDomain ((A ⧸ J) ⧸ R₀)), IsUnipotent k ((Spec ↧((A ⧸ J) ⧸ R₀)).asOver (Spec ↧k)) ∧
      (killSubgroup (k := k) R₀).map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)) = killSubgroup (k := k) R := by
  have _ := isHopfIdeal_map_mk (k := k) J R
  let R₀ : Ideal (A ⧸ J) := R.map (Ideal.Quotient.mk J)
  obtain ⟨e⟩ : Nonempty ((A ⧸ R) ≃ₐc[k] ((A ⧸ J) ⧸ R₀)) := ⟨quotBialgEquivOfSurjective R ((Bialgebra.Quotient.mkBialgHom (R := k) R₀).comp (Bialgebra.Quotient.mkBialgHom (R := k) J))
      (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
      (fun a => Ideal.Quotient.eq_zero_iff_mem.trans (by
        change a ∈ Ideal.comap (Ideal.Quotient.mk J) (R.map (Ideal.Quotient.mk J)) ↔ a ∈ R
        rw [comap_map_mk_of_le hJR]))⟩
  have _ : IsDomain ((A ⧸ J) ⧸ R₀) := isDomain_of_bialgEquiv e.symm
  refine ⟨R₀, inferInstance, inferInstance, isUnipotent_of_bialgEquiv e.symm hU, ?_⟩
  have hmap : (killSubgroup (k := k) R₀).map (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) J)) = killSubgroup (k := k) R := by
    ext x
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (mem_killSubgroup_iff _ _).2 ((killsIdeal_map_mk_iff_pull J R y).1 ((mem_killSubgroup_iff _ _).1 hy))
    · intro hx
      obtain ⟨y, rfl⟩ := exists_kPointsPullHom_mk_eq J fun a ha => (mem_killSubgroup_iff _ x).1 hx a (hJR ha)
      exact ⟨y, (mem_killSubgroup_iff _ _).2 ((killsIdeal_map_mk_iff_pull J R y).2 ((mem_killSubgroup_iff _ _).1 hx)), rfl⟩
  exact hmap

/-- A subgroup of `G°(k)` which is `G`-completely reducible is `G°`-completely reducible. -/
theorem isGCompletelyReducible_identityComponent_of_map_pull (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (X : Subgroup (WithConv ((A ⧸ J₀) →ₐ[k] k)))
    (hX : IsGCompletelyReducible k A ((X.map (kPointsPullHom (k := k) π₀)).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k (A ⧸ J₀) (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ J₀) (T := k)).toMonoidHom) := by
  have _ := isReduced_of_isReductive hred
  refine isGCompletelyReducible_of_map_pull_of_normal J₀ hred (fun g n hn => ?_) X hX
  exact (mem_killSubgroup_iff _ _).2 (killsIdeal_identityComponentIdeal_conj g ((mem_killSubgroup_iff _ _).1 hn))

/-- A connected unipotent closed subgroup which is `G`-completely reducible is trivial; `G` reductive, possibly disconnected. -/
theorem eq_one_of_isUnipotent_of_isGCompletelyReducible_disc (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (R : Ideal A) [R.IsHopfIdeal k]
    [IsDomain (A ⧸ R)] (hU : IsUnipotent k ((Spec ↧(A ⧸ R)).asOver (Spec ↧k)))
    (hR : IsGCompletelyReducible k A ((killSubgroup (k := k) R).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    ∀ x ∈ killSubgroup (k := k) R, x = 1 := by
  have _ := isReduced_of_isReductive hred
  have hdom : IsDomain (A ⧸ J₀) := (Ideal.Quotient.isDomain_iff_prime _).2 (identityComponentIdeal_mem_minimalPrimes k A).1.1
  have _ : R.IsPrime := (Ideal.Quotient.isDomain_iff_prime R).mp inferInstance
  have hJR : J₀ ≤ R := identityComponentIdeal_le_of_isPrime R
  obtain ⟨R₀, _, _, hU₀, hmap⟩ := exists_isUnipotent_map_pull_eq J₀ R hJR hU
  have hcr := isGCompletelyReducible_identityComponent_of_map_pull hred (killSubgroup (k := k) R₀) (by rw [hmap]; exact hR)
  have hred₀ := isReductive_quotient_identityComponentIdeal hred
  have h1 := eq_one_of_isUnipotent_of_isGCompletelyReducible hred₀ R₀ hU₀ hcr
  intro x hx
  rw [← hmap] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [h1 y hy, map_one]

private lemma isReductive_closureIdentity_of_closed_disc (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {H : Subgroup (WithConv (A →ₐ[k] k))} (hHc : IsZariskiClosedPoints H)
    (hH : IsGCompletelyReducible k A (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsReductive k ((Spec ↧(A ⧸ closureIdentityIdeal H)).asOver (Spec ↧k)) := by
  set J := closureIdentityIdeal H with hJ
  have _ : IsDomain (A ⧸ unipotentRadicalIdealOf (k := k) J) := isDomain_quotient_unipotentRadicalIdealOf J
  have hJH : killSubgroup (k := k) J ≤ H := fun x hx => mem_of_mem_killSubgroup_closureIdentityIdeal hHc hx
  have hJcr := isGCompletelyReducible_of_normalizes_disc hred hJH
    (fun h hh n hn => conj_mem_killSubgroup_closureIdentityIdeal (fun s hs => mul_mem (mul_mem hh hs) (inv_mem hh)) hn) hH
  refine isReductive_of_forall_unipotentRadical_eq_one J
    (eq_one_of_isUnipotent_of_isGCompletelyReducible_disc hred _ (isUnipotent_unipotentRadicalIdealOf J) ?_)
  refine isGCompletelyReducible_of_normalizes_disc hred (H := killSubgroup (k := k) J) (fun x hx => ?_) (fun h hh n hn => ?_) hJcr
  · exact (mem_killSubgroup_iff _ x).2 fun a ha => (mem_killSubgroup_iff _ x).1 hx a (le_unipotentRadicalIdealOf J ha)
  · exact (mem_killSubgroup_iff _ _).2 (killsIdeal_unipotentRadicalIdealOf_conj J ((mem_killSubgroup_iff _ _).1 hh) ((mem_killSubgroup_iff _ _).1 hn))

/-- **The identity component of a `G`-completely reducible subgroup is reductive** (Serre; Bate–Martin–Röhrle, Invent. Math. 161 (2005), §2.4), for
`G` reductive, possibly disconnected. Here `H ≤ G(k)` is any subgroup, and the group which is reductive is the identity component of its Zariski closure. -/
theorem isReductive_closureIdentity_of_isGCompletelyReducible_disc (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {H : Subgroup (WithConv (A →ₐ[k] k))}
    (hH : IsGCompletelyReducible k A (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsReductive k ((Spec ↧(A ⧸ closureIdentityIdeal H)).asOver (Spec ↧k)) := by
  have h := isReductive_closureIdentity_of_closed_disc hred (isZariskiClosedPoints_killSubgroup (vanishingIdeal k A H))
    ((isGCompletelyReducible_map_iff_closure H).mp hH)
  have hv : vanishingIdeal k A (killSubgroup (k := k) (vanishingIdeal k A H)) = vanishingIdeal k A H := vanishingIdeal_killSubgroup _
  have heq : closureIdentityIdeal (killSubgroup (k := k) (vanishingIdeal k A H)) = closureIdentityIdeal H :=
    le_antisymm (closureIdentityIdeal_le _ _ (hv.le.trans (vanishingIdeal_le_closureIdentityIdeal H)) (killsIdeal_one (k := k) _))
      (closureIdentityIdeal_le _ _ (hv.ge.trans (vanishingIdeal_le_closureIdentityIdeal _)) (killsIdeal_one (k := k) _))
  have key : ∀ (I I' : Ideal A) [I.IsHopfIdeal k] [I'.IsHopfIdeal k], I = I' →
      IsReductive k ((Spec ↧(A ⧸ I)).asOver (Spec ↧k)) → IsReductive k ((Spec ↧(A ⧸ I')).asOver (Spec ↧k)) := by
    intro I I' _ _ e hI
    subst e
    exact hI
  exact key _ _ heq h

/-- **The named proposition `IdentityComponentReductiveOfGCR k A` holds** for `G = Spec A`, connected or not. -/
theorem identityComponentReductiveOfGCR_disc : IdentityComponentReductiveOfGCR k A := fun hred _ _ hK =>
  isReductive_closureIdentity_of_isGCompletelyReducible_disc hred hK

/-! ### The centraliser and the normaliser of a completely reducible subgroup -/

/-- **The centraliser of a `G`-completely reducible subgroup has no unipotent part in a parabolic subgroup containing it.** Let `X` be `G`-completely
reducible, centralised by the cocharacter `σ`, with `C_G(X) ≤ P_σ`. Then `C_G(X) ∩ U_σ = 1`.

Proof. Let `u ∈ C_G(X) ∩ U_σ`, `P⁻ = P_{-σ}` and `Q = u P⁻ u⁻¹`; then `X ≤ P⁻ ∩ Q`. Let `a`, `b` be commuting cocharacters with `P_a = P⁻`, `P_b = Q`. As `X` is
`G`-completely reducible and contained in `P_c`, `c = m a + b`, some `w ∈ U_c` has `w⁻¹ X w ≤ L_a ∩ L_b`. Write `w = q s` with `q ∈ P_b`, `s ∈ U_{-b}`; then
`z = q s q⁻¹` centralises `X`. Since `C_G(X) ∩ P⁻ ≤ L_σ`, the cocharacters `w · a` and `w · b` commute with `σ`; this gives `z = u⁻¹`, `Q = P⁻` and `u = 1`. -/
theorem eq_one_of_mem_uniSubgroup_of_centralizer_le_disc (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {X : Subgroup (WithConv (A →ₐ[k] k))}
    (hX : IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    {σ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hXσ : X ≤ leviSubgroup k k σ)
    (hZσ : Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k))) ≤ parSubgroup k k σ) {u : WithConv (A →ₐ[k] k)}
    (hu : u ∈ uniSubgroup k k σ) (huZ : u ∈ Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k)))) : u = 1 := by
  classical
  have _ := isReduced_of_isReductive hred
  set Z := Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k))) with hZ
  have hZm : ∀ {z}, z ∈ Z ↔ ∀ x ∈ X, z⁻¹ * x * z = x := fun {z} => by
    rw [hZ, Subgroup.mem_centralizer_iff]
    refine forall₂_congr fun x _ => ?_
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  have huP := mem_parSubgroup_of_mem_uniSubgroup hu
  have hσZ : ∀ t, cocharEval (k := k) σ t ∈ Z := fun t => hZm.2 fun x hx => by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]; exact ((mem_leviSubgroup_iff_commute σ x).1 (hXσ hx) t).symm
  have hLU : ∀ {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {x}, x ∈ leviSubgroup k k c → x ∈ uniSubgroup k k c → x = 1 := fun {c _} h h' =>
    eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c h h'
  have hLn : ∀ {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} {x}, x ∈ leviSubgroup k k c → x ∈ parSubgroup k k c.neg := fun {c _} h =>
    leviSubgroup_le_parSubgroup c.neg k (by rw [leviSubgroup_neg]; exact h)
  -- `C_G(X) ∩ P⁻ ≤ L_σ`
  have F1 : ∀ y ∈ Z, y ∈ parSubgroup k k σ.neg → y ∈ leviSubgroup k k σ := by
    intro y hy hyP
    have h1 : y ∈ parSubgroup k k σ := hZσ hy
    exact mem_leviSubgroup_of_mem_parSubgroup_neg σ h1 hyP
  -- commuting cocharacters `a₁`, `b₁` with parabolic subgroups `P⁻` and `Q`
  obtain ⟨p, hp, q₀, hq₀, hab⟩ := exists_commute_cocharConj hred σ.neg (cocharConj u σ.neg)
  set a₁ := cocharConj p σ.neg with ha₁
  set b₁ := cocharConj q₀ (cocharConj u σ.neg) with hb₁
  have hPa : parSubgroup k k a₁ = parSubgroup k k σ.neg := parSubgroup_cocharConj_of_mem hp
  have hPb : ∀ x, x ∈ parSubgroup k k b₁ ↔ u⁻¹ * x * u ∈ parSubgroup k k σ.neg := fun x => by
    rw [hb₁, parSubgroup_cocharConj_of_mem hq₀, mem_par_conj]
  have haLb : ∀ s, cocharEval (k := k) a₁ s ∈ leviSubgroup k k b₁ := fun s => (mem_leviSubgroup_iff_commute _ _).2 fun t => (hab s t).symm
  have hbLa : ∀ t, cocharEval (k := k) b₁ t ∈ leviSubgroup k k a₁ := fun t => (mem_leviSubgroup_iff_commute _ _).2 fun s => hab s t
  obtain ⟨T, hTc, a', b', -, -, m, hm⟩ := BMR.exists_dynamicParabolic_nsmul_add_eq_of_commute a₁ b₁ hab
  obtain ⟨hc, hPc, hLc, hle⟩ := hm m le_rfl
  set c := T.cocharacter k (m • a' + b')
  -- `X ≤ P_c`
  have hXa : X ≤ parSubgroup k k a₁ := fun x hx => by rw [hPa]; exact hLn (hXσ hx)
  have hXb : X ≤ parSubgroup k k b₁ := fun x hx => by rw [hPb, hZm.1 huZ x hx]; exact hLn (hXσ hx)
  have hXc : X ≤ parSubgroup k k c := fun x hx => by
    obtain ⟨l, hl, hlb, hlu⟩ := BMR.exists_limit_mem a₁ (dynamicParabolicIdeal k A b₁) ((killsIdeal_parabolic_iff k x).2 (hXa hx)) fun s =>
      (killsIdeal_parabolic_iff k _).2 (mul_mem (mul_mem (leviSubgroup_le_parSubgroup b₁ k (haLb s)) (hXb hx))
        (inv_mem (leviSubgroup_le_parSubgroup b₁ k (haLb s))))
    rw [← mem_dynamicParabolic_mapMulEquiv_iff, hPc, ← mul_inv_cancel_left l x, map_mul]
    exact mul_mem (Subgroup.mem_sup_left ⟨(killsIdeal_parabolic_iff_mem _ _).1 hlb, (killsIdeal_levi_iff_mem _ _).1 hl⟩)
      (Subgroup.mem_sup_right ((killsIdeal_unipotent_iff_mem _ _).1 hlu))
  obtain ⟨w, hw, hwX⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred c hXc hX
  have hwa : ∀ x ∈ X, w⁻¹ * x * w ∈ leviSubgroup k k a₁ ∧ w⁻¹ * x * w ∈ leviSubgroup k k b₁ := fun x hx => by
    have h1 := (mem_dynamicLevi_mapMulEquiv_iff k A c _).2 (hwX x hx)
    rw [hLc] at h1
    exact ⟨(mem_dynamicLevi_mapMulEquiv_iff k A a₁ _).1 h1.1, (mem_dynamicLevi_mapMulEquiv_iff k A b₁ _).1 h1.2⟩
  have hwP : w ∈ parSubgroup k k a₁ := (mem_dynamicParabolic_mapMulEquiv_iff k A a₁ w).1
    (hle ((mem_dynamicParabolic_mapMulEquiv_iff k A c w).2 (mem_parSubgroup_of_mem_uniSubgroup hw)))
  -- `w = q s` in the open cell of `b₁`
  obtain ⟨q, hq, s, hs, hwqs⟩ := exists_mul_of_mem_uniSubgroup (b := b₁) (c := c) (fun t => by
    rw [hc]
    exact mul_mem (pow_mem (haLb t) m) (mem_leviSubgroup_cocharEval b₁ t)) hw
  have hql : ∀ x ∈ X, q⁻¹ * x * q = w⁻¹ * x * w := by
    intro x hx
    have hl := (hwa x hx).2
    have h1 : (q⁻¹ * x * q) * (w⁻¹ * x * w)⁻¹ = s * ((w⁻¹ * x * w) * s⁻¹ * (w⁻¹ * x * w)⁻¹) := by rw [hwqs]; group
    have h2 : (q⁻¹ * x * q) * (w⁻¹ * x * w)⁻¹ = 1 := by
      refine eq_one_of_par_neg (c := b₁) ?_ ?_
      · exact mul_mem (mul_mem (mul_mem (inv_mem hq) (hXb hx)) hq) (inv_mem (leviSubgroup_le_parSubgroup b₁ k hl))
      · rw [h1]
        exact mul_mem hs (conj_mem_uniSubgroup_of_mem_parSubgroup _ (hLn hl) (inv_mem hs))
    exact mul_inv_eq_one.1 h2
  set z := q * s * q⁻¹ with hz
  have hzq : z * q = w := by rw [hz, hwqs]; group
  have hzZ : z ∈ Z := hZm.2 fun x hx => by
    have h1 := hql x hx
    have h2 : z⁻¹ * x * z = q * (w⁻¹ * x * w) * q⁻¹ := by rw [← hzq]; group
    rw [h2, ← h1]; group
  -- the cocharacters `b = q · b₁`, `a = w · a₁`, `b' = w · b₁ = z · b` centralise `X`
  have hconjZ : ∀ (r : WithConv (A →ₐ[k] k)) (d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))), (∀ x ∈ X, r⁻¹ * x * r ∈ leviSubgroup k k d) →
      ∀ t, r * cocharEval (k := k) d t * r⁻¹ ∈ Z := fun r d h t => hZm.2 fun x hx => by
    have h1 := (mem_leviSubgroup_iff_commute d _).1 (h x hx) t
    have h2 : (r * cocharEval (k := k) d t * r⁻¹)⁻¹ * x * (r * cocharEval (k := k) d t * r⁻¹) =
        r * (cocharEval (k := k) d t)⁻¹ * ((r⁻¹ * x * r) * cocharEval (k := k) d t) * r⁻¹ := by group
    rw [h2, ← h1]; group
  have hbZ : ∀ t, q * cocharEval (k := k) b₁ t * q⁻¹ ∈ Z := hconjZ q b₁ fun x hx => by rw [hql x hx]; exact (hwa x hx).2
  have hb'Z : ∀ t, w * cocharEval (k := k) b₁ t * w⁻¹ ∈ Z := hconjZ w b₁ fun x hx => (hwa x hx).2
  -- `u⁻¹ b(t) u ∈ L_σ`
  have hbu : ∀ t, u⁻¹ * (q * cocharEval (k := k) b₁ t * q⁻¹) * u ∈ leviSubgroup k k σ := fun t => by
    refine F1 _ (mul_mem (mul_mem (inv_mem huZ) (hbZ t)) huZ) ((hPb _).1 ?_)
    exact mul_mem (mul_mem hq (leviSubgroup_le_parSubgroup b₁ k (mem_leviSubgroup_cocharEval b₁ t))) (inv_mem hq)
  -- `b'(t) ∈ L_σ`
  have hb'σ : ∀ t, w * cocharEval (k := k) b₁ t * w⁻¹ ∈ leviSubgroup k k σ := fun t => by
    refine F1 _ (hb'Z t) ?_
    rw [← hPa]
    exact mul_mem (mul_mem hwP (leviSubgroup_le_parSubgroup a₁ k (hbLa t))) (inv_mem hwP)
  -- `z ∈ U_σ`
  have hzb : z ∈ uniSubgroup k k (cocharConj q b₁).neg := by
    rw [cocharConj_neg, mem_uni_conj]
    rwa [show q⁻¹ * z * q = s by rw [hz]; group]
  have hzσ : z ∈ uniSubgroup k k σ := by
    have hz₁ : u⁻¹ * z * u ∈ parSubgroup k k σ := mul_mem (mul_mem (inv_mem huP) (hZσ hzZ)) huP
    obtain ⟨l, hl, hlJ, hlu⟩ := BMR.exists_limit_mem (cocharConj u σ) (dynamicUnipotentIdeal k A (cocharConj q b₁).neg)
      ((killsIdeal_parabolic_iff k z).2 ((mem_par_conj u z σ).2 hz₁)) fun t => by
        refine (killsIdeal_unipotent_iff k _).2 (conj_mem_uniSubgroup_of_mem_parSubgroup _ (hLn ?_) hzb)
        rw [mem_leviSubgroup_iff_commute]
        intro t'
        have h1 := (mem_leviSubgroup_iff_commute σ _).1 (hbu t') t
        have h2 := congrArg (fun x => u * x * u⁻¹) h1
        rw [cocharEval_cocharConj q b₁, cocharEval_cocharConj u σ]
        simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at h2 ⊢
        exact h2.symm
    have hl1 : l = 1 := by
      refine eq_one_of_par_neg (c := cocharConj q b₁) ?_ ((killsIdeal_unipotent_iff k l).1 hlJ)
      rw [parSubgroup_cocharConj_of_mem hq, hPb]
      exact hLn ((mem_leviSubgroup_cocharConj_iff' u l σ).1 ((killsIdeal_levi_iff k l).1 hl))
    rw [hl1, inv_one, one_mul, killsIdeal_unipotent_iff, mem_uni_conj] at hlu
    have := mul_mem (mul_mem hu hlu) (inv_mem hu)
    rwa [show u * (u⁻¹ * z * u) * u⁻¹ = z by group] at this
  -- `v = z u` commutes with `b'`, hence is `1`
  have hv : z * u ∈ uniSubgroup k k σ := mul_mem hzσ hu
  have hvb : ∀ t, (z * u)⁻¹ * (w * cocharEval (k := k) b₁ t * w⁻¹) * (z * u) = w * cocharEval (k := k) b₁ t * w⁻¹ := fun t => by
    set β := w * cocharEval (k := k) b₁ t * w⁻¹ with hβ
    have h1 : (z * u)⁻¹ * β * (z * u) = u⁻¹ * (q * cocharEval (k := k) b₁ t * q⁻¹) * u := by rw [hβ, ← hzq]; group
    have h2 : (z * u)⁻¹ * β * (z * u) * β⁻¹ = 1 := by
      refine hLU (c := σ) (mul_mem (h1 ▸ hbu t) (inv_mem (hb'σ t))) ?_
      rw [show (z * u)⁻¹ * β * (z * u) * β⁻¹ = (z * u)⁻¹ * (β * (z * u) * β⁻¹) by group]
      exact mul_mem (inv_mem hv) (conj_mem_uniSubgroup_of_mem_parSubgroup _ (leviSubgroup_le_parSubgroup σ k (hb'σ t)) hv)
    exact mul_inv_eq_one.1 h2
  have hPb' : ∀ x, x ∈ parSubgroup k k (cocharConj w b₁) ↔ (z * u)⁻¹ * x * (z * u) ∈ parSubgroup k k σ.neg := fun x => by
    rw [← hzq, ← cocharConj_cocharConj, mem_par_conj, parSubgroup_cocharConj_of_mem hq, hPb]
    rw [show u⁻¹ * (z⁻¹ * x * z) * u = (z * u)⁻¹ * x * (z * u) by group]
  have hv1 : z * u = 1 := by
    refine eq_one_of_par_neg (c := σ.neg) ?_ (by rw [show σ.neg.neg = σ from cocharacter_ext_cocharEval fun t => by
      rw [cocharEval_neg, cocharEval_neg, inv_inv]]; exact hv)
    have h1 : z * u ∈ parSubgroup k k (cocharConj w b₁) := by
      refine leviSubgroup_le_parSubgroup _ k ((mem_leviSubgroup_iff_commute _ _).2 fun t => ?_)
      rw [cocharEval_cocharConj]
      have := hvb t
      rw [mul_assoc, inv_mul_eq_iff_eq_mul] at this
      exact this
    have h2 := (hPb' _).1 h1
    rwa [inv_mul_cancel, one_mul] at h2
  -- so `Q = P⁻`
  have hσu : ∀ t, u⁻¹ * cocharEval (k := k) σ t * u ∈ leviSubgroup k k σ := fun t => by
    refine F1 _ (mul_mem (mul_mem (inv_mem huZ) (hσZ t)) huZ) ((hPb _).1 ?_)
    have h1 : w * cocharEval (k := k) σ t * w⁻¹ ∈ parSubgroup k k (cocharConj w b₁) := by
      rw [hPb', hv1, inv_one, one_mul, mul_one, ← hPa]
      refine mul_mem (mul_mem hwP ?_) (inv_mem hwP)
      rw [hPa]; exact hLn (mem_leviSubgroup_cocharEval σ t)
    rw [mem_par_conj] at h1
    rwa [show w⁻¹ * (w * cocharEval (k := k) σ t * w⁻¹) * w = cocharEval (k := k) σ t by group] at h1
  refine hLU ((mem_leviSubgroup_iff_commute σ u).2 fun t => ?_) hu
  have hσL := mem_leviSubgroup_cocharEval σ t
  have h2 : u⁻¹ * cocharEval (k := k) σ t * u * (cocharEval (k := k) σ t)⁻¹ = 1 := by
    refine hLU (c := σ) (mul_mem (hσu t) (inv_mem hσL)) ?_
    rw [show u⁻¹ * cocharEval (k := k) σ t * u * (cocharEval (k := k) σ t)⁻¹ = u⁻¹ * (cocharEval (k := k) σ t * u * (cocharEval (k := k) σ t)⁻¹) by group]
    exact mul_mem (inv_mem hu) (conj_mem_uniSubgroup_of_mem_parSubgroup _ (leviSubgroup_le_parSubgroup σ k hσL) hu)
  have h3 := mul_inv_eq_one.1 h2
  rwa [mul_assoc, inv_mul_eq_iff_eq_mul] at h3

/-- **The normaliser of a `G`-completely reducible subgroup is `G`-completely reducible** (compare Bate–Martin–Röhrle, Invent. Math. 161 (2005),
Section 3), for `G` reductive, possibly disconnected and any subgroup `X ≤ G(k)`. -/
theorem isGCompletelyReducible_normalizer_disc (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {X : Subgroup (WithConv (A →ₐ[k] k))}
    (hX : IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A
      ((Subgroup.normalizer (X : Set (WithConv (A →ₐ[k] k)))).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_forall_conj_le_leviSubgroup fun c hc => ?_
  obtain ⟨r, hr, hXr⟩ := exists_le_leviSubgroup_cocharConj_disc hred hX (Subgroup.le_normalizer.trans hc)
  set σ := cocharConj r c
  have hPσ : parSubgroup k k σ = parSubgroup k k c := parSubgroup_cocharConj_of_mem (mem_parSubgroup_of_mem_uniSubgroup hr)
  have hZ : Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k))) ≤ parSubgroup k k σ := by
    rw [hPσ]; exact (Subgroup.centralizer_le_normalizer _).trans hc
  refine ⟨r⁻¹, inv_mem hr, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  have hnP : n ∈ parSubgroup k k σ := by rw [hPσ]; exact hc hn
  obtain ⟨l, u, hl, hu, rfl⟩ := exists_levi_mul_unipotent σ ((killsIdeal_parabolic_iff k n).2 hnP)
  rw [killsIdeal_levi_iff] at hl
  rw [killsIdeal_unipotent_iff] at hu
  have huZ : u ∈ Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k))) := by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    have h1 := hXr ((Subgroup.mem_normalizer_iff.1 hn x).1 hx)
    have h2 : u * x * u⁻¹ ∈ leviSubgroup k k σ := by
      have := mul_mem (mul_mem (inv_mem hl) h1) hl
      rwa [show l⁻¹ * (l * u * x * (l * u)⁻¹) * l = u * x * u⁻¹ by group] at this
    have h3 : u * x * u⁻¹ * x⁻¹ = 1 := by
      refine eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup σ (mul_mem h2 (inv_mem (hXr hx))) ?_
      rw [show u * x * u⁻¹ * x⁻¹ = u * (x * u⁻¹ * x⁻¹) by group]
      exact mul_mem hu (conj_mem_uniSubgroup_of_mem_parSubgroup _ (leviSubgroup_le_parSubgroup σ k (hXr hx)) (inv_mem hu))
    have h4 := mul_inv_eq_one.1 h3
    exact (mul_inv_eq_iff_eq_mul.1 h4).symm
  rw [eq_one_of_mem_uniSubgroup_of_centralizer_le_disc hred hX hXr hZ hu huZ, mul_one]
  have := (mem_leviSubgroup_cocharConj_iff' r l c).1 hl
  simpa [MulAut.conj_apply] using this

/-- **The centraliser of a `G`-completely reducible subgroup is `G`-completely reducible** (Bate–Martin–Röhrle, Invent. Math. 161 (2005),
Corollary 3.17), for `G` reductive, possibly disconnected and any subgroup `X ≤ G(k)`. -/
theorem isGCompletelyReducible_centralizer_disc (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {X : Subgroup (WithConv (A →ₐ[k] k))}
    (hX : IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A
      ((Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k)))).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_normalizes_disc hred (Subgroup.centralizer_le_normalizer _) (fun h hh z hz => ?_) (isGCompletelyReducible_normalizer_disc hred hX)
  rw [Subgroup.mem_centralizer_iff] at hz ⊢
  intro x hx
  have h1 := hz _ ((Subgroup.mem_normalizer_iff''.1 hh x).1 hx)
  have h2 := congrArg (fun y => h * y * h⁻¹) h1
  simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, mul_one] using h2

/-- **The named proposition `CentralizerGCROfGCR k A` holds** for `G = Spec A`, connected or not. -/
theorem centralizerGCROfGCR_disc : CentralizerGCROfGCR k A := fun hred _ _ hK => isGCompletelyReducible_centralizer_disc hred hK

/-- **The connected normaliser of a `G`-completely reducible subgroup is reductive** (Bate–Martin–Röhrle, Invent. Math. 161 (2005), Proposition 3.12). -/
theorem isReductive_normalizerIdentity_disc (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {X : Subgroup (WithConv (A →ₐ[k] k))}
    (hX : IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsReductive k ((Spec ↧(A ⧸ closureIdentityIdeal (Subgroup.normalizer (X : Set (WithConv (A →ₐ[k] k)))))).asOver (Spec ↧k)) :=
  isReductive_closureIdentity_of_isGCompletelyReducible_disc hred (isGCompletelyReducible_normalizer_disc hred hX)

/-- **The connected centraliser `C_G(X)°` of a `G`-completely reducible subgroup is reductive.** -/
theorem isReductive_centralizerIdentity_disc (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {X : Subgroup (WithConv (A →ₐ[k] k))}
    (hX : IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsReductive k ((Spec ↧(A ⧸ centralizerIdentityIdeal k A (X : Set (WithConv (A →ₐ[k] k))))).asOver (Spec ↧k)) :=
  isReductive_centralizerIdentity_of_isGCompletelyReducible centralizerGCROfGCR_disc identityComponentReductiveOfGCR_disc hred X hX

end Main

end GroupScheme
end AlgebraicGeometry
