/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.Isogeny

/-!
# Connected projections `π_C(K)` to the simple factors

Let `H = Spec A` be a connected reductive group over an algebraically closed field `k`, with
simple factors `H_C` (`simpleFactorPoints`, indexed by the components `C` of `Φ(H, T)`), and let
`φ : H~ = Z° × ∏_C H_C → H` be the multiplication isogeny (`centralProductMul`). Following
BMR 2008, Definition 4.1, the
**connected projection** of a subgroup `K ≤ H` to `H_C` is the identity component of the image of
the (reduced) preimage `φ⁻¹(K)` under the projection `p_C : H~ → H_C`:

* `factorPreimage K = φ⁻¹(K)(k)`, `projectionImage C K = p_C(φ⁻¹(K)(k))`,
* `connectedProjection C K = closureIdentityIdeal (projectionImage C K)`, a prime Hopf ideal of `A`
  (a connected closed subgroup of `H`, contained in `H_C`: `simpleFactorIdeal_le_connectedProjection`).

For closed `K` the image is already closed (`isZariskiClosedPoints_projectionImage`, by the closed
image theorem applied to `p_C` on the reduced preimage), so the Zariski closure taken by
`closureIdentityIdeal` changes nothing.

## Main results

* `projectionImage_eq`: `p_C(φ⁻¹(K))(k) = H_C(k) ∩ K(k) M_C(k)`, hence
  `connectedProjection_eq`: `π_C(K) = (H_C ∩ K M_C)°`; `projectionImage_sup`:
  `p_C(φ⁻¹(X ⊔ Y)) = p_C(φ⁻¹X) ⊔ p_C(φ⁻¹Y)` for all subgroups.
* L22 `commute_connectedProjection`: for commuting `X, Y`, the groups `π_C(X)(k)` and `π_C(Y)(k)`
  commute (the commutator of `p_C(φ⁻¹X)` and `p_C(φ⁻¹Y)` lies in the finite group
  `H_C ∩ M_C`, and centralisers of finite-index subgroups have the same identity component).
* L22 `killSubgroup_connectedProjection_sup`: for closed commuting `X, Y`,
  `π_C(X ⊔ Y)(k) = π_C(X)(k) ⊔ π_C(Y)(k)` (i.e. `π_C(XY) = π_C(X) π_C(Y)`).
* `connectedProjectionInFactor`: `π_C(K)` as a subgroup of `H_C(k) = (A ⧸ simpleFactorIdeal C)(k)`,
  with `map_connectedProjectionInFactor`.

Generic tools (any affine algebraic group over `k = k̄`): `closureIdentityIdeal_eq_of_finset_cover`
(a subgroup of finite index has the same `(closure)°`), `relIndex_closureIdentity_ne_zero`,
`commute_of_mem_killSubgroup_closureIdentityIdeal`, `killSubgroup_closureIdentityIdeal_sup`.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### Group lemmas -/

section GroupLemmas

variable {G : Type*} [Group G]

/-- A subgroup of finite relative index is covered by finitely many left cosets, with
representatives in the bigger group. -/
lemma exists_finset_cover_of_relIndex_ne_zero {H K : Subgroup G} (h : H.relIndex K ≠ 0) :
    ∃ S : Finset G, (∀ s ∈ S, s ∈ K) ∧ ∀ g ∈ K, ∃ s ∈ S, s⁻¹ * g ∈ H := by
  classical
  have : (H.subgroupOf K).FiniteIndex := ⟨h⟩
  let _ := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  refine ⟨Finset.univ.image fun q : K ⧸ H.subgroupOf K => ((Quotient.out q : K) : G), ?_,
    fun g hg => ?_⟩
  · intro s hs
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hs
    exact (Quotient.out q).2
  let q : K ⧸ H.subgroupOf K := QuotientGroup.mk ⟨g, hg⟩
  refine ⟨((Quotient.out q : K) : G), Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩
  have h1 : (QuotientGroup.mk (Quotient.out q) : K ⧸ H.subgroupOf K) = QuotientGroup.mk ⟨g, hg⟩ :=
    QuotientGroup.out_eq' q
  have h2 := QuotientGroup.eq.mp h1
  rw [Subgroup.mem_subgroupOf] at h2
  simpa using h2

/-- If `[a, b] = [a, s]` then `s⁻¹ b` commutes with `a`. -/
lemma commute_inv_mul_of_commutator_eq {a b s : G}
    (h : a * b * a⁻¹ * b⁻¹ = a * s * a⁻¹ * s⁻¹) : Commute a (s⁻¹ * b) := by
  have h' : b * a⁻¹ * b⁻¹ = s * a⁻¹ * s⁻¹ := by
    have := congrArg (a⁻¹ * ·) h
    simpa [mul_assoc] using this
  have h'' : s⁻¹ * b * a⁻¹ = a⁻¹ * s⁻¹ * b := by
    calc s⁻¹ * b * a⁻¹ = s⁻¹ * (b * a⁻¹ * b⁻¹) * b := by group
      _ = s⁻¹ * (s * a⁻¹ * s⁻¹) * b := by rw [h']
      _ = a⁻¹ * s⁻¹ * b := by group
  show a * (s⁻¹ * b) = s⁻¹ * b * a
  calc a * (s⁻¹ * b) = a * (s⁻¹ * b * a⁻¹) * a := by group
    _ = a * (a⁻¹ * s⁻¹ * b) * a := by rw [h'']
    _ = s⁻¹ * b * a := by group

end GroupLemmas

/-! ### Identity components of Zariski closures -/

section ClosureIdentity

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
lemma killsIdeal_vanishingIdeal_of_mem {Γ : Subgroup (WithConv (A →ₐ[k] k))}
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ Γ) : KillsIdeal k A (vanishingIdeal k A Γ) g :=
  fun _ ha => (mem_vanishingIdeal_iff k A Γ _).mp ha g hg

lemma killsIdeal_vanishingIdeal_of_mem_killSubgroup {Γ : Subgroup (WithConv (A →ₐ[k] k))}
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ killSubgroup (k := k) (closureIdentityIdeal Γ)) :
    KillsIdeal k A (vanishingIdeal k A Γ) g :=
  fun a ha => (mem_killSubgroup_iff _ g).mp hg a (vanishingIdeal_le_closureIdentityIdeal Γ ha)

/-- The points of `(closure Γ)°` lie in `Γ` when `Γ` is Zariski closed. -/
lemma mem_of_mem_killSubgroup_closureIdentityIdeal {Γ : Subgroup (WithConv (A →ₐ[k] k))}
    (hΓ : IsZariskiClosedPoints Γ) {g : WithConv (A →ₐ[k] k)}
    (hg : g ∈ killSubgroup (k := k) (closureIdentityIdeal Γ)) : g ∈ Γ :=
  hΓ g (killsIdeal_vanishingIdeal_of_mem_killSubgroup hg)

/-- `Γ ↦ (closure Γ)°` is antitone on ideals (monotone on subgroups). -/
lemma closureIdentityIdeal_anti {Γ Δ : Subgroup (WithConv (A →ₐ[k] k))} (h : Δ ≤ Γ) :
    closureIdentityIdeal Γ ≤ closureIdentityIdeal Δ :=
  closureIdentityIdeal_le Γ _
    (le_trans (show vanishingIdeal k A Γ ≤ vanishingIdeal k A Δ from
      fun a ha => (mem_vanishingIdeal_iff k A Δ a).mpr fun g hg =>
        (mem_vanishingIdeal_iff k A Γ a).mp ha g (h hg))
      (vanishingIdeal_le_closureIdentityIdeal Δ)) (killsIdeal_one _)

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- Centralisers are closed: a point in the closure of `Γ ≤ C(S)` lies in `C(S)`. -/
lemma mem_centraliser_of_killsIdeal_vanishingIdeal {Γ : Subgroup (WithConv (A →ₐ[k] k))}
    {S : Set (WithConv (A →ₐ[k] k))} (hΓ : Γ ≤ Subgroup.centralizer S)
    {g : WithConv (A →ₐ[k] k)} (hg : KillsIdeal k A (vanishingIdeal k A Γ) g) :
    g ∈ Subgroup.centralizer S := by
  refine (killsIdeal_centraliserSetIdeal_kPoints_iff k A S g).mp fun a ha => hg a ?_
  exact (mem_vanishingIdeal_iff k A Γ a).mpr fun d hd =>
    (killsIdeal_centraliserSetIdeal_kPoints_iff k A S d).mpr (hΓ hd) a ha

/-- **A subgroup of finite index has the same `(closure)°`.** If `Δ ≤ Γ` and finitely many left
cosets `sΔ` cover `Γ`, then `closureIdentityIdeal Γ = closureIdentityIdeal Δ`. The prime
`(closure Γ)°` contains the finite intersection of the ideals of the closed sets `sΔ`, hence one of
them; since it vanishes at `1`, that `s` lies in `closure Δ`, so `sΔ` and `Δ` have the same closure. -/
theorem closureIdentityIdeal_eq_of_finset_cover {Γ Δ : Subgroup (WithConv (A →ₐ[k] k))}
    (hle : Δ ≤ Γ) (S : Finset (WithConv (A →ₐ[k] k))) (hS : ∀ g ∈ Γ, ∃ s ∈ S, s⁻¹ * g ∈ Δ) :
    closureIdentityIdeal Γ = closureIdentityIdeal Δ := by
  refine le_antisymm (closureIdentityIdeal_anti hle) ?_
  refine closureIdentityIdeal_le Δ _ ?_ (killsIdeal_one _)
  let J : WithConv (A →ₐ[k] k) → Ideal A := fun s =>
    ⨅ d : Δ, RingHom.ker (s * (d : WithConv (A →ₐ[k] k))).ofConv.toRingHom
  have hJ : ∀ s a, a ∈ J s ↔ ∀ d ∈ Δ, (s * d).ofConv a = 0 := by
    intro s a
    simp only [J, Ideal.mem_iInf, RingHom.mem_ker]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d d.2⟩
  have hinf : S.inf J ≤ closureIdentityIdeal Γ := by
    refine le_trans ?_ (vanishingIdeal_le_closureIdentityIdeal Γ)
    intro a ha
    rw [mem_vanishingIdeal_iff]
    intro g hg
    obtain ⟨s, hs, hd⟩ := hS g hg
    have h1 := (hJ s a).mp ((Finset.inf_le hs : S.inf J ≤ J s) ha) _ hd
    rwa [mul_inv_cancel_left] at h1
  obtain ⟨s, -, hJs⟩ := ((inferInstance : (closureIdentityIdeal Γ).IsPrime).inf_le').mp hinf
  -- `s⁻¹`, hence `s`, lies in the closure of `Δ`
  have hsinv : s⁻¹ ∈ killSubgroup (k := k) (vanishingIdeal k A Δ) := by
    rw [mem_killSubgroup_iff]
    intro v hv
    have hb : leftTransAlgHom s⁻¹ v ∈ J s := by
      rw [hJ]
      intro d hd
      rw [← AlgHom.comp_apply, comp_leftTransAlgHom, inv_mul_cancel_left]
      exact (mem_vanishingIdeal_iff k A Δ v).mp hv d hd
    have h1 := killsIdeal_one (k := k) (closureIdentityIdeal Γ) _ (hJs hb)
    rwa [← AlgHom.comp_apply, comp_leftTransAlgHom, mul_one] at h1
  have hs : s ∈ killSubgroup (k := k) (vanishingIdeal k A Δ) := by
    simpa using inv_mem hsinv
  intro v hv
  refine hJs ((hJ s v).mpr fun d hd => ?_)
  have hsd : s * d ∈ killSubgroup (k := k) (vanishingIdeal k A Δ) :=
    mul_mem hs ((mem_killSubgroup_iff _ _).mpr (killsIdeal_vanishingIdeal_of_mem hd))
  exact (mem_killSubgroup_iff _ _).mp hsd v hv

/-- `(closure Γ)°(k)` has finite index in `(closure Γ)(k)`. -/
theorem relIndex_closureIdentity_ne_zero (Γ : Subgroup (WithConv (A →ₐ[k] k))) :
    (killSubgroup (k := k) (closureIdentityIdeal Γ)).relIndex
      (killSubgroup (k := k) (vanishingIdeal k A Γ)) ≠ 0 := by
  set I := vanishingIdeal k A Γ
  set B := A ⧸ I
  set pull := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
  have hinj : Function.Injective pull := kPointsPullHom_mk_injective I
  have hC : killSubgroup (k := k) I = (⊤ : Subgroup (WithConv (B →ₐ[k] k))).map pull := by
    ext g
    rw [mem_killSubgroup_iff]
    constructor
    · intro hg
      obtain ⟨x, hx⟩ := exists_kPointsPullHom_mk_eq I hg
      exact ⟨x, trivial, hx⟩
    · rintro ⟨x, -, rfl⟩
      exact killsIdeal_kPointsPullHom_mk I x
  have hC0 : killSubgroup (k := k) (closureIdentityIdeal Γ) =
      (killSubgroup (k := k) (identityComponentIdeal k B)).map pull := by
    ext g
    rw [mem_killSubgroup_iff]
    constructor
    · intro hg
      obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq I
        (fun a ha => hg a (vanishingIdeal_le_closureIdentityIdeal Γ ha))
      refine ⟨x, (mem_killSubgroup_iff _ _).mpr fun b hb => ?_, rfl⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact hg a hb
    · rintro ⟨x, hx, rfl⟩ a ha
      exact (mem_killSubgroup_iff _ _).mp hx _ ha
  rw [hC, hC0, Subgroup.relIndex_map_map_of_injective _ _ hinj, Subgroup.relIndex_top_right]
  have hfin := finite_quotient_identityComponent k B
  have he : killSubgroup (k := k) (identityComponentIdeal k B) =
      ((identityComponent k B).pointsSubgroup (baseSpec k)).comap
        (affinePointsEquiv (R := k) (A := B) (T := k)).toMonoidHom := rfl
  rw [he, Subgroup.index_comap_of_surjective _
    (affinePointsEquiv (R := k) (A := B) (T := k)).surjective]
  exact Subgroup.index_ne_zero_of_finite

/-- **Commutators in a finite set.** If `[a, b] ∈ F` (finite) for all `a ∈ Γ`, `b ∈ Δ`, then `Γ`
centralises `(closure Δ)°(k)`: for fixed `a`, `b ↦ [a, b]` has finite image, so `Δ ∩ C(a)` has
finite index in `Δ` and `(closure Δ)° = (closure (Δ ∩ C(a)))° ≤ C(a)`. -/
theorem commute_of_mem_killSubgroup_closureIdentityIdeal {Γ Δ : Subgroup (WithConv (A →ₐ[k] k))}
    {F : Set (WithConv (A →ₐ[k] k))} (hF : F.Finite)
    (h : ∀ a ∈ Γ, ∀ b ∈ Δ, a * b * a⁻¹ * b⁻¹ ∈ F) {a b : WithConv (A →ₐ[k] k)} (ha : a ∈ Γ)
    (hb : b ∈ killSubgroup (k := k) (closureIdentityIdeal Δ)) : Commute a b := by
  classical
  have hr : ∀ f ∈ F, ∃ s, (∃ b ∈ Δ, a * b * a⁻¹ * b⁻¹ = f) → s ∈ Δ ∧ a * s * a⁻¹ * s⁻¹ = f := by
    intro f _
    by_cases hf : ∃ b ∈ Δ, a * b * a⁻¹ * b⁻¹ = f
    · obtain ⟨b, hb, e⟩ := hf
      exact ⟨b, fun _ => ⟨hb, e⟩⟩
    · exact ⟨1, fun h => absurd h hf⟩
  choose! r hr using hr
  have hcover : ∀ g ∈ Δ, ∃ s ∈ hF.toFinset.image r, s⁻¹ * g ∈ Δ ⊓ Subgroup.centralizer {a} := by
    intro g hg
    have hfF := h a ha g hg
    obtain ⟨hsΔ, hs⟩ := hr _ hfF ⟨g, hg, rfl⟩
    refine ⟨r _, Finset.mem_image_of_mem _ (hF.mem_toFinset.mpr hfF),
      Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem hsΔ) hg, ?_⟩⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ rfl
    exact (commute_inv_mul_of_commutator_eq hs.symm).eq
  rw [mem_killSubgroup_iff,
    closureIdentityIdeal_eq_of_finset_cover inf_le_left _ hcover] at hb
  have hbc := mem_centraliser_of_killsIdeal_vanishingIdeal (inf_le_right :
      Δ ⊓ Subgroup.centralizer {a} ≤ _)
    (killsIdeal_vanishingIdeal_of_mem_killSubgroup ((mem_killSubgroup_iff _ _).mpr hb))
  exact Subgroup.mem_centralizer_iff.mp hbc a rfl

/-- Under the hypothesis of `commute_of_mem_killSubgroup_closureIdentityIdeal`,
`(closure Γ)°(k)` and `(closure Δ)°(k)` commute. -/
theorem commute_of_mem_killSubgroup_closureIdentityIdeal₂
    {Γ Δ : Subgroup (WithConv (A →ₐ[k] k))}
    {F : Set (WithConv (A →ₐ[k] k))} (hF : F.Finite)
    (h : ∀ a ∈ Γ, ∀ b ∈ Δ, a * b * a⁻¹ * b⁻¹ ∈ F) {a b : WithConv (A →ₐ[k] k)}
    (ha : a ∈ killSubgroup (k := k) (closureIdentityIdeal Γ))
    (hb : b ∈ killSubgroup (k := k) (closureIdentityIdeal Δ)) : Commute a b := by
  have hΓ : Γ ≤ Subgroup.centralizer {b} := fun a' ha' => by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ rfl
    exact (commute_of_mem_killSubgroup_closureIdentityIdeal hF h ha' hb).eq.symm
  have := mem_centraliser_of_killsIdeal_vanishingIdeal hΓ
    (killsIdeal_vanishingIdeal_of_mem_killSubgroup ha)
  exact (Subgroup.mem_centralizer_iff.mp this b rfl).symm

/-- **Identity component of a product.** Let `Γ_X, Γ_Y` be closed subgroups with `Γ_X`
normalising `Γ_Y` and `Γ_Y` centralising `Γ_X°`. Then `(Γ_X ⊔ Γ_Y)° = Γ_X° Γ_Y°` on `k`-points
(identity components of the Zariski closures). -/
theorem killSubgroup_closureIdentityIdeal_sup [IsDomain A]
    {ΓX ΓY : Subgroup (WithConv (A →ₐ[k] k))}
    (hX : IsZariskiClosedPoints ΓX) (hY : IsZariskiClosedPoints ΓY)
    (hnorm : ΓX ≤ Subgroup.normalizer (ΓY : Set (WithConv (A →ₐ[k] k))))
    (hcY : ∀ b ∈ ΓY, ∀ a ∈ killSubgroup (k := k) (closureIdentityIdeal ΓX), Commute a b) :
    killSubgroup (k := k) (closureIdentityIdeal (ΓX ⊔ ΓY)) =
      killSubgroup (k := k) (closureIdentityIdeal ΓX) ⊔
        killSubgroup (k := k) (closureIdentityIdeal ΓY) := by
  classical
  set kX := killSubgroup (k := k) (closureIdentityIdeal ΓX)
  set kY := killSubgroup (k := k) (closureIdentityIdeal ΓY)
  have hmono : ∀ {Δ : Subgroup (WithConv (A →ₐ[k] k))}, Δ ≤ ΓX ⊔ ΓY →
      killSubgroup (k := k) (closureIdentityIdeal Δ) ≤
        killSubgroup (k := k) (closureIdentityIdeal (ΓX ⊔ ΓY)) := fun hΔ g hg => by
    rw [mem_killSubgroup_iff] at hg ⊢
    exact fun a ha => hg a (closureIdentityIdeal_anti hΔ ha)
  refine le_antisymm ?_ (sup_le (hmono le_sup_left) (hmono le_sup_right))
  have hEX : kX ≤ ΓX := fun g hg => mem_of_mem_killSubgroup_closureIdentityIdeal hX hg
  have hEY : kY ≤ ΓY := fun g hg => mem_of_mem_killSubgroup_closureIdentityIdeal hY hg
  -- `Γ_X° Γ_Y°` is closed
  have hEcl : IsZariskiClosedPoints (kX ⊔ kY) := by
    let J : Bool → Ideal A := fun i => cond i (closureIdentityIdeal ΓX) (closureIdentityIdeal ΓY)
    have hJH : ∀ i, (J i).IsHopfIdeal k := fun i => by
      cases i <;> dsimp only [J, cond] <;> infer_instance
    have hJD : ∀ i, IsDomain (A ⧸ J i) := fun i => by
      cases i <;> dsimp only [J, cond] <;> infer_instance
    obtain ⟨-, hcl⟩ := isDomain_and_isZariskiClosedPoints_closure J
      ((kX : Set (WithConv (A →ₐ[k] k))) ∪ kY) fun g => by
        simp only [Set.mem_union, SetLike.mem_coe, kX, kY, mem_killSubgroup_iff, Bool.exists_bool,
          J, Bool.cond_false, Bool.cond_true]
        exact or_comm
    rwa [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq] at hcl
  -- finitely many cosets of `Γ_X° Γ_Y°` cover `Γ_X ⊔ Γ_Y`
  obtain ⟨SX, -, hSX⟩ := exists_finset_cover_of_relIndex_ne_zero (relIndex_closureIdentity_ne_zero ΓX)
  obtain ⟨SY, hSYmem, hSY⟩ :=
    exists_finset_cover_of_relIndex_ne_zero (relIndex_closureIdentity_ne_zero ΓY)
  have hcov : ∀ g ∈ ΓX ⊔ ΓY, ∃ s ∈ (SX ×ˢ SY).image (fun p => p.1 * p.2), s⁻¹ * g ∈ kX ⊔ kY := by
    intro g hg
    have hg' : g ∈ ((ΓX ⊔ ΓY : Subgroup _) : Set (WithConv (A →ₐ[k] k))) := hg
    rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hnorm] at hg'
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg'
    obtain ⟨s, hs, ha0⟩ :=
      hSX a ((mem_killSubgroup_iff _ _).mpr (killsIdeal_vanishingIdeal_of_mem ha))
    obtain ⟨t, ht, hb0⟩ :=
      hSY b ((mem_killSubgroup_iff _ _).mpr (killsIdeal_vanishingIdeal_of_mem hb))
    have htY : t ∈ ΓY := hY t ((mem_killSubgroup_iff _ _).mp (hSYmem t ht))
    refine ⟨s * t, Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr ⟨hs, ht⟩, rfl⟩, ?_⟩
    have hc : Commute (s⁻¹ * a) t := hcY t htY _ ha0
    have e : (s * t)⁻¹ * (a * b) = (s⁻¹ * a) * (t⁻¹ * b) := by
      calc (s * t)⁻¹ * (a * b) = t⁻¹ * ((s⁻¹ * a) * t) * (t⁻¹ * b) := by group
        _ = t⁻¹ * (t * (s⁻¹ * a)) * (t⁻¹ * b) := by rw [hc.eq]
        _ = (s⁻¹ * a) * (t⁻¹ * b) := by group
    rw [e]
    exact mul_mem (Subgroup.mem_sup_left ha0) (Subgroup.mem_sup_right hb0)
  have heq := closureIdentityIdeal_eq_of_finset_cover (sup_le_sup hEX hEY) _ hcov
  intro g hg
  refine mem_of_mem_killSubgroup_closureIdentityIdeal hEcl ((mem_killSubgroup_iff _ _).mpr ?_)
  rw [← heq]
  exact (mem_killSubgroup_iff _ _).mp hg

end ClosureIdentity

/-! ### The connected projections `π_C(K)` -/

section Projection

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- The `k`-points of the reduced preimage `φ⁻¹(K)` under the multiplication isogeny
`φ : H~ = Z° × ∏_C H_C → H`. -/
noncomputable def factorPreimage (K : Subgroup (WithConv (A →ₐ[k] k))) :
    Subgroup (WithConv (CentralProductRing I hred hT →ₐ[k] k)) :=
  K.comap (kPointsPullHom (centralProductMul I hred hT))

/-- The image `p_C(φ⁻¹(K))(k) ≤ H_C(k)` of `φ⁻¹(K)` under the projection `p_C : H~ → H_C`. -/
noncomputable def projectionImage (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) : Subgroup (WithConv (A →ₐ[k] k)) :=
  (factorPreimage I hred hT K).map (kPointsPullHom (centralProductProjFactor I hred hT C))

/-- **The connected projection** `π_C(K)` of `K` to the simple factor `H_C` (BMR
2008, Def. 4.1): the identity component of the image of `φ⁻¹(K)` in `H_C`, as a prime Hopf ideal
of `A`. (The image is closed for closed `K`, `isZariskiClosedPoints_projectionImage`, so taking the
Zariski closure first changes nothing.) -/
noncomputable def connectedProjection (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) : Ideal A :=
  closureIdentityIdeal (projectionImage I hred hT C K)

instance instIsHopfIdealConnectedProjection (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) : (connectedProjection I hred hT C K).IsHopfIdeal k :=
  isHopfIdeal_closureIdentityIdeal _

instance instIsPrimeConnectedProjection (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) : (connectedProjection I hred hT C K).IsPrime :=
  isPrime_closureIdentityIdeal _

/-- `π_C(K)` is connected. -/
instance instIsDomainConnectedProjection (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) : IsDomain (A ⧸ connectedProjection I hred hT C K) :=
  isDomain_closureIdentityIdeal _

/-! #### Points of `H~` with one coordinate -/

/-- A point of `H~` with a single nontrivial coordinate `g ∈ Γ_j`. -/
lemma exists_productPointsHom_eq_mulSingle (j : Fin (factorCount I hred hT))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ centralProductFamily I hred hT j) :
    ∃ x : WithConv (CentralProductRing I hred hT →ₐ[k] k),
      productPointsHom (centralProductFamily I hred hT) x = Pi.mulSingle j g ∧
        kPointsPullHom (centralProductMul I hred hT) x = g := by
  classical
  obtain ⟨x, hx⟩ := exists_productPointsHom_eq (centralProductFamily I hred hT)
    (f := Pi.mulSingle j g) fun i => by
      by_cases hij : i = j
      · subst hij; simpa using hg
      · rw [Pi.mulSingle_eq_of_ne hij]; exact one_mem _
  refine ⟨x, hx, ?_⟩
  rw [kPointsPullHom_centralProductMul, hx, tupleProd_mulSingle]

lemma kPointsPullHom_centralProductProjFactor_eq (C : GroupRootComponent I hred hT)
    (x : WithConv (CentralProductRing I hred hT →ₐ[k] k)) :
    kPointsPullHom (centralProductProjFactor I hred hT C) x =
      productPointsHom (centralProductFamily I hred hT) x (factorEquiv I hred hT (some C)) := rfl

/-- If the `C`-coordinate of `x ∈ H~(k)` is trivial then `φ(x) ∈ M_C(k)`. -/
lemma mem_complementPoints_of_projFactor_eq_one (C : GroupRootComponent I hred hT)
    {x : WithConv (CentralProductRing I hred hT →ₐ[k] k)}
    (hx : kPointsPullHom (centralProductProjFactor I hred hT C) x = 1) :
    kPointsPullHom (centralProductMul I hred hT) x ∈ complementPoints I hred hT C := by
  rw [kPointsPullHom_centralProductMul]
  refine list_prod_mem fun y hy => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
  by_cases hi : i = factorEquiv I hred hT (some C)
  · subst hi
    rw [← kPointsPullHom_centralProductProjFactor_eq, hx]
    exact one_mem _
  have hfi := productPointsHom_mem _ (centralProductFamily_closed I hred hT) x i
  unfold centralProductFamily at hfi
  have hne' : (factorEquiv I hred hT).symm i ≠ some C := fun h =>
    hi (by rw [← h, Equiv.apply_symm_apply])
  generalize (factorEquiv I hred hT).symm i = o at hfi hne'
  cases o with
  | none => exact radicalPoints_le_complementPoints I hred hT C hfi
  | some D =>
    exact simpleFactorPoints_le_complementPoints I hred hT (fun h => hne' (congrArg some h)) hfi

/-- Every `m ∈ M_C(k)` is `φ(x)` for some `x ∈ H~(k)` with trivial `C`-coordinate. -/
lemma exists_projFactor_eq_one_of_mem_complementPoints (C : GroupRootComponent I hred hT)
    {m : WithConv (A →ₐ[k] k)} (hm : m ∈ complementPoints I hred hT C) :
    ∃ x : WithConv (CentralProductRing I hred hT →ₐ[k] k),
      kPointsPullHom (centralProductProjFactor I hred hT C) x = 1 ∧
        kPointsPullHom (centralProductMul I hred hT) x = m := by
  classical
  let S : Subgroup (WithConv (A →ₐ[k] k)) :=
    (kPointsPullHom (centralProductProjFactor I hred hT C)).ker.map
      (kPointsPullHom (centralProductMul I hred hT))
  -- a factor `Γ_j` with `j ≠ C` lies in `S`
  have hS : ∀ j, j ≠ factorEquiv I hred hT (some C) → ∀ g ∈ centralProductFamily I hred hT j,
      g ∈ S := by
    intro j hj g hg
    obtain ⟨x, hx, hφ⟩ := exists_productPointsHom_eq_mulSingle I hred hT j hg
    refine ⟨x, ?_, hφ⟩
    show kPointsPullHom (centralProductProjFactor I hred hT C) x = 1
    rw [kPointsPullHom_centralProductProjFactor_eq, hx,
      Pi.mulSingle_eq_of_ne (Ne.symm hj)]
  have hle : complementPoints I hred hT C ≤ S := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro g (hg | ⟨β, hβ, b, hβC, rfl⟩)
    · refine hS (factorEquiv I hred hT none) (fun h => ?_) g ?_
      · exact Option.some_ne_none C ((factorEquiv I hred hT).injective h).symm
      · rw [centralProductFamily_none]; exact hg
    · refine hS (factorEquiv I hred hT (some (rootCompOf I hred hT hβ))) (fun h => ?_) _ ?_
      · exact hβC (Option.some_injective _ ((factorEquiv I hred hT).injective h))
      · rw [centralProductFamily_some]; exact rootPt_mem_simpleFactorPoints I hred hT hβ b
  obtain ⟨x, hx, hφ⟩ := hle hm
  exact ⟨x, hx, hφ⟩

/-! #### The bridge `p_C(φ⁻¹(K)) = H_C ∩ K M_C` -/

/-- **The bridge.** `p_C(φ⁻¹(K))(k) = H_C(k) ∩ K(k) M_C(k)`. -/
theorem projectionImage_eq (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    projectionImage I hred hT C K =
      simpleFactorPoints I hred hT C ⊓ (K ⊔ complementPoints I hred hT C) := by
  have hM := complementPoints_normal I hred hT C
  set jC := factorEquiv I hred hT (some C)
  have hjC : centralProductFamily I hred hT jC = simpleFactorPoints I hred hT C :=
    centralProductFamily_some I hred hT C
  ext h
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨kPointsPullHom_centralProductProjFactor_mem I hred hT C x, ?_⟩
    set h := kPointsPullHom (centralProductProjFactor I hred hT C) x
    obtain ⟨y, hy, hφy⟩ := exists_productPointsHom_eq_mulSingle I hred hT jC
      (g := h) (by rw [hjC]; exact kPointsPullHom_centralProductProjFactor_mem I hred hT C x)
    have hpy : kPointsPullHom (centralProductProjFactor I hred hT C) y = h := by
      rw [kPointsPullHom_centralProductProjFactor_eq, hy, Pi.mulSingle_eq_same]
    have h1 : kPointsPullHom (centralProductProjFactor I hred hT C) (y⁻¹ * x) = 1 := by
      rw [map_mul, map_inv, hpy, inv_mul_cancel]
    have hm := mem_complementPoints_of_projFactor_eq_one I hred hT C h1
    rw [map_mul, map_inv, hφy] at hm
    have e : h = kPointsPullHom (centralProductMul I hred hT) x *
        (h⁻¹ * kPointsPullHom (centralProductMul I hred hT) x)⁻¹ := by group
    rw [e]
    exact mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right (inv_mem hm))
  · rintro ⟨hH, hKM⟩
    have hKM' : h ∈ ((K ⊔ complementPoints I hred hT C : Subgroup _) :
        Set (WithConv (A →ₐ[k] k))) := hKM
    rw [Subgroup.mul_normal] at hKM'
    obtain ⟨κ, hκ, m, hm, rfl⟩ := Set.mem_mul.mp hKM'
    obtain ⟨x1, hx1, hφx1⟩ :=
      exists_projFactor_eq_one_of_mem_complementPoints I hred hT C (inv_mem hm)
    obtain ⟨y, hy, hφy⟩ := exists_productPointsHom_eq_mulSingle I hred hT jC
      (g := κ * m) (by rw [hjC]; exact hH)
    refine ⟨y * x1, ?_, ?_⟩
    · change kPointsPullHom (centralProductMul I hred hT) (y * x1) ∈ K
      rw [map_mul, hφy, hφx1, mul_inv_cancel_right]
      exact hκ
    · rw [map_mul, hx1, mul_one, kPointsPullHom_centralProductProjFactor_eq, hy,
        Pi.mulSingle_eq_same]

/-- **The bridge.** `π_C(K) = (H_C ∩ K M_C)°`. -/
theorem connectedProjection_eq (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    connectedProjection I hred hT C K =
      closureIdentityIdeal (simpleFactorPoints I hred hT C ⊓ (K ⊔ complementPoints I hred hT C)) := by
  rw [connectedProjection, projectionImage_eq]

lemma projectionImage_le_simpleFactorPoints (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    projectionImage I hred hT C K ≤ simpleFactorPoints I hred hT C := by
  rw [projectionImage_eq]; exact inf_le_left

/-- `H_C ∩ M_C` lies in every `p_C(φ⁻¹(K))`. -/
lemma inf_complementPoints_le_projectionImage (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    simpleFactorPoints I hred hT C ⊓ complementPoints I hred hT C ≤
      projectionImage I hred hT C K := by
  rw [projectionImage_eq]
  exact inf_le_inf_left _ le_sup_right

/-- `π_C(K) ≤ H_C`. -/
theorem simpleFactorIdeal_le_connectedProjection (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    simpleFactorIdeal I hred hT C ≤ connectedProjection I hred hT C K := by
  refine le_trans ?_ (vanishingIdeal_le_closureIdentityIdeal _)
  intro a ha
  exact (mem_vanishingIdeal_iff k A _ a).mpr fun g hg =>
    (mem_vanishingIdeal_iff k A _ a).mp ha g (projectionImage_le_simpleFactorPoints I hred hT C K hg)

/-- `π_C(K)(k) ≤ H_C(k)`. -/
theorem killSubgroup_connectedProjection_le (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    killSubgroup (k := k) (connectedProjection I hred hT C K) ≤ simpleFactorPoints I hred hT C :=
  fun g hg => (killsIdeal_simpleFactorIdeal_iff I hred hT C g).mp fun a ha =>
    (mem_killSubgroup_iff _ g).mp hg a (simpleFactorIdeal_le_connectedProjection I hred hT C K ha)

/-- **Closed image.** for closed `K`, the image `p_C(φ⁻¹(K))` is closed (closed image
theorem for `p_C` on the reduced preimage `φ⁻¹(K)`), so `π_C(K)` is the identity component of the
image itself. -/
theorem isZariskiClosedPoints_projectionImage (C : GroupRootComponent I hred hT)
    {K : Subgroup (WithConv (A →ₐ[k] k))} (hK : IsZariskiClosedPoints K) :
    IsZariskiClosedPoints (projectionImage I hred hT C K) := by
  set R := CentralProductRing I hred hT
  set P := factorPreimage I hred hT K
  set V := vanishingIdeal k R P
  set φ := centralProductMul I hred hT
  set p := centralProductProjFactor I hred hT C
  let ψ : A →ₐc[k] R ⧸ V := (Bialgebra.Quotient.mkBialgHom (R := k) V).comp p
  intro g hg
  have hker : KillsIdeal k A (RingHom.ker ψ.toAlgHom.toRingHom) g := by
    intro a ha
    refine hg a ((mem_vanishingIdeal_iff k A _ a).mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    have ha' : p a ∈ V := Ideal.Quotient.eq_zero_iff_mem.mp ha
    exact (mem_vanishingIdeal_iff k R P _).mp ha' x hx
  obtain ⟨y, hy⟩ := exists_kPointsPullHom_eq_of_killsIdeal_ker ψ hker
  set x := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) V) y
  -- `φ⁻¹(K)(k)` is closed
  have hxP : x ∈ P := by
    refine hK _ fun a ha => ?_
    change x.ofConv (φ a) = 0
    refine killsIdeal_kPointsPullHom_mk V y _ ((mem_vanishingIdeal_iff k R P _).mpr fun z hz => ?_)
    exact (mem_vanishingIdeal_iff k A K a).mp ha _ hz
  refine ⟨x, hxP, ?_⟩
  rw [← hy]
  rfl

/-- for closed `K`, `π_C(K)(k) ≤ p_C(φ⁻¹(K))(k) = H_C(k) ∩ K(k) M_C(k)`. -/
theorem killSubgroup_connectedProjection_le_projectionImage (C : GroupRootComponent I hred hT)
    {K : Subgroup (WithConv (A →ₐ[k] k))} (hK : IsZariskiClosedPoints K) :
    killSubgroup (k := k) (connectedProjection I hred hT C K) ≤ projectionImage I hred hT C K :=
  fun _ hg => mem_of_mem_killSubgroup_closureIdentityIdeal
    (isZariskiClosedPoints_projectionImage I hred hT C hK) hg

/-! #### L22: commuting subgroups -/

/-- `p_C(φ⁻¹(X ⊔ Y)) = p_C(φ⁻¹X) ⊔ p_C(φ⁻¹Y)` (any subgroups `X, Y`): `p_C(φ⁻¹K)` is the preimage
in `H_C` of the image of `K` in `H/M_C`, and `H_C → H/M_C` is surjective. -/
theorem projectionImage_sup (C : GroupRootComponent I hred hT)
    (X Y : Subgroup (WithConv (A →ₐ[k] k))) :
    projectionImage I hred hT C (X ⊔ Y) =
      projectionImage I hred hT C X ⊔ projectionImage I hred hT C Y := by
  have hM := complementPoints_normal I hred hT C
  set M := complementPoints I hred hT C
  set H := simpleFactorPoints I hred hT C
  let ψ := QuotientGroup.mk' M
  let f : H →* _ := ψ.comp H.subtype
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M q
    obtain ⟨h, hh, m, hm, rfl⟩ := exists_simpleFactor_mul_complement I hred hT C g
    refine ⟨⟨h, hh⟩, ?_⟩
    change (QuotientGroup.mk h : _ ⧸ M) = QuotientGroup.mk (h * m)
    rw [QuotientGroup.eq]
    simpa using hm
  have key : ∀ K, projectionImage I hred hT C K = (Subgroup.comap f (K.map ψ)).map H.subtype := by
    intro K
    rw [projectionImage_eq, ← Subgroup.comap_comap, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    change _ = ((K ⊔ M).subgroupOf H).map H.subtype
    rw [Subgroup.subgroupOf_map_subtype, inf_comm]
  rw [key, key, key, Subgroup.map_sup, ← Subgroup.comap_sup_eq f _ _ hf, Subgroup.map_sup]

/-- For commuting `X, Y`, the commutator of `a ∈ p_C(φ⁻¹X)` and `b ∈ p_C(φ⁻¹Y)` lies in the
finite central subgroup `H_C ∩ M_C`. -/
theorem commutator_mem_inf_complementPoints (C : GroupRootComponent I hred hT)
    {X Y : Subgroup (WithConv (A →ₐ[k] k))} (hXY : ∀ x ∈ X, ∀ y ∈ Y, Commute x y)
    {a b : WithConv (A →ₐ[k] k)} (ha : a ∈ projectionImage I hred hT C X)
    (hb : b ∈ projectionImage I hred hT C Y) :
    a * b * a⁻¹ * b⁻¹ ∈ simpleFactorPoints I hred hT C ⊓ complementPoints I hred hT C := by
  rw [projectionImage_eq] at ha hb
  have hM := complementPoints_normal I hred hT C
  set M := complementPoints I hred hT C
  refine Subgroup.mem_inf.mpr
    ⟨mul_mem (mul_mem (mul_mem ha.1 hb.1) (inv_mem ha.1)) (inv_mem hb.1), ?_⟩
  have ha2 : a ∈ ((X ⊔ M : Subgroup _) : Set (WithConv (A →ₐ[k] k))) := ha.2
  have hb2 : b ∈ ((Y ⊔ M : Subgroup _) : Set (WithConv (A →ₐ[k] k))) := hb.2
  rw [Subgroup.mul_normal] at ha2 hb2
  obtain ⟨x, hx, m, hm, rfl⟩ := Set.mem_mul.mp ha2
  obtain ⟨y, hy, m', hm', rfl⟩ := Set.mem_mul.mp hb2
  rw [← QuotientGroup.eq_one_iff (N := M)]
  have e1 : ((m : WithConv (A →ₐ[k] k)) : _ ⧸ M) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
  have e2 : ((m' : WithConv (A →ₐ[k] k)) : _ ⧸ M) = 1 := (QuotientGroup.eq_one_iff _).mpr hm'
  have e3 : ((x : WithConv (A →ₐ[k] k)) : _ ⧸ M) * (y : _ ⧸ M) = (y : _ ⧸ M) * (x : _ ⧸ M) := by
    rw [← QuotientGroup.mk_mul, (hXY x hx y hy).eq, QuotientGroup.mk_mul]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e1, e2, mul_one]
  rw [e3]
  group

/-- **L22**: for commuting subgroups `X, Y ≤ H`, `π_C(X)` and `π_C(Y)` commute. -/
theorem commute_connectedProjection (C : GroupRootComponent I hred hT)
    {X Y : Subgroup (WithConv (A →ₐ[k] k))} (hXY : ∀ x ∈ X, ∀ y ∈ Y, Commute x y)
    {a b : WithConv (A →ₐ[k] k)} (ha : a ∈ killSubgroup (k := k) (connectedProjection I hred hT C X))
    (hb : b ∈ killSubgroup (k := k) (connectedProjection I hred hT C Y)) : Commute a b :=
  commute_of_mem_killSubgroup_closureIdentityIdeal₂ (finite_simpleFactor_inf_complement I hred hT C)
    (fun _ ha' _ hb' => commutator_mem_inf_complementPoints I hred hT C hXY ha' hb') ha hb

/-- **L22**: for closed commuting subgroups `X, Y ≤ H`, `π_C(XY) = π_C(X) π_C(Y)` on `k`-points
(`X ⊔ Y` is the subgroup `XY`). -/
theorem killSubgroup_connectedProjection_sup (C : GroupRootComponent I hred hT)
    {X Y : Subgroup (WithConv (A →ₐ[k] k))} (hX : IsZariskiClosedPoints X)
    (hY : IsZariskiClosedPoints Y) (hXY : ∀ x ∈ X, ∀ y ∈ Y, Commute x y) :
    killSubgroup (k := k) (connectedProjection I hred hT C (X ⊔ Y)) =
      killSubgroup (k := k) (connectedProjection I hred hT C X) ⊔
        killSubgroup (k := k) (connectedProjection I hred hT C Y) := by
  have hYX : ∀ y ∈ Y, ∀ x ∈ X, Commute y x := fun y hy x hx => (hXY x hx y hy).symm
  simp only [connectedProjection, projectionImage_sup]
  refine killSubgroup_closureIdentityIdeal_sup
    (isZariskiClosedPoints_projectionImage I hred hT C hX)
    (isZariskiClosedPoints_projectionImage I hred hT C hY) (fun a ha => ?_)
    (fun b hb a ha => (commute_of_mem_killSubgroup_closureIdentityIdeal
      (finite_simpleFactor_inf_complement I hred hT C)
      (fun _ hb' _ ha' => commutator_mem_inf_complementPoints I hred hT C hYX hb' ha') hb ha).symm)
  -- `p_C(φ⁻¹X)` normalises `p_C(φ⁻¹Y)`: commutators lie in `H_C ∩ M_C ≤ p_C(φ⁻¹Y)`
  have hconj : ∀ t ∈ projectionImage I hred hT C X, ∀ n ∈ projectionImage I hred hT C Y,
      t * n * t⁻¹ ∈ projectionImage I hred hT C Y := by
    intro t ht n hn
    have hc := inf_complementPoints_le_projectionImage I hred hT C Y
      (commutator_mem_inf_complementPoints I hred hT C hXY ht hn)
    have e : t * n * t⁻¹ = (t * n * t⁻¹ * n⁻¹) * n := by group
    rw [e]
    exact mul_mem hc hn
  exact mem_normaliser_of_conj (hconj a ha) (hconj a⁻¹ (inv_mem ha))

/-! #### `π_C(K)` as a subgroup of `H_C(k)` -/

/-- `π_C(K)(k)` as a subgroup of `H_C(k) = (A ⧸ simpleFactorIdeal C)(k)` (for statements about
`H_C`-complete reducibility). -/
noncomputable def connectedProjectionInFactor (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    Subgroup (WithConv ((A ⧸ simpleFactorIdeal I hred hT C) →ₐ[k] k)) :=
  (killSubgroup (k := k) (connectedProjection I hred hT C K)).comap
    (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (simpleFactorIdeal I hred hT C)))

/-- The image of `connectedProjectionInFactor C K` in `H(k)` is `π_C(K)(k)`. -/
theorem map_connectedProjectionInFactor (C : GroupRootComponent I hred hT)
    (K : Subgroup (WithConv (A →ₐ[k] k))) :
    (connectedProjectionInFactor I hred hT C K).map
      (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (simpleFactorIdeal I hred hT C))) =
      killSubgroup (k := k) (connectedProjection I hred hT C K) := by
  refine Subgroup.map_comap_eq_self fun g hg => ?_
  have hgH := killSubgroup_connectedProjection_le I hred hT C K hg
  obtain ⟨x, hx⟩ := exists_kPointsPullHom_mk_eq (simpleFactorIdeal I hred hT C)
    ((killsIdeal_simpleFactorIdeal_iff I hred hT C g).mpr hgH)
  exact ⟨x, hx⟩

end Projection

end GroupScheme
end AlgebraicGeometry
