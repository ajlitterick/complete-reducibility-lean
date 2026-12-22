import CompleteReducibility.CitedResults
import CompleteReducibility.AdjoinCentralisingTorus
import AlgGroups.Structure.CenterDerived
import AlgGroups.Structure.Lie.FixedUnipotent
import AlgGroups.Structure.SubgroupClass

/-!
# Complete reducibility, Zariski closures and normal subgroups

Let `G = Spec A` over an algebraically closed field `k`.

* `isGCompletelyReducible_map_iff_closure`: an abstract subgroup `J ≤ G(k)` is `G`-completely
  reducible iff its Zariski closure `killSubgroup (vanishingIdeal J)` is (R-parabolic and R-Levi
  subgroups are closed). No hypothesis on `G`.
* `isGCompletelyReducible_of_closure_union_of_isTorus_commute`: for `G` reductive, `X ≤ G(k)` and
  `S` a torus centralising `X`, if `⟨X, S(k)⟩` is `G`-completely reducible then so is `X`, modulo
  the cited `NormalSubgroupGCROfGCR` (BMR 2005, Thm. 3.10): the closure of `X` is normal in the
  closure of `⟨X, S(k)⟩`. The converse is
  `isGCompletelyReducible_closure_union_of_isTorus_commute`.
* `isGCompletelyReducible_map_pull_iff_of_normal`: for `N = Spec (A ⧸ K_N)` closed normal in `G`
  reductive and an abstract subgroup `Y ≤ N(k)`, `Y` is `G`-cr iff it is `N`-cr, modulo the cited
  `GCRIffNormalSubgroupCR` (BMR 2008, Prop. 2.8); `isGCompletelyReducible_map_pull_derivedIdeal_iff`
  is the instance `N = [G, G]`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

variable {k : Type u} [Field k] [IsAlgClosed k]

section Closure

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **`G`-complete reducibility passes to and from the Zariski closure.** An abstract subgroup
`J ≤ G(k)` is `G`-completely reducible iff its Zariski closure `killSubgroup (vanishingIdeal J)` is.
(BMR, *Complete reducibility in algebraic groups*, Remark 4.1.2; proved here directly.) -/
theorem isGCompletelyReducible_map_iff_closure (J : Subgroup (WithConv (A →ₐ[k] k))) :
    IsGCompletelyReducible k A (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k A ((killSubgroup (k := k) (vanishingIdeal k A J)).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  constructor
  · intro hJ c hc
    obtain ⟨L, ⟨c', hP, hL⟩, hJL⟩ :=
      hJ c ((Subgroup.map_mono (le_killSubgroup_vanishingIdeal J)).trans hc)
    refine ⟨L, ⟨c', hP, hL⟩, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    subst hL
    exact (killsIdeal_levi_iff_mem c' h).mp (killsIdeal_of_mem_killSubgroup_vanishingIdeal
      (fun j hj => (killsIdeal_levi_iff_mem c' j).mpr (hJL ⟨j, hj, rfl⟩)) hh)
  · intro hcl c hc
    have hc' : (killSubgroup (k := k) (vanishingIdeal k A J)).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom ≤ dynamicParabolic k A c := by
      rintro _ ⟨h, hh, rfl⟩
      exact (killsIdeal_parabolic_iff_mem c h).mp (killsIdeal_of_mem_killSubgroup_vanishingIdeal
        (fun j hj => (killsIdeal_parabolic_iff_mem c j).mpr (hc ⟨j, hj, rfl⟩)) hh)
    obtain ⟨L, hL, hle⟩ := hcl c hc'
    exact ⟨L, hL, (Subgroup.map_mono (le_killSubgroup_vanishingIdeal J)).trans hle⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- If `g` normalises `X ≤ G(k)`, then `g` maps the Zariski closure of `X` into itself. -/
lemma killsIdeal_vanishingIdeal_conj {X : Subgroup (WithConv (A →ₐ[k] k))}
    {g : WithConv (A →ₐ[k] k)} (hg : ∀ x ∈ X, g * x * g⁻¹ ∈ X) {h : WithConv (A →ₐ[k] k)}
    (hh : KillsIdeal k A (vanishingIdeal k A X) h) :
    KillsIdeal k A (vanishingIdeal k A X) (g * h * g⁻¹) := by
  intro a ha
  rw [← ofConv_conjAlgEquiv_apply]
  refine hh _ (fun x hx => ?_)
  rw [ofConv_conjAlgEquiv_apply]
  exact ha _ (hg x hx)

/-- An element normalising `X ≤ G(k)` normalises its Zariski closure. -/
lemma mem_normalizerPoints_vanishingIdeal {X : Subgroup (WithConv (A →ₐ[k] k))}
    {g : WithConv (A →ₐ[k] k)} (hg : ∀ x ∈ X, g * x * g⁻¹ ∈ X ∧ g⁻¹ * x * g ∈ X) :
    g ∈ normalizerPoints k (vanishingIdeal k A X) := by
  refine (mem_normalizerPoints_iff _ g).mpr fun h hh => ⟨?_, ?_⟩
  · exact killsIdeal_vanishingIdeal_conj (fun x hx => (hg x hx).1) hh
  · have := killsIdeal_vanishingIdeal_conj (g := g⁻¹)
      (fun x hx => by simpa only [inv_inv] using (hg x hx).2) hh
    simpa only [inv_inv] using this

/-- If `Γ ≤ killSubgroup I` then the Zariski closure of `Γ` lies in `killSubgroup I`. -/
lemma killSubgroup_vanishingIdeal_le {Γ : Subgroup (WithConv (A →ₐ[k] k))} {I : Ideal A}
    [I.IsHopfIdeal k] (hΓ : Γ ≤ killSubgroup (k := k) I) :
    killSubgroup (k := k) (vanishingIdeal k A Γ) ≤ killSubgroup (k := k) I := fun h hh =>
  (mem_killSubgroup_iff _ h).mpr (killsIdeal_of_mem_killSubgroup_vanishingIdeal
    (fun j hj => (mem_killSubgroup_iff _ j).mp (hΓ hj)) hh)

end Closure

section Torus

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- **Removing a centralising torus preserves `G`-complete reducibility** (modulo the cited
`NormalSubgroupGCROfGCR`, BMR 2005, Thm. 3.10 = BMR 2008, Thm. 1.1). Let `G = Spec A` be reductive (not necessarily connected), `X ≤ G(k)` and
`S = Spec (A ⧸ I_S)` a torus of `G` whose `k`-points commute with `X`. If the subgroup generated by
`X` and `S(k)` is `G`-completely reducible, then so is `X`.

Proof: the Zariski closure `X̄` of `X` is normalised by `X` and by `S(k)` (which centralises `X̄`),
hence by the closure `H` of `⟨X, S(k)⟩`, as the normaliser of `X̄` is closed. So `X̄` is a closed
normal subgroup of the closed `G`-completely reducible subgroup `H`. -/
theorem isGCompletelyReducible_of_closure_union_of_isTorus_commute
    (hN : NormalSubgroupGCROfGCR k A) (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (X : Subgroup (Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k)))
    (I_S : Ideal A) (hS : IsTorusIdeal k A I_S)
    (hSX : ∀ s : WithConv (A →ₐ[k] k), KillsIdeal k A I_S s →
      ∀ x ∈ X, Commute (Spec.mapMulEquiv (R := k) (S := A) (T := k) s) x)
    (hXS : IsGCompletelyReducible k A (Subgroup.closure ((X : Set _) ∪
      {p | ∃ s : WithConv (A →ₐ[k] k), KillsIdeal k A I_S s ∧
        Spec.mapMulEquiv (R := k) (S := A) (T := k) s = p}))) :
    IsGCompletelyReducible k A X := by
  classical
  have _ := hS.isHopfIdeal
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  set Y := Subgroup.closure ((X : Set _) ∪
      {p | ∃ s : WithConv (A →ₐ[k] k), KillsIdeal k A I_S s ∧ e s = p}) with hYdef
  let X' : Subgroup (WithConv (A →ₐ[k] k)) := X.comap e.toMonoidHom
  let Y' : Subgroup (WithConv (A →ₐ[k] k)) := Y.comap e.toMonoidHom
  have hXm : X'.map e.toMonoidHom = X := Subgroup.map_comap_eq_self_of_surjective e.surjective X
  have hYm : Y'.map e.toMonoidHom = Y := Subgroup.map_comap_eq_self_of_surjective e.surjective Y
  have hX'Y' : X' ≤ Y' := Subgroup.comap_mono fun x hx => Subgroup.subset_closure (Or.inl hx)
  -- every element of `Y'` normalises the closure of `X'`
  have hYN : Y' ≤ normalizerPoints k (vanishingIdeal k A X') := by
    have hle : Y ≤ (normalizerPoints k (vanishingIdeal k A X')).map e.toMonoidHom := by
      rw [hYdef, Subgroup.closure_le]
      rintro p (hp | ⟨s, hs, rfl⟩)
      · obtain ⟨x, rfl⟩ := e.surjective p
        have hx : x ∈ X' := hp
        exact ⟨x, mem_normalizerPoints_vanishingIdeal fun y hy =>
          ⟨mul_mem (mul_mem hx hy) (inv_mem hx), mul_mem (mul_mem (inv_mem hx) hy) hx⟩, rfl⟩
      · have hcomm : ∀ y ∈ X', s * y = y * s := fun y hy => by
          apply e.injective
          rw [map_mul, map_mul]
          exact (hSX s hs (e y) hy).eq
        refine ⟨s, mem_normalizerPoints_vanishingIdeal fun y hy => ⟨?_, ?_⟩, rfl⟩
        · rw [hcomm y hy, mul_inv_cancel_right]; exact hy
        · rw [mul_assoc, ← hcomm y hy, inv_mul_cancel_left]; exact hy
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hle hy
    rwa [e.injective hzy] at hz
  have hNH : killSubgroup (k := k) (vanishingIdeal k A X') ≤
      killSubgroup (k := k) (vanishingIdeal k A Y') :=
    killSubgroup_vanishingIdeal_le ((le_killSubgroup_vanishingIdeal Y').trans' hX'Y')
  have hnorm : ∀ h ∈ killSubgroup (k := k) (vanishingIdeal k A Y'),
      ∀ n ∈ killSubgroup (k := k) (vanishingIdeal k A X'),
        h * n * h⁻¹ ∈ killSubgroup (k := k) (vanishingIdeal k A X') := by
    intro h hh n hn
    have hhN : h ∈ normalizerPoints k (vanishingIdeal k A X') :=
      killSubgroup_vanishingIdeal_le hYN hh
    exact (mem_killSubgroup_iff _ _).mpr
      ((mem_normalizerPoints_iff _ h).mp hhN n ((mem_killSubgroup_iff _ n).mp hn)).1
  have hYcl : IsGCompletelyReducible k A ((killSubgroup (k := k) (vanishingIdeal k A Y')).map
      e.toMonoidHom) := (isGCompletelyReducible_map_iff_closure Y').mp (by rw [hYm]; exact hXS)
  have hXcl := hN hred (vanishingIdeal k A Y') (vanishingIdeal k A X') hNH hnorm hYcl
  rw [← hXm]
  exact (isGCompletelyReducible_map_iff_closure X').mpr hXcl

end Torus

section Normal

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  (I : Ideal A) [I.IsHopfIdeal k]

local notation "pull" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- The Zariski closure in `G(k)` of `pull Y`, for `Y ≤ H(k)` and `H = Spec (A ⧸ I)` closed, is
`pull` of the Zariski closure of `Y` in `H(k)`. -/
lemma killSubgroup_vanishingIdeal_map_pull (Y : Subgroup (WithConv ((A ⧸ I) →ₐ[k] k))) :
    killSubgroup (k := k) (vanishingIdeal k A (Y.map pull)) =
      (killSubgroup (k := k) (vanishingIdeal k (A ⧸ I) Y)).map pull := by
  ext g
  rw [mem_killSubgroup_iff, vanishingIdeal_map_pull]
  constructor
  · intro hg
    have hgI : KillsIdeal k A I g := fun a ha => hg a (by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact zero_mem _)
    obtain ⟨g₀, rfl⟩ := exists_kPointsPullHom_mk_eq I hgI
    refine ⟨g₀, (mem_killSubgroup_iff _ _).mpr fun b hb => ?_, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact hg a hb
  · rintro ⟨g₀, hg₀, rfl⟩ a ha
    exact (mem_killSubgroup_iff _ g₀).mp hg₀ _ ha

/-- **Complete reducibility relative to a closed normal subgroup** (modulo the cited
`GCRIffNormalSubgroupCR`, BMR 2008, Prop. 2.8). Let `G = Spec A` be reductive (not necessarily
connected) and `N = Spec (A ⧸ I)` a closed reduced subgroup, normal in `G`. An abstract subgroup
`Y ≤ N(k)` is `G`-completely reducible iff it is `N`-completely reducible. -/
theorem isGCompletelyReducible_map_pull_iff_of_normal (hP : GCRIffNormalSubgroupCR k A)
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) [_root_.IsReduced (A ⧸ I)]
    (hI : ∀ g : WithConv (A →ₐ[k] k), ∀ n ∈ killSubgroup (k := k) I,
      g * n * g⁻¹ ∈ killSubgroup (k := k) I)
    (Y : Subgroup (WithConv ((A ⧸ I) →ₐ[k] k))) :
    IsGCompletelyReducible k A
        ((Y.map pull).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k (A ⧸ I)
        (Y.map (Spec.mapMulEquiv (R := k) (S := A ⧸ I) (T := k)).toMonoidHom) := by
  rw [isGCompletelyReducible_map_iff_closure, killSubgroup_vanishingIdeal_map_pull,
    isGCompletelyReducible_map_iff_closure (A := A ⧸ I) Y]
  exact hP hred I ‹_› hI (vanishingIdeal k (A ⧸ I) Y)

end Normal

section Derived

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

local notation "pullD" =>
  kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (derivedIdeal k A))

/-- **Complete reducibility in the derived subgroup** (modulo the cited `GCRIffNormalSubgroupCR`,
BMR 2008, Prop. 2.8). Let `G = Spec A` be connected reductive. An
abstract subgroup `Y ≤ [G, G](k)` is `G`-completely reducible iff it is `[G, G]`-completely
reducible. -/
theorem isGCompletelyReducible_map_pull_derivedIdeal_iff (hP : GCRIffNormalSubgroupCR k A)
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    (Y : Subgroup (WithConv ((A ⧸ derivedIdeal k A) →ₐ[k] k))) :
    IsGCompletelyReducible k A
        ((Y.map pullD).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k (A ⧸ derivedIdeal k A)
        (Y.map (Spec.mapMulEquiv (R := k) (S := A ⧸ derivedIdeal k A) (T := k)).toMonoidHom) :=
  isGCompletelyReducible_map_pull_iff_of_normal (derivedIdeal k A) hP hred
    (fun g n hn => by
      rw [mem_killSubgroup_iff, killsIdeal_derivedIdeal_iff] at hn ⊢
      exact (normal_derivedPoints (k := k) (A := A)).conj_mem n hn g) Y

end Derived

end GroupScheme
end AlgebraicGeometry
