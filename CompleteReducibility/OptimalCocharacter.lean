import AlgGroups.Structure.Kempf.Optimal
import AlgGroups.Structure.Kempf.SelfNormalizing
import AlgGroups.Structure.Kempf.CentralizerMaxTorus
import AlgGroups.Structure.LeviConjugacy
import AlgGroups.Structure.WeylLength
import AlgGroups.Structure.Lie.SubtorusWeights
import CompleteReducibility.GCR
import CompleteReducibility.AdjoinCentralisingTorus

/-!
# Optimal cocharacters of `G`-completely reducible stabilisers

Assuming Kempf's theorem in the form `KempfOptimal k A N` (Kempf, Ann. of Math. 108 (1978),
Lemma 3.2(c) and Theorem 3.4; see also Bate–Martin–Röhrle, Invent. Math. 161 (2005)), which is proved for lengths of invariant forms
in `AlgGroups.Structure.Kempf.KempfTheorem`:

* `exists_optimal_cochar_levi_of_gcr_stabilises_line`: for `G = Spec A` connected reductive over
  `k = k̄`, a conjugation-invariant length `N` and an unstable `v ≠ 0` in `Lie G`, the ratio
  `m(v, γ) / N γ` has a maximum `κ > 0` over nontrivial `γ`, and if `H ≤ G(k)` is
  `G`-completely reducible and stabilises the line `k v` then some nontrivial `γ` with ratio `κ`
  has `H ≤ L_γ`.
* `exists_optimal_cochar_factorsThrough_torus_of_gcr` and `..._weylLength`: if `J ≤ G(k)` is
  `G`-completely reducible, `S` a torus centralising `J` that is maximal for this property, and
  `v ≠ 0` in `Lie(G)^J` has `S`-weight `χ` with `⟨χ, c⟩ > 0` for some `c ∈ Y(S)`, then the maximum
  of `m(v, ·)/N` is attained at a nontrivial cocharacter factoring through `S`.

This file lives in `CompleteReducibility` (not `AlgGroups.Structure.Kempf`) because it uses
`IsGCompletelyReducible`. The self-normalising property `N_G(P) = P` comes from
`killsIdeal_dynamicParabolicIdeal_of_cocharConj_eq`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]


/-- **Optimal cocharacter in the Levi of a `G`-completely reducible line stabiliser**
(Kempf 1978, Thm 3.4; Bate–Martin–Röhrle 2005), assuming Kempf's theorem
`KempfOptimal k A N`.
Let `G = Spec A` be connected reductive, `N` a conjugation-invariant length, and `v ≠ 0` in
`Lie G` with `m(v, μ) > 0` for some `μ`. Then the ratio `m(v, γ) / N γ` over nontrivial `γ` has a
maximum `κ > 0`, and for every `G`-completely reducible `H ≤ G(k)` stabilising the line `k v`
there is a nontrivial `γ` with ratio `κ` and `H ≤ L_γ`. -/
theorem exists_optimal_cochar_levi_of_gcr_stabilises_line [IsDomain A] (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ} (hN : IsConjInvariantLength k A N)
    (hK : KempfOptimal k A N) {v : PointDerivation k A} (hv : v ≠ 0)
    (hunst : ∃ ν₀ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), 0 < minWeight ν₀ v) :
    ∃ κ : ℝ, 0 < κ ∧
      (∃ γ₀, γ₀ ≠ trivialCocharacter k _ ∧ kempfRatio N v γ₀ = κ) ∧
      (∀ γ, γ ≠ trivialCocharacter k _ → kempfRatio N v γ ≤ κ) ∧
      ∀ H : Subgroup (WithConv (A →ₐ[k] k)),
        IsGCompletelyReducible k A
          (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) →
        (∀ a ∈ H, ∃ c : k, c ≠ 0 ∧ Ad a v = c • v) →
        ∃ γ, γ ≠ trivialCocharacter k _ ∧ kempfRatio N v γ = κ ∧
          H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom ≤ dynamicLevi k A γ := by
  have := finiteType_of_isReductive hred
  obtain ⟨⟨γ₀, hγ₀⟩, hP, hconj⟩ := hK v hv hunst
  obtain ⟨ν₀, hν₀⟩ := hunst
  have hν₀1 : ν₀ ≠ trivialCocharacter k _ := by
    rintro rfl
    exact absurd (minWeight_trivial_nonpos hv) (not_le.mpr hν₀)
  have hκ : 0 < kempfRatio N v γ₀ :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hν₀) (hN.2.1 ν₀ hν₀1)) (hγ₀.2 ν₀ hν₀1)
  refine ⟨_, hκ, ⟨γ₀, hγ₀.1, rfl⟩, hγ₀.2, fun H hH hstab => ?_⟩
  -- `H ≤ P_{γ₀}`: `H` normalises the optimal class, hence `P_{γ₀}`, and `N_G(P) = P`.
  have hHP : H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom ≤
      dynamicParabolic k A γ₀ := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, hc, hac⟩ := hstab a ha
    have hopt := isKempfOptimal_cocharConj hN hc hac hγ₀
    exact (killsIdeal_parabolic_iff_mem γ₀ a).mp
      (killsIdeal_dynamicParabolicIdeal_of_cocharConj_eq hred γ₀ a (hP _ _ hopt hγ₀))
  obtain ⟨L, ⟨ν, hPν, rfl⟩, hHL⟩ := hH γ₀ hHP
  obtain ⟨u, huU, hLev⟩ := exists_dynamicUnipotent_dynamicLevi_conj_eq hred γ₀ ν hPν
  have hopt := hconj γ₀ hγ₀ u (dynamicUnipotent_le_dynamicParabolic k A γ₀ huU)
  refine ⟨_, hopt.1, le_antisymm (hγ₀.2 _ hopt.1) (hopt.2 _ hγ₀.1), ?_⟩
  rw [hLev]
  exact hHL

section Torus

variable [Algebra.FiniteType k A] [IsDomain A]

/-- **Optimal cocharacter through a centralising torus**. Let `G = Spec A` be connected
reductive, `J ≤ G(k)` `G`-completely reducible, and `S = Spec (A ⧸ I_S)` a torus centralising `J`
such that every cocharacter centralising `J` and `S` factors through `S` (true for a maximal torus
of `C_G(J)°`). Let `c ∈ Y(S)`, `χ ∈ X(S)` with `⟨χ, c⟩ > 0`, and `v ≠ 0` in `Lie(G)^J ∩ Lie(G)_χ`.
For a conjugation-invariant length `N` satisfying Kempf's theorem, `m(v, ·)/N` has a maximum
`κ > 0` over nontrivial cocharacters, attained at a nontrivial `γ ∈ Y(S)`. -/
theorem exists_optimal_cochar_factorsThrough_torus_of_gcr (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {N : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)) → ℝ} (hN : IsConjInvariantLength k A N)
    (hK : KempfOptimal k A N) (J : Subgroup (WithConv (A →ₐ[k] k)))
    (hJ : IsGCompletelyReducible k A (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (I_S : Ideal A) [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]
    (hTS : IsTorus k ((Spec ↧(A ⧸ I_S)).asOver (Spec ↧k)))
    (hSJ : ∀ s, KillsIdeal k A I_S s → ∀ x ∈ J, Commute x s)
    (hmax : ∀ γ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      (∀ lam : kˣ, ∀ x ∈ J, Commute x (cocharEval (k := k) γ lam)) →
      dynamicLeviIdeal k A γ ≤ I_S → CocharFactorsThrough I_S γ)
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))} (hc : CocharFactorsThrough I_S c)
    {χ : CharLattice k I_S} (hχ : 0 < cocharLatticeOf I_S c hc χ)
    {v : PointDerivation k A} (hv : v ≠ 0) (hvJ : v ∈ lieFixed J)
    (hvχ : v ∈ pdWeightSpace I_S hTS χ) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ γ, γ ≠ trivialCocharacter k _ → kempfRatio N v γ ≤ κ) ∧
      ∃ γ, CocharFactorsThrough I_S γ ∧ γ ≠ trivialCocharacter k _ ∧ kempfRatio N v γ = κ := by
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  have hunst : ∃ ν₀ : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), 0 < minWeight ν₀ v :=
    ⟨c, by rw [minWeight_eq_of_mem_pdWeightSpace I_S hTS hv hvχ hc]; exact hχ⟩
  obtain ⟨κ, hκ, -, hle, hH⟩ := exists_optimal_cochar_levi_of_gcr_stabilises_line hred hN hK hv hunst
  let Sk : Set (WithConv (A →ₐ[k] k)) := {s | KillsIdeal k A I_S s}
  let H := Subgroup.closure ((J : Set (WithConv (A →ₐ[k] k))) ∪ Sk)
  have hHmap : H.map e.toMonoidHom = Subgroup.closure (((J.map e.toMonoidHom :
      Subgroup (Points ((Spec ↧A).asOver (Spec ↧k)) (baseSpec k))) : Set _) ∪
      {p | ∃ s : WithConv (A →ₐ[k] k), KillsIdeal k A I_S s ∧ e s = p}) := by
    rw [MonoidHom.map_closure, Set.image_union, Subgroup.coe_map]
    rfl
  have hHcr : IsGCompletelyReducible k A (H.map e.toMonoidHom) := by
    rw [hHmap]
    refine isGCompletelyReducible_closure_union_of_isTorus_commute _ hJ I_S ⟨inferInstance, inferInstance, hTS⟩ fun s hs y hy => ?_
    obtain ⟨x, hx, rfl⟩ := hy
    exact ((hSJ s hs x hx).symm).map e.toMonoidHom
  have hstab : ∀ a ∈ H, ∃ c : k, c ≠ 0 ∧ Ad a v = c • v := by
    refine exists_ad_eq_smul_of_mem_closure_of_forall_mem fun a ha => ?_
    rcases ha with ha | ha
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact hvJ a ha⟩
    · exact Ad_eq_smul_of_mem_pdWeightSpace I_S hTS ha hvχ
  obtain ⟨γ, hγ1, hγκ, hHL⟩ := hH H hHcr hstab
  have hkill : ∀ a ∈ H, KillsIdeal k A (dynamicLeviIdeal k A γ) a := fun a ha =>
    (killsIdeal_levi_iff_mem γ a).mpr (hHL ⟨a, ha, rfl⟩)
  have hγJ : ∀ lam : kˣ, ∀ x ∈ J, Commute x (cocharEval (k := k) γ lam) := fun lam x hx =>
    (((killsIdeal_dynamicLeviIdeal_iff_commute γ x).mp
      (hkill x (Subgroup.subset_closure (Or.inl hx)))) lam).symm
  have hγS : dynamicLeviIdeal k A γ ≤ I_S :=
    le_of_forall_killsIdeal (k := k) _ _ fun s hs =>
      hkill s (Subgroup.subset_closure (Or.inr hs))
  exact ⟨κ, hκ, hle, γ, hmax γ hγJ hγS, hγ1, hγκ⟩

/-- The previous result with `S` a maximal torus of `C_G(J)°` and `N` the Weyl length.** Here
`I_S = I.comap (mk IC)` for `IC = C_G(J)°` and `IsMaxTorusIdeal k (A ⧸ IC) I` (as produced by
`exists_maxTorus_centralizerIdentity_levi`), and `N = weylLength hT` for a maximal torus
`T = Spec (A ⧸ I_T)` of `G`. -/
theorem exists_optimal_cochar_factorsThrough_torus_of_gcr_weylLength (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k)))
    {I_T : Ideal A} [I_T.IsHopfIdeal k] [IsDomain (A ⧸ I_T)] (hT : IsMaxTorusIdeal k A I_T)
    (hK : KempfOptimal k A (weylLength hT)) (J : Subgroup (WithConv (A →ₐ[k] k)))
    (hJ : IsGCompletelyReducible k A (J.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    {I : Ideal (A ⧸ centralizerIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k))))}
    (hS : IsMaxTorusIdeal k (A ⧸ centralizerIdentityIdeal k A (J : Set (WithConv (A →ₐ[k] k)))) I)
    [(I.comap (Ideal.Quotient.mk (centralizerIdentityIdeal k A
      (J : Set (WithConv (A →ₐ[k] k)))))).IsHopfIdeal k]
    [IsDomain (A ⧸ I.comap (Ideal.Quotient.mk (centralizerIdentityIdeal k A
      (J : Set (WithConv (A →ₐ[k] k))))))]
    (hTS : IsTorus k ((Spec ↧(A ⧸ I.comap (Ideal.Quotient.mk (centralizerIdentityIdeal k A
      (J : Set (WithConv (A →ₐ[k] k))))))).asOver (Spec ↧k)))
    {c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))}
    (hc : CocharFactorsThrough (I.comap (Ideal.Quotient.mk (centralizerIdentityIdeal k A
      (J : Set (WithConv (A →ₐ[k] k)))))) c)
    {χ : CharLattice k (I.comap (Ideal.Quotient.mk (centralizerIdentityIdeal k A
      (J : Set (WithConv (A →ₐ[k] k))))))}
    (hχ : 0 < cocharLatticeOf _ c hc χ)
    {v : PointDerivation k A} (hv : v ≠ 0) (hvJ : v ∈ lieFixed J)
    (hvχ : v ∈ pdWeightSpace _ hTS χ) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ γ, γ ≠ trivialCocharacter k _ → kempfRatio (weylLength hT) v γ ≤ κ) ∧
      ∃ γ, CocharFactorsThrough (I.comap (Ideal.Quotient.mk (centralizerIdentityIdeal k A
        (J : Set (WithConv (A →ₐ[k] k)))))) γ ∧
        γ ≠ trivialCocharacter k _ ∧ kempfRatio (weylLength hT) v γ = κ :=
  exists_optimal_cochar_factorsThrough_torus_of_gcr hred (isConjInvariantLength_weylLength hT) hK J hJ _ hTS
    (fun _ hs _ hx => commute_of_killsIdeal_comap_centralizerIdentity J hs hx)
    (fun γ hγJ hγS => cocharFactorsThrough_maxTorus_centralizerIdentity J hS γ hγJ hγS)
    hc hχ hv hvJ hvχ

end Torus

end GroupScheme
end AlgebraicGeometry
