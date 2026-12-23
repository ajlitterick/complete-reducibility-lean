import AlgGroups.Structure.CentralizerE
import AlgGroups.Structure.CocharImage
import AlgGroups.Structure.Isogeny.Cocharacters

/-!
# A criterion for `(G^σ)°` to be reductive, in every characteristic

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)`, `σ` an endomorphism of `G`, and `c` a regular cocharacter of `T` whose image is fixed by
`σ`. Put `H = (G^σ)°`. No assumption is made on the order of `σ` or on the characteristic.

* `cocharFactorsThrough_fixedIdentityIdeal`: a cocharacter of `G` fixed by `σ` is a cocharacter of `H`.
* `killsIdeal_borel_of_unipotentRadical`: `R_u(H)` lies in every Borel subgroup.
* `fixedRadical_mem_parSubgroup`: `R_u(H) ≤ P_G(c)`, provided `H ∩ P_G(c)` is so large that every `P_G(d) ⊇ H ∩ P_G(c)`, `d` a cocharacter of `T`, contains `P_G(c)`.
* `isReductive_fixedIdentity_of_regular`: if this holds for `c` and for `-c`, then `H` is reductive.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WithConv

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

attribute [local instance] finiteType_quotient

section

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- A cocharacter of `G` with image fixed by `σ` is a cocharacter of `(G^σ)°`. -/
theorem cocharFactorsThrough_fixedIdentityIdeal (σ : A →ₐc[k] A) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hc : ∀ s : kˣ, pullPts σ k (cocharEval (k := k) c s) = cocharEval (k := k) c s) : CocharFactorsThrough (fixedIdentityIdeal σ) c := by
  rw [cocharFactorsThrough_iff_le_cocharImageIdeal]
  have hp : (cocharImageIdeal k c).IsPrime := RingHom.ker_isPrime _
  refine comap_identityComponentIdeal_le _ _ (fun a ha => ?_) (killsIdeal_one _)
  rw [mem_cocharImageIdeal_iff]
  exact fun s => (killsIdeal_fixedPointsIdeal_iff σ _).2 (hc s) a ha

variable [IsDomain A]

/-- The unipotent radical lies in every Borel subgroup. -/
theorem killsIdeal_borel_of_unipotentRadical {J : Ideal A} (hB : IsBorelIdeal k A J) {u : WithConv (A →ₐ[k] k)}
    (hu : KillsIdeal k A (unipotentRadicalIdeal k A) u) : KillsIdeal k A J u := by
  obtain ⟨hdom, hnorm, hunip, _⟩ := unipotentRadical_spec (k := k) (A := A)
  have hunip' : IsUnipotent k ((Spec ↧(A ⧸ unipotentRadicalIdeal k A)).asOver (Spec ↧k)) := hunip
  obtain ⟨J', hB', hle⟩ := exists_borelIdeal_le_of_solvable (k := k) (unipotentRadicalIdeal k A) (isSolvable_of_isUnipotent hunip')
  obtain ⟨g, rfl⟩ := borelIdeals_conjugate hB' hB
  rw [killsIdeal_comap_conj_iff]
  have h := killsIdeal_conj_of_isNormal (unipotentRadicalIdeal k A) hnorm g⁻¹ hu
  rw [inv_inv] at h
  exact fun a ha => h a (hle ha)

omit [IsDomain A] in
/-- A connected closed subgroup of `P_G(c)` is solvable if `L_G(c)` is a torus. -/
theorem isSolvable_of_dynamicParabolicIdeal_le [_root_.IsReduced A] (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hL : IsTorus k ((Spec ↧(A ⧸ dynamicLeviIdeal k A c)).asOver (Spec ↧k))) {B : Type u} [CommRing B] [HopfAlgebra k B] (f : A →ₐc[k] B)
    (hf : Function.Surjective f) (hle : ∀ a ∈ dynamicParabolicIdeal k A c, f a = 0) : Group.IsSolvable (WithConv (B →ₐ[k] k)) := by
  have h1 := isSolvable_dynamicParabolic_of_levi_isTorus c hL
  let F : (A ⧸ dynamicParabolicIdeal k A c) →ₐc[k] B := quotLiftBialgHom _ f hle
  refine Group.isSolvable_of_isSolvable_injective (f := pullPts F k) fun x y h => ?_
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
  obtain ⟨a, rfl⟩ := hf b
  exact AlgHom.congr_fun (congrArg WithConv.ofConv h) (Ideal.Quotient.mk _ a)

/-- Let `B` be a Borel subgroup of `G` containing the image of the regular cocharacter `c` of `T`. Then `T ≤ B`. -/
theorem borel_le_of_regular (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c) (hreg : IsRegularCochar I hT.isTorus (cocharLatticeOf I c hc))
    {J : Ideal A} (hB : IsBorelIdeal k A J) (hcJ : CocharFactorsThrough J c) : J ≤ I := by
  have _ := hB.choose
  have _ : IsDomain (A ⧸ J) := hB.choose_spec.1
  obtain ⟨I₀, hT₀, hBT₀⟩ : ∃ I₀ : Ideal A, IsMaxTorusIdeal k A I₀ ∧ J ≤ I₀ := by
    obtain ⟨I₁, hI₁⟩ := exists_isMaxTorusIdeal (k := k) A
    have _ := hI₁.isHopfIdeal
    have _ := hI₁.isDomain
    obtain ⟨J₁, hB₁, hle₁⟩ := exists_borelIdeal_le_of_solvable (k := k) I₁ (torus_solvable I₁ hI₁.isTorus)
    obtain ⟨g, rfl⟩ := borelIdeals_conjugate hB₁ hB
    exact ⟨_, hI₁.conj g, Ideal.comap_mono hle₁⟩
  obtain ⟨g, hg⟩ := exists_cocharFactorsThrough_cocharConj_of_le J c hcJ (hT₀.map_mk J hBT₀)
  rw [comap_map_mk_of_le hBT₀] at hg
  have hgJ : KillsIdeal k A J (pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) k g) := killsIdeal_kPointsPullHom_mk J g
  generalize pointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) J) k g = h at hg hgJ
  have hT' := hT₀.conj h⁻¹
  have hcT' : CocharFactorsThrough (Ideal.comap (conjAlgEquiv h⁻¹).toRingHom I₀) c := by
    rw [cocharFactorsThrough_iff_forall_cocharEval] at hg ⊢
    intro s
    have h1 := hg s
    rw [cocharEval_cocharConj] at h1
    rw [killsIdeal_comap_conj_iff, inv_inv]
    exact h1
  have hL := dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hreg
  have h1 : I = Ideal.comap (conjAlgEquiv h⁻¹).toRingHom I₀ :=
    hT'.eq_of_le I hT.toIsTorusIdeal (hL ▸ dynamicLeviIdeal_le_of_cocharFactorsThrough hT'.toIsTorusIdeal hcT')
  refine le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_
  rw [h1, killsIdeal_comap_conj_iff, inv_inv] at hx
  have h2 : KillsIdeal k A J (h * x * h⁻¹) := fun a ha => hx a (hBT₀ ha)
  rw [← mem_killSubgroup_iff] at h2 hgJ ⊢
  have h3 := mul_mem (mul_mem (inv_mem hgJ) h2) hgJ
  rwa [show h⁻¹ * (h * x * h⁻¹) * h = x by group] at h3

/-- **`R_u((G^σ)°) ≤ P_G(c)`** for a regular cocharacter `c` of `T` fixed by `σ`, if every `P_G(d)`, `d` a cocharacter of `T`, containing `(G^σ)° ∩ P_G(c)`
contains `P_G(c)`. -/
theorem fixedRadical_mem_parSubgroup (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsMaxTorusIdeal k A I) (σ : A →ₐc[k] A) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hreg : IsRegularCochar I hT.isTorus (cocharLatticeOf I c hc)) (hσ : ∀ s : kˣ, pullPts σ k (cocharEval (k := k) c s) = cocharEval (k := k) c s)
    (hbig : ∀ (d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hd : CocharFactorsThrough I d),
      (∀ u, KillsIdeal k A (fixedIdentityIdeal σ) u → u ∈ parSubgroup k k c → u ∈ parSubgroup k k d) →
      ∀ α ∈ rootSet I hT.isTorus, 0 ≤ cocharLatticeOf I c hc α → 0 ≤ cocharLatticeOf I d hd α)
    {u : WithConv (A →ₐ[k] k)} (hu : KillsIdeal k A (fixedRadicalIdeal σ) u) : u ∈ parSubgroup k k c := by
  set J := fixedIdentityIdeal σ with hJ
  have hcJ := cocharFactorsThrough_fixedIdentityIdeal σ c hσ
  have hL := dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hreg
  have hLt : IsTorus k ((Spec ↧(A ⧸ dynamicLeviIdeal k A c)).asOver (Spec ↧k)) := isTorus_quotient_of_eq hL.symm hT.isTorus
  let c' := cocharRestrict J c hcJ
  let K := dynamicParabolicIdeal k (A ⧸ J) c'
  have _ : IsDomain ((A ⧸ J) ⧸ K) := isDomain_dynamicParabolic c'
  have hK : Group.IsSolvable (WithConv (((A ⧸ J) ⧸ K) →ₐ[k] k)) :=
    isSolvable_of_dynamicParabolicIdeal_le c hLt ((Bialgebra.Quotient.mkBialgHom (R := k) K).comp (Bialgebra.Quotient.mkBialgHom (R := k) J))
      (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
      fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (dynamicParabolicIdeal_le_comap_cocharRestrict J c hcJ ha)
  obtain ⟨M, hM, hMK⟩ := exists_borelIdeal_le_of_solvable (k := k) K hK
  have _ := hM.choose
  have _ : IsDomain ((A ⧸ J) ⧸ M) := hM.choose_spec.1
  have hMs := hM.choose_spec.2.1
  have _ : (M.comap (Ideal.Quotient.mk J)).IsHopfIdeal k := isHopfIdeal_comap_mk (k := k) J M
  let eM := quotComapBialgEquiv (k := k) J M
  have _ : IsDomain (A ⧸ M.comap (Ideal.Quotient.mk J)) := Function.Injective.isDomain eM.toAlgEquiv.toRingEquiv.toRingHom eM.toAlgEquiv.injective
  obtain ⟨B, hB, hBM⟩ := exists_borelIdeal_le_of_solvable (k := k) (M.comap (Ideal.Quotient.mk J)) (isSolvable_of_bialgEquiv eM hMs)
  -- the points of `H ∩ P_G(c)` lie in `B`
  have hHP : ∀ v, KillsIdeal k A J v → v ∈ parSubgroup k k c → KillsIdeal k A B v := fun v hv hvc a ha => by
    obtain ⟨v', rfl⟩ := exists_kPointsPullHom_mk_eq J hv
    have h1 : v' ∈ parSubgroup k k c' := by
      rw [mem_parSubgroup_iff] at hvc ⊢
      intro x n hn
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [dynCoeff_cocharRestrict]
      exact hvc x n hn
    exact (killsIdeal_parabolic_iff k v').2 h1 _ (hMK (hBM ha))
  have hcB : CocharFactorsThrough B c := (cocharFactorsThrough_iff_forall_cocharEval B c).2 fun s =>
    hHP _ ((cocharFactorsThrough_iff_forall_cocharEval J c).1 hcJ s) ((killsIdeal_parabolic_iff k _).1 fun a ha =>
      (cocharFactorsThrough_iff_forall_cocharEval I c).1 hc s a (hL ▸ dynamicParabolicIdeal_le_dynamicLeviIdeal k A c ha))
  have hBT := borel_le_of_regular hred hT c hc hreg hB hcB
  obtain ⟨d, rfl, hd, -⟩ := regularCochar hred I B hT hB hBT
  have hdI : CocharFactorsThrough I d := cocharFactorsThrough_of_dynamicLeviIdeal_le d hT hd.symm.le
  have h1 := (dynamicParabolicIdeal_le_dynamicParabolicIdeal_iff I hT.isTorus d c hdI hc).2
    (hbig d hdI fun v hv hvc => (killsIdeal_parabolic_iff k v).1 (hHP v hv hvc))
  have hBc := isBorelIdeal_dynamicParabolicIdeal_of_isRegularCochar I hred hT c hc hreg
  have _ : IsDomain (A ⧸ dynamicParabolicIdeal k A d) := isDomain_dynamicParabolic d
  have h2 := hBc.choose_spec.2.2 _ hB.choose_spec.2.1 h1
  rw [← killsIdeal_parabolic_iff, ← h2]
  have huJ : KillsIdeal k A J u := fun a ha => hu a (by
    change Ideal.Quotient.mk J a ∈ unipotentRadicalIdeal k (A ⧸ J); rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact zero_mem _)
  obtain ⟨u', rfl⟩ := exists_kPointsPullHom_mk_eq J huJ
  have h3 : KillsIdeal k (A ⧸ J) M u' := killsIdeal_borel_of_unipotentRadical hM fun x hx => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hu x hx
  exact fun a ha => h3 _ (hBM ha)

/-- **A criterion for `(G^σ)°` to be reductive.** Let `c` be a regular cocharacter of `T` fixed by `σ`. Suppose that every `P_G(d)`, `d` a cocharacter of `T`,
containing `(G^σ)° ∩ P_G(c)` contains `P_G(c)`, and likewise for `-c`. Then `(G^σ)°` is reductive. -/
theorem isReductive_fixedIdentity_of_regular (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hT : IsMaxTorusIdeal k A I) (σ : A →ₐc[k] A) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hc : CocharFactorsThrough I c)
    (hreg : IsRegularCochar I hT.isTorus (cocharLatticeOf I c hc)) (hσ : ∀ s : kˣ, pullPts σ k (cocharEval (k := k) c s) = cocharEval (k := k) c s)
    (hbig : ∀ (d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hd : CocharFactorsThrough I d),
      (∀ u, KillsIdeal k A (fixedIdentityIdeal σ) u → u ∈ parSubgroup k k c → u ∈ parSubgroup k k d) →
      ∀ α ∈ rootSet I hT.isTorus, 0 ≤ cocharLatticeOf I c hc α → 0 ≤ cocharLatticeOf I d hd α)
    (hbig' : ∀ (d : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (hd : CocharFactorsThrough I d),
      (∀ u, KillsIdeal k A (fixedIdentityIdeal σ) u → u ∈ parSubgroup k k c.neg → u ∈ parSubgroup k k d) →
      ∀ α ∈ rootSet I hT.isTorus, cocharLatticeOf I c hc α ≤ 0 → 0 ≤ cocharLatticeOf I d hd α) :
    IsReductive k ((Spec ↧(A ⧸ fixedIdentityIdeal σ)).asOver (Spec ↧k)) := by
  have hL := dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hreg
  have hcn : CocharFactorsThrough I c.neg := hc.neg
  have hn : ∀ α, cocharLatticeOf I c.neg hcn α = -cocharLatticeOf I c hc α := fun α => by rw [cocharLatticeOf_neg I c hc]
  refine isReductive_fixedIdentity_of_opposite σ c (isTorus_quotient_of_eq hL.symm hT.isTorus) fun u hu =>
    ⟨fixedRadical_mem_parSubgroup hred hT σ c hc hreg hσ hbig hu,
      fixedRadical_mem_parSubgroup hred hT σ c.neg hcn (fun α hα h => hreg α hα (by rw [hn] at h; omega))
        (fun s => by rw [cocharEval_neg, map_inv, hσ]) (fun d hd h α hα h0 => hbig' d hd h α hα (by rw [hn] at h0; omega)) hu⟩

end

end GroupScheme
end AlgebraicGeometry
