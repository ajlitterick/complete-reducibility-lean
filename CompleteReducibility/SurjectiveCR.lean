import CompleteReducibility.BialgEquivTransportCR
import CompleteReducibility.LeviConjugate
import AlgGroups.Structure.Dynamic.OpenCell
import AlgGroups.Structure.SimpleFactors.Projection

/-!
# Complete reducibility and surjective homomorphisms

Let `π : G = Spec A → G' = Spec B` be a surjective homomorphism of connected groups over `k = k̄` (the comorphism
`f : B → A` is injective), let `λ` be a cocharacter of `G` and `λ' = π ∘ λ`.

* `exists_uniSubgroup_kPointsPullHom_eq`: `π(U_λ(k)) = U_{λ'}(k)`. (The open cell of `G'` for `λ'` is open and that of `G` is dense.)
* `exists_conj_le_leviSubgroup_of_map`: if `G'` is reductive, `ker π ∩ U_λ = 1`, `X ≤ P_λ(k)` and `π(X)` is `G'`-completely
  reducible, then `u⁻¹ X u ≤ L_λ(k)` for some `u ∈ U_λ(k)`.
* `isGCompletelyReducible_of_map_of_finite_ker`: if moreover the kernel is finite on `k`-points then `X` is `G`-completely reducible as soon
  as `π(X)` is `G'`-completely reducible.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- The cocharacter `π ∘ λ` of `Spec B`, for `f : B → A` the comorphism of `π`. -/
noncomputable abbrev cocharPush (f : B →ₐc[k] A) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    Cocharacter k ((Spec ↧B).asOver (Spec ↧k)) := Cocharacter.map k (ofBialgHom f) c

omit [IsAlgClosed k] in
lemma cocharAlg_cocharPush (f : B →ₐc[k] A) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (b : B) :
    cocharAlg k (cocharPush f c) b = cocharAlg k c (f b) := AlgHom.congr_fun (cocharAlg_map f c) b

omit [IsAlgClosed k] in
lemma cocharPush_neg (f : B →ₐc[k] A) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    cocharPush f c.neg = (cocharPush f c).neg :=
  Cocharacter.ext _ (Category.assoc _ _ _)

omit [IsAlgClosed k] in
lemma kPointsPullHom_mem_parSubgroup_cocharPush (f : B →ₐc[k] A) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ parSubgroup k k c) : kPointsPullHom (k := k) f g ∈ parSubgroup k k (cocharPush f c) :=
  pullPts_mem_parSubgroup_of_bialgHom f c _ (cocharAlg_cocharPush f c) hg

omit [IsAlgClosed k] in
lemma kPointsPullHom_mem_leviSubgroup_cocharPush (f : B →ₐc[k] A) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ leviSubgroup k k c) : kPointsPullHom (k := k) f g ∈ leviSubgroup k k (cocharPush f c) :=
  pullPts_mem_leviSubgroup_of_bialgHom f c _ (cocharAlg_cocharPush f c) hg

omit [IsAlgClosed k] in
lemma kPointsPullHom_mem_uniSubgroup_cocharPush (f : B →ₐc[k] A) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    {g : WithConv (A →ₐ[k] k)} (hg : g ∈ uniSubgroup k k c) : kPointsPullHom (k := k) f g ∈ uniSubgroup k k (cocharPush f c) := by
  obtain ⟨ψ, hψ, hψg⟩ := hg
  refine ⟨pullPts f _ ψ, ?_, ?_⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker] at hψ ⊢
    rw [convPost_pullPts, hψ, map_one]
  · exact (convPost_pullPts f _ ψ).trans ((congrArg _ hψg).trans
      (orbitHom_pullPts_of_bialgHom f c _ (cocharAlg_cocharPush f c) k g).symm)

omit [IsAlgClosed k] in
/-- For a closed subgroup `Spec A ≤ Spec B` (`f` surjective) one has `P_λ(A) = P_{λ'}(B) ∩ A` on points. -/
lemma kPointsPullHom_mem_parSubgroup_cocharPush_iff (f : B →ₐc[k] A) (hf : Function.Surjective f) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (g : WithConv (A →ₐ[k] k)) : kPointsPullHom (k := k) f g ∈ parSubgroup k k (cocharPush f c) ↔ g ∈ parSubgroup k k c := by
  refine ⟨fun h => ?_, kPointsPullHom_mem_parSubgroup_cocharPush f c⟩
  rw [mem_parSubgroup_iff_negSucc] at h ⊢
  intro a n
  obtain ⟨b, rfl⟩ := hf a
  rw [← h b n]
  exact congrArg (fun x : WithConv (B →ₐ[k] GmHopf k) => (x.ofConv b).coeff (Int.negSucc n))
    (orbitHom_pullPts_of_bialgHom f c _ (cocharAlg_cocharPush f c) k g).symm

omit [IsAlgClosed k] in
/-- The same for the Levi subgroups. -/
lemma kPointsPullHom_mem_leviSubgroup_cocharPush_iff (f : B →ₐc[k] A) (hf : Function.Surjective f) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (g : WithConv (A →ₐ[k] k)) : kPointsPullHom (k := k) f g ∈ leviSubgroup k k (cocharPush f c) ↔ g ∈ leviSubgroup k k c := by
  refine ⟨fun h => ?_, kPointsPullHom_mem_leviSubgroup_cocharPush f c⟩
  have h1 : orbitHom k k (cocharPush f c) (pullPts f k g) = convPost k B (laurentConst k k) (pullPts f k g) := h
  rw [orbitHom_pullPts_of_bialgHom f c _ (cocharAlg_cocharPush f c), convPost_pullPts] at h1
  change orbitHom k k c g = convPost k A (laurentConst k k) g
  apply WithConv.ofConv_injective; apply AlgHom.ext; intro a
  obtain ⟨b, rfl⟩ := hf a
  exact congrArg (fun x : WithConv (B →ₐ[k] GmHopf k) => x.ofConv b) h1

/-- **A surjective homomorphism of connected groups maps `U_λ` onto `U_{π ∘ λ}`.** -/
theorem exists_uniSubgroup_kPointsPullHom_eq [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k B] [IsDomain B]
    (f : B →ₐc[k] A) (hf : Function.Injective f) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) {v : WithConv (B →ₐ[k] k)}
    (hv : v ∈ uniSubgroup k k (cocharPush f c)) : ∃ u ∈ uniSubgroup k k c, kPointsPullHom (k := k) f u = v := by
  set c' := cocharPush f c with hc'
  have ftA : Algebra.FiniteType k (A ⧸ dynamicUnipotentIdeal k A c) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have ftB : Algebra.FiniteType k (B ⧸ dynamicUnipotentIdeal k B c') :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
  have hdA : IsDomain (A ⧸ dynamicUnipotentIdeal k A c) := isDomain_dynamicUnipotent c
  have hle : ∀ b ∈ dynamicUnipotentIdeal k B c', f b ∈ dynamicUnipotentIdeal k A c := by
    intro b hb
    by_contra hne
    have hne' : Ideal.Quotient.mk (dynamicUnipotentIdeal k A c) (f b) ≠ 0 := fun h => hne (Ideal.Quotient.eq_zero_iff_mem.mp h)
    obtain ⟨χ, hχ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) hne'
    let x := WithConv.toConv χ
    have hx := (killsIdeal_unipotent_iff k _).mp (killsIdeal_kPointsPullHom_mk (dynamicUnipotentIdeal k A c) x)
    exact hχ ((killsIdeal_unipotent_iff k _).mpr (kPointsPullHom_mem_uniSubgroup_cocharPush f c hx) b hb)
  have hinj : ∀ b, f b ∈ dynamicUnipotentIdeal k A c → b ∈ dynamicUnipotentIdeal k B c' := by
    intro b hb
    by_contra hne
    rw [← Cocharacter.neg_neg_eq c'] at hne
    obtain ⟨b₁, hb₁, h⟩ := exists_ne_zero_of_notMem_dynamicUnipotentIdeal_neg c'.neg hne
    refine hb₁ (hf ((eq_zero_of_forall_cell c.neg fun u p hu hp => ?_).trans (map_zero f).symm))
    rw [Cocharacter.neg_neg_eq] at hu
    have hp' := (killsIdeal_parabolic_iff k p).mp hp
    have h1 := h (kPointsPullHom (k := k) f u) (kPointsPullHom (k := k) f p) ?_ ?_ (hu _ hb)
    · rw [← map_mul] at h1; exact h1
    · rw [Cocharacter.neg_neg_eq]
      exact (killsIdeal_unipotent_iff k _).mpr (kPointsPullHom_mem_uniSubgroup_cocharPush f c ((killsIdeal_unipotent_iff k u).mp hu))
    · refine (killsIdeal_parabolic_iff k _).mpr ?_
      rw [hc', ← cocharPush_neg]
      exact kPointsPullHom_mem_parSubgroup_cocharPush f c.neg hp'
  let g : (B ⧸ dynamicUnipotentIdeal k B c') →ₐc[k] A ⧸ dynamicUnipotentIdeal k A c :=
    quotLiftBialgHom _ ((Bialgebra.Quotient.mkBialgHom (R := k) (dynamicUnipotentIdeal k A c)).comp f)
      fun b hb => Ideal.Quotient.eq_zero_iff_mem.mpr (hle b hb)
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hinj b (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  obtain ⟨w, hw⟩ := exists_kPointsPullHom_mk_eq _ ((killsIdeal_unipotent_iff k v).mpr hv)
  obtain ⟨z, rfl⟩ := kPointsPullHom_surjective_of_injective g hg w
  exact ⟨kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) (dynamicUnipotentIdeal k A c)) z,
    (killsIdeal_unipotent_iff k _).mp (killsIdeal_kPointsPullHom_mk _ z), hw⟩

/-- **Lifting a Levi subgroup along a surjection.** Let `π : G → G'` be a surjective homomorphism of connected groups with `G'` reductive, and
let `λ` be a cocharacter of `G` with `ker π ∩ U_λ(k) = 1`. If `X ≤ P_λ(k)` and `π(X)` is `G'`-completely reducible, then
`u⁻¹ X u ≤ L_λ(k)` for some `u ∈ U_λ(k)`. -/
theorem exists_conj_le_leviSubgroup_of_map [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k B] [IsDomain B]
    (hred : IsReductive k ((Spec ↧B).asOver (Spec ↧k)))
    (f : B →ₐc[k] A) (hf : Function.Injective f) (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))
    (hker : ∀ u ∈ uniSubgroup k k c, kPointsPullHom (k := k) f u = 1 → u = 1)
    {X : Subgroup (WithConv (A →ₐ[k] k))} (hX : X ≤ parSubgroup k k c)
    (hcr : IsGCompletelyReducible k B
      ((X.map (kPointsPullHom (k := k) f)).map (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom)) :
    ∃ u ∈ uniSubgroup k k c, ∀ x ∈ X, u⁻¹ * x * u ∈ leviSubgroup k k c := by
  obtain ⟨v, hv, hvX⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred (cocharPush f c)
    (Y := X.map (kPointsPullHom (k := k) f)) (by rintro _ ⟨x, hx, rfl⟩; exact kPointsPullHom_mem_parSubgroup_cocharPush f c (hX hx)) hcr
  obtain ⟨u, hu, rfl⟩ := exists_uniSubgroup_kPointsPullHom_eq f hf c hv
  have huP : u ∈ parSubgroup k k c := (mem_parSubgroup_iff k k c u).mpr ((mem_uniSubgroup_iff k k c u).mp hu).1
  refine ⟨u, hu, fun x hx => ?_⟩
  have hy : u⁻¹ * x * u ∈ parSubgroup k k c := mul_mem (mul_mem (inv_mem huP) (hX hx)) huP
  obtain ⟨l, w, hl, hw, hlw⟩ := exists_levi_mul_unipotent c ((killsIdeal_parabolic_iff k _).mpr hy)
  rw [killsIdeal_levi_iff] at hl
  rw [killsIdeal_unipotent_iff] at hw
  have h1 : kPointsPullHom (k := k) f (u⁻¹ * x * u) ∈ leviSubgroup k k (cocharPush f c) := by
    rw [map_mul, map_mul, map_inv]; exact hvX _ ⟨x, hx, rfl⟩
  rw [hlw, map_mul] at h1
  have h2 := (Subgroup.mul_mem_cancel_left _ (kPointsPullHom_mem_leviSubgroup_cocharPush f c hl)).mp h1
  have h3 := hker w hw (eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup _ h2 (kPointsPullHom_mem_uniSubgroup_cocharPush f c hw))
  rw [hlw, h3, mul_one]
  exact hl

omit [IsAlgClosed k] in
/-- If every parabolic subgroup containing `X` has a `U_λ`-conjugate of its Levi subgroup containing `X`, then `X` is completely reducible. -/
lemma isGCompletelyReducible_of_forall_conj {X : Subgroup (WithConv (A →ₐ[k] k))}
    (h : ∀ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)), X ≤ parSubgroup k k c →
      ∃ u ∈ uniSubgroup k k c, ∀ x ∈ X, u⁻¹ * x * u ∈ leviSubgroup k k c) :
    IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_unipotentConjCondition k A fun c _ hc => ?_
  set e := Spec.mapMulEquiv (R := k) (S := A) (T := k) with he
  obtain ⟨u, hu, h1⟩ := h c fun x hx => (mem_dynamicParabolic_mapMulEquiv_iff k A c x).mp (hc ⟨x, hx, rfl⟩)
  refine ⟨e u, ⟨(mem_dynamicUnipotent_mapMulEquiv_iff k A c u).mpr hu, trivial⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_dynamicLevi_conj_iff k A (e u) c (e x)).mpr ?_
  rw [← map_inv, ← map_mul, ← map_mul]
  exact (mem_dynamicLevi_mapMulEquiv_iff k A c _).mpr (h1 x hx)

/-- A finite normal subgroup of the `k`-points of a connected group is central. -/
lemma commute_of_mem_finite_normal [Algebra.FiniteType k A] [IsDomain A] {N : Subgroup (WithConv (A →ₐ[k] k))} (hN : N.Normal)
    (hfin : (N : Set (WithConv (A →ₐ[k] k))).Finite) {n : WithConv (A →ₐ[k] k)} (hn : n ∈ N) (g : WithConv (A →ₐ[k] k)) : Commute n g := by
  refine commute_of_mem_killSubgroup_closureIdentityIdeal (Γ := N) (Δ := ⊤) hfin (fun a ha b _ => ?_) hn ?_
  · rw [mul_assoc, mul_assoc, ← mul_assoc b]
    exact mul_mem ha (hN.conj_mem _ (inv_mem ha) b)
  · have h0 : closureIdentityIdeal (⊤ : Subgroup (WithConv (A →ₐ[k] k))) ≤ ⊥ := by
      have : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
      refine closureIdentityIdeal_le ⊤ ⊥ (fun a ha => ?_) (fun a ha => by rw [(Submodule.mem_bot A).mp ha, map_zero])
      by_contra h
      obtain ⟨χ, hχ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) (a := a) h
      exact hχ ((mem_vanishingIdeal_iff k A ⊤ a).mp ha (WithConv.toConv χ) trivial)
    refine (mem_killSubgroup_iff _ _).mpr fun a ha => ?_
    rw [(Submodule.mem_bot A).mp (h0 ha), map_zero]

/-- **Complete reducibility lifts along an isogeny.** Let `π : G → G'` be a surjective homomorphism of connected groups, with `G'` reductive and
`ker π` finite on `k`-points. If `π(X)` is `G'`-completely reducible then `X` is `G`-completely reducible. This is part of
Bate–Martin–Röhrle 2008, Lemma 2.7(ii)(b). -/
theorem isGCompletelyReducible_of_map_of_finite_ker [Algebra.FiniteType k A] [IsDomain A] [Algebra.FiniteType k B] [IsDomain B]
    (hred : IsReductive k ((Spec ↧B).asOver (Spec ↧k)))
    (f : B →ₐc[k] A) (hf : Function.Injective f)
    (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A →ₐ[k] k))).Finite) {X : Subgroup (WithConv (A →ₐ[k] k))}
    (hcr : IsGCompletelyReducible k B
      ((X.map (kPointsPullHom (k := k) f)).map (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_forall_conj fun c hc =>
    exists_conj_le_leviSubgroup_of_map hred f hf c (fun u hu h1 => ?_) hc hcr
  refine eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c ?_ hu
  rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_iff_commute]
  exact fun lam => (commute_of_mem_finite_normal (MonoidHom.normal_ker _) hfin (MonoidHom.mem_ker.mpr h1) _).eq.symm

end GroupScheme
end AlgebraicGeometry
