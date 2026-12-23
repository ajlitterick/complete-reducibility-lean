import AlgGroups.Structure.CentreQuotient
import AlgGroups.Structure.Isogeny.Cocharacters
import CompleteReducibility.CitedEpiCR
import CompleteReducibility.CitedIsogenyCR
import CompleteReducibility.SurjectiveCR

/-!
# Complete reducibility under epimorphisms with central kernel

Let `π : G = Spec A → G' = Spec B` be a surjective homomorphism of connected reductive groups over `k = k̄` whose kernel is central (on `k`-points).
Examples are isogenies, separable or not, and quotients by central tori. A subgroup `X ≤ G(k)` is `G`-completely reducible iff `π(X)` is
`G'`-completely reducible. This is part of Bate–Martin–Röhrle, *Complete reducibility and commuting subgroups*, J. reine angew. Math. 621 (2008),
Lemma 2.7(ii)(b), for connected groups.

* `isGCompletelyReducible_map_iff_of_central_ker`, `isGCompletelyReducible_comap_iff_of_central_ker`: the equivalences for `π(X)` and `π⁻¹(Y)`.
* `isGCompletelyReducible_map_iff_of_finite_ker`: the case of an isogeny.
* `gcrUnderNonDegenerateEpi`, `gcrUnderCentralIsogeny`: the named propositions `GCRUnderNonDegenerateEpi k` and `GCRUnderCentralIsogeny k` hold.
* `exists_cochar_lift_of_central_ker`: a multiple of a cocharacter of `G'` lifts to `G`.
* `mem_parSubgroup_iff_of_central_ker`: `π⁻¹(P_{π ∘ c}) = P_c`.

One direction is `exists_conj_le_leviSubgroup_of_map`. For the other, if `π(X) ≤ P_{c'}` then a multiple of `c'` lifts to a cocharacter `c` of `G`,
and `X ≤ π⁻¹(P_{c'}) = P_c`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

open CentreQuotient

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]

/-- **Cocharacters lift along a surjection with central kernel, up to a multiple.** Let `π : G → G'` be a surjective homomorphism of connected
groups with central kernel, `G` reductive, and `c'` a cocharacter of `G'`. Then `π(c(t)) = c'(t)ⁿ` for some cocharacter `c` of `G` and some `n ≥ 1`.
(The case where the kernel is the whole centre is `CentreQuotient.levi_lift`.) -/
theorem exists_cochar_lift_of_central_ker [IsDomain A] [IsDomain B]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (φ : B →ₐc[k] A)
    (hs : Function.Surjective (kPointsPullHom φ))
    (hker : ∀ g, kPointsPullHom φ g = 1 → g ∈ Subgroup.center (WithConv (A →ₐ[k] k)))
    (c' : Cocharacter k ((Spec ↧B).asOver (Spec ↧k))) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
      ∀ t, kPointsPullHom φ (cocharEval c t) = cocharEval c' t ^ n := by
  obtain ⟨T', hT', hle⟩ := IsLeviIdeal.exists_isMaxTorusIdeal_le (k := k) (A := B) ⟨c', rfl⟩
  have hc' := cocharFactorsThrough_of_dynamicLeviIdeal_le c' hT' hle
  have := hT'.isHopfIdeal
  have := hT'.isDomain
  obtain ⟨IT, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have := hT.isHopfIdeal
  have := hT.isDomain
  let f : B →ₐc[k] (A ⧸ IT) := (Bialgebra.Quotient.mkBialgHom IT).comp φ
  obtain ⟨IS, hISdef⟩ : ∃ IS, IS = RingHom.ker f.toAlgHom.toRingHom := ⟨_, rfl⟩
  have hISh : IS.IsHopfIdeal k := by rw [hISdef]; infer_instance
  have hISp : IS.IsPrime := by rw [hISdef]; exact RingHom.ker_isPrime _
  have hISd : IsDomain (B ⧸ IS) := (Ideal.Quotient.isDomain_iff_prime _).2 hISp
  have hIS : ∀ b, b ∈ IS ↔ φ b ∈ IT := fun b => by
    rw [hISdef, RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem (I := IT)]; rfl
  have hpt : ∀ y : WithConv (B →ₐ[k] k), KillsIdeal k B IS y →
      ∃ x, KillsIdeal k A IT x ∧ kPointsPullHom φ x = y := by
    intro y hy
    obtain ⟨g, hg⟩ := exists_kPointsPullHom_eq_of_killsIdeal_ker f (x := y) (by rw [hISdef] at hy; exact hy)
    exact ⟨_, killsIdeal_kPointsPullHom_mk IT g, hg⟩
  have hpt' : ∀ x, KillsIdeal k A IT x → KillsIdeal k B IS (kPointsPullHom φ x) :=
    fun x hx b hb => hx _ ((hIS b).1 hb)
  have hS : IsTorus k ((Spec ↧(B ⧸ IS)).asOver (Spec ↧k)) := by
    rw [isTorus_iff_isSplitTorus_of_isAlgClosed]
    apply isSplitTorus_of_comm_connected_semisimple
    · intro g h
      obtain ⟨x, hx, hx'⟩ := hpt _ (killsIdeal_kPointsPullHom_mk IS g)
      obtain ⟨y, hy, hy'⟩ := hpt _ (killsIdeal_kPointsPullHom_mk IS h)
      apply kPointsPullHom_mk_injective IS
      rw [map_mul, map_mul, ← hx', ← hy', ← map_mul, ← map_mul,
        mul_comm_of_killsIdeal_isTorus IT hT.isTorus hx hy]
    · intro g
      obtain ⟨x, hx, hx'⟩ := hpt _ (killsIdeal_kPointsPullHom_mk IS g)
      refine isSemisimplePoint_of_kPointsPullHom (Bialgebra.Quotient.mkBialgHom IS)
        Ideal.Quotient.mk_surjective ?_
      rw [← hx']
      exact isSemisimplePoint_kPointsPullHom φ (isSemisimplePoint_of_killsIdeal_isTorus IT hT.isTorus hx)
  obtain ⟨I1, h1h, h1d, h1T, h1le, h1max⟩ := exists_maximalTorus_le IS hS
  obtain ⟨g, hg⟩ := maximalTori_conjugate I1 h1T h1max T' hT'.isTorus hT'.forall_eq
  have hkc := (conj_hopfIdeal_properties (k := k) g T').choose_spec.2.2.1
  rw [hg] at hkc
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = cocharConj g c' := ⟨_, rfl⟩
  have hc1e : ∀ t, cocharEval c1 t = g * cocharEval c' t * g⁻¹ := fun t => by
    rw [hc1, cocharEval_cocharConj]
  have hc1k : ∀ t, KillsIdeal k B I1 (cocharEval c1 t) := fun t => by
    rw [hkc, hc1e]
    have e : g⁻¹ * (g * cocharEval c' t * g⁻¹) * g = cocharEval c' t := by group
    rw [e]
    exact (cocharFactorsThrough_iff_forall_cocharEval _ _).1 hc' t
  obtain ⟨r, ⟨eD⟩⟩ := isTorus_iff_exists_bialgEquiv.1 hT.isTorus
  obtain ⟨m, hm, hmc⟩ := exists_pow_central IT eD
  have hpow : ∀ y : WithConv (B →ₐ[k] k), KillsIdeal k B I1 y → KillsIdeal k B IS (y ^ m) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hs y
    have hnorm : ∀ x' : WithConv (A →ₐ[k] k), KillsIdeal k B I1 (kPointsPullHom φ x') →
        ∀ h, KillsIdeal k A IT h → KillsIdeal k A IT (x' * h * x'⁻¹) := by
      intro x' hx' h hh
      have hh' : KillsIdeal k B I1 (kPointsPullHom φ h) := fun b hb => hpt' h hh b (h1le hb)
      have hcm := mul_comm_of_killsIdeal_isTorus I1 h1T hx' hh'
      have hz : x' * h * x'⁻¹ * h⁻¹ ∈ Subgroup.center (WithConv (A →ₐ[k] k)) := by
        refine hker _ ?_
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hcm]; group
      have := mul_mem ((mem_killSubgroup_iff IT _).2 (center_mem_torus hred IT hT _ hz))
        ((mem_killSubgroup_iff IT _).2 hh)
      rw [mem_killSubgroup_iff] at this
      simpa using this
    have hxi : KillsIdeal k B I1 (kPointsPullHom φ x⁻¹) := by
      rw [map_inv, ← mem_killSubgroup_iff]
      exact inv_mem ((mem_killSubgroup_iff _ _).2 hy)
    have h3 := hmc x (fun h hh => ⟨hnorm x hy h hh, by simpa using hnorm x⁻¹ hxi h hh⟩)
    have h4 := (centralizer_maximalTorus_kPoints_eq_self hred IT hT.isTorus hT.forall_eq (x ^ m)).1 h3
    rw [← map_pow]
    exact hpt' _ h4
  obtain ⟨c2, hc2⟩ := cochar_mult I1 h1T c1
    ((cocharFactorsThrough_iff_forall_cocharEval _ _).2 hc1k) m
  have hc2k : CocharFactorsThrough IS c2 := by
    rw [cocharFactorsThrough_iff_forall_cocharEval]
    intro t
    rw [hc2]
    exact hpow _ (hc1k t)
  obtain ⟨n, hn, c, hc⟩ := lift_torus φ IT hT.isTorus IS hIS hS c2 hc2k
  obtain ⟨g₀, hg₀⟩ := hs g
  refine ⟨m * n, Nat.mul_pos hm hn, cocharConj g₀⁻¹ c, fun t => ?_⟩
  have hgi : kPointsPullHom φ g₀⁻¹ = g⁻¹ := by rw [map_inv, hg₀]
  rw [cocharEval_cocharConj, map_mul, map_mul, map_inv (kPointsPullHom φ) g₀⁻¹, hgi, hc, hc2, hc1e,
    conj_pow, conj_pow, pow_mul]
  group

section Main

variable [IsDomain A] [IsDomain B] (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (f : B →ₐc[k] A) (hf : Function.Injective f)
  (hker : ∀ g, kPointsPullHom f g = 1 → g ∈ Subgroup.center (WithConv (A →ₐ[k] k)))

omit [Algebra.FiniteType k B] [IsDomain B] in
include hred hker in
/-- `π⁻¹(L_{π ∘ c}) = L_c`. -/
theorem mem_leviSubgroup_iff_of_central_ker (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (x : WithConv (A →ₐ[k] k)) :
    kPointsPullHom (k := k) f x ∈ leviSubgroup k k (cocharPush f c) ↔ x ∈ leviSubgroup k k c := by
  refine ⟨fun h => ?_, kPointsPullHom_mem_leviSubgroup_cocharPush f c⟩
  rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_iff_commute] at h ⊢
  refine commute_of_commute_mod_center hred c x fun t => hker _ ?_
  have ht : cocharEval (k := k) (cocharPush f c) t = kPointsPullHom f (cocharEval c t) := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
    change laurentEvalT k t (cocharAlg k (cocharPush f c) b) = laurentEvalT k t (cocharAlg k c (f b))
    rw [cocharAlg_cocharPush]
  have h1 := h t
  rw [ht] at h1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← h1]
  group

include hred hf hker in
/-- `π⁻¹(P_{π ∘ c}) = P_c`. -/
theorem mem_parSubgroup_iff_of_central_ker (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) (x : WithConv (A →ₐ[k] k)) :
    kPointsPullHom (k := k) f x ∈ parSubgroup k k (cocharPush f c) ↔ x ∈ parSubgroup k k c := by
  refine ⟨fun h => ?_, kPointsPullHom_mem_parSubgroup_cocharPush f c⟩
  obtain ⟨l', v', hl', hv', hx⟩ := exists_levi_mul_unipotent _ ((killsIdeal_parabolic_iff k _).mpr h)
  rw [killsIdeal_levi_iff] at hl'
  rw [killsIdeal_unipotent_iff] at hv'
  obtain ⟨v, hv, rfl⟩ := exists_uniSubgroup_kPointsPullHom_eq f hf c hv'
  have hl : x * v⁻¹ ∈ leviSubgroup k k c := by
    rw [← mem_leviSubgroup_iff_of_central_ker hred f hker, map_mul, map_inv, hx, mul_inv_cancel_right]
    exact hl'
  have h1 := mul_mem ((killsIdeal_parabolic_iff k _).mp (killsIdeal_parabolic_of_levi c ((killsIdeal_levi_iff k _).mpr hl)))
    ((killsIdeal_parabolic_iff k _).mp (killsIdeal_parabolic_of_unipotent c ((killsIdeal_unipotent_iff k _).mpr hv)))
  rwa [inv_mul_cancel_right] at h1

include hred hf hker in
/-- **Complete reducibility under an epimorphism with central kernel** (Bate–Martin–Röhrle 2008, Lemma 2.7(ii)(b), for connected groups). Let
`π : G → G'` be a surjective homomorphism of connected reductive groups with central kernel. A subgroup `X ≤ G(k)` is `G`-completely reducible iff
`π(X)` is `G'`-completely reducible. -/
theorem isGCompletelyReducible_map_iff_of_central_ker (hred' : IsReductive k ((Spec ↧B).asOver (Spec ↧k)))
    (X : Subgroup (WithConv (A →ₐ[k] k))) :
    IsGCompletelyReducible k B ((X.map (kPointsPullHom (k := k) f)).map (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  constructor
  · intro h
    refine isGCompletelyReducible_of_forall_conj fun c hc =>
      exists_conj_le_leviSubgroup_of_map hred' f hf c (fun u hu h1 => ?_) hc h
    refine eq_one_of_mem_leviSubgroup_of_mem_uniSubgroup c ?_ hu
    rw [← killsIdeal_levi_iff, killsIdeal_dynamicLeviIdeal_iff_commute]
    exact fun t => Subgroup.mem_center_iff.mp (hker u h1) _
  · intro h
    refine isGCompletelyReducible_of_forall_conj fun c' hc' => ?_
    obtain ⟨n, hn, c, hc⟩ := exists_cochar_lift_of_central_ker hred f (kPointsPullHom_surjective_of_injective f hf) hker c'
    have hpow : IsCocharPow (cocharPush f c) c' n := fun t => by
      rw [cocharEval_pow, ← hc]
      apply WithConv.ofConv_injective; apply AlgHom.ext; intro b
      change laurentEvalT k t (cocharAlg k (cocharPush f c) b) = laurentEvalT k t (cocharAlg k c (f b))
      rw [cocharAlg_cocharPush]
    have hXc : X ≤ parSubgroup k k c := fun x hx => by
      rw [← mem_parSubgroup_iff_of_central_ker hred f hf hker, hpow.mem_parSubgroup_iff hn]
      exact hc' ⟨x, hx, rfl⟩
    obtain ⟨u, hu, huX⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred c hXc h
    have huP : kPointsPullHom (k := k) f u ∈ parSubgroup k k c' := by
      rw [← hpow.mem_parSubgroup_iff hn]
      exact kPointsPullHom_mem_parSubgroup_cocharPush f c
        ((killsIdeal_parabolic_iff k _).mp (killsIdeal_parabolic_of_unipotent c ((killsIdeal_unipotent_iff k _).mpr hu)))
    -- replace `π(u)` by its `U_{c'}`-component
    obtain ⟨l, v, hl, hv, hlv⟩ := exists_levi_mul_unipotent c' ((killsIdeal_parabolic_iff k _).mpr (inv_mem huP))
    rw [killsIdeal_levi_iff] at hl
    rw [killsIdeal_unipotent_iff] at hv
    refine ⟨v⁻¹, inv_mem hv, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 := kPointsPullHom_mem_leviSubgroup_cocharPush f c (huX x hx)
    rw [hpow.leviSubgroup_eq hn, map_mul, map_mul, map_inv] at h1
    have h2 := mul_mem (mul_mem (inv_mem hl) h1) hl
    have h3 : kPointsPullHom (k := k) f u = (l * v)⁻¹ := by rw [← hlv, inv_inv]
    rw [h3] at h2
    rwa [show l⁻¹ * ((l * v)⁻¹⁻¹ * kPointsPullHom f x * (l * v)⁻¹) * l = v⁻¹⁻¹ * kPointsPullHom f x * v⁻¹ by group] at h2

include hred hf hker in
/-- The inverse image `π⁻¹(Y)` is `G`-completely reducible iff `Y ≤ G'(k)` is `G'`-completely reducible. -/
theorem isGCompletelyReducible_comap_iff_of_central_ker (hred' : IsReductive k ((Spec ↧B).asOver (Spec ↧k)))
    (Y : Subgroup (WithConv (B →ₐ[k] k))) :
    IsGCompletelyReducible k B (Y.map (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k A
        ((Y.comap (kPointsPullHom (k := k) f)).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  rw [← isGCompletelyReducible_map_iff_of_central_ker hred f hf hker hred',
    Subgroup.map_comap_eq_self_of_surjective (kPointsPullHom_surjective_of_injective f hf)]

include hred hf in
/-- **Complete reducibility under an isogeny.** The kernel is assumed finite on `k`-points; it is then central. The isogeny may be inseparable. -/
theorem isGCompletelyReducible_map_iff_of_finite_ker (hfin : ((kPointsPullHom (k := k) f).ker : Set (WithConv (A →ₐ[k] k))).Finite)
    (hred' : IsReductive k ((Spec ↧B).asOver (Spec ↧k))) (X : Subgroup (WithConv (A →ₐ[k] k))) :
    IsGCompletelyReducible k B ((X.map (kPointsPullHom (k := k) f)).map (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) :=
  isGCompletelyReducible_map_iff_of_central_ker hred f hf (fun _ hg => Subgroup.mem_center_iff.mpr fun x =>
    (commute_of_mem_finite_normal (MonoidHom.normal_ker _) hfin (MonoidHom.mem_ker.mpr hg) x).eq.symm) hred' X

end Main

/-- The named proposition `GCRUnderNonDegenerateEpi k` holds, so it can always be discharged. -/
theorem gcrUnderNonDegenerateEpi (k : Type u) [Field k] [IsAlgClosed k] : GCRUnderNonDegenerateEpi k := by
  intro A₂ _ _ _ _ A₁ _ _ _ _ hred₂ hred₁ f hf hfin
  refine ⟨fun J₁ _ => (isGCompletelyReducible_map_iff_of_finite_ker hred₁ f hf hfin hred₂ _).symm, fun J₂ _ => ?_⟩
  rw [← isGCompletelyReducible_map_iff_of_finite_ker hred₁ f hf hfin hred₂,
    Subgroup.map_comap_eq_self_of_surjective (kPointsPullHom_surjective_of_injective f hf)]

/-- The named proposition `GCRUnderCentralIsogeny k` holds: it is the special case of `gcrUnderNonDegenerateEpi` where the source is simply
connected. -/
theorem gcrUnderCentralIsogeny (k : Type u) [Field k] [IsAlgClosed k] : GCRUnderCentralIsogeny k := by
  intro A _ _ _ _ A' _ _ _ _ hred hred' I _ _ I' _ _ hT hT' f hle h
  have hfin := finite_ker_of_algDim_eq_zero f (h.isRootIsogeny.algDim_ker
    (centralizerIdeal_maximalTorus_eq_self hred I hT.isTorus hT.forall_eq)
    (centralizerIdeal_maximalTorus_eq_self hred' I' hT'.isTorus hT'.forall_eq))
  exact gcrUnderNonDegenerateEpi k A A' hred hred' f h.2.1 hfin

end GroupScheme
end AlgebraicGeometry
