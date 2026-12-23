import ReductiveReps.HighestWeight.Casimir
import ReductiveReps.Weights.Linearise

/-!
# Rational modules of connected reductive groups in characteristic `0` are semisimple

Let `G = Spec A` be a connected reductive group over an algebraically closed field `k` of characteristic `0`.

* `IsHwModule.mem_span_of_mem_wt`: in a highest weight module the highest weight space is spanned by the generator.
* `exists_nondegenerate_traceForm`: some rational module of `G` has a nondegenerate trace form.
* `casimirScalar_ne`: the Casimir scalars of dominant weights `mu < lam` are distinct.
* `HasComplements A`: every submodule of a finite-dimensional rational module of `G(k)` has a complementary submodule.
* `hasComplements_of_charZero`: Weyl's theorem, `HasComplements A` for `G` connected reductive in characteristic `0`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct ReflectionParabolic

namespace AlgebraicGeometry
namespace GroupScheme

/-! ### A faithful module -/

/-- A finitely generated commutative Hopf algebra is a quotient of some `GLHopf k (Fin m)`. -/
theorem exists_surjective_glHopf {k : Type u} [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] :
    ∃ (m : ℕ) (f : GLHopf k (Fin m) →ₐc[k] A), Function.Surjective f := by
  classical
  obtain ⟨S, hS⟩ := (Algebra.FiniteType.out (R := k) (A := A))
  obtain ⟨W, hWfin, hSW⟩ := (regularComodule k A).exists_fg_subcomodule_containing S
  let m : ℕ := Module.finrank k W.toSubmodule
  let b : Module.Basis (Fin m) k W.toSubmodule := Module.finBasis k W.toSubmodule
  let f : GLHopf k (Fin m) →ₐc[k] A := W.toComodule.glBialgHom b
  have hsurj : Function.Surjective f := by
    have hrange : ∀ s ∈ S, s ∈ f.toAlgHom.range := by
      intro s hs
      have hWmem : ∀ w : W.toSubmodule, w.1 ∈ f.toAlgHom.range := by
        intro w
        have hbj : ∀ j : Fin m, (b j).1 ∈ f.toAlgHom.range := by
          intro j
          have hco := W.toComodule_coact (b j)
          rw [W.toComodule.coact_basis b j, map_sum] at hco
          have hlc := congrArg (TensorProduct.lid k A).toLinearMap
            (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := k) (A := A)) (b j).1)
          simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap,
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
        have hrepr : w = ∑ j : Fin m, b.repr w j • b j := (b.sum_repr w).symm
        have hw1 : w.1 = ∑ j : Fin m, b.repr w j • (b j).1 := by
          conv_lhs => rw [hrepr]
          rw [Submodule.coe_sum]
          rfl
        rw [hw1]
        exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (hbj j) _
      exact hWmem ⟨s, hSW s hs⟩
    have htop : f.toAlgHom.range = ⊤ := by
      rw [eq_top_iff, ← hS, Algebra.adjoin_le_iff]
      intro s hs
      exact hrange s hs
    intro a
    have ha : a ∈ f.toAlgHom.range := by rw [htop]; trivial
    exact ha
  exact ⟨m, f, hsurj⟩

/-! ### Complements of submodules -/

section Complements

variable {k : Type u} [Field k]

variable (A : Type u) [CommRing A] [HopfAlgebra k A]

/-- Every submodule of a finite-dimensional rational module of `G(k)`, `G = Spec A`, has a complementary submodule. -/
def HasComplements : Prop :=
  ∀ (m : ℕ) (ρ : Representation k (WithConv (A →ₐ[k] k)) (Fin m → k)), IsRational ρ →
    ∀ S : Submodule k (Fin m → k), (∀ g, ∀ w ∈ S, ρ g w ∈ S) → ∃ N : Submodule k (Fin m → k), (∀ g, ∀ w ∈ N, ρ g w ∈ N) ∧ IsCompl S N

variable {A}

/-- The same for modules which are not given with a basis. -/
theorem HasComplements.exists_isCompl (h : HasComplements (k := k) A) {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ρ : Representation k (WithConv (A →ₐ[k] k)) V} (hρ : IsRational ρ) (S : Submodule k V) (hS : ∀ g, ∀ w ∈ S, ρ g w ∈ S) :
    ∃ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) ∧ IsCompl S N := by
  let e := (Module.finBasis k V).equivFun
  let σ : Representation k (WithConv (A →ₐ[k] k)) (Fin (Module.finrank k V) → k) :=
    { toFun := fun g => e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
      map_one' := LinearMap.ext fun v => by simp
      map_mul' := fun g h => LinearMap.ext fun v => by simp [map_mul] }
  have hσ : ∀ g v, σ g (e v) = e (ρ g v) := fun g v => by
    change e (ρ g (e.symm (e v))) = _
    rw [e.symm_apply_apply]
  obtain ⟨N, hN, hc⟩ := h _ σ (hρ.of_surjective e.toLinearMap e.surjective fun g v => (hσ g v).symm) (S.map e.toLinearMap)
    (by rintro g _ ⟨w, hw, rfl⟩; exact ⟨ρ g w, hS g w hw, (hσ g w).symm⟩)
  refine ⟨N.comap e.toLinearMap, fun g w hw => ?_, ?_⟩
  · change e (ρ g w) ∈ N
    rw [← hσ]; exact hN g _ hw
  · constructor
    · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
      exact e.map_eq_zero_iff.1 (Submodule.disjoint_def.1 hc.1 (e x) ⟨x, hx, rfl⟩ hx')
    · refine codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)
      obtain ⟨_, ⟨s, hs, rfl⟩, n, hn, hsn⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ trivial : e x ∈ S.map e.toLinearMap ⊔ N)
      refine Submodule.mem_sup.2 ⟨s, hs, e.symm n, by change e (e.symm n) ∈ N; rwa [e.apply_symm_apply], e.injective ?_⟩
      rw [map_add, e.apply_symm_apply]; exact hsn

/-- If the extensions of simple modules by simple modules split then every submodule has a complement. -/
theorem exists_isCompl_of_simple_of_charZero {G : Type*} [Monoid G] (P : ∀ (V : Type u) [AddCommGroup V] [Module k V], Representation k G V → Prop)
    (hsub : ∀ (V : Type u) [AddCommGroup V] [Module k V] (ρ : Representation k G V) (U : Submodule k V) (hU : ∀ g, U ≤ U.comap (ρ g)), P V ρ →
      P U (ρ.subrepresentation U hU))
    (hquot : ∀ (V : Type u) [AddCommGroup V] [Module k V] (ρ : Representation k G V) (U : Submodule k V) (hU : ∀ g, U ≤ U.comap (ρ g)), P V ρ →
      P (V ⧸ U) (ρ.quotient U hU))
    (hext : ∀ (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) (S : Submodule k V)
      (hS : ∀ g, S ≤ S.comap (ρ g)), P V ρ → S ≠ ⊥ → S ≠ ⊤ → NoSub (ρ.subrepresentation S hS) → NoSub (ρ.quotient S hS) →
      ∃ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) ∧ IsCompl S N) (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V), P V ρ → Module.finrank k V = n →
      ∀ S : Submodule k V, (∀ g, ∀ w ∈ S, ρ g w ∈ S) → ∃ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) ∧ IsCompl S N := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ρ hρ hn S hS
  by_cases h0 : S = ⊥
  · exact ⟨⊤, fun _ _ _ => trivial, h0 ▸ isCompl_bot_top⟩
  by_cases h1 : S = ⊤
  · exact ⟨⊥, fun g w hw => by rw [(Submodule.mem_bot k).1 hw, map_zero]; exact zero_mem _, h1 ▸ isCompl_top_bot⟩
  -- complements in a proper submodule and in a proper quotient
  have ihS : ∀ (Y : Submodule k V), (∀ g, ∀ w ∈ Y, ρ g w ∈ Y) → Y ≠ ⊤ → ∀ X ≤ Y, (∀ g, ∀ w ∈ X, ρ g w ∈ X) →
      ∃ N ≤ Y, (∀ g, ∀ w ∈ N, ρ g w ∈ N) ∧ X ⊓ N = ⊥ ∧ X ⊔ N = Y := by
    intro Y hY hYt X hXY hX
    obtain ⟨N, hN, hc⟩ := ih _ (hn ▸ Submodule.finrank_lt hYt) Y (ρ.subrepresentation Y hY) (hsub V ρ Y hY hρ) rfl (X.comap Y.subtype)
      (fun g w hw => hX g _ hw)
    refine ⟨N.map Y.subtype, Submodule.map_subtype_le _ _, ?_, ?_, ?_⟩
    · rintro g _ ⟨w, hw, rfl⟩
      exact ⟨_, hN g w hw, rfl⟩
    · refine (Submodule.eq_bot_iff _).2 ?_
      rintro _ ⟨hx, w, hw, rfl⟩
      rw [Submodule.disjoint_def.1 hc.1 w hx hw, map_zero]
    · have h2 := congrArg (Submodule.map Y.subtype) hc.sup_eq_top
      rwa [Submodule.map_sup, Submodule.map_comap_subtype, inf_eq_right.2 hXY, Submodule.map_subtype_top] at h2
  have ihQ : ∀ (X : Submodule k V), (∀ g, ∀ w ∈ X, ρ g w ∈ X) → X ≠ ⊥ → ∀ Y, X ≤ Y → (∀ g, ∀ w ∈ Y, ρ g w ∈ Y) →
      ∃ N, X ≤ N ∧ (∀ g, ∀ w ∈ N, ρ g w ∈ N) ∧ Y ⊓ N = X ∧ Y ⊔ N = ⊤ := by
    intro X hX hX0 Y hXY hY
    have hlt : Module.finrank k (V ⧸ X) < n := by
      have h2 := X.finrank_quotient_add_finrank
      have h3 : 0 < Module.finrank k X := Nat.pos_of_ne_zero fun h => hX0 (Submodule.finrank_eq_zero.1 h)
      omega
    obtain ⟨N, hN, hc⟩ := ih _ hlt (V ⧸ X) (ρ.quotient X hX) (hquot V ρ X hX hρ) rfl (Y.map X.mkQ)
      (by rintro g _ ⟨w, hw, rfl⟩; exact ⟨ρ g w, hY g w hw, rfl⟩)
    have hYX : (Y.map X.mkQ).comap X.mkQ = Y := by rw [Submodule.comap_map_mkQ, sup_eq_right.2 hXY]
    refine ⟨N.comap X.mkQ, fun x hx => ?_, fun g w hw => hN g _ hw, ?_, ?_⟩
    · change X.mkQ x ∈ N
      rw [(Submodule.Quotient.mk_eq_zero X).2 hx |> fun h => (h : X.mkQ x = 0)]; exact zero_mem _
    · conv_lhs => rw [← hYX]
      rw [← Submodule.comap_inf, hc.inf_eq_bot]
      exact X.ker_mkQ
    · refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨_, ⟨y, hy, rfl⟩, z, hz, h2⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ trivial : X.mkQ x ∈ Y.map X.mkQ ⊔ N)
      refine Submodule.mem_sup.2 ⟨y, hy, x - y, ?_, by abel⟩
      change X.mkQ (x - y) ∈ N
      rwa [map_sub, ← h2, add_sub_cancel_left]
  by_cases h2 : NoSub (ρ.subrepresentation S hS)
  · by_cases h3 : NoSub (ρ.quotient S hS)
    · exact hext V ρ S hS hρ h0 h1 h2 h3
    · -- the quotient is not simple
      simp only [NoSub, not_forall, not_or] at h3
      obtain ⟨Y', hY', hYb, hYt⟩ := h3
      let Y := Y'.comap S.mkQ
      have hSY : S ≤ Y := fun x hx => by
        change S.mkQ x ∈ Y'
        rw [(Submodule.Quotient.mk_eq_zero S).2 hx |> fun h => (h : S.mkQ x = 0)]; exact zero_mem _
      have hY : ∀ g, ∀ w ∈ Y, ρ g w ∈ Y := fun g w hw => hY' g _ hw
      have hYY : Y.map S.mkQ = Y' := Submodule.map_comap_eq_of_surjective S.mkQ_surjective _
      obtain ⟨N, hNY, hN, hSN, hSN'⟩ := ihS Y hY (fun h => hYt (by rw [← hYY, h, Submodule.map_top, S.range_mkQ])) S hSY hS
      have hN0 : N ≠ ⊥ := fun h => hYb (by rw [← hYY, ← hSN', h, sup_bot_eq, Submodule.mkQ_map_self])
      obtain ⟨M, hNM, hM, hYM, hYM'⟩ := ihQ N hN hN0 Y hNY hY
      refine ⟨M, hM, disjoint_iff.2 (eq_bot_iff.2 ?_), codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
      · rw [← hSN, ← hYM]
        exact le_inf inf_le_left (le_inf (inf_le_left.trans hSY) inf_le_right)
      · rw [← hYM', ← hSN', sup_assoc, sup_eq_right.2 hNM]
  · -- the submodule is not simple
    simp only [NoSub, not_forall, not_or] at h2
    obtain ⟨X', hX', hXb, hXt⟩ := h2
    let X := X'.map S.subtype
    have hXS : X ≤ S := Submodule.map_subtype_le _ _
    have hX : ∀ g, ∀ w ∈ X, ρ g w ∈ X := by
      rintro g _ ⟨w, hw, rfl⟩
      exact ⟨_, hX' g w hw, rfl⟩
    have hX0 : X ≠ ⊥ := fun h => hXb (by
      refine (Submodule.eq_bot_iff _).2 fun w hw => S.injective_subtype ?_
      rw [map_zero]; exact (Submodule.mem_bot k).1 (h ▸ Submodule.mem_map_of_mem hw))
    obtain ⟨M, hXM, hM, hSM, hSM'⟩ := ihQ X hX hX0 S hXS hS
    have hMt : M ≠ ⊤ := fun h => hXt (by
      rw [h, inf_top_eq] at hSM
      refine Submodule.map_injective_of_injective S.injective_subtype ?_
      rw [Submodule.map_subtype_top]; exact hSM.symm)
    obtain ⟨N, hNM, hN, hXN, hXN'⟩ := ihS M hM hMt X hXM hX
    refine ⟨N, hN, disjoint_iff.2 (eq_bot_iff.2 ?_), codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
    · rw [← hXN, ← hSM]
      exact le_inf (le_inf inf_le_left (inf_le_right.trans hNM)) inf_le_right
    · rw [← hSM', ← hXN', ← sup_assoc, sup_eq_left.2 hXS]

end Complements

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hred hT).Base}

/-! ### The highest weight space -/

section HighestSpace

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- The highest weight space of a highest weight module is spanned by the generator. -/
theorem IsHwModule.mem_span_of_mem_wt (hρ : IsRational ρ) {lam : CharLattice k I} {v : V} (h : IsHwModule b ρ lam v) {s : V} (hs : s ∈ wt I ρ lam) :
    s ∈ k ∙ v := by
  obtain ⟨y, hy⟩ := exists_posOn b
  obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
  -- the sum of the lower weight spaces
  let U : Submodule k V := ⨆ ν ∈ {ν : CharLattice k I | cocharLatticeOf I c hc ν < cocharLatticeOf I c hc lam}, wt I ρ ν
  have hUl : U ⊓ wt I ρ lam = ⊥ := by
    have h1 := (iSupIndep_wt (ρ := ρ) hT.isTorus lam).symm
    refine (h1.mono_left ?_).eq_bot
    exact iSup₂_le fun ν hν => le_iSup₂_of_le ν (fun h0 => lt_irrefl _ (h0 ▸ hν : cocharLatticeOf I c hc lam < _)) le_rfl
  by_contra hsv
  have hsU : s ∉ U ⊔ k ∙ v := fun h1 => by
    obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.1 h1
    have h2 : w ∈ wt I ρ lam := by
      rw [← eq_sub_iff_add_eq] at hwz
      rw [hwz]; exact sub_mem hs ((Submodule.span_singleton_le_iff_mem _ _).2 h.mem_wt hz)
    have h3 : w = 0 := (Submodule.mem_bot k).1 (hUl ▸ ⟨hw, h2⟩)
    exact hsv (by rw [← hwz, h3, zero_add]; exact hz)
  obtain ⟨f, hfs, hf⟩ := Submodule.exists_le_ker_of_notMem hsU
  have hfU : ∀ w ∈ U, f w = 0 := fun w hw => hf (Submodule.mem_sup_left hw)
  have hfv : f v = 0 := hf (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
  -- a negative root element changes a vector of weight at most `lam` by an element of `U`
  have hneg : ∀ α (hα : α ∈ rootSet I hT.isTorus), cocharLatticeOf I c hc α < 0 → ∀ a, ∀ ν, cocharLatticeOf I c hc ν ≤ cocharLatticeOf I c hc lam →
      ∀ u ∈ wt I ρ ν, ρ (rootPt I hred hT hα a) u - u ∈ U := fun α hα hlt a ν hν u hu => by
    obtain ⟨N, X, hX⟩ := exists_rootOps hred hT hρ hα
    rw [(hX.mono (Nat.le_succ N)).rep_apply, Finset.sum_range_succ', hX.zero]
    simp only [pow_zero, one_smul, one_apply_eq_self, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ?_ (hX.mem_wt hu (n + 1))))
    change cocharLatticeOf I c hc (ν + (n + 1) • α) < _
    rw [map_add, map_nsmul, nsmul_eq_mul]
    have : ((n + 1 : ℕ) : ℤ) * cocharLatticeOf I c hc α < 0 := mul_neg_of_pos_of_neg (by positivity) hlt
    omega
  have hnegU : ∀ α (hα : α ∈ rootSet I hT.isTorus), cocharLatticeOf I c hc α < 0 → ∀ a, ∀ u ∈ U, ρ (rootPt I hred hT hα a) u ∈ U := fun α hα hlt a => by
    have : U ≤ U.comap (ρ (rootPt I hred hT hα a)) := iSup₂_le fun ν hν u hu => by
      have h1 := hneg α hα hlt a ν (le_of_lt hν) u hu
      have h2 : u ∈ U := Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν hu)
      rw [Submodule.mem_comap]
      simpa using add_mem h1 h2
    exact this
  have hcell : ∀ g, f (ρ g v) = 0 := fun g => by
    obtain ⟨F, hF⟩ := hρ f v
    suffices F = 0 by rw [hF, this, map_zero]
    refine eq_zero_of_forall_cell c fun u p hu hp => ?_
    rw [← hF]
    obtain ⟨l, x, hl, hx, rfl⟩ := exists_levi_mul_unipotent c hp
    rw [dynamicLeviIdeal_eq_of_isRegularCochar I hred hT c hc hy.isRegularCochar] at hl
    have hxv : ρ x v = v := by
      obtain ⟨N, αs, hαs, hinj, hall⟩ := exists_posRootFamily I hT c hc
      obtain ⟨a, ha, -⟩ := existsUnique_prodPt_eq I hred hT c hc αs hαs hinj hall x hx
      rw [← ha]
      refine List.prod_induction (fun g => ρ g v = v) (fun a b ha hb => ?_) (by rw [map_one]; rfl) (fun z hz => ?_)
      · rw [map_mul, mul_apply_eq_comp, hb, ha]
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
        exact h.fixed ⟨αs i, (hαs i).1⟩ ((hy.isPos_iff _).2 (hαs i).2) _
    have huv : ρ u v - v ∈ U := by
      have hc' := cocharFactorsThrough_neg I hc
      obtain ⟨N, αs, hαs, hinj, hall⟩ := exists_posRootFamily I hT c.neg hc'
      obtain ⟨a, ha, -⟩ := existsUnique_prodPt_eq I hred hT c.neg hc' αs hαs hinj hall u hu
      rw [← ha]
      refine (List.prod_induction (fun g => (∀ w ∈ U, ρ g w ∈ U) ∧ ρ g v - v ∈ U) (fun a b ha hb => ⟨fun w hw => ?_, ?_⟩)
        ⟨fun w hw => by rw [map_one]; exact hw, by rw [map_one]; simp⟩ (fun z hz => ?_)).2
      · rw [map_mul, mul_apply_eq_comp]; exact ha.1 _ (hb.1 _ hw)
      · rw [map_mul, mul_apply_eq_comp]
        have h1 := add_mem (ha.1 _ hb.2) ha.2
        rwa [map_sub, sub_add_sub_cancel] at h1
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
        have h1 := (hαs i).2
        rw [cocharLatticeOf_neg I c hc] at h1
        have h2 : cocharLatticeOf I c hc (αs i) < 0 := by change 0 < -(cocharLatticeOf I c hc (αs i)) at h1; omega
        exact ⟨hnegU _ (hαs i).1 h2 _, hneg _ (hαs i).1 h2 _ lam le_rfl v h.mem_wt⟩
    rw [map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp, hxv, h.mem_wt l hl, map_smul, map_smul]
    have h3 := hfU _ huv
    rw [map_sub, hfv, sub_zero] at h3
    rw [h3, smul_zero]
  let N : Submodule k V := ⨅ g, (LinearMap.ker f).comap (ρ g)
  have hN : ∀ w, w ∈ N ↔ ∀ g, f (ρ g w) = 0 := fun w => by simp [N, Submodule.mem_iInf]
  have h4 := h.gen N (fun g w hw => (hN _).2 fun h => by rw [← mul_apply_eq_comp, ← map_mul]; exact (hN w).1 hw _) ((hN v).2 hcell)
  have h5 := (hN s).1 (h4 ▸ trivial) 1
  rw [map_one] at h5
  exact hfs h5

end HighestSpace

/-! ### A nondegenerate trace form -/

section TraceForm

variable (hred hT) in
/-- In characteristic `0` a connected reductive group has a rational module with nondegenerate trace form, for which the numbers
`∑_ν dim(V_ν) ⟨ν, y⟩²` are positive for `y ≠ 0`. -/
theorem exists_nondegenerate_traceForm [CharZero k] (b : (reductiveRootDatum I hred hT).Base) :
    ∃ (m : ℕ) (σ : Representation k (WithConv (A →ₐ[k] k)) (Fin m → k)) (hσ : IsRational σ), hσ.traceForm.Nondegenerate ∧
      ∀ y : CocharLattice k I, y ≠ 0 → 0 < wtGram σ I y y := by
  classical
  obtain ⟨m, f, hf⟩ := exists_surjective_glHopf (k := k) A
  have hσ : IsRational (stdRep f) := isRational_stdRep f
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  -- the weights span
  have hsep : ∀ y : CocharLattice k I, (∀ ν, wt I (stdRep f) ν ≠ ⊥ → y ν = 0) → y = 0 := fun y hy => by
    obtain ⟨c, hc, rfl⟩ := exists_cocharLatticeOf_eq I hT.isTorus y
    have h1 : ∀ s : kˣ, cocharEval (k := k) c s = 1 := fun s => by
      have h2 : stdRep f (cocharEval (k := k) c s) = 1 := by
        refine LinearMap.ext fun v => ?_
        have h3 : (⊤ : Submodule k (Fin m → k)) ≤ LinearMap.ker (stdRep f (cocharEval (k := k) c s) - 1) := by
          rw [← iSup_wt_eq_top hT.isTorus hσ]
          refine iSup_le fun ν w hw => ?_
          rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, hw _ (cocharEval_kills I c hc s), torusPtChar_cocharEval I c hc]
          by_cases hν : wt I (stdRep f) ν = ⊥
          · rw [hν, Submodule.mem_bot] at hw; simp [hw]
          · rw [hy ν hν, zpow_zero, one_smul]; rfl
        exact sub_eq_zero.1 (h3 (trivial : v ∈ (⊤ : Submodule k (Fin m → k))))
      refine WithConv.ofConv_injective (AlgHom.ext fun a => ?_)
      obtain ⟨a, rfl⟩ := hf a
      have h4 : (cocharEval (k := k) c s).ofConv.comp f.toAlgHom = (1 : WithConv (A →ₐ[k] k)).ofConv.comp f.toAlgHom := by
        refine glHopf_algHom_ext k _ fun i j => ?_
        have h5 := congrFun (LinearMap.congr_fun (h2.trans (map_one (stdRep f)).symm) (Pi.single j 1)) i
        rw [stdRep_apply, stdRep_apply] at h5
        simpa [Pi.single_apply] using h5
      exact AlgHom.congr_fun h4 a
    refine AddMonoidHom.ext fun χ => ?_
    have h2 : ∀ s : kˣ, (s : k) ^ cocharLatticeOf I c hc χ = 1 := fun s => by
      rw [← torusPtChar_cocharEval I c hc s χ]
      have : ∀ (t : WithConv (A →ₐ[k] k)) (ht : ∀ a ∈ I, t.ofConv a = 0), t = 1 → torusPtChar I t ht (Multiplicative.ofAdd χ) = 1 := by
        rintro _ ht rfl
        exact (torusVal χ).map_one
      exact this _ _ (h1 s)
    have h3 := h2 (Units.mk0 2 two_ne_zero)
    rw [Units.val_mk0] at h3
    have h4 : ((2 : ℚ) ^ cocharLatticeOf I c hc χ : ℚ) = 1 := by
      have : ((((2 : ℚ) ^ cocharLatticeOf I c hc χ : ℚ)) : k) = ((1 : ℚ) : k) := by push_cast; exact h3
      exact_mod_cast this
    exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h4
  let S := (finite_weights hT (stdRep f)).toFinset
  have hS : ∀ ν, wt I (stdRep f) ν ≠ ⊥ → ν ∈ S := fun ν hν => (finite_weights hT _).mem_toFinset.2 hν
  have hnn : ∀ y : CocharLattice k I, 0 ≤ wtGram (stdRep f) I y y := fun y => by
    rw [wtGram_eq_sum S hS]
    exact Finset.sum_nonneg fun ν _ => mul_nonneg (by positivity) (mul_self_nonneg _)
  have hpos : ∀ y : CocharLattice k I, y ≠ 0 → 0 < wtGram (stdRep f) I y y := fun y hy => by
    refine lt_of_le_of_ne (hnn y) fun h0 => hy (hsep y fun ν hν => ?_)
    rw [wtGram_eq_sum S hS, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun ν _ => mul_nonneg (by positivity) (mul_self_nonneg _)] at h0
    have h1 := h0 ν (hS ν hν)
    rw [mul_eq_zero, mul_self_eq_zero] at h1
    exact h1.resolve_left fun h2 => hν (Submodule.finrank_eq_zero.1 (by exact_mod_cast h2))
  refine ⟨m, stdRep f, hσ, ?_, hpos⟩
  let B := Module.finBasis ℤ (CharLattice k I)
  refine nondegenerate_of_gram b hσ (fun i => (B.coord i).toAddMonoidHom) (Fintype.card_fin _) ?_ fun i hi h0 => ?_
  · intro h0
    have h1 : (Matrix.of fun i j => wtGram (stdRep f) I (B.coord i).toAddMonoidHom (B.coord j).toAddMonoidHom).det = 0 := by
      have h2 := Int.cast_det (R := k) (Matrix.of fun i j => wtGram (stdRep f) I (B.coord i).toAddMonoidHom (B.coord j).toAddMonoidHom)
      have h3 : (((Matrix.of fun i j => wtGram (stdRep f) I (B.coord i).toAddMonoidHom (B.coord j).toAddMonoidHom).det : ℤ) : k) = 0 := h2.trans h0
      exact_mod_cast h3
    obtain ⟨z, hz, hz0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    let y : CocharLattice k I := (∑ i, z i • B.coord i : CharLattice k I →ₗ[ℤ] ℤ).toAddMonoidHom
    have hy : ∀ ν, y ν = ∑ i, z i * B.coord i ν := fun ν => by
      change (∑ i, z i • B.coord i : CharLattice k I →ₗ[ℤ] ℤ) ν = _
      simp [LinearMap.sum_apply]
    have hy0 : y ≠ 0 := fun h => hz (funext fun j => by
      have h2 : y (B j) = 0 := by rw [h]; rfl
      rw [hy, Finset.sum_eq_single j (fun i _ hij => by simp [Finsupp.single_eq_of_ne hij]) (by simp)] at h2
      simpa using h2)
    refine (hpos y hy0).ne' ?_
    have h3 : wtGram (stdRep f) I y y = ∑ i, z i * ∑ j, wtGram (stdRep f) I (B.coord i).toAddMonoidHom (B.coord j).toAddMonoidHom * z j := by
      simp only [wtGram_eq_sum S hS, Finset.mul_sum, Finset.sum_mul]
      have h4 : ∀ ν ∈ S, (Module.finrank k (wt I (stdRep f) ν) : ℤ) * (y ν * y ν) =
          ∑ i, ∑ j, z i * ((Module.finrank k (wt I (stdRep f) ν) : ℤ) * (B.coord i ν * B.coord j ν) * z j) := fun ν _ => by
        rw [hy, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl h4, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      rfl
    rw [h3]
    exact Finset.sum_eq_zero fun i _ => by
      have := congrFun hz0 i
      rw [show (∑ j, wtGram (stdRep f) I (B.coord i).toAddMonoidHom (B.coord j).toAddMonoidHom * z j) = 0 from this, mul_zero]
  · have h1 : (weylRootDatum I hred hT).coroot i.1 ≠ 0 := fun h => by
      have := (weylRootDatum I hred hT).coroot_self i.2
      rw [h] at this; exact absurd this (by norm_num)
    exact (hpos _ h1).ne' (by exact_mod_cast h0)

end TraceForm

/-! ### Casimir scalars -/

section Scalars

/-- The elements of `posCone b` are combinations of the simple roots with coefficients in `ℕ`. -/
theorem exists_sum_nonneg_of_mem_posCone {x : CharLattice k I} (h : x ∈ posCone b) :
    ∃ n : rootSet I hT.isTorus → ℤ, (∀ i, 0 ≤ n i) ∧ x = ∑ i ∈ b.support, n i • i.1 := by
  classical
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
    · by_cases h : j = i
      · subst h; simp
      · rw [Pi.single_eq_of_ne h]
    · rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) fun h => absurd hi h, Pi.single_eq_same, one_smul]
  | zero => exact ⟨0, fun _ => le_rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, rfl⟩ := hx; obtain ⟨m', hm', rfl⟩ := hy
    exact ⟨m + m', fun i => add_nonneg (hm i) (hm' i), by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm⟩

/-- In characteristic `0` the Casimir scalars, for the trace form of a suitable module, of two dominant weights `mu < lam` are distinct. -/
theorem casimirScalar_ne [CharZero k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}
    (hρ : IsRational ρ) (hnd : hρ.traceForm.Nondegenerate) (hpos : ∀ y : CocharLattice k I, y ≠ 0 → 0 < wtGram ρ I y y)
    {mu lam : CharLattice k I} (hmu : Dominant b mu) (hlam : Dominant b lam) (h : lam - mu ∈ posCone b) (hne : mu ≠ lam) :
    casimirScalar b (hρ.isInvForm_traceForm hnd) mu ≠ casimirScalar b (hρ.isInvForm_traceForm hnd) lam := by
  intro heq
  have hB := hρ.isInvForm_traceForm hnd
  obtain ⟨n, hn0, hn⟩ := exists_sum_nonneg_of_mem_posCone h
  let T : rootSet I hT.isTorus → ℤ := fun i => wtGram ρ I ((weylRootDatum I hred hT).coroot i.1) ((weylRootDatum I hred hT).coroot i.1)
  have hT0 : ∀ i, 0 < T i := fun i => hpos _ fun h => by
    have := (weylRootDatum I hred hT).coroot_self i.2
    rw [h] at this; exact absurd this (by norm_num)
  have h1 : charForm hred hT hB (lam - mu) (lam + mu + twoRho b) = 0 := by rw [← casimirScalar_sub, heq, sub_self]
  -- `(α_i | x) = (2 / T_i) ⟨x, α_i^∨⟩`
  have key : ∀ i ∈ b.support, charForm hred hT hB i.1 (lam + mu + twoRho b) =
      (((2 * ((weylRootDatum I hred hT).coroot i.1 (lam + mu) + 2) / T i : ℚ)) : k) := fun i hi => by
    obtain ⟨γ, hγ, hγα⟩ := exists_cocharLatticeOf_eq I hT.isTorus ((weylRootDatum I hred hT).coroot i.1)
    have h2 := charForm_root_mul hB i (lam + mu + twoRho b) hγ hγα
    rw [IsRational.traceForm_apply, hρ.trace_lie_cocharDer (hT := hT) hγ hγ, hγα,
      map_add ((weylRootDatum I hred hT).coroot i.1) (lam + mu), coroot_twoRho hi] at h2
    have h3 : ((T i : ℤ) : k) ≠ 0 := by exact_mod_cast (hT0 i).ne'
    push_cast
    rw [eq_div_iff h3]
    refine h2.trans ?_
    push_cast; ring
  rw [hn, map_sum, AddMonoidHom.finsetSum_apply] at h1
  have h3 : ((∑ i ∈ b.support, (n i : ℚ) * (2 * ((weylRootDatum I hred hT).coroot i.1 (lam + mu) + 2) / T i) : ℚ) : k) = 0 := by
    rw [← h1, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_zsmul, AddMonoidHom.zsmul_apply, zsmul_eq_mul, key i hi, Rat.cast_mul, Rat.cast_intCast]
  have h4 : ∑ i ∈ b.support, (n i : ℚ) * (2 * ((weylRootDatum I hred hT).coroot i.1 (lam + mu) + 2) / T i) = 0 := by exact_mod_cast h3
  have h5 : ∀ i ∈ b.support, (0 : ℚ) < 2 * ((weylRootDatum I hred hT).coroot i.1 (lam + mu) + 2) / T i := fun i hi => by
    have h6 : (0 : ℚ) ≤ (weylRootDatum I hred hT).coroot i.1 (lam + mu) := by
      rw [map_add]; exact_mod_cast add_nonneg (hlam i hi) (hmu i hi)
    have h7 : (0 : ℚ) < T i := by exact_mod_cast hT0 i
    positivity
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (by exact_mod_cast hn0 i) (h5 i hi).le] at h4
  refine hne (sub_eq_zero.1 ?_).symm
  rw [hn]
  exact Finset.sum_eq_zero fun i hi => by
    have h6 : (n i : ℚ) = 0 := (mul_eq_zero.1 (h4 i hi)).resolve_right (h5 i hi).ne'
    rw [show n i = 0 by exact_mod_cast h6, zero_smul]

end Scalars

/-! ### Weyl's theorem -/

section Weyl

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : Representation k (WithConv (A →ₐ[k] k)) V}

/-- A simple module of highest weight `lam` is a highest weight module. -/
theorem IsHighest.exists_isHwModule (hρ : IsRational ρ) (hs : NoSub ρ) {lam : CharLattice k I} (h : IsHighest b ρ lam) : ∃ v, IsHwModule b ρ lam v := by
  obtain ⟨v, hv, hv0, hfix⟩ := h.exists_fixed hρ
  exact ⟨v, hv, hv0, hfix, fun N hN hvN => (hs N hN).resolve_left fun h => hv0 (by rwa [h, Submodule.mem_bot] at hvN)⟩

/-- An extension of simple modules with distinct Casimir scalars splits. -/
theorem exists_isCompl_of_casimirScalar_ne {B : LinearMap.BilinForm k (PointDerivation k A)} (hB : IsInvLieForm B) (hρ : IsRational ρ) {S : Submodule k V}
    (hS : ∀ g, S ≤ S.comap (ρ g)) (h1 : NoSub (ρ.subrepresentation S hS)) (h2 : NoSub (ρ.quotient S hS)) {mu lam : CharLattice k I}
    (hmu : IsHighest b (ρ.subrepresentation S hS) mu) (hlam : IsHighest b (ρ.quotient S hS) lam) (hne : casimirScalar b hB mu ≠ casimirScalar b hB lam) :
    ∃ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) ∧ IsCompl S N := by
  obtain ⟨u, hu⟩ := hmu.exists_isHwModule (hρ.sub S hS) h1
  obtain ⟨w, hw⟩ := hlam.exists_isHwModule (hρ.quot S hS) h2
  set c := casimirScalar b hB mu
  set d := casimirScalar b hB lam
  have hcS : ∀ s ∈ S, hρ.casimir hB s = c • s := fun s hs => by
    have h3 := (hρ.sub S hS).casimir_natural hρ hB S.subtype (fun _ _ => rfl) ⟨s, hs⟩
    rw [hu.casimir_eq (hρ.sub S hS) hB] at h3
    exact h3.symm
  have hcQ : ∀ v, hρ.casimir hB v - d • v ∈ S := fun v => by
    have h3 := hρ.casimir_natural (hρ.quot S hS) hB S.mkQ (fun _ _ => rfl) v
    rw [hw.casimir_eq (hρ.quot S hS) hB, ← map_smul] at h3
    exact (Submodule.Quotient.eq S).1 h3
  have hcd : c - d ≠ 0 := sub_ne_zero.2 hne
  refine ⟨LinearMap.ker (hρ.casimir hB - d • 1), fun g v hv => ?_, disjoint_iff.2 ((Submodule.eq_bot_iff _).2 fun s hs => ?_),
    codisjoint_iff.2 (eq_top_iff.2 fun v _ => ?_)⟩
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv ⊢
    have h3 := LinearMap.congr_fun (hρ.casimir_comm hB g) v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hv] at h3
    rw [← h3]; simp
  · have h3 : s ∈ LinearMap.ker (hρ.casimir hB - d • 1) := hs.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, hcS s hs.1, LinearMap.smul_apply, one_apply_eq_self, ← sub_smul] at h3
    exact (smul_eq_zero.1 h3).resolve_left hcd
  · refine Submodule.mem_sup.2 ⟨(c - d)⁻¹ • (hρ.casimir hB v - d • v), S.smul_mem _ (hcQ v), _, ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply, LinearMap.sub_apply, hcS _ (hcQ v), LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, one_apply_eq_self, ← sub_smul, smul_smul, inv_mul_cancel₀ hcd, one_smul, sub_self]

/-- An extension of a simple module by a module of the same highest weight splits. -/
theorem exists_isCompl_of_eq (hρ : IsRational ρ) {S : Submodule k V} (hS : ∀ g, S ≤ S.comap (ρ g)) (h1 : NoSub (ρ.subrepresentation S hS))
    (h2 : NoSub (ρ.quotient S hS)) {lam : CharLattice k I} (hmu : IsHighest b (ρ.subrepresentation S hS) lam) (hlam : IsHighest b (ρ.quotient S hS) lam) :
    ∃ N : Submodule k V, (∀ g, ∀ w ∈ N, ρ g w ∈ N) ∧ IsCompl S N := by
  obtain ⟨y, hy⟩ := exists_posOn b
  -- a vector of weight `lam` outside `S`
  obtain ⟨w, hw, hw0⟩ := (wt I _ lam).ne_bot_iff.1 hlam.ne_bot
  obtain ⟨x, rfl⟩ := S.mkQ_surjective w
  have hxS : x ∉ S := fun h => hw0 ((Submodule.Quotient.mk_eq_zero S).2 h)
  obtain ⟨x', hx', hxx⟩ := exists_mem_wt_sub_mem hT hρ (fun t _ u hu => hS t hu) (x := x) (lam := lam)
    fun t ht => (Submodule.Quotient.eq S).1 (hw t ht)
  have hxS' : x' ∉ S := fun h => hxS ((Submodule.sub_mem_iff_left _ h).1 hxx)
  have hx0 : x' ≠ 0 := fun h => hxS' (h ▸ zero_mem _)
  -- all weights are at most `lam`
  have hhi : IsHighest b ρ lam := by
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨x', hx', hx0⟩, fun ν hν => ?_⟩
    obtain ⟨z, hz, hz0⟩ := (wt I ρ ν).ne_bot_iff.1 hν
    by_cases hzS : z ∈ S
    · exact hmu.sub_mem ν ((Submodule.ne_bot_iff _).2 ⟨⟨z, hzS⟩, fun t ht => Subtype.ext (hz t ht), fun h => hz0 (congrArg Subtype.val h)⟩)
    · refine hlam.sub_mem ν ((Submodule.ne_bot_iff _).2 ⟨S.mkQ z, fun t ht => ?_, fun h => hzS ((Submodule.Quotient.mk_eq_zero S).1 h)⟩)
      exact (congrArg S.mkQ (hz t ht)).trans (map_smul _ _ _)
  have hfix : ∀ i : rootSet I hT.isTorus, b.IsPos i → ∀ a, ρ (rootPt I hred hT i.2 a) x' = x' := fun i hi a =>
    (hhi.isTop hy).rootPt_apply (hred := hred) (hT := hT) hρ i.2 (hy.pos_of_isPos hi) hx' a
  by_contra hns
  have hgen : IsHwModule b ρ lam x' := by
    refine ⟨hx', hx0, hfix, fun N hN hvN => ?_⟩
    have h3 : S ⊔ N = ⊤ := by
      rcases h2 (N.map S.mkQ) (by rintro g _ ⟨z, hz, rfl⟩; exact ⟨ρ g z, hN g z hz, rfl⟩) with h | h
      · refine absurd ((Submodule.Quotient.mk_eq_zero S).1 ?_) hxS'
        exact (Submodule.mem_bot k).1 (h ▸ Submodule.mem_map_of_mem hvN)
      · refine eq_top_iff.2 fun z _ => ?_
        obtain ⟨n, hn, hnz⟩ := (h ▸ trivial : S.mkQ z ∈ N.map S.mkQ)
        have h4 : z - n ∈ S := (Submodule.Quotient.eq S).1 hnz.symm
        exact Submodule.mem_sup.2 ⟨z - n, h4, n, hn, sub_add_cancel _ _⟩
    rcases h1 (N.comap S.subtype) (fun g z hz => hN g _ hz) with h | h
    · refine absurd ⟨N, hN, disjoint_iff.2 ?_, codisjoint_iff.2 h3⟩ hns
      refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
      have h4 : (⟨z, hz.1⟩ : S) ∈ N.comap S.subtype := hz.2
      rw [h, Submodule.mem_bot] at h4
      exact congrArg Subtype.val h4
    · have h4 : S ≤ N := fun z hz => (h ▸ trivial : (⟨z, hz⟩ : S) ∈ N.comap S.subtype)
      rwa [sup_eq_right.2 h4] at h3
  -- but `S` has a vector of weight `lam`, which is not a multiple of `x'`
  obtain ⟨s, hs, hs0⟩ := (wt I _ lam).ne_bot_iff.1 hmu.ne_bot
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hgen.mem_span_of_mem_wt hρ (s := s.1) fun t ht => congrArg Subtype.val (hs t ht))
  have hc0 : c ≠ 0 := fun h => hs0 (Subtype.ext (by rw [← hc, h, zero_smul]; rfl))
  exact hxS' ((S.smul_mem_iff hc0).1 (hc ▸ s.2))

variable (k) in
/-- **Weyl's theorem.** Every finite-dimensional rational module of a connected reductive group over an algebraically closed field of characteristic `0` is
semisimple. -/
theorem hasComplements_of_charZero [CharZero k] (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) : HasComplements (k := k) A := by
  obtain ⟨I, hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have := hT.isHopfIdeal
  have := hT.isDomain
  have := finite_rootSet_subtype I hT
  have := isReduced_reductiveRootDatum I hred hT
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨b⟩ : Nonempty (reductiveRootDatum I hred hT).Base := nonempty_base_of_rootDatum _
  obtain ⟨m, σ, hσ, hnd, hpos⟩ := exists_nondegenerate_traceForm hred hT b
  have hB : IsInvLieForm hσ.traceForm := hσ.isInvForm_traceForm hnd
  intro n ρ hρ S hS
  refine exists_isCompl_of_simple_of_charZero (k := k) (G := WithConv (A →ₐ[k] k)) (fun V _ _ ρ => IsRational ρ) (fun V _ _ ρ U hU h => h.sub U hU)
    (fun V _ _ ρ U hU h => h.quot U hU) (fun V _ _ _ ρ S hS hρ h0 h1 hs hq => ?_) _ (Fin n → k) ρ hρ rfl S hS
  have := Submodule.nontrivial_iff_ne_bot.2 h0
  have := Submodule.Quotient.nontrivial_iff.2 h1
  obtain ⟨mu, hmu⟩ := exists_isHighest b (hρ.sub S hS) hs
  obtain ⟨lam, hlam⟩ := exists_isHighest b (hρ.quot S hS) hq
  by_cases heq : mu = lam
  · subst heq
    exact exists_isCompl_of_eq hρ hS hs hq hmu hlam
  by_cases hc : mu - lam ∈ posCone b
  · exact exists_isCompl_of_casimirScalar_ne hB hρ hS hs hq hmu hlam (casimirScalar_ne hσ hnd hpos hlam.dominant hmu.dominant hc (Ne.symm heq)).symm
  · by_contra hns
    exact hns (exists_isCompl_of_casimirScalar_ne hB hρ hS hs hq hmu hlam
      (casimirScalar_ne hσ hnd hpos hmu.dominant hlam.dominant (linked_of_nonsplit hρ hS hs hq hmu hlam hc hns).sub_mem heq))

end Weyl

end GroupScheme
end AlgebraicGeometry
