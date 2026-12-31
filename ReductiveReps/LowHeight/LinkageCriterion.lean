import ReductiveReps.LowHeight.HeightProperties

/-!
# Low height and extensions of simple modules

The interval argument is the one from `allSS_of_restrictedTwoMul`.
Here one bounds weights of subquotients directly and uses the
opposition involution to treat the two possible orders of an extension.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
local notation:max "H" μ:max => serreHeight I hr hT b μ

open LatticeIntervals

/-- A highest weight below the height bound can link only to itself. -/
def NoLinks (b : (reductiveRootDatum I hr hT).Base) (p : ℕ) : Prop :=
  ∀ {μ ν : CharLattice k I}, Linked b μ ν → serreHeight I hr hT b ν < p → μ = ν

variable {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {σ : Representation k (WithConv (A →ₐ[k] k)) W} {p : ℕ}

private theorem simple_extension (h : NoLinks b p) (hσ : IsRational σ)
    (hp : BelowSerreBound I hr hT b σ p) {S : Subrepresentation σ}
    (h₁ : ⊥ ⋖ S) (h₂ : S ⋖ ⊤) : ∃ C, IsCompl S C := by
  by_contra hn
  have hN := noSub_subRepOf h₁
  have hQ := noSub_quotient h₂
  have hS := isRational_subRepOf hσ S
  have hR : IsRational (σ.quotient S.toSubmodule fun g => S.apply_mem_toSubmodule g) :=
    hσ.quot _ _
  have hSn : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr fun he =>
    h₁.lt.ne' (Subrepresentation.toSubmodule_injective he)
  have hQn : Nontrivial (W ⧸ S.toSubmodule) := Submodule.Quotient.nontrivial_iff.mpr fun he =>
    h₂.lt.ne (Subrepresentation.toSubmodule_injective he)
  obtain ⟨μ,hμ⟩ := exists_isHighest b hS hN
  obtain ⟨ν,hν⟩ := exists_isHighest b hR hQ
  have hs : ¬ Splits σ (σ.quotient S.toSubmodule fun g => S.apply_mem_toSubmodule g)
      S.toSubmodule.mkQ := fun h0 => hn (by
    obtain ⟨C,hC⟩ := (isExt_of_sub S).isCompl_of_splits h0
    have : (isExt_of_sub S).sub = S :=
      Subrepresentation.toSubmodule_injective (Submodule.range_subtype _)
    exact ⟨C,this ▸ hC⟩)
  have hne : μ ≠ ν := by
    rintro rfl
    exact hs ((isExt_of_sub S).splits_of_isHighest_eq (hred := hr) hσ hN hQ hμ hν)
  by_cases hc : μ - ν ∈ posCone b
  swap
  · apply hne
    apply h (linked_of_nonsplit hσ (fun g => S.apply_mem_toSubmodule g)
      hN hQ hμ hν hc (not_exists_isCompl hn))
    exact hp ν (wt_ne_bot_of_surjective hT hσ S.toSubmodule.mkQ (Submodule.mkQ_surjective _)
      (fun _ _ => rfl) hν.ne_bot)
  obtain ⟨w,hw,_⟩ := exists_longest b
  have hc' : -(w • ν) - -(w • μ) ∉ posCone b := by
    intro h'
    apply hne
    apply smul_left_cancel w
    have h₂ := hw _ hc
    rw [smul_sub,neg_sub] at h₂
    rw [show -(w • ν) - -(w • μ) = w • μ - w • ν by abel] at h'
    exact isHighest_antisymm h' h₂
  obtain ⟨ε,T,he,h1,h2,h3,h4,h5⟩ := (isExt_of_sub S).dual.exists_fin hσ.dual
    (noSub_dual hQ) (noSub_dual hN) (hν.dual hR hw) (hμ.dual hS hw)
    fun h0 => hs ((isExt_of_sub S).splits_of_dual h0)
  have hlink := linked_of_nonsplit he (fun g => T.apply_mem_toSubmodule g)
    h1 h2 h3 h4 hc' (not_exists_isCompl h5)
  have hwt : wt I σ μ ≠ ⊥ := by
    obtain ⟨v,hv,h0⟩ := (wt I (subRepOf S) μ).ne_bot_iff.mp hμ.ne_bot
    exact (Submodule.ne_bot_iff _).mpr
      ⟨v.1,fun t ht => congrArg Subtype.val (hv t ht),fun hz => h0 (Subtype.ext hz)⟩
  have hlt : H (-(w • μ)) < p := by
    apply lt_of_le_of_lt (height_le _)
    rw [maxHeight_neg,maxHeight_smul]
    exact maxHeight_lt hp hwt
  exact hc' (by rw [h hlink hlt,sub_self]; exact zero_mem _)

set_option maxHeartbeats 500000 in
/-- Testing all length-two sections suffices for semisimplicity. -/
theorem semisimple_of_noLinks (h : NoLinks b p) (hσ : IsRational σ)
    (hp : BelowSerreBound I hr hT b σ p) : σ.IsSemisimpleRepresentation := by
  refine isSemisimple_of_compl ?_
  by_contra h0
  obtain ⟨X, Y, Z, -, hXY, hYZ, -, hn⟩ := LatticeIntervals.exists_covBy_covBy bot_le h0
  have hXZ : X ≤ Z := hXY.le.trans hYZ.le
  let κ := subquotRep X Z
  have hκ : IsRational κ := isRational_subquot hσ X Z
  let S : Subrepresentation κ := ⟨pushSub X Z Y, fun g w hw => pushSub_stable X Z Y g w hw⟩
  let ψ (T : Subrepresentation κ) :=
    pullSub X Z T.toSubmodule fun g => T.apply_mem_toSubmodule g
  have hSp : ψ S = Y := pullSub_pushSub hXY.le hYZ.le
  have hmono : ∀ T T' : Subrepresentation κ, T ≤ T' → ψ T ≤ ψ T' := by
    intro T T' ht v hv
    obtain ⟨h3, h4⟩ := mem_pullSub.1 hv
    exact mem_pullSub.2 ⟨h3, ht h4⟩
  have hbot : ψ ⊥ = X := pullSub_bot hXZ _
  have htop : ψ ⊤ = Z := pullSub_top _
  have hinj : ∀ T T' : Subrepresentation κ, ψ T = ψ T' → T = T' :=
    fun _ _ h => Subrepresentation.toSubmodule_injective (pullSub_injective h)
  have hS1 : ⊥ ⋖ S := by
    refine ⟨lt_of_le_of_ne bot_le fun h3 => hXY.lt.ne (hbot.symm.trans ((congrArg ψ h3).trans hSp)),
      fun T h3 h4 => ?_⟩
    rcases hXY.eq_or_eq (hbot ▸ hmono _ _ h3.le) (hSp ▸ hmono _ _ h4.le) with h6 | h6
    · exact h3.ne (hinj _ _ (hbot.trans h6.symm))
    · exact h4.ne (hinj _ _ (h6.trans hSp.symm))
  have hS2 : S ⋖ ⊤ := by
    refine ⟨lt_of_le_of_ne le_top fun h3 => hYZ.lt.ne (hSp.symm.trans ((congrArg ψ h3).trans htop)),
      fun T h3 h4 => ?_⟩
    rcases hYZ.eq_or_eq (hSp ▸ hmono _ _ h3.le) ((hmono _ _ h4.le).trans htop.le) with h6 | h6
    · exact h3.ne (hinj _ _ (hSp.trans h6.symm))
    · exact h4.ne (hinj _ _ (h6.trans htop.symm))

  have hκp : BelowSerreBound I hr hT b κ p := by
    intro μ hμ
    apply hp
    intro hh
    have hi := finrank_wt_subquot hT hσ hXZ μ
    have hz : mult μ Z = 0 := by rw [mult,hh,inf_bot_eq,finrank_bot]
    exact hμ (Submodule.finrank_eq_zero.mp (by unfold κ; omega))
  obtain ⟨C,hC'⟩ := simple_extension h hκ hκp hS1 hS2
  have hC2 : IsCompl (pushSub X Z Y) C.toSubmodule := by
    refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · exact congrArg Subrepresentation.toSubmodule hC'.inf_eq_bot
    · have h3 := congrArg Subrepresentation.toSubmodule hC'.sup_eq_top
      rwa [Subrepresentation.toSubmodule_sup] at h3
  obtain ⟨D, h3, h4⟩ := exists_compl_of_isCompl hXY.le hYZ.le (fun g w hw => C.apply_mem_toSubmodule g hw) hC2
  exact hn (compl_of_isCompl_of_covBy hXY hYZ h3 h4)

end AlgebraicGeometry.GroupScheme.LowHeight
