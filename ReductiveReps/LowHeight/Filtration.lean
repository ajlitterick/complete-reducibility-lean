import ReductiveReps.LowHeight.CoxeterRank
import ReductiveReps.LowHeight.HeightProperties

/-! # Bounding the height by a filtration

A weight of maximal dominant height can be reflected down to the
antidominant chamber along simple root strings. Each step is reversed by
a divided power. If those operators raise a filtration by their degrees,
a filtration of length p therefore forces the height to be below p.
-/
open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
local notation "X" => CharLattice k I
local notation "Φ" => rootSet I hT.isTorus
local notation "D" => weylRootDatum I hr hT
local notation "H" => serreHeight I hr hT b
local notation "M" => maxHeight I hr hT

theorem height_nsmul (n : ℕ) (μ : X) : H (n • μ) = n * H μ := by
  simpa only [natCast_zsmul] using height_zsmul (b := b) (n : ℤ) μ

theorem height_neg (μ : X) : H (-μ) = -H μ := by
  simp [serreHeight,map_neg,Finset.sum_neg_distrib]

theorem height_pos_root {i : Φ} (hi : b.IsPos i) : 2 ≤ H i.val := by
  rw [serreHeight_root]
  rw [RootPairing.Base.isPos_iff] at hi
  omega

/-- Moving further in the direction of a root with positive pairing
strictly increases the height of the dominant representative. -/
theorem maxHeight_lt_of_coroot_pos (b : (reductiveRootDatum I hr hT).Base)
    {μ : X} (i : Φ) (hi : 0 < (D).coroot i.1 μ) {n : ℕ} (hn : 1 ≤ n) :
    M μ < M (μ + n • i.1) := by
  have := finite_weylGroup I hT.isTorus
  have := free_charLattice I hT.isTorus
  have := moduleFinite_charLattice I hT.isTorus
  obtain ⟨w,hw⟩ := exists_dominant_smul b μ
  let j : Φ := ⟨w • i.1,(D).smul_mem w i.2⟩
  have hj : 0 < (D).coroot j.1 (w • μ) := by
    change 0 < (D).coroot (w • i.1) (w • μ)
    rwa [(D).coroot_smul_eq w i.2,inv_smul_smul]
  have hp : 2 ≤ serreHeight I hr hT b (w • i.1) := height_pos_root (isPos_of_coroot_pos (i := j) hw hj)
  rw [← maxHeight_smul w μ,← height_eq hw,← maxHeight_smul w (μ + n • i.1)]
  apply lt_of_lt_of_le _ (height_le (b := b) _)
  rw [smul_add,smul_comm w n,height_add,height_nsmul]
  exact lt_add_of_pos_right _ (mul_pos (by omega) (by omega))

variable {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}

theorem reflected_preimage (hρ : IsRational ρ) (b : (reductiveRootDatum I hr hT).Base)
    {μ : X} (hmax : ∀ ν, wt I ρ ν ≠ ⊥ → M ν ≤ M μ)
    (i : Φ) (hi : 0 < (D).coroot i.1 μ) {m : ℕ} (hm : (D).coroot i.1 μ = m)
    {N : ℕ} {U : ℕ → Module.End k W} (hu : IsRootOps hr hT ρ i.2 N U)
    {v : W} (hv : v ∈ wt I ρ μ) :
    ∃ w ∈ wt I ρ (μ - m • i.1), U m w = v := by
  obtain ⟨_,F,hF⟩ := exists_rootOps hr hT hρ (neg_mem_rootSet I hr hT i.2)
  obtain ⟨c,_,hc⟩ := exists_string hr hT hρ i.2 hu hF
  have hz (n : ℕ) (hn : 1 ≤ n) : U n v = 0 := by
    have hbot : wt I ρ (μ + n • i.1) = ⊥ := by
      by_contra h
      exact (maxHeight_lt_of_coroot_pos b i hi hn).not_ge (hmax _ h)
    simpa [hbot] using hu.mem_wt hv n
  refine ⟨c ^ m • F m v,?_,?_⟩
  · apply Submodule.smul_mem
    simpa only [smul_neg,sub_eq_add_neg] using hF.mem_wt hv m
  · rw [map_smul,hc hv hz hm m,Nat.choose_self,Nat.cast_one,one_smul]

variable (F : ℕ → Submodule k W) (ha : Antitone F) (h0 : F 0 = ⊤)
  (hρ : IsRational ρ)
  (hF : ∀ (i : rootSet I hT.isTorus), i ∈ b.support → ∀ {N : ℕ} {U : ℕ → Module.End k W},
    IsRootOps hr hT ρ i.2 N U → ∀ j n, ∀ v ∈ F j, U n v ∈ F (j+n))

include hρ ha h0 hF in
theorem wt_le_filtration (j : ℕ) {μ : X}
    (hmax : ∀ ν, wt I ρ ν ≠ ⊥ → M ν ≤ M μ) (hj : 2 * (j : ℤ) - M μ ≤ H μ) :
    wt I ρ μ ≤ F j := by
  induction j using Nat.strong_induction_on generalizing μ with
  | ind j ih =>
    by_cases hz : j = 0
    · rw [hz,h0]; exact le_top
    have nd : ¬ Dominant b (-μ) := by
      intro hd
      have he := height_eq hd
      rw [height_neg,maxHeight_neg] at he
      omega
    unfold Dominant at nd
    push Not at nd
    obtain ⟨i,hi,he⟩ := nd
    rw [map_neg,neg_neg_iff_pos] at he
    let m := ((D).coroot i.1 μ).toNat
    have hm : (D).coroot i.1 μ = m := (Int.toNat_of_nonneg he.le).symm
    have hm' : 0 < m := by omega
    have hM : M (μ - m • i.1) = M μ := by
      simpa only [(D).s_smul i.2,hm,natCast_zsmul] using maxHeight_smul
        ((D).s i.1) μ
    have hV : wt I ρ (μ - m • i.1) ≤ F (j-m) := by
      by_cases h : j ≤ m
      · rw [Nat.sub_eq_zero_of_le h,h0]; exact le_top
      refine ih _ (by omega) (fun ν hν => (hmax ν hν).trans_eq hM.symm) ?_
      rw [hM,height_sub,height_nsmul,height_simple hi]
      omega
    obtain ⟨N,U,hu⟩ := exists_rootOps hr hT hρ i.2
    intro v hv
    obtain ⟨w,hw,rfl⟩ := reflected_preimage hρ b hmax i he hm hu hv
    exact ha (by omega : j ≤ (j-m)+m) (hF i hi hu (j-m) m w (hV hw))

include hρ ha h0 hF in
theorem below_of_filtration {p : ℕ} (hp : F p = ⊥) : BelowSerreBound I hr hT b ρ p := by
  intro ν hν
  by_contra! h
  obtain ⟨μ,hμ,hmax⟩ := Set.exists_max_image _ (maxHeight I hr hT) (finite_weights hT ρ) ⟨ν,hν⟩
  obtain ⟨w,hw⟩ := exists_dominant_smul b μ
  have hwm := maxHeight_smul (hr := hr) (hT := hT) w μ
  have hs : wt I ρ (w • μ) ≤ F p := by
    refine wt_le_filtration F ha h0 hρ hF p (fun chi hchi => (hmax chi hchi).trans_eq hwm.symm) ?_
    have he := h.trans ((height_le (b := b) ν).trans (hmax ν hν))
    rw [height_eq hw,hwm]
    omega
  rw [hp] at hs
  exact wt_smul_ne_bot w hμ (le_bot_iff.mp hs)

end AlgebraicGeometry.GroupScheme.LowHeight
