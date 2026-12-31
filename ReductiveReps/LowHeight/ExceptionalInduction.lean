import ReductiveReps.LowHeight.Translation

/-!
# Low height in types E and F

Translate by the fundamental weight at a distinguished vertex of
the diagram. An induction on the coefficient at this vertex reduces
to the low-height statement for a proper Levi.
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
local notation:max "H" μ:max => serreHeight I hr hT b μ

open IntVector IsLabelled

variable {r : ℕ} {D : Dat} {a : Fin r → rootSet I hT.isTorus}
  {w : List ℤ} {T : ℤ} {L : List (List ℤ)} {c : Fin r → ℤ} {t : Fin r}
local notation:max "F" x:max => lab hr hT a x


variable {p N : ℕ} [hp : Fact p.Prime] [CharP k p]

set_option maxHeartbeats 800000 in
theorem translate_induction (ha : IsLabelled b a D) (hsc : IsSimplyConnected I hr hT)
    (hD : D.Valid r) (hc : D.LowData c t w L) (hL : IsOrbit D r w T L)
    (ih : Smaller k p N) (hN : Nat.card Φ ≤ N) (h5 : 5 ≤ p) (hT' : ¬ (p : ℤ) ∣ 2 * T * D.d)
    {μ ω : X} (hμ : Dominant b μ) (hω : F ω = vec r w)
    (step : ∀ y x : X, Linked b y x → ∃ ξ : X, ω - ξ ∈ posCone b ∧
      (F ξ = 0 ∨ List.ofFn (F ξ) ∈ L) ∧ Linked b (y + ω) (x + ξ))
    (j : ℕ) (x : X) (n : Fin r → ℕ)
    (h : Linked b (μ + (j : ℤ) • ω) x)
    (hn : x - (μ + (j : ℤ) • ω) = ∑ i, (n i : ℤ) • (a i).1)
    (hb : H μ + H (x - (μ + (j : ℤ) • ω)) < p) (hd : 8 * ((n t : ℤ) + j) < p) :
    μ + (j : ℤ) • ω = x := by
  generalize eq : n t = d
  induction d using Nat.strong_induction_on generalizing j x n with
  | ind d rec =>
    by_cases hz : n t = 0
    · exact vanishing_shift ha hc ih hN hμ hω h hn hb hz
    obtain ⟨ξ,hξ,hv,h'⟩ := step _ _ h
    obtain ⟨g,hg⟩ := ha.exists_sum hξ
    have hstep := hc.estimate hD (hL.len _ hL.mem) hv (by rw [← hω]; exact labelled_cone ha hg)
      (g := g)
    rcases hstep.pos with ht | hv'
    · obtain ⟨m,hm⟩ := ha.exists_sum h'.sub_mem
      have hadd := coeff_add ha hD hn hg hm t
      refine cancel_shift ha hsc hD hc hL h5 hT' hμ hω hv h hn hb hd ?_
      have he : μ + ((j + 1 : ℕ) : ℤ) • ω = μ + (j : ℤ) • ω + ω := by
        rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_assoc]
      rw [← he]
      refine rec (m t) (by omega) (j + 1) (x + ξ) m ?_ ?_ ?_ (by omega) rfl
      · rwa [he]
      · rwa [he]
      · rw [he,show x + ξ - (μ + (j : ℤ) • ω + ω) = x - (μ + (j : ℤ) • ω) - (ω - ξ)
          from by abel,height_sub]
        have := height_cone hξ
        omega
    · have hξω := ha.lab_injective hsc.isSemisimpleGroup (hv'.trans hω.symm)
      subst ξ
      exact False.elim (no_fixed_shift ha hsc hD hc hL (p := p) (by omega) hT'
        hω h hn (by omega) (by omega) h')

theorem noLinks_EF (hsc : IsSimplyConnected I hr hT) (ha : IsLabelled b a D)
    (hD : D.Valid r) (hc : D.LowData c t w L) (hL : IsOrbit D r w T L)
    (ih : Smaller k p N) (hN : Nat.card Φ ≤ N)
    (hTd : 6 < p → ¬ (p : ℤ) ∣ 2 * T * D.d) : NoLinks b p := by
  intro μ ν h hν
  have hu := ha.dominant_iff.mp h.dominant_left
  have hv := ha.dominant_iff.mp h.dominant_right
  obtain ⟨n,hn⟩ := ha.exists_sum h.sub_mem
  have hcone := labelled_cone ha hn
  by_cases hz : F ν = 0
  · have hle := hD.sum_mm_le hcone
    rw [hz] at hle
    simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero] at hle
    exact ha.lab_injective hsc.isSemisimpleGroup
      ((hD.eq_zero_of_wdot hu (le_antisymm hle
        (Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (hu i)))).trans hz.symm)
  have hp6 : 6 < p := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    change (F ν) i ≠ 0 at hi
    have hpos := hv i
    have hlarge : 6 ≤ (F ν) i * c i :=
      (hc.large i).trans (le_mul_of_one_le_left (by have := hc.large i; omega) (by omega))
    have hupp : (F ν) i * c i ≤ ∑ j, (F ν) j * c j :=
      Finset.single_le_sum (f := fun j => (F ν) j * c j)
        (fun j _ => mul_nonneg (hv j) (by have := hc.large j; omega)) (Finset.mem_univ i)
    rw [← labelled_height hsc ha hc] at hupp
    omega
  obtain ⟨ω,hω,step⟩ := labelled_step ha hD (.of_isSimplyConnected hsc) hL
  have hd := hc.coeff_le hD hv hu hcone
  rw [← labelled_height hsc ha hc] at hd
  have hb : H μ + H (ν - μ) < p := by rw [height_sub]; omega
  simpa only [Nat.cast_zero,zero_smul,add_zero] using
    translate_induction ha hsc hD hc hL ih hN (by omega) (hTd hp6)
      h.dominant_left hω step 0 ν n (by simpa) (by simpa using hn) (by simpa) (by omega)

end AlgebraicGeometry.GroupScheme.LowHeight
