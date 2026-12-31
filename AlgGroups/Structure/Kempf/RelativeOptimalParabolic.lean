import AlgGroups.Structure.Disconnected.Length
import AlgGroups.Structure.Disconnected.TorusData
import AlgGroups.Structure.FixedPoints.TwistedCover
import AlgGroups.Structure.Isogeny.Cocharacters
import AlgGroups.Structure.Kempf.StateFunction
import AlgGroups.Structure.Lie.QuotientDifferential

/-!
# Optimal parabolics for a reductive actor

Restrict a length from G to the connected reductive actor J. If the state
function is preserved by H, the optimal cocharacter and each H-conjugate
are conjugate under its J-parabolic. Hence H lies in its G-parabolic.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
variable (J : Ideal A) [J.IsHopfIdeal k]
local notation:max "push" c:max => Cocharacter.map k (ofBialgHom (mkH J)) c

omit [Algebra.FiniteType k A] in
private lemma push_trivial_iff (c : Cocharacter k (Spec[k] (A ⧸ J))) :
    push c = trivialCocharacter k _ ↔ c = trivialCocharacter k _ := by
  constructor
  · intro h
    apply cochar_ext_eval
    intro t
    apply kPointsPullHom_mk_injective J
    have ht := congrArg (fun d => cocharEval (k := k) d t) h
    change cocharEval (k := k) (Cocharacter.map k (ofBialgHom (mkH J)) c) t = _ at ht
    rw [cocharEval_trivialCocharacter,← kPointsPullHom_cocharEval_map] at ht
    rwa [cocharEval_trivialCocharacter,map_one]
  · rintro rfl
    apply cochar_ext_eval
    intro t
    rw [← kPointsPullHom_cocharEval_map,cocharEval_trivialCocharacter,
      cocharEval_trivialCocharacter,map_one]

variable [IsDomain (A ⧸ J)] (I : Ideal (A ⧸ J)) [I.IsHopfIdeal k] [IsDomain ((A ⧸ J) ⧸ I)]

omit [IsDomain (A ⧸ J)] [IsDomain ((A ⧸ J) ⧸ I)] in
/-- A length on G restricting to the square root of a positive definite
integral quadratic form on the specified maximal torus of J. -/
private theorem restricted_length (hG : IsReductive k (Spec[k] A))
    (hI : IsMaxTorusIdeal k (A ⧸ J) I) :
    ∃ (N : Cocharacter k (Spec[k] A) → ℝ) (b : LinearMap.BilinForm ℤ (CocharLattice k I)),
      IsConjInvariantLength k A N ∧
      IsConjInvariantLength k (A ⧸ J) (fun c => N (push c)) ∧
      (∀ y z, b y z = b z y) ∧ (∀ y, y ≠ 0 → 0 < b y y) ∧
      ∀ c (hc : CocharFactorsThrough I c),
        N (push c) ^ 2 = ((b (cocharLatticeOf I c hc) (cocharLatticeOf I c hc) : ℤ) : ℝ) := by
  have := isReduced_of_isReductive hG
  obtain ⟨T,hT,hle⟩ := exists_isMaxTorusIdeal_le_of_isTorusIdeal_disc
    (hI.toIsTorusIdeal.comap_mk J)
  have := hT.isHopfIdeal
  have := hT.isDomain
  obtain ⟨b,B,N,hB,hBb,hN,hNb⟩ := exists_length hG hT
  have ht : T ≤ I.comap (mkH J) := fun _ ha => hle ha
  let r : CocharLattice k I →ₗ[ℤ] CocharLattice k T :=
    (AddMonoidHom.compHom' (charLatticeRes (mkH J) T I ht)).toIntLinearMap
  let b' := b.compl₁₂ r r
  have hN' : IsConjInvariantLength k (A ⧸ J) (fun c => N (push c)) := by
    refine ⟨?_,fun c hc => hN.2.1 _ ((push_trivial_iff J c).not.mpr hc),fun p c => ?_⟩
    · dsimp only
      rw [(push_trivial_iff (k := k) J _).mpr rfl,hN.1]
    · obtain ⟨g,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ J) (T := k)).surjective p
      change N (push (cocharConj g c)) = N (push c)
      rw [map_cocharConj]
      exact hN.2.2 _ _
  have hb' (c) (hc : CocharFactorsThrough I c) :
      N (push c) ^ 2 = ((b' (cocharLatticeOf I c hc) (cocharLatticeOf I c hc) : ℤ) : ℝ) := by
    have hz := hNb _ (cocharFactorsThrough_map ht hc)
    rw [cocharLatticeOf_map ht hc] at hz
    exact hz
  refine ⟨N,b',hN,hN',?_,?_,hb'⟩
  · intro y z
    have hs := hB.symm (toQ (r y)) (toQ (r z))
    rw [hBb,hBb] at hs
    exact_mod_cast hs
  · intro y hy
    obtain ⟨c,hc,rfl⟩ := exists_cocharLatticeOf_eq I hI.isTorus y
    have hn : c ≠ trivialCocharacter k _ := by
      rintro rfl
      exact hy (cocharLatticeOf_trivialCocharacter I)
    have hh := pow_pos (hN'.2.1 c hn) 2
    rw [hb' c hc] at hh
    exact_mod_cast hh

/-- The relative optimal parabolic contains the subgroup preserving the
state function. Only its positive value and this containment are needed. -/
theorem optimal_parabolic (hG : IsReductive k (Spec[k] A))
    (hJ : IsReductive k (Spec[k] (A ⧸ J))) (hI : IsMaxTorusIdeal k (A ⧸ J) I)
    (m : Cocharacter k (Spec[k] (A ⧸ J)) → ℤ) (hm : IsStateFunction I m)
    (hpos : ∃ c, 0 < m c) (H : Subgroup (Pt A))
    (hinv : ∀ h ∈ H, ∀ c, ∃ d, push d = cocharConj h (push c) ∧ m d = m c) :
    ∃ c, 0 < m c ∧ H ≤ parSubgroup k k (push c) := by
  obtain ⟨N,b,hN,hN',hbs,hb,hNb⟩ := restricted_length J I hG hI
  let L := fun c => N (push c)
  obtain ⟨c,hc⟩ := hm.exists_isOptimalFor hI hbs hb hN' hNb hpos
  refine ⟨c,?_,?_⟩
  · obtain ⟨d,hd⟩ := hpos
    have h₀ := hm.ne_trivial hd
    have h₁ : (0 : ℝ) < (m d : ℝ) / L d :=
      div_pos (by exact_mod_cast hd) (hN'.2.1 d h₀)
    have h₂ := (div_pos_iff_of_pos_right (hN'.2.1 c hc.1)).mp (h₁.trans_le (hc.2 d h₀))
    exact_mod_cast h₂
  intro h hh
  obtain ⟨d,hd,he⟩ := hinv h hh c
  have hL : L d = L c := (congrArg N hd).trans (hN.2.2 _ _)
  have ho : IsOptimalFor L m d := by
    refine ⟨?_,fun e he' => ?_⟩
    · intro h₀
      apply hc.1
      apply (push_trivial_iff J _).mp
      apply eq_trivialCocharacter_of_cocharConj_eq h
      exact hd.symm.trans ((push_trivial_iff J _).mpr h₀)
    · rw [he,hL]
      exact hc.2 e he'
  obtain ⟨q,hq,heq⟩ :=
    (hm.parSubgroup_eq_of_isOptimalFor hJ hI hb hN' hNb hpos hc ho).2 hL.symm
  let p := inc J q
  have hp : p ∈ parSubgroup k k (push c) := by
    obtain ⟨hf,hr⟩ := restrict_after_inclusion J c
    have h := dynamicParabolicIdeal_le_comap_cocharRestrict J _ hf
    rw [hr] at h
    exact (killsIdeal_parabolic_iff k p).mp fun a ha =>
      (killsIdeal_parabolic_iff k q).mpr hq _ (h ha)
  have he' : cocharConj p (push c) = cocharConj h (push c) := by
    rw [← hd,← heq,map_cocharConj]
  have hl : p⁻¹ * h ∈ leviSubgroup k k (push c) := by
    rw [← killsIdeal_levi_iff,killsIdeal_dynamicLeviIdeal_iff_commute]
    intro t
    have h₁ := congrArg (fun a => cocharEval (k := k) a t) he'
    simp only [cocharEval_cocharConj] at h₁
    have h₂ := congrArg (fun x => p⁻¹ * x * h) h₁
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] at h₂
    simp only [mul_assoc]
    exact h₂
  have hi := Subgroup.mul_mem _ hp (leviSubgroup_le_parSubgroup _ _ hl)
  rwa [mul_inv_cancel_left] at hi

end AlgebraicGeometry.GroupScheme
