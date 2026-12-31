import ReductiveReps.LowHeight.RootCurve

/-! # Polynomial powers of unipotent elements

Ordered root coordinates lift the interpolated action on the module
to a curve in the group. Its image under the representation is a
one-parameter group, even for a representation with kernel.
-/

open CategoryTheory AlgebraicGeometry ReflectionParabolic WithConv
universe u v
namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
  {b : (reductiveRootDatum I hr hT).Base}
  {W : Type v} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
local notation "X" => CharLattice k I
local notation "Φ" => rootSet I hT.isTorus
local notation "H" => serreHeight I hr hT b
local notation "L" => layer b ρ
local notation "G" => WithConv (A →ₐ[k] k)
local notation "C" => WithConv (A →ₐ[k] Polynomial k)

omit [Algebra.FiniteType k A] [IsDomain A] [IsAlgClosed k] in
noncomputable def pointAt (ψ : WithConv (A →ₐ[k] Polynomial k)) (t : k) : G :=
  convPost k A (Polynomial.aeval t) ψ

omit [Algebra.FiniteType k A] [IsDomain A] [IsAlgClosed k] in
theorem pointAt_apply (ψ : C) (t : k) (x : A) :
    (pointAt ψ t).ofConv x = (ψ.ofConv x).eval t := by
  rw [pointAt,convPost_ofConv_apply]
  rfl

variable {p : ℕ} [Fact p.Prime] [CharP k p]

omit [IsDomain (A ⧸ I)] in
private theorem lift_coordinates {m : ℕ} (r : Fin m → X)
    (hr' : ∀ i, r i ∈ rootSet I hT.isTorus) (P : Fin m → Polynomial k) :
    ∃ ψ : C, ∀ t, pointAt ψ t = (List.ofFn fun i => rootPt I hr hT (hr' i) ((P i).eval t)).prod := by
  refine ⟨convPost k A (MvPolynomial.aeval P) (prodPt I hr hT r hr'),fun t => ?_⟩
  rw [list_prod_rootPt_eq_convPost,pointAt,convPost_comp]
  have e : (Polynomial.aeval t).comp (MvPolynomial.aeval P) =
      MvPolynomial.aeval (fun i => (P i).eval t) := by
    ext i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl
  rw [e]

theorem power_curve_mem_uni (hρ : IsRational ρ) (hb : BelowSerreBound I hr hT b ρ p)
    (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough I c)
    (hpos : ∀ i : Φ, 0 < cocharLatticeOf I c hc i.1 → b.IsPos i)
    {u : G} (hu : u ∈ uniSubgroup k k c) :
    ρ u - 1 ∈ raises L 2 ∧
    ∃ ψ : C, pointAt ψ 0 = 1 ∧ pointAt ψ 1 = u ∧
      (∀ t, ρ (pointAt ψ t) = powerAt p (ρ u) t) ∧
      (∀ s t, ρ (pointAt ψ (s+t)) = ρ (pointAt ψ s) * ρ (pointAt ψ t)) := by
  obtain ⟨m,r,hr',hinj,hall⟩ := exists_posRootFamily I hT c hc
  let α : Fin m → Φ := fun i => ⟨r i,(hr' i).1⟩
  choose N U hU using fun i => exists_rootOps hr hT hρ (hr' i).1
  have hF := root_factors hρ hb α (fun i => hpos _ (hr' i).2)
    (fun _ _ he => hinj (congrArg Subtype.val he)) hU
  have coord (s : ℕ) : ∃ a : Fin m → k, (List.ofFn fun j =>
      rootPt I hr hT (hr' j).1 (a j)).prod = u ^ s :=
    (existsUnique_prodPt_eq I hr hT c hc r hr' hinj hall _
      ((killsIdeal_unipotent_iff k _).mpr (pow_mem hu s))).exists
  choose a ha using coord
  have rep (s : ℕ) : (List.ofFn fun i =>
      ρ (rootPt I hr hT (hr' i).1 (a s i))).prod = ρ u ^ s := by
    rw [← map_pow,← ha,map_list_prod,List.map_ofFn]
    rfl
  have hs : ρ u - 1 ∈ raises L 2 := by
    have := hF.step_two (a 1)
    rw [rep,pow_one] at this
    exact this
  have hz (n : ℕ) (hn : p ≤ n) (f : Module.End k W) (hf : f ∈ raises L (2 * n)) :
      f = 0 := raises_eq_zero hρ hb (by omega : 2 * (p : ℤ) ≤ 2 * n) hf
  obtain ⟨P,hP,hact⟩ := hF.recover a hs hz (fun s _ => rep s)
  obtain ⟨ψ,hψ⟩ := lift_coordinates (hr := hr) (hT := hT) r (fun i => (hr' i).1) P
  have hp := (Fact.out : p.Prime).one_lt
  have hev (s : ℕ) (h : s < p) : pointAt ψ (s : k) = u^s := by
    rw [hψ]
    simp only [hP s h,ha]
  have hpw (t : k) : ρ (pointAt ψ t) = powerAt p (ρ u) t := by
    rw [hψ,map_list_prod,List.map_ofFn]
    exact hact t
  refine ⟨hs,ψ,by simpa using hev 0 (by omega),by simpa using hev 1 hp,hpw,fun s t => ?_⟩
  rw [hpw,hpw,hpw,powerAt_add layer_antitone hs hz]

end AlgebraicGeometry.GroupScheme.LowHeight
