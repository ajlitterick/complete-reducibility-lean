import AlgGroups.Structure.BialgEquivTransport
import AlgGroups.Structure.TorusIndependence
import AlgGroups.RootData.DynkinClassification

/-!
# Recognising type `A_n`, and independence of the maximal torus

Let `G = Spec A` be a connected reductive group with maximal torus `T = Spec (A ⧸ I)`.

* `isOfDynkinType_A_of_weights`: if there are characters `χ_0, …, χ_n ∈ X(T)` (`n ≥ 1`) with
  `Φ(G, T) = {χ_i - χ_j : i ≠ j}` and homomorphisms `c_i : X(T) → ℤ` with
  `(c_i - c_j)(χ_l) = δ_il - δ_jl`, then `(G, T)` has type `A_n`. The roots need not span `X(T)`
  rationally, so this covers `GL_{n+1}` as well as `SL_{n+1}`; `Structure.MatrixGroup.RootDatumOfModel`
  only treats semisimple groups.
* `isSimplyConnected_A_of_weights`: if moreover the `χ_i` generate `X(T)` and `∑ χ_i = 0`, then `G` is
  simply connected.
* `isOfDynkinType_of_isMaxTorus`, `isSimplyConnected_of_isMaxTorus`: Dynkin type and simple
  connectedness do not depend on the maximal torus, for every connected reductive group.
-/

open CategoryTheory AlgebraicGeometry Module

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

section Conjugacy

/-- **The Dynkin type does not depend on the maximal torus** (`G` connected reductive). -/
theorem isOfDynkinType_of_isMaxTorus {I₀ I : Ideal A} [I₀.IsHopfIdeal k] [IsDomain (A ⧸ I₀)]
    [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))} {hT₀ : IsMaxTorusIdeal k A I₀}
    (hT : IsMaxTorusIdeal k A I) {t : SimpleDynkinType} (h : IsOfDynkinType I₀ hred hT₀ t) :
    IsOfDynkinType I hred hT t := by
  obtain ⟨g, hg⟩ := maximalTori_conjugate I₀ hT₀.isTorus hT₀.forall_eq I hT.isTorus hT.forall_eq
  exact isOfDynkinType_of_iff (conjBialgEquiv g) I₀ I (fun a => by rw [← hg]; rfl)
    hred hT₀ hred hT h

/-- **Simple connectedness does not depend on the maximal torus** (`G` connected reductive). -/
theorem isSimplyConnected_of_isMaxTorus {I₀ I : Ideal A} [I₀.IsHopfIdeal k] [IsDomain (A ⧸ I₀)]
    [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))} {hT₀ : IsMaxTorusIdeal k A I₀}
    (hT : IsMaxTorusIdeal k A I) (h : IsSimplyConnected I₀ hred hT₀) :
    IsSimplyConnected I hred hT := by
  obtain ⟨g, hg⟩ := maximalTori_conjugate I₀ hT₀.isTorus hT₀.forall_eq I hT.isTorus hT.forall_eq
  exact isSimplyConnected_of_iff (conjBialgEquiv g) I₀ I (fun a => by rw [← hg]; rfl)
    hred hT₀ hred hT h

/-- **The rank of `X(T)` does not depend on the maximal torus.** -/
theorem finrank_charLattice_eq_of_isMaxTorus {I₀ I : Ideal A} [I₀.IsHopfIdeal k]
    [IsDomain (A ⧸ I₀)] [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT₀ : IsMaxTorusIdeal k A I₀)
    (hT : IsMaxTorusIdeal k A I) :
    finrank ℤ (CharLattice k I) = finrank ℤ (CharLattice k I₀) := by
  obtain ⟨ψ, -⟩ := exists_charLatticeEquiv_image_rootSet (k := k) hT₀ hT
  exact ψ.toIntLinearEquiv.finrank_eq

end Conjugacy

section TypeA

variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k ((Spec ↧A).asOver (Spec ↧k))) (hT : IsMaxTorusIdeal k A I)
variable {n : ℕ} (χ : Fin (n + 1) → CharLattice k I)
variable (hΦ : ∀ α, α ∈ rootSet I hT.isTorus ↔ ∃ i j, i ≠ j ∧ α = χ i - χ j)
variable (c : Fin (n + 1) → CharLattice k I →+ ℤ)
variable (hc : ∀ i j l, c i (χ l) - c j (χ l) = (if i = l then 1 else 0) - (if j = l then 1 else 0))

/-- The root `χ_i - χ_j`. -/
noncomputable def rootA {i j : Fin (n + 1)} (hij : i ≠ j) : rootSet I hT.isTorus :=
  ⟨χ i - χ j, (hΦ _).2 ⟨i, j, hij, rfl⟩⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A] [IsDomain (A ⧸ I)] in
include hc in
/-- The reflection `x ↦ x - (c_i - c_j)(x) (χ_i - χ_j)` permutes the `χ_l` by the transposition
`(i j)`. -/
lemma sub_smul_weight_eq_swap (i j l : Fin (n + 1)) :
    χ l - (c i - c j) (χ l) • (χ i - χ j) = χ (Equiv.swap i j l) := by
  rw [AddMonoidHom.sub_apply, hc]
  by_cases h1 : i = l
  · subst h1
    by_cases h2 : j = i
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : j = l
    · subst h2; simp [h1]
    · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)]; simp [h1, h2]

include hc in
/-- The coroot of `χ_i - χ_j` agrees with `c_i - c_j` on the `ℤ`-span of the roots. -/
lemma coroot_rootA_apply {i j : Fin (n + 1)} (hij : i ≠ j) {x : CharLattice k I}
    (hx : x ∈ Submodule.span ℤ (rootSet I hT.isTorus : Set (CharLattice k I))) :
    (reductiveRootDatum I hred hT).coroot (rootA I hT χ hΦ hij) x = (c i - c j) x := by
  let _ : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  have hα : χ i - χ j ∈ rootSet I hT.isTorus := (hΦ _).2 ⟨i, j, hij, rfl⟩
  obtain ⟨hc2, hcs⟩ := weylRootDatum_s_smul I hred hT hα
  have ha2 : (c i - c j) (χ i - χ j) = 2 := by
    rw [map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, hc, hc]
    simp [hij, hij.symm]
  have hma : Set.MapsTo (fun x => x - (c i - c j) x • (χ i - χ j)) (rootSet I hT.isTorus)
      (rootSet I hT.isTorus) := by
    intro y hy
    obtain ⟨a, b, hab, rfl⟩ := (hΦ _).1 hy
    refine (hΦ _).2 ⟨Equiv.swap i j a, Equiv.swap i j b, fun h => hab ((Equiv.swap i j).injective h), ?_⟩
    rw [← sub_smul_weight_eq_swap I χ c hc, ← sub_smul_weight_eq_swap I χ c hc]
    change _ - (c i - c j) (χ a - χ b) • _ = _
    rw [map_sub, sub_smul]
    abel
  have hmb : Set.MapsTo (fun x => x - (reductiveRootDatum I hred hT).coroot
      (rootA I hT χ hΦ hij) x • (χ i - χ j)) (rootSet I hT.isTorus) (rootSet I hT.isTorus) := by
    intro y hy
    have hy' : y ∈ (weylRootDatum I hred hT).Φ := by rw [weylRootDatum_Φ]; exact hy
    have := (weylRootDatum I hred hT).smul_mem ((weylRootDatum I hred hT).s (χ i - χ j)) hy'
    rw [hcs y, weylRootDatum_Φ] at this
    exact this
  have key := Module.Dual.eq_of_preReflection_mapsTo' (R := ℤ) (finite_rootSet I hT.isTorus)
    (Submodule.subset_span hα)
    (f := ((reductiveRootDatum I hred hT).coroot (rootA I hT χ hΦ hij)).toIntLinearMap)
    (g := (c i - c j).toIntLinearMap) hc2
    (fun y hy => by simpa [Module.preReflection_apply] using hmb hy) (by simpa using ha2)
    (fun y hy => by simpa [Module.preReflection_apply] using hma hy)
  exact congrArg (fun F => F ⟨x, hx⟩) key

include hc in
/-- The pairing of `reductiveRootDatum` on the roots `χ_a - χ_b`, `χ_i - χ_j`. -/
lemma pairing_rootA {a b i j : Fin (n + 1)} (hab : a ≠ b) (hij : i ≠ j) :
    (reductiveRootDatum I hred hT).pairing (rootA I hT χ hΦ hab) (rootA I hT χ hΦ hij) =
      ((if i = a then 1 else 0) - (if j = a then 1 else 0)) -
        ((if i = b then 1 else 0) - (if j = b then 1 else 0)) := by
  rw [reductiveRootDatum_pairing_eq_coroot_root]
  refine (coroot_rootA_apply I hred hT χ hΦ c hc hij
    (Submodule.subset_span (rootA I hT χ hΦ hab).2)).trans ?_
  change (c i - c j) (χ a - χ b) = _
  rw [map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, hc, hc]

/-- The `i`-th simple root `χ_i - χ_{i+1}`. -/
noncomputable def simpleRootA (i : Fin n) : rootSet I hT.isTorus :=
  rootA I hT χ hΦ (Fin.castSucc_lt_succ (i := i)).ne

include hc in
lemma pairing_simpleRootA (i j : Fin n) :
    (reductiveRootDatum I hred hT).pairing (simpleRootA I hT χ hΦ i) (simpleRootA I hT χ hΦ j) =
      CartanMatrix.A n i j := by
  rw [simpleRootA, simpleRootA, pairing_rootA I hred hT χ hΦ c hc]
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

include hc in
/-- Every root and its coroot lie in the spans of the simple roots and simple coroots. -/
lemma mem_span_simpleRootA (α : rootSet I hT.isTorus) :
    (reductiveRootDatum I hred hT).root α ∈ Submodule.span ℤ
        (Set.range fun i => (reductiveRootDatum I hred hT).root (simpleRootA I hT χ hΦ i)) ∧
      (reductiveRootDatum I hred hT).coroot α ∈ Submodule.span ℤ
        (Set.range fun i => (reductiveRootDatum I hred hT).coroot (simpleRootA I hT χ hΦ i)) := by
  set P := reductiveRootDatum I hred hT with hP
  set SR := Submodule.span ℤ (Set.range fun i => P.root (simpleRootA I hT χ hΦ i))
  set SC := Submodule.span ℤ (Set.range fun i => P.coroot (simpleRootA I hT χ hΦ i))
  have hrefl : ∀ a b : rootSet I hT.isTorus, P.root a ∈ SR ∧ P.coroot a ∈ SC →
      P.root b ∈ SR ∧ P.coroot b ∈ SC →
      P.root (P.reflectionPerm a b) ∈ SR ∧ P.coroot (P.reflectionPerm a b) ∈ SC := by
    intro a b ha hb
    rw [P.root_reflectionPerm, P.coroot_reflectionPerm, P.reflection_apply, P.coreflection_apply]
    exact ⟨SR.sub_mem hb.1 (SR.smul_mem _ ha.1), SC.sub_mem hb.2 (SC.smul_mem _ ha.2)⟩
  have hsimple : ∀ i, P.root (simpleRootA I hT χ hΦ i) ∈ SR ∧
      P.coroot (simpleRootA I hT χ hΦ i) ∈ SC := fun i =>
    ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.subset_span ⟨i, rfl⟩⟩
  -- the reflection in `χ_i - χ_j` permutes the roots by the transposition `(i j)`
  have hswap : ∀ {i j a b : Fin (n + 1)} (hij : i ≠ j) (hab : a ≠ b)
      (h' : Equiv.swap i j a ≠ Equiv.swap i j b),
      P.reflectionPerm (rootA I hT χ hΦ hij) (rootA I hT χ hΦ hab) = rootA I hT χ hΦ h' := by
    intro i j a b hij hab h'
    apply P.root.injective
    rw [P.root_reflectionPerm, P.reflection_apply]
    change (χ a - χ b) - P.coroot (rootA I hT χ hΦ hij) (χ a - χ b) • (χ i - χ j) =
      χ (Equiv.swap i j a) - χ (Equiv.swap i j b)
    have h1 : P.coroot (rootA I hT χ hΦ hij) (χ a - χ b) = (c i - c j) (χ a - χ b) :=
      coroot_rootA_apply I hred hT χ hΦ c hc hij (Submodule.subset_span (rootA I hT χ hΦ hab).2)
    rw [h1, ← sub_smul_weight_eq_swap I χ c hc, ← sub_smul_weight_eq_swap I χ c hc, map_sub, sub_smul]
    abel
  have hpos : ∀ d : ℕ, ∀ i j : Fin (n + 1), ∀ hij : i ≠ j, j.val = i.val + d + 1 →
      P.root (rootA I hT χ hΦ hij) ∈ SR ∧ P.coroot (rootA I hT χ hΦ hij) ∈ SC := by
    intro d
    induction d with
    | zero =>
      intro i j hij hd
      have hi : i.val < n := by omega
      have e1 : i = (⟨i.val, hi⟩ : Fin n).castSucc := by ext; rfl
      have e2 : j = (⟨i.val, hi⟩ : Fin n).succ := by ext; simp [hd]
      have : rootA I hT χ hΦ hij = simpleRootA I hT χ hΦ ⟨i.val, hi⟩ :=
        Subtype.ext (by change χ i - χ j = χ _ - χ _; rw [← e1, ← e2])
      rw [this]; exact hsimple _
    | succ d ih =>
      intro i j hij hd
      let m : Fin (n + 1) := ⟨j.val - 1, by omega⟩
      have him : i ≠ m := fun h => by have := congrArg Fin.val h; simp [m] at this; omega
      have hmj : m ≠ j := fun h => by have := congrArg Fin.val h; simp [m] at this; omega
      have h1 := ih i m him (by simp [m]; omega)
      have hmn : m.val < n := by simp [m]; omega
      have e1 : m = (⟨m.val, hmn⟩ : Fin n).castSucc := by ext; rfl
      have e2 : j = (⟨m.val, hmn⟩ : Fin n).succ := by ext; simp [m]; omega
      have h2 : P.root (rootA I hT χ hΦ hmj) ∈ SR ∧ P.coroot (rootA I hT χ hΦ hmj) ∈ SC := by
        have : rootA I hT χ hΦ hmj = simpleRootA I hT χ hΦ ⟨m.val, hmn⟩ :=
          Subtype.ext (by change χ m - χ j = χ _ - χ _; rw [← e1, ← e2])
        rw [this]; exact hsimple _
      have hi' : Equiv.swap m j i = i := Equiv.swap_apply_of_ne_of_ne him hij
      have hm' : Equiv.swap m j m = j := Equiv.swap_apply_left _ _
      have h3 := hrefl _ _ h2 h1
      rw [hswap hmj him (by rw [hi', hm']; exact hij)] at h3
      have : rootA I hT χ hΦ (show Equiv.swap m j i ≠ Equiv.swap m j m by
          rw [hi', hm']; exact hij) = rootA I hT χ hΦ hij :=
        Subtype.ext (by change χ _ - χ _ = χ _ - χ _; rw [hi', hm'])
      rwa [this] at h3
  obtain ⟨i, j, hij, hα⟩ := (hΦ _).1 α.2
  have hα' : α = rootA I hT χ hΦ hij := Subtype.ext hα
  rw [hα']
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : i.val ≠ j.val) with h | h
  · exact hpos (j.val - i.val - 1) i j hij (by omega)
  · have h1 := hpos (i.val - j.val - 1) j i hij.symm (by omega)
    have h2 := hrefl _ _ h1 h1
    rw [hswap hij.symm hij.symm (by simpa using hij)] at h2
    have : rootA I hT χ hΦ (show Equiv.swap j i j ≠ Equiv.swap j i i by simpa using hij) =
        rootA I hT χ hΦ hij :=
      Subtype.ext (by change χ _ - χ _ = χ _ - χ _; simp)
    rwa [this] at h2

include hΦ hc in
/-- **Recognising type `A_n`.** If `Φ(G, T) = {χ_i - χ_j : i ≠ j}` for characters `χ_0, …, χ_n` that
are separated by homomorphisms `c_i : X(T) → ℤ` in the sense that `(c_i - c_j)(χ_l) = δ_il - δ_jl`,
then `(G, T)` has type `A_n`. The group need not be semisimple. -/
theorem isOfDynkinType_A_of_weights : IsOfDynkinType I hred hT (SimpleDynkinType.A n) := by
  classical
  have : (reductiveRootDatum I hred hT).IsCrystallographic :=
    isCrystallographic_reductiveRootDatum I hred hT
  have : Finite (rootSet I hT.isTorus) := finite_rootSet_subtype I hT
  set P := reductiveRootDatum I hred hT with hP
  let sIdx : Fin n → rootSet I hT.isTorus := simpleRootA I hT χ hΦ
  have hpair : ∀ i j, P.pairing (sIdx i) (sIdx j) = CartanMatrix.A n i j :=
    pairing_simpleRootA I hred hT χ hΦ c hc
  have hpairIn : ∀ i j, P.pairingIn ℤ (sIdx i) (sIdx j) = CartanMatrix.A n i j := fun i j => by
    have := P.algebraMap_pairingIn ℤ (sIdx i) (sIdx j)
    rw [← hpair]; simpa using this
  have hli : LinearIndependent ℤ (P.root ∘ sIdx) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have : Matrix.vecMul g (CartanMatrix.A n) = 0 := by
      funext j
      have h := congrArg (P.coroot (sIdx j)) hg
      rw [map_sum, map_zero] at h
      rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, smul_eq_mul, ← hpair]; rfl
    have hdet : (CartanMatrix.A n).det ≠ 0 := by rw [det_A]; positivity
    exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet this) i
  have hinj : Function.Injective sIdx := fun a b h => hli.injective (congrArg P.root h)
  let s : Finset (rootSet I hT.isTorus) := Finset.univ.image sIdx
  have hscoe : (s : Set (rootSet I hT.isTorus)) = Set.range sIdx := by simp [s]
  have h₀ : LinearIndepOn ℤ P.root (s : Set (rootSet I hT.isTorus)) := by
    rw [hscoe, ← Set.image_univ]
    exact LinearIndepOn.image_of_comp sIdx P.root hli.linearIndepOn_univ
  have h₁ : (s : Set (rootSet I hT.isTorus)).Pairwise fun i j => P.pairingIn ℤ i j ≤ 0 := by
    rw [hscoe]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hij
    rw [hpairIn]
    exact (isFiniteCartan_A n).offDiag_nonpos a b fun h => hij (by rw [h])
  have h₂ : ∀ i, P.coroot i ∈ Submodule.span ℤ (P.coroot '' (s : Set (rootSet I hT.isTorus))) := by
    intro i
    rw [hscoe, ← Set.range_comp]
    exact (mem_span_simpleRootA I hred hT χ hΦ c hc i).2
  have h₃ : ∀ i, P.root i ∈ Submodule.span ℤ (P.root '' (s : Set (rootSet I hT.isTorus))) := by
    intro i
    rw [hscoe, ← Set.range_comp]
    exact (mem_span_simpleRootA I hred hT χ hΦ c hc i).1
  let b := RootPairing.Base.mkOfPairwiseLEZero P h₀ h₁ h₂ h₃
  have hb : b.support = s := RootPairing.Base.mkOfPairwiseLEZero_support P h₀ h₁ h₂ h₃
  let f : Fin n → b.support := fun a => ⟨sIdx a, by rw [hb]; simp [s]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a c h => hinj (congrArg Subtype.val h), fun x => ?_⟩
    have hx : x.1 ∈ s := hb ▸ x.2
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hx
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨b, Equiv.ofBijective f hf, ?_⟩
  ext i j
  exact hpairIn i j

include hΦ hc in
/-- **Simple connectedness in type `A_n`.** In the situation of `isOfDynkinType_A_of_weights`, if the
`χ_i` generate `X(T)` and `∑ χ_i = 0`, then `G` is simply connected. -/
theorem isSimplyConnected_A_of_weights (hgen : AddSubgroup.closure (Set.range χ) = ⊤)
    (hsum : ∑ i, χ i = 0) : IsSimplyConnected I hred hT := by
  set P := reductiveRootDatum I hred hT with hP
  -- the roots span a subgroup of finite index
  have hspan : ∀ x : CharLattice k I, ((n : ℤ) + 1) • x ∈
      Submodule.span ℤ (rootSet I hT.isTorus : Set (CharLattice k I)) := by
    have hχ : ∀ l, ((n : ℤ) + 1) • χ l ∈
        Submodule.span ℤ (rootSet I hT.isTorus : Set (CharLattice k I)) := by
      intro l
      have : ((n : ℤ) + 1) • χ l = ∑ i, (χ l - χ i) := by
        rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← natCast_zsmul]
        push_cast; rfl
      rw [this]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases h : l = i
      · subst h; simp
      · exact Submodule.subset_span ((hΦ _).2 ⟨l, i, h, rfl⟩)
    intro x
    have hx : x ∈ AddSubgroup.closure (Set.range χ) := by rw [hgen]; trivial
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => obtain ⟨l, rfl⟩ := hy; exact hχ l
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
    | neg a _ ha => rw [smul_neg]; exact Submodule.neg_mem _ ha
  have hcor : ∀ {i j : Fin (n + 1)} (hij : i ≠ j) (x : CharLattice k I),
      P.coroot (rootA I hT χ hΦ hij) x = c i x - c j x := by
    intro i j hij x
    have h := coroot_rootA_apply I hred hT χ hΦ c hc hij (hspan x)
    rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at h
    exact mul_left_cancel₀ (by positivity) h
  unfold IsSimplyConnected
  rw [eq_top_iff]
  intro y _
  let z : Fin (n + 1) := Fin.last n
  have hy0 : ∑ i, y (χ i) = 0 := by rw [← map_sum, hsum, map_zero]
  have hy : y = ∑ i, y (χ i) • (if h : i ≠ z then P.coroot (rootA I hT χ hΦ h) else 0) := by
    refine AddMonoidHom.ext fun x => ?_
    have hx : x ∈ AddSubgroup.closure (Set.range χ) := by rw [hgen]; trivial
    induction hx using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      have h1 : ∀ i, (y (χ i) • (if h : i ≠ z then P.coroot (rootA I hT χ hΦ h) else 0) :
          CocharLattice k I) (χ l) =
          y (χ i) * ((if i = l then 1 else 0) - (if z = l then 1 else 0)) := by
        intro i
        change y (χ i) • ((if h : i ≠ z then P.coroot (rootA I hT χ hΦ h) else 0 :
          CocharLattice k I) (χ l)) = _
        rw [smul_eq_mul]
        congr 1
        by_cases h : i = z
        · subst h; simp
        · rw [dite_eq_left h, hcor, hc]
      rw [AddMonoidHom.finsetSum_apply, Finset.sum_congr rfl fun i _ => h1 i]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy0]
      simp
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ← ha, ← hb]
    | neg a _ ha => rw [map_neg, map_neg, ← ha]
  rw [hy]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  split_ifs with h
  · exact Submodule.subset_span ⟨_, rfl⟩
  · exact Submodule.zero_mem _

end TypeA

end GroupScheme
end AlgebraicGeometry
