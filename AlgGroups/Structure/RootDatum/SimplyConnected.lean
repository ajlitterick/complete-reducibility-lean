/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Lie.WeightSpaceMap
import AlgGroups.RootData.LeviCover
import AlgGroups.Structure.RootDatum.RootDatumBridge

/-!
# Simply connected groups and simply connected covers of Levi components

Let `G = Spec A` be a connected reductive group over an algebraically closed field `k` with maximal
torus `T = Spec (A ⧸ I)`.

* `IsSimplyConnected I hred hT`: the coroots span `Y(T)`.
* `IsOfDynkinType I hred hT t`: the root datum of `(G, T)` has a base whose Cartan matrix is
  `t.cartanMatrix` (for canonical `t` this says that the root system is irreducible of type `t`).
* `eq_zero_of_coroot_eq_zero_of_isSimplyConnected`: in a simply connected group, a character
  orthogonal to every coroot is trivial.
* `SimplyConnectedCoversOfLeviComponents k A`: the statement (proved as `simplyConnectedCoversOfLeviComponents` in
  `ReductiveReps.Isomorphism.LeviComponentCovers`) that for every maximal torus `T`, cocharacter `c` and irreducible component `Φ₁` of
  `Φ(L_c, T) = {α | ⟨α, c⟩ = 0}`, there is a simply connected simple group `M̃ → G` whose root datum
  is `Φ₁`, compatibly with roots, coroots and root spaces.  Sources: Springer, *Linear Algebraic
  Groups*, 2nd ed., 8.1.13 and 9.6.5.
* `LeviCover.of_simplyConnectedCovers`: the output of this statement is a `LeviCover`
  (`Structure/RootDatum/LeviCover`).
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme

section Defs

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-! ### Simply connected groups and Dynkin types -/

/-- A connected reductive group `G = Spec A` with maximal torus `T = Spec (A ⧸ I)` is *simply
connected* if the coroots span `Y(T)`. (For semisimple `G` this is the usual notion; in general it
says the derived group is simply connected and `G` is semisimple.) -/
def IsSimplyConnected (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I) : Prop :=
  Submodule.span ℤ (Set.range (reductiveRootDatum I hred hT).coroot) = ⊤

/-- The root datum of `(G, T)` has a base `b` and an indexing `e : Fin t.rank ≃ b.support` in which
its Cartan matrix is `t.cartanMatrix`. For canonical `t` this says the root system is irreducible
of type `t`. -/
def IsOfDynkinType (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    (t : SimpleDynkinType) : Prop :=
  ∃ (b : (reductiveRootDatum I hred hT).Base) (e : Fin t.rank ≃ b.support),
    b.cartanMatrix.submatrix e e = t.cartanMatrix

end Defs

/-! ### Orthogonality to the coroots -/

section SC

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- The pairing of the root datum of `(G, T)`: `⟨α_i, α_j^∨⟩ = α_j^∨(α_i)`. -/
theorem reductiveRootDatum_pairing_eq_coroot_root (i j : rootSet I hT.isTorus) :
    (reductiveRootDatum I hred hT).pairing i j =
      (reductiveRootDatum I hred hT).coroot j ((reductiveRootDatum I hred hT).root i) := rfl

/-- In a simply connected group, a character orthogonal to every coroot is trivial. -/
theorem eq_zero_of_coroot_eq_zero_of_isSimplyConnected (hsc : IsSimplyConnected I hred hT) (x : CharLattice k I)
    (hx : ∀ i, (reductiveRootDatum I hred hT).coroot i x = 0) : x = 0 := by
  have hy : ∀ y : CocharLattice k I, y x = 0 := by
    intro y
    have hy : y ∈ Submodule.span ℤ (Set.range (reductiveRootDatum I hred hT).coroot) := by
      rw [hsc]; trivial
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hx i
    | zero => rfl
    | add a b _ _ ha hb => simp [ha, hb]
    | smul n a _ ha => simp [ha]
  let _ : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  let bs := Module.Free.chooseBasis ℤ (CharLattice k I)
  have : bs.repr x = 0 := by
    ext i
    exact hy (bs.coord i).toAddMonoidHom
  simpa using this

end SC

/-! ### Simply connected covers of the simple factors of Levi subgroups -/

section Cover

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- **Simply connected covers of the simple factors of Levi subgroups**, for `G = Spec A`.

For every maximal torus `T = Spec (A ⧸ I)` of the connected reductive group `G`, every `c ∈ Y(T)`
and every irreducible component `Φ₁` of `Φ(L_c, T) = {α | ⟨α, c⟩ = 0}`, there are a connected
reductive, simply connected group `M̃ = Spec A'` whose root datum is irreducible of some canonical
type `t`, a maximal torus `T̃ = Spec (A' ⧸ I')`, and a homomorphism `π : M̃ → G` (comorphism the
bialgebra map `f : A →ₐc[k] A'`) with `π(T̃) ≤ T` (`I ≤ f⁻¹(I')`), such that, writing
`res : X(T) → X(T̃)` for `χ ↦ χ ∘ π`:
* (i) `res` maps `Φ₁` bijectively onto `Φ(M̃, T̃)`, and `π ∘ α̃^∨ = α^∨` (i.e. `α̃^∨ ∘ res = α^∨`
  in `Y(T) = Hom(X(T), ℤ)`) when `res α = α̃`;
* (ii) `dπ` maps `Lie(M̃)_{α̃}` bijectively onto `Lie(G)_α` when `res α = α̃`.

Source: the derived group of `L_c` is semisimple, its simple factors correspond to the
irreducible components of `Φ(L_c, T)`, and each has a simply connected central cover (Springer,
*Linear Algebraic Groups*, 2nd ed., 8.1.13 and 9.6.5). The cover `π` is a central isogeny onto the
simple factor `M₁`; that `π(M̃) ≤ L_c` and `ker π` is central are not recorded, as they are not
needed here. -/
def SimplyConnectedCoversOfLeviComponents (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A] :
    Prop :=
  ∀ (hred : IsReductive k (Spec[k] A))
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I)
    (c : CocharLattice k I) (i₀ : rootSet I hT.isTorus), c i₀.1 = 0 →
  ∃ (A' : Type u) (_ : CommRing A') (_ : HopfAlgebra k A') (_ : Algebra.FiniteType k A')
    (_ : IsDomain A') (hred' : IsReductive k (Spec[k] A'))
    (I' : Ideal A') (_ : I'.IsHopfIdeal k) (_ : IsDomain (A' ⧸ I'))
    (hT' : IsMaxTorusIdeal k A' I') (f : A →ₐc[k] A') (hle : I ≤ I'.comap f),
    IsSimplyConnected I' hred' hT' ∧
    (∃ t : SimpleDynkinType, t.IsCanonical ∧ IsOfDynkinType I' hred' hT' t) ∧
    Set.BijOn (fun i => charLatticeRes f I I' hle ((reductiveRootDatum I hred hT).root i))
      (leviRootComponent (reductiveRootDatum I hred hT) c i₀) (Set.range (reductiveRootDatum I' hred' hT').root) ∧
    ∀ i ∈ leviRootComponent (reductiveRootDatum I hred hT) c i₀, ∀ i' : rootSet I' hT'.isTorus,
      charLatticeRes f I I' hle ((reductiveRootDatum I hred hT).root i) =
        (reductiveRootDatum I' hred' hT').root i' →
      ((reductiveRootDatum I' hred' hT').coroot i').comp (charLatticeRes f I I' hle) =
          (reductiveRootDatum I hred hT).coroot i ∧
        Set.BijOn (PointDerivation.map f)
          (pdWeightSpace I' hT'.isTorus ((reductiveRootDatum I' hred' hT').root i'))
          (pdWeightSpace I hT.isTorus ((reductiveRootDatum I hred hT).root i))

end Cover

/-! ### The cover gives a `LeviCover` -/

section ToLeviCover

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable {A' : Type u} [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']

/-- The output of `SimplyConnectedCoversOfLeviComponents` for `(c, i₀)` gives `LeviCover`. -/
theorem LeviCover.of_simplyConnectedCovers {I : Ideal A} [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    {hred : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}
    {hred' : IsReductive k (Spec[k] A')}
    {I' : Ideal A'} [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')] {hT' : IsMaxTorusIdeal k A' I'}
    {f : A →ₐc[k] A'} {hle : I ≤ I'.comap f} {c : CocharLattice k I} {i₀ : rootSet I hT.isTorus}
    (hc : c i₀.1 = 0) (hsc : IsSimplyConnected I' hred' hT')
    (hbij : Set.BijOn (fun i => charLatticeRes f I I' hle ((reductiveRootDatum I hred hT).root i))
      (leviRootComponent (reductiveRootDatum I hred hT) c i₀) (Set.range (reductiveRootDatum I' hred' hT').root))
    (hcomp : ∀ i ∈ leviRootComponent (reductiveRootDatum I hred hT) c i₀, ∀ i' : rootSet I' hT'.isTorus,
      charLatticeRes f I I' hle ((reductiveRootDatum I hred hT).root i) =
        (reductiveRootDatum I' hred' hT').root i' →
      ((reductiveRootDatum I' hred' hT').coroot i').comp (charLatticeRes f I I' hle) =
          (reductiveRootDatum I hred hT).coroot i ∧
        Set.BijOn (PointDerivation.map f)
          (pdWeightSpace I' hT'.isTorus ((reductiveRootDatum I' hred' hT').root i'))
          (pdWeightSpace I hT.isTorus ((reductiveRootDatum I hred hT).root i))) :
    LeviCover (reductiveRootDatum I hred hT) (reductiveRootDatum I' hred' hT') c i₀
      (charLatticeRes f I I' hle) where
  pair_eq _ _ := rfl
  pair_eq' _ _ := rfl
  apply_root_eq_zero := hc
  maps_root i hi := by
    obtain ⟨i', hi'⟩ := hbij.mapsTo hi
    exact ⟨i', hi'⟩
  surjective i' := by
    obtain ⟨i, hi, he⟩ := hbij.surjOn ⟨i', rfl⟩
    exact ⟨i, hi, he⟩
  coroot_comp_res i hi i' h := (hcomp i hi i' h).1
  coroots_span := hsc

end ToLeviCover

end GroupScheme
end AlgebraicGeometry
