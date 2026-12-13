import Mathlib.LinearAlgebra.RootSystem.Defs
import Workbench.CompleteReducibility.Dynamic

/-!
# Tables of bad/good/torsion primes, root subsets, and R-parabolic / R-Levi subgroups

This file contains three independent pieces, none of which connects a root datum or a Dynkin type
to an actual group scheme.

1. **Tables of primes by Dynkin type (`SimpleDynkinType`)**. `SimpleDynkinType` is an inductive
   type listing `A_n, B_n, C_n, D_n, G_2, F_4, E_6, E_7, E_8`. `IsBadPrime`, `IsGoodChar`,
   `IsVeryGoodChar` and `IsTorsionPrime` are *definitions by cases*, i.e. the standard tables
   written out by hand (they are not derived from root systems, highest roots or cohomology, and the
   Dynkin type carries no link to any algebraic group). The only results are finite case checks:
   every torsion prime is bad (`isTorsionPrime_imp_isBadPrime`), `0` and every `p > 5` is good
   (`isGoodChar_zero`, `isGoodChar_of_gt_five`), very good ↔ good for the exceptional types, and `3`
   is bad but not torsion for `G_2`. (For the degenerate small ranks `B_0, B_1, C_0, C_1, D_0, ...`
   the tables are applied literally, e.g. `2` is bad for `B_1`, contrary to `B_1 = A_1`.)
2. **Sets of roots determined by a cocharacter in Mathlib's `RootDatum`**:
   `parabolicRoots`, `leviRoots`, `unipotentRoots` (`⟨α, c⟩ ≥ 0`, `= 0`, `> 0`), with elementary
   closure properties under root addition and `Ψ_P(c) ∩ Ψ_P(-c) = Ψ_L(c)`. These are combinatorial
   sets of indices; they are not related here to the dynamic subgroups `P_G(c)`, `L_G(c)` of
   `Dynamic.lean`.
3. **R-parabolic and R-Levi subgroups of `G(R)`**, for an affine group scheme `G = Spec A` over a
   commutative ring `R`, defined as the subgroups `P_G(c)`, `L_G(c)` of `Dynamic.lean` for
   cocharacters `c` defined over `R`:
   * `trivialCocharacter`: the constant cocharacter `1 : 𝔾ₘ ⟶ G`, giving `P_G(1) = L_G(1) = ⊤`.
   * `IsRParabolic`, `IsRLevi`, `IsRLeviOf`: definitions.
   * Conjugation invariance of these notions (`isRParabolic_conj`, `isRLevi_conj`, `isRLeviOf_conj`).
   * `dynamicParabolic_conj_of_mem` and `isRLeviOf_conj_of_mem_unipotent`: for `p ∈ P_G(c)`,
     `P_G(p · c) = P_G(c)`; and for `u ∈ U_G(c)`, `u L_G(c) u⁻¹ = L_G(u · c)` is an R-Levi subgroup
     of `P_G(c)`. (The converse, that all R-Levi subgroups of `P_G(c)` arise this way, is not proved.)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

/-! ### Tables of Good, Very Good, Bad, and Torsion Primes by Dynkin Type -/

section PrimesAndTypes

/-- The irreducible Dynkin types of simple algebraic groups. -/
inductive SimpleDynkinType : Type
  | A (n : ℕ)
  | B (n : ℕ)
  | C (n : ℕ)
  | D (n : ℕ)
  | G2
  | F4
  | E6
  | E7
  | E8
  deriving DecidableEq, Repr

namespace SimpleDynkinType

/-- The rank of a simple Dynkin type. -/
def rank : SimpleDynkinType → ℕ
  | A n => n
  | B n => n
  | C n => n
  | D n => n
  | G2 => 2
  | F4 => 4
  | E6 => 6
  | E7 => 7
  | E8 => 8

/-- Predicate distinguishing the five exceptional Dynkin types `G₂, F₄, E₆, E₇, E₈`. -/
def isExceptional : SimpleDynkinType → Prop
  | G2 | F4 | E6 | E7 | E8 => True
  | _ => False

/-- The bad primes of a simple Dynkin type, written out as a table. (A prime is bad if it divides a
coefficient of the highest root in a simple root basis; this definition is by cases and the
connection with highest roots is not formalised.)
* none for `A_n`,
* `2` for `B_n, C_n, D_n`,
* `2, 3` for `G_2, F_4, E_6, E_7`,
* `2, 3, 5` for `E_8`. -/
def IsBadPrime : SimpleDynkinType → ℕ → Prop
  | A _, _ => False
  | B _, p => p = 2
  | C _, p => p = 2
  | D _, p => p = 2
  | G2, p => p = 2 ∨ p = 3
  | F4, p => p = 2 ∨ p = 3
  | E6, p => p = 2 ∨ p = 3
  | E7, p => p = 2 ∨ p = 3
  | E8, p => p = 2 ∨ p = 3 ∨ p = 5

/-- A characteristic `p` (`0` or a prime) is good for `t` if `p` is not a bad prime for `t`. -/
def IsGoodChar (t : SimpleDynkinType) (p : ℕ) : Prop :=
  ¬ t.IsBadPrime p

/-- A characteristic `p` is very good for `t` if it is good for `t` and, when `t = A_n` and
`p ≠ 0`, `p` does not divide `n + 1`. -/
def IsVeryGoodChar : SimpleDynkinType → ℕ → Prop
  | A n, p => p = 0 ∨ ¬ (p ∣ n + 1)
  | t, p => t.IsGoodChar p

/-- Steinberg's torsion primes for a simply connected simple algebraic group of type `t`, written
out as a table (the primes dividing the torsion of `H*(G, ℤ)`; the table is not derived from this,
nor is the relation to non-toral elementary abelian `p`-subgroups formalised):
* none for `A_n, C_n`,
* `2` for `B_n` (`n ≥ 3`), `D_n` (`n ≥ 4`), `G_2`,
* `2, 3` for `F_4, E_6, E_7`,
* `2, 3, 5` for `E_8`. -/
def IsTorsionPrime : SimpleDynkinType → ℕ → Prop
  | A _, _ => False
  | C _, _ => False
  | B n, p => 3 ≤ n ∧ p = 2
  | D n, p => 4 ≤ n ∧ p = 2
  | G2, p => p = 2
  | F4, p => p = 2 ∨ p = 3
  | E6, p => p = 2 ∨ p = 3
  | E7, p => p = 2 ∨ p = 3
  | E8, p => p = 2 ∨ p = 3 ∨ p = 5

/-- Every torsion prime of a simple Dynkin type is a bad prime (finite check against the tables). -/
theorem isTorsionPrime_imp_isBadPrime (t : SimpleDynkinType) (p : ℕ) :
    t.IsTorsionPrime p → t.IsBadPrime p := by
  cases t <;> simp [IsTorsionPrime, IsBadPrime]
  tauto

/-- Characteristic `0` is good for every simple Dynkin type (table check). -/
theorem isGoodChar_zero (t : SimpleDynkinType) : t.IsGoodChar 0 := by
  cases t <;> simp [IsGoodChar, IsBadPrime]

/-- Characteristic `0` is very good for every simple Dynkin type. -/
theorem isVeryGoodChar_zero (t : SimpleDynkinType) : t.IsVeryGoodChar 0 := by
  cases t <;> simp [IsVeryGoodChar, IsGoodChar, IsBadPrime]

/-- Every characteristic `p > 5` is good for every simple Dynkin type (table check). -/
theorem isGoodChar_of_gt_five (t : SimpleDynkinType) {p : ℕ} (hp : 5 < p) :
    t.IsGoodChar p := by
  cases t <;> simp [IsGoodChar, IsBadPrime] <;> omega

/-- For exceptional Dynkin types (`G₂, F₄, E₆, E₇, E₈`), very good characteristic coincides with
good characteristic (table check). -/
theorem isVeryGoodChar_iff_isGoodChar_of_exceptional {t : SimpleDynkinType}
    (ht : t.isExceptional) (p : ℕ) :
    t.IsVeryGoodChar p ↔ t.IsGoodChar p := by
  cases t <;> simp_all [isExceptional, IsVeryGoodChar, IsGoodChar]

/-- For `G₂`, `3` is a bad prime that is *not* a torsion prime (table check). -/
theorem G2_three_bad_not_torsion :
    SimpleDynkinType.G2.IsBadPrime 3 ∧ ¬ SimpleDynkinType.G2.IsTorsionPrime 3 := by
  simp [IsBadPrime, IsTorsionPrime]

end SimpleDynkinType

end PrimesAndTypes

/-! ### Parabolic, Levi, and Unipotent Root Subsets of Mathlib's `RootDatum` -/

section RootDatumSubsets

variable {I X₁ X₂ : Type*} [AddCommGroup X₁] [AddCommGroup X₂]

/-- The parabolic set of roots `Ψ_P(c) = {α ∈ Φ | ⟨α, c⟩ ≥ 0}` determined by a cocharacter
`c : X₂` in a root datum `P : RootDatum I X₁ X₂`. -/
def parabolicRoots (P : RootDatum I X₁ X₂) (c : X₂) : Set I :=
  {i : I | 0 ≤ P.toLinearMap (P.root i) c}

/-- The Levi subsystem of roots `Ψ_L(c) = {α ∈ Φ | ⟨α, c⟩ = 0}` determined by `c : X₂`. -/
def leviRoots (P : RootDatum I X₁ X₂) (c : X₂) : Set I :=
  {i : I | P.toLinearMap (P.root i) c = 0}

/-- The unipotent (strictly positive) root subset `Ψ_U(c) = {α ∈ Φ | ⟨α, c⟩ > 0}`. -/
def unipotentRoots (P : RootDatum I X₁ X₂) (c : X₂) : Set I :=
  {i : I | 0 < P.toLinearMap (P.root i) c}

lemma leviRoots_subset_parabolicRoots (P : RootDatum I X₁ X₂) (c : X₂) :
    leviRoots P c ⊆ parabolicRoots P c :=
  fun _ hi => le_of_eq hi.symm

lemma unipotentRoots_subset_parabolicRoots (P : RootDatum I X₁ X₂) (c : X₂) :
    unipotentRoots P c ⊆ parabolicRoots P c :=
  fun i hi => le_of_lt (show 0 < P.toLinearMap (P.root i) c from hi)

lemma disjoint_leviRoots_unipotentRoots (P : RootDatum I X₁ X₂) (c : X₂) :
    Disjoint (leviRoots P c) (unipotentRoots P c) := by
  rw [Set.disjoint_left]
  intro i h0 hpos
  exact (ne_of_gt hpos) h0

lemma parabolicRoots_eq_union (P : RootDatum I X₁ X₂) (c : X₂) :
    parabolicRoots P c = leviRoots P c ∪ unipotentRoots P c := by
  ext i
  simp only [parabolicRoots, leviRoots, unipotentRoots, Set.mem_ofPred_eq, Set.mem_union]
  omega

/-- Opposite parabolic root subsets intersect in the Levi root subset:
`Ψ_P(c) ∩ Ψ_P(-c) = Ψ_L(c)`. -/
lemma parabolicRoots_inter_neg (P : RootDatum I X₁ X₂) (c : X₂) :
    parabolicRoots P c ∩ parabolicRoots P (-c) = leviRoots P c := by
  ext i
  simp only [parabolicRoots, leviRoots, Set.mem_inter_iff, Set.mem_ofPred_eq, map_neg]
  omega

/-- `parabolicRoots P c` is closed under root addition. -/
lemma parabolicRoots_closed_add (P : RootDatum I X₁ X₂) (c : X₂) {i j k : I}
    (hi : i ∈ parabolicRoots P c) (hj : j ∈ parabolicRoots P c)
    (hsum : P.root k = P.root i + P.root j) :
    k ∈ parabolicRoots P c := by
  change 0 ≤ P.toLinearMap (P.root k) c
  rw [hsum, map_add, LinearMap.add_apply]
  exact add_nonneg hi hj

/-- `leviRoots P c` is closed under root addition. -/
lemma leviRoots_closed_add (P : RootDatum I X₁ X₂) (c : X₂) {i j k : I}
    (hi : i ∈ leviRoots P c) (hj : j ∈ leviRoots P c)
    (hsum : P.root k = P.root i + P.root j) :
    k ∈ leviRoots P c := by
  change P.toLinearMap (P.root k) c = 0
  rw [hsum, map_add, LinearMap.add_apply, hi, hj, add_zero]

/-- `unipotentRoots P c` is closed under root addition. -/
lemma unipotentRoots_closed_add (P : RootDatum I X₁ X₂) (c : X₂) {i j k : I}
    (hi : i ∈ unipotentRoots P c) (hj : j ∈ unipotentRoots P c)
    (hsum : P.root k = P.root i + P.root j) :
    k ∈ unipotentRoots P c := by
  change 0 < P.toLinearMap (P.root k) c
  rw [hsum, map_add, LinearMap.add_apply]
  exact add_pos hi hj

/-- `leviRoots P c` is symmetric (`α ∈ Ψ_L(c) ↔ -α ∈ Ψ_L(c)`). -/
lemma leviRoots_neg_root (P : RootDatum I X₁ X₂) (c : X₂) {i j : I}
    (hi : i ∈ leviRoots P c) (hneg : P.root j = -P.root i) :
    j ∈ leviRoots P c := by
  change P.toLinearMap (P.root j) c = 0
  rw [hneg, map_neg, LinearMap.neg_apply, hi, neg_zero]

end RootDatumSubsets

/-! ### R-Parabolic and R-Levi Subgroups of `G(R)` -/

section RParabolicAndRLevi

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- The trivial (constant identity) cocharacter `1 : 𝔾ₘ ⟶ G` of any group scheme `G`. -/
noncomputable def trivialCocharacter (G : Over (Spec ↧R)) [GrpObj G] : Cocharacter R G where
  hom := 1
  isMonHom := inferInstance

lemma conjOrbitHom_trivial :
    conjOrbitHom R A (trivialCocharacter R ((Spec ↧A).asOver (Spec ↧R))) =
      gmProjPointsHom R A := by
  apply MonoidHom.ext; intro g
  change (1 : Points _ (Gm R)) * gmProjPointsHom R A g * 1⁻¹ = gmProjPointsHom R A g
  simp

lemma dynamicLevi_trivial :
    dynamicLevi R A (trivialCocharacter R ((Spec ↧A).asOver (Spec ↧R))) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_dynamicLevi_iff, conjOrbitHom_trivial]

lemma dynamicParabolic_trivial :
    dynamicParabolic R A (trivialCocharacter R ((Spec ↧A).asOver (Spec ↧R))) = ⊤ := by
  rw [eq_top_iff, ← dynamicLevi_trivial R A]
  exact dynamicLevi_le_dynamicParabolic R A _

lemma dynamicUnipotent_trivial :
    dynamicUnipotent R A (trivialCocharacter R ((Spec ↧A).asOver (Spec ↧R))) = ⊥ := by
  have hinf := dynamicLevi_inf_dynamicUnipotent R A
    (trivialCocharacter R ((Spec ↧A).asOver (Spec ↧R)))
  rw [dynamicLevi_trivial, top_inf_eq] at hinf
  exact hinf

/-- A subgroup `P ≤ G(R)` is an R-parabolic subgroup (in the sense of Richardson, as used by
Bate–Martin–Röhrle) if `P = P_G(c)` for some cocharacter `c : 𝔾ₘ,R ⟶ G` defined over `R`. This is
only the definition: the facts that over an algebraically closed field the R-parabolic subgroups of
a reductive group are exactly its parabolic subgroups, and the behaviour over non-perfect fields,
are not formalised. -/
def IsRParabolic (P : Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))) : Prop :=
  ∃ c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)), P = dynamicParabolic R A c

/-- A subgroup `L ≤ G(R)` is an R-Levi subgroup if `L = L_G(c)` for some cocharacter `c`. -/
def IsRLevi (L : Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))) : Prop :=
  ∃ c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)), L = dynamicLevi R A c

/-- `L` is an R-Levi subgroup of the R-parabolic `P` if there exists a cocharacter `c` with
`P = P_G(c)` and `L = L_G(c)`. -/
def IsRLeviOf (L P : Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))) : Prop :=
  ∃ c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)),
    P = dynamicParabolic R A c ∧ L = dynamicLevi R A c

lemma top_isRParabolic : IsRParabolic R A ⊤ :=
  ⟨trivialCocharacter R _, (dynamicParabolic_trivial R A).symm⟩

lemma top_isRLevi : IsRLevi R A ⊤ :=
  ⟨trivialCocharacter R _, (dynamicLevi_trivial R A).symm⟩

lemma top_isRLeviOf_top : IsRLeviOf R A ⊤ ⊤ :=
  ⟨trivialCocharacter R _, (dynamicParabolic_trivial R A).symm, (dynamicLevi_trivial R A).symm⟩

lemma isRLeviOf_le {L P : Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))}
    (h : IsRLeviOf R A L P) : L ≤ P := by
  rcases h with ⟨c, rfl, rfl⟩
  exact dynamicLevi_le_dynamicParabolic R A c

/-- Conjugate of a subgroup `H ≤ G(R)` by `g ∈ G(R)`: `g H g⁻¹ = {g h g⁻¹ | h ∈ H}`. -/
def conjSubgroup {G : Type*} [Group G] (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

@[simp]
lemma mem_conjSubgroup_iff {G : Type*} [Group G] (g : G) (H : Subgroup G) (x : G) :
    x ∈ conjSubgroup g H ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hh
  · intro hx
    exact ⟨g⁻¹ * x * g, hx, by simp [MulAut.conj_apply, mul_assoc]⟩

lemma conjSubgroup_dynamicParabolic
    (g : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))
    (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    conjSubgroup g (dynamicParabolic R A c) =
      dynamicParabolic R A (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) c) := by
  ext x
  rw [mem_conjSubgroup_iff, mem_dynamicParabolic_conj_iff]

lemma conjSubgroup_dynamicLevi
    (g : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))
    (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    conjSubgroup g (dynamicLevi R A c) =
      dynamicLevi R A (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) c) := by
  ext x
  rw [mem_conjSubgroup_iff, mem_dynamicLevi_conj_iff]

/-- Any conjugate of an R-parabolic subgroup is an R-parabolic subgroup. -/
lemma isRParabolic_conj {P : Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))}
    (hP : IsRParabolic R A P) (g : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)) :
    IsRParabolic R A (conjSubgroup g P) := by
  rcases hP with ⟨c, rfl⟩
  exact ⟨Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) c,
    conjSubgroup_dynamicParabolic R A g c⟩

/-- Any conjugate of an R-Levi subgroup is an R-Levi subgroup. -/
lemma isRLevi_conj {L : Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))}
    (hL : IsRLevi R A L) (g : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)) :
    IsRLevi R A (conjSubgroup g L) := by
  rcases hL with ⟨c, rfl⟩
  exact ⟨Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) c,
    conjSubgroup_dynamicLevi R A g c⟩

/-- Conjugation preserves the relation "`L` is an R-Levi subgroup of `P`". -/
lemma isRLeviOf_conj {L P : Subgroup (Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R))}
    (h : IsRLeviOf R A L P) (g : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)) :
    IsRLeviOf R A (conjSubgroup g L) (conjSubgroup g P) := by
  rcases h with ⟨c, rfl, rfl⟩
  exact ⟨Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) c,
    conjSubgroup_dynamicParabolic R A g c, conjSubgroup_dynamicLevi R A g c⟩

/-- If `p ∈ P_G(c)` (in particular, if `p ∈ U_G(c)`), then `P_G(p · c) = P_G(c)`. -/
theorem dynamicParabolic_conj_of_mem (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    {p : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)}
    (hp : p ∈ dynamicParabolic R A c) :
    dynamicParabolic R A (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ p) c) =
      dynamicParabolic R A c := by
  ext x
  rw [mem_dynamicParabolic_conj_iff]
  constructor
  · intro h
    have h' := mul_mem (mul_mem hp h) (inv_mem hp)
    simpa [mul_assoc] using h'
  · intro h
    exact mul_mem (mul_mem (inv_mem hp) h) hp

/-- For any `u ∈ U_G(c)`, the conjugate `u L_G(c) u⁻¹` is an R-Levi subgroup of the same
R-parabolic `P_G(c)`. (Only this direction is proved; not that every R-Levi of `P_G(c)` is of this
form.) -/
theorem isRLeviOf_conj_of_mem_unipotent (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R)))
    {u : Points ((Spec ↧A).asOver (Spec ↧R)) (baseSpec R)}
    (hu : u ∈ dynamicUnipotent R A c) :
    IsRLeviOf R A (conjSubgroup u (dynamicLevi R A c)) (dynamicParabolic R A c) := by
  have hu_p : u ∈ dynamicParabolic R A c := dynamicUnipotent_le_dynamicParabolic R A c hu
  refine ⟨Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ u) c, ?_, ?_⟩
  · exact (dynamicParabolic_conj_of_mem R A c hu_p).symm
  · exact conjSubgroup_dynamicLevi R A u c

end RParabolicAndRLevi

end GroupScheme

end AlgebraicGeometry
