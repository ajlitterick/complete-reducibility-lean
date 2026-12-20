import AlgGroups.Structure.Dynamic.Dynamic
import AlgGroups.Foundations.Subgroup

/-!
# R-parabolic and R-Levi subgroups; cocharacters of closed subgroup schemes

* `trivialCocharacter`, `IsRParabolic`, `IsRLevi`, `IsRLeviOf`, `conjSubgroup`, and their
  conjugation invariance, for an affine group scheme `G = Spec A` over a commutative ring.
* Conjugation and homomorphisms (`conjBy_comp_hom`, `conjSubgroup_eq_smul`, ...).
* `ClosedSubgroupScheme.cocharacter`: a cocharacter of a closed subgroup scheme `K` as one of `G`.
* `LeviConjugacy`: conjugacy of R-Levi subgroups, as a property of `K ≤ G` (proved in
  `AlgGroups.Structure.LeviConjugacy`).

(Split on 2026-12-20 from the former `Reductive.lean` and `RelativeCR.lean`; no content changed.)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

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

section RelativePieces

open scoped Pointwise

/-! ### Conjugation and homomorphisms -/

section ConjHom

variable {S : Scheme.{u}}

/-- A homomorphism of group schemes intertwines conjugation by a rational point `x` with
conjugation by its image. -/
lemma conjBy_comp_hom {G H : Over S} [GrpObj G] [GrpObj H] (φ : G ⟶ H) [IsMonHom φ]
    (x : kPoints G) : conjBy x ≫ φ = φ ≫ conjBy (x ≫ φ) := by
  rw [comp_conjBy]
  have h : conjBy x = (CartesianMonoidalCategory.toUnit G ≫ x) * 𝟙 G *
      (CartesianMonoidalCategory.toUnit G ≫ x)⁻¹ := by
    have := comp_conjBy x (𝟙 G)
    rwa [Category.id_comp] at this
  rw [h]
  change homPoints φ G _ = _
  rw [map_mul, map_mul, map_inv]
  simp [homPoints]

/-- `conjSubgroup g H` is Mathlib's pointwise conjugate `MulAut.conj g • H`. -/
lemma conjSubgroup_eq_smul {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    conjSubgroup g H = MulAut.conj g • H :=
  rfl

lemma conjSubgroup_mono {G : Type*} [Group G] (g : G) {H H' : Subgroup G} (h : H ≤ H') :
    conjSubgroup g H ≤ conjSubgroup g H' :=
  Subgroup.map_mono h

lemma conjSubgroup_conjSubgroup_inv {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    conjSubgroup g (conjSubgroup g⁻¹ H) = H := by
  ext x; simp [mem_conjSubgroup_iff, mul_assoc]

lemma conjSubgroup_inv_conjSubgroup {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    conjSubgroup g⁻¹ (conjSubgroup g H) = H := by
  ext x; simp [mem_conjSubgroup_iff, mul_assoc]

end ConjHom

/-! ### Cocharacters of a closed subgroup scheme -/

section Cocharacters

variable (R : Type u) [CommRing R]

/-- The map `Y(K) → Y(G)` induced by the inclusion of a closed subgroup scheme `K ≤ G`. -/
noncomputable def ClosedSubgroupScheme.cocharacter {G : Over (Spec ↧R)} [GrpObj G]
    (K : ClosedSubgroupScheme G) (c : Cocharacter R K.carrier) : Cocharacter R G :=
  Cocharacter.map R K.incl c

@[simp]
lemma ClosedSubgroupScheme.cocharacter_hom {G : Over (Spec ↧R)} [GrpObj G]
    (K : ClosedSubgroupScheme G) (c : Cocharacter R K.carrier) :
    (K.cocharacter R c).hom = c.hom ≫ K.incl :=
  rfl

/-- `Y(K) → Y(G)` is injective. -/
lemma ClosedSubgroupScheme.cocharacter_injective {G : Over (Spec ↧R)} [GrpObj G]
    (K : ClosedSubgroupScheme G) : Function.Injective (K.cocharacter R) := by
  intro c₁ c₂ h
  apply Cocharacter.ext
  exact K.pointsHom_injective (Gm R) (congrArg Cocharacter.hom h)

/-- For `K = G`, the map `Y(K) → Y(G)` is the identity. -/
@[simp]
lemma ClosedSubgroupScheme.top_cocharacter {G : Over (Spec ↧R)} [GrpObj G]
    (c : Cocharacter R (ClosedSubgroupScheme.top G).carrier) :
    (ClosedSubgroupScheme.top G).cocharacter R c = (c : Cocharacter R G) :=
  Cocharacter.ext R (Category.comp_id c.hom)

/-- `Y(K) → Y(G)` is equivariant for conjugation by points of `K`. -/
lemma ClosedSubgroupScheme.cocharacter_conj {G : Over (Spec ↧R)} [GrpObj G]
    (K : ClosedSubgroupScheme G) (x : kPoints K.carrier) (c : Cocharacter R K.carrier) :
    K.cocharacter R (Cocharacter.conj R x c) = Cocharacter.conj R (x ≫ K.incl) (K.cocharacter R c) := by
  apply Cocharacter.ext
  change (c.hom ≫ conjBy x) ≫ K.incl = (c.hom ≫ K.incl) ≫ conjBy (x ≫ K.incl)
  rw [Category.assoc, Category.assoc, conjBy_comp_hom]

/-- The image in `Y(G)` of the trivial cocharacter of `K` is the trivial cocharacter of `G`. -/
@[simp]
lemma ClosedSubgroupScheme.cocharacter_trivial {G : Over (Spec ↧R)} [GrpObj G]
    (K : ClosedSubgroupScheme G) :
    K.cocharacter R (trivialCocharacter R K.carrier) = trivialCocharacter R G := by
  apply Cocharacter.ext
  exact map_one (homPoints K.incl (Gm R))

end Cocharacters

section LeviConjugacyDef

/-- **Conjugacy of R-Levi subgroups**, stated as a property of `K ≤ G` (proved for
`G` reductive over an algebraically closed field as `leviConjugacy_of_isReductive`): if `λ, ν ∈ Y(K)` and `P_λ = P_ν` in `G`, then some point `u` of `K` lying in
`U_λ = R_u(P_λ)` satisfies `L_{u·λ} = L_ν`.

For reductive `K ≤ G` over an algebraically closed field this is the combination of
* Bate–Martin–Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161 (2005),
  Corollary 6.7, applied to `K`: R-Levi subgroups of the R-parabolic subgroup `P_λ(K)` are
  `R_u(P_λ(K))`-conjugate; and
* Bate–Martin–Röhrle–Tange, *Complete reducibility and conjugacy classes of tuples in algebraic
  groups and Lie algebras*, Math. Z. 269 (2011), Lemma 3.3(i): if `u L_λ(K) u⁻¹ = L_ν(K)` then
  `u L_λ u⁻¹ = L_ν`.

The proof in `AlgGroups.Structure.LeviConjugacy` is different: it uses conjugacy of maximal tori
and the symmetry of the roots under negation, and does not need `K` to be reductive. -/
def LeviConjugacy (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]
    (K : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧R))) : Prop :=
  ∀ c ν : Cocharacter R K.carrier,
    dynamicParabolic R A (K.cocharacter R c) = dynamicParabolic R A (K.cocharacter R ν) →
    ∃ x : Points K.carrier (baseSpec R),
      x ≫ K.incl ∈ dynamicUnipotent R A (K.cocharacter R c) ∧
      dynamicLevi R A (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ (x ≫ K.incl))
        (K.cocharacter R c)) = dynamicLevi R A (K.cocharacter R ν)

end LeviConjugacyDef

end RelativePieces

end GroupScheme

end AlgebraicGeometry
