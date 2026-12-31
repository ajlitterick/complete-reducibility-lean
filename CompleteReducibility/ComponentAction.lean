import AlgGroups.Structure.Disconnected.ComponentMaps
import ReductiveReps.ComponentAveraging
import CompleteReducibility.DisconnectedKempf
import CompleteReducibility.EpimorphismCR
import CompleteReducibility.LinearlyReductiveExtension
import CompleteReducibility.NormalSubgroupRelative

/-! # Complete reducibility under normalisation and passage to a component cover

Two reductions to a cover of the identity component. For a subgroup Y
of Q the relevant index is [Y : Y ∩ Q°]. It can be smaller than [Y : Y°].
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)
local notation:max "idI" R:max => identityComponentIdeal k R
/-- A central cover of Q° tests complete reducibility in Q when the image
of Y in the group of components has order invertible in k. -/
theorem cr_on_cover_iff [IsDomain A] [_root_.IsReduced B]
    (f : B →ₐc[k] A) (hf : (pull f).range = V (idI B))
    (Y : Subgroup (Pt B))
    (hr : IsReductive k (Spec[k] A)) (hs : IsReductive k (Spec[k] B))
    (hk : (pull f).ker ≤ Subgroup.center (Pt A))
    (hi : (Subgroup.relIndex (V (idI B) ⊓ Y) Y : k) ≠ 0) :
    IsGCompletelyReducible k A ((Y.comap (pull f)).map (ev A).toMonoidHom) ↔
      IsGCompletelyReducible k B (Y.map (ev B).toMonoidHom) := by
  let Z := V (idI B) ⊓ Y
  obtain ⟨q,hq,he⟩ := factor_component f hf
  have hc (x : Pt A) (hx : pull q x = 1) : x ∈ Subgroup.center (Pt A) := by
    apply hk
    rw [MonoidHom.mem_ker,← he,MonoidHom.comp_apply,hx,map_one]
  have hm : (Y.comap (inc (idI B))).map (inc (idI B)) = Z := by
    rw [Subgroup.map_comap_eq,inc_range]
  rw [← he,← comap_comap,
    ← isGCompletelyReducible_comap_iff_of_central_ker hr q hq hc
      (isReductive_quotient_identityComponentIdeal hs),
    ← isGCompletelyReducible_map_pull_iff_of_normal (idI B) hs
      (fun g n hn => (normal_killSubgroup_identityComponentIdeal (k := k) (B := B)).conj_mem n hn g),
    hm]
  have hn : ∀ g ∈ Y, ∀ n ∈ Z, g * n * g⁻¹ ∈ Z := fun g hg n hn =>
    ⟨(normal_killSubgroup_identityComponentIdeal (k := k) (B := B)).conj_mem n hn.1 g,
      Y.mul_mem (Y.mul_mem hg hn.2) (Y.inv_mem hg)⟩
  exact ⟨isGCompletelyReducible_of_relIndex_ne_zero hs inf_le_right hn hi,
    isGCompletelyReducible_of_normalises hs inf_le_right hn⟩

omit [Algebra.FiniteType k A] in
/-- Restrict to the intersection with Q°, use Clifford theory in one
direction and the averaging lemma in the other, and pull back the action. -/
theorem semisimple_on_cover_iff (f : B →ₐc[k] A) (hf : (pull f).range = V (idI B))
    (Y : Subgroup (Pt B))
    {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (ρ : Representation k (Pt B) W)
    (hi : (Subgroup.relIndex (V (idI B) ⊓ Y) Y : k) ≠ 0) :
    (Representation.restrict (ρ.comp (pull f)) (Y.comap (pull f))).IsSemisimpleRepresentation ↔
      (ρ.restrict Y).IsSemisimpleRepresentation := by
  let Z := V (idI B) ⊓ Y
  have he : (Y.comap (pull f)).map (pull f) = Z := by
    rw [Subgroup.map_comap_eq,hf]
  constructor
  · intro h
    refine Representation.isSemisimpleRepresentation_restrict_of_relIndex_ne_zero
      (N := Z) inf_le_right hi (h.of_same_operators ?_ ?_)
    · exact fun g => ⟨⟨pull f g,he.le ⟨g,g.2,rfl⟩⟩,rfl⟩
    · intro g
      obtain ⟨x,hx,e⟩ := he.ge g.2
      exact ⟨⟨x,hx⟩,congrArg ρ e⟩
  · intro h
    have : ((V (idI B)).subgroupOf Y).Normal :=
      (normal_killSubgroup_identityComponentIdeal (k := k) (B := B)).subgroupOf Y
    refine (h.restrict_normal ((V (idI B)).subgroupOf Y)).of_same_operators ?_ ?_
    · intro g
      obtain ⟨x,hx⟩ := hf.ge (show g.1.1 ∈ V (idI B) from g.2)
      exact ⟨⟨x,show pull f x ∈ Y from hx.symm ▸ g.1.2⟩,congrArg ρ hx⟩
    · exact fun g => ⟨⟨⟨pull f g,g.2⟩,hf.le ⟨g,rfl⟩⟩,rfl⟩

end AlgebraicGeometry.GroupScheme
