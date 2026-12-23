import CompleteReducibility.GCR
import AlgGroups.Structure.CentralizerE

/-!
# Results on `G`-complete reducibility, as named propositions

Results of Bate, Martin and Röhrle, stated here as propositions (`def … : Prop`) about a fixed group
`G = Spec A` over an algebraically closed field `k`. All of them are proved in later files, named in the docstrings;
theorems in files before those take them as hypotheses. Closed subgroups are given by Hopf ideals `K` of `A`, through their groups
of `k`-points `killSubgroup K ≤ G(k)`; a subgroup of `G(k)` is regarded as a subgroup of the points
of the scheme via `Spec.mapMulEquiv`, as in `IsGCompletelyReducible`.

* `NormalSubgroupGCROfGCR k A`: a closed normal subgroup of a `G`-completely reducible closed
  subgroup is `G`-completely reducible (BMR 2005, Thm. 3.10 = BMR 2008, Thm. 1.1).
* `GCRIffNormalSubgroupCR k A`: for `N` closed normal in `G` and `K ≤ N` closed, `K` is
  `G`-completely reducible iff it is `N`-completely reducible (BMR 2008, Prop. 2.8).
* `CentralizerGCROfGCR k A`: the centraliser of a `G`-completely reducible closed subgroup is
  `G`-completely reducible (BMR 2005, Cor. 3.17; §6.3 for `G` non-connected).
* `IdentityComponentReductiveOfGCR k A`: a `G`-completely reducible closed subgroup has reductive
  identity component (BMR 2005, §2.4, after Serre; §6.2 for `G` non-connected).
* `GCROfNormalGCRFiniteQuotient k A`: if `N` is closed normal in the closed subgroup `H`, `N` is
  `G`-completely reducible and `[H : N]` is finite and prime to `p`, then `H` is `G`-completely
  reducible (BMR 2008, Cor. 3.7(ii), for the linearly reductive quotient `H/N` a finite
  `p'`-group).
* `GCRIffFiniteIndexSubgroupCR k A`: for `H` closed of finite index in `G` and `K ≤ H` closed, `K`
  is `H`-completely reducible iff it is `G`-completely reducible (BMR 2008, Prop. 2.12).

The library's `IsGCompletelyReducible` is the R-parabolic/R-Levi definition of BMR 2005, §6, and
`IsReductive` (smooth affine, trivial geometric unipotent radical) does not require connectedness,
so all of them are stated for possibly non-connected `G`: as in BMR 2008, and for `CentralizerGCROfGCR` and
`IdentityComponentReductiveOfGCR` by BMR 2005, §6.2 and §6.3.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

attribute [local instance] finiteType_quotient

variable (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- **Normal subgroups of `G`-completely reducible subgroups.** Let `G = Spec A` be a
reductive group over `k = k̄`, possibly non-connected. Let `H = killSubgroup K_H` be a closed
subgroup of `G` and `N = killSubgroup K_N` a closed subgroup normal in `H`. If `H` is
`G`-completely reducible, then so is `N`. No restriction on the characteristic.

Sources: M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*,
Invent. Math. 161 (2005), no. 1, 177–218, Theorem 3.10, p. 190 (for connected reductive `G`);
M. Bate, B. Martin, G. Röhrle, *Complete reducibility and commuting subgroups*, J. reine angew.
Math. 621 (2008), 213–235, Theorem 1.1, p. 213 (for `G` reductive, possibly non-connected; all
subgroups closed, `k` algebraically closed).

Proved: `normalSubgroupGCROfGCR_disc` in `CompleteReducibility.DisconnectedKempf`. -/
def NormalSubgroupGCROfGCR : Prop :=
  IsReductive k ((Spec ↧A).asOver (Spec ↧k)) →
    ∀ (K_H K_N : Ideal A) [K_H.IsHopfIdeal k] [K_N.IsHopfIdeal k],
      killSubgroup (k := k) K_N ≤ killSubgroup (k := k) K_H →
      (∀ h ∈ killSubgroup (k := k) K_H, ∀ n ∈ killSubgroup (k := k) K_N,
        h * n * h⁻¹ ∈ killSubgroup (k := k) K_N) →
      IsGCompletelyReducible k A
        ((killSubgroup (k := k) K_H).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) →
      IsGCompletelyReducible k A
        ((killSubgroup (k := k) K_N).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)

/-- **Complete reducibility relative to a normal subgroup.** Let `G = Spec A` be a
reductive group over `k = k̄`, possibly non-connected, and let `N = Spec (A ⧸ K_N)` be a closed
(reduced) subgroup of `G`, normal in `G`. Let `K = killSubgroup K'` be a closed subgroup of `N`,
given by a Hopf ideal `K'` of `A ⧸ K_N`. Then `K` is `G`-completely reducible if and only if `K`
is `N`-completely reducible. No restriction on the characteristic.

Source: M. Bate, B. Martin, G. Röhrle, *Complete reducibility and commuting subgroups*, J. reine
angew. Math. 621 (2008), 213–235, Proposition 2.8, p. 218 (`G` reductive, possibly non-connected;
all subgroups closed; `k` algebraically closed). Also M. Bate, B. Martin, G. Röhrle, *Complete
reducibility in algebraic groups* (book), Proposition 4.2.9.

Proved: `gcrIffNormalSubgroupCR` in `CompleteReducibility.NormalSubgroupRelative`. -/
def GCRIffNormalSubgroupCR : Prop :=
  IsReductive k ((Spec ↧A).asOver (Spec ↧k)) →
    ∀ (K_N : Ideal A) [K_N.IsHopfIdeal k], _root_.IsReduced (A ⧸ K_N) →
      (∀ g : WithConv (A →ₐ[k] k), ∀ n ∈ killSubgroup (k := k) K_N,
        g * n * g⁻¹ ∈ killSubgroup (k := k) K_N) →
      ∀ (K' : Ideal (A ⧸ K_N)) [K'.IsHopfIdeal k],
        (IsGCompletelyReducible k A
            (((killSubgroup (k := k) K').map
              (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K_N))).map
              (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
          IsGCompletelyReducible k (A ⧸ K_N)
            ((killSubgroup (k := k) K').map
              (Spec.mapMulEquiv (R := k) (S := A ⧸ K_N) (T := k)).toMonoidHom))

/-- **The centraliser of a `G`-completely reducible subgroup.** Let `G = Spec A` be a
reductive group over `k = k̄`, possibly disconnected, and let `H = killSubgroup K` be a
closed subgroup of `G`. If `H` is `G`-completely reducible, then so is its centraliser `C_G(H)` (the closed subgroup whose
`k`-points are `C_{G(k)}(H)`). No restriction on the characteristic.

Source: M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*,
Invent. Math. 161 (2005), no. 1, 177–218, Corollary 3.17, p. 192 (connected reductive `G`,
`k` algebraically closed, `H` closed); for `G` not necessarily connected, §6.3 of the same paper (with the
convention stated before §6.2, p. 212: the results of §3 hold for non-connected `G` unless otherwise stated).

Proved: `centralizerGCROfGCR_disc` in `CompleteReducibility.DisconnectedKempf`. -/
def CentralizerGCROfGCR : Prop :=
  IsReductive k ((Spec ↧A).asOver (Spec ↧k)) →
    ∀ (K : Ideal A) [K.IsHopfIdeal k],
      IsGCompletelyReducible k A
        ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) →
      IsGCompletelyReducible k A
        ((Subgroup.centralizer ((killSubgroup (k := k) K : Subgroup (WithConv (A →ₐ[k] k))) :
            Set (WithConv (A →ₐ[k] k)))).map
          (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)

/-- **`G`-completely reducible subgroups have reductive identity component.** Let
`G = Spec A` be a reductive group over `k = k̄`, possibly disconnected, and let `H = killSubgroup K` be a
closed subgroup of `G`. If `H` is `G`-completely reducible, then its identity component
`H° = Spec (A ⧸ closureIdentityIdeal H)` is reductive. No restriction on the characteristic.

Source: M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*,
Invent. Math. 161 (2005), no. 1, 177–218, §2.4, p. 183 (connected reductive `G`, `k`
algebraically closed, `H` closed), quoting J.-P. Serre, *The notion of complete reducibility in
group theory*, Moursund Lectures, University of Oregon, 1998, Property 4. For `G` not necessarily
connected: §6.2 of the BMR paper ("a `G`-cr subgroup of `G` is non-connected reductive", i.e. has
reductive identity component); §6.3 extends the results of §3 on `G`-complete reducibility to this case.

Proved: `identityComponentReductiveOfGCR_disc` in `CompleteReducibility.DisconnectedKempf`. -/
def IdentityComponentReductiveOfGCR : Prop :=
  IsReductive k ((Spec ↧A).asOver (Spec ↧k)) →
    ∀ (K : Ideal A) [K.IsHopfIdeal k],
      IsGCompletelyReducible k A
        ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) →
      IsReductive k ((Spec ↧(A ⧸ closureIdentityIdeal
        (killSubgroup (k := k) K : Subgroup (WithConv (A →ₐ[k] k))))).asOver (Spec ↧k))

/-- **Extensions by finite groups of order prime to `p`.** Let `G = Spec A` be a reductive
group over `k = k̄`, possibly non-connected, of characteristic `p ≥ 0`. Let `H = killSubgroup K_H`
be a closed subgroup of `G` and `N = killSubgroup K_N` a closed subgroup normal in `H`, such that
the index `[H : N]` (of `k`-points) is finite and, if `p > 0`, prime to `p`; this is encoded as
`([H : N] : k) ≠ 0` (in characteristic `0` it says `[H : N] ≠ 0`, i.e. finite; Mathlib's index is
`0` for infinite index). If `N` is `G`-completely reducible, then so is `H`.

This is the instance of the source with `H/N` a finite group of order prime to `p`; such groups are
linearly reductive (Maschke; Nagata, see BMR 2008, §2.1), which is the hypothesis of the source.

Source: M. Bate, B. Martin, G. Röhrle, *Complete reducibility and commuting subgroups*, J. reine
angew. Math. 621 (2008), 213–235, Corollary 3.7(ii), p. 222 (`G` reductive, possibly
non-connected; `N ≤ H` closed subgroups with `N` normal in `H`; if `H/N` is linearly reductive,
then `H` is `G`-completely reducible iff `N` is). Only the implication `N` `G`-cr ⇒ `H` `G`-cr is
stated here; the converse is `NormalSubgroupGCROfGCR`.

Proved: `gcrOfNormalGCRFiniteQuotient` in `CompleteReducibility.LinearlyReductiveExtension`. -/
def GCROfNormalGCRFiniteQuotient : Prop :=
  IsReductive k ((Spec ↧A).asOver (Spec ↧k)) →
    ∀ (K_H K_N : Ideal A) [K_H.IsHopfIdeal k] [K_N.IsHopfIdeal k],
      killSubgroup (k := k) K_N ≤ killSubgroup (k := k) K_H →
      (∀ h ∈ killSubgroup (k := k) K_H, ∀ n ∈ killSubgroup (k := k) K_N,
        h * n * h⁻¹ ∈ killSubgroup (k := k) K_N) →
      (((killSubgroup (k := k) K_N).relIndex (killSubgroup (k := k) K_H) : ℕ) : k) ≠ 0 →
      IsGCompletelyReducible k A
        ((killSubgroup (k := k) K_N).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) →
      IsGCompletelyReducible k A
        ((killSubgroup (k := k) K_H).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)

/-- **Complete reducibility in a subgroup of finite index.** Let `G = Spec A` be a
reductive group over `k = k̄`, possibly non-connected, and let `H = Spec (A ⧸ K_H)` be a closed
(reduced) subgroup of `G` whose group of `k`-points has finite index in `G(k)`. Let
`K = killSubgroup K'` be a closed subgroup of `H`, given by a Hopf ideal `K'` of `A ⧸ K_H`. Then `K`
is `H`-completely reducible if and only if `K` is `G`-completely reducible. No restriction on the
characteristic.

Source: M. Bate, B. Martin, G. Röhrle, *Complete reducibility and commuting subgroups*, J. reine
angew. Math. 621 (2008), 213–235, Proposition 2.12, p. 219 (`G` reductive, possibly
non-connected; `K ≤ H` closed subgroups, `H` of finite index in `G`). Also M. Bate, B. Martin,
G. Röhrle, *Complete reducibility in algebraic groups* (book), Proposition 4.2.12.

The instance `H = G°` is `isGCompletelyReducible_map_pull_identityComponentIdeal_iff`
(`CompleteReducibility.DoubleCentraliser`).

Proved: `gcrIffFiniteIndexSubgroupCR` in `CompleteReducibility.FiniteIndexCR`. -/
def GCRIffFiniteIndexSubgroupCR : Prop :=
  IsReductive k ((Spec ↧A).asOver (Spec ↧k)) →
    ∀ (K_H : Ideal A) [K_H.IsHopfIdeal k], _root_.IsReduced (A ⧸ K_H) →
      (killSubgroup (k := k) K_H).index ≠ 0 →
      ∀ (K' : Ideal (A ⧸ K_H)) [K'.IsHopfIdeal k],
        (IsGCompletelyReducible k A
            (((killSubgroup (k := k) K').map
              (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K_H))).map
              (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
          IsGCompletelyReducible k (A ⧸ K_H)
            ((killSubgroup (k := k) K').map
              (Spec.mapMulEquiv (R := k) (S := A ⧸ K_H) (T := k)).toMonoidHom))

end GroupScheme
end AlgebraicGeometry
