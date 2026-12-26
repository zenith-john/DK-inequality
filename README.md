# DK inequality in Lean

This Lean 4 project formalizes the projective counterexamples in
*Counterexamples to the inequality part of the DK conjecture in every dimension at least three*
by Nantao Zhang and Shizhuo Zhang ([arXiv:2612.01502](https://arxiv.org/abs/2612.01502)).

The theorem [`DKInequality.dk_counterexamples`](DKInequality.lean) gives smooth
projective complex varieties in each dimension n ≥ 3 with strict K-inequality
and no fully faithful ℂ-linear exact functor in the predicted direction.
On the common resolution the canonical difference is twice a prime divisor
in dimension three and a prime divisor in higher dimensions.

The project uses the pinned Lean toolchain and TauCeti revision in this
directory, with mathlib as a transitive dependency. From this directory, run `lake build`. The library entry point is
[`DKInequality.lean`](DKInequality.lean).

The [fourfold counterexample](DKInequality/FourfoldCounterexample.lean)
is proved for the constructed varieties themselves. `fourfold_counterexample`
fixes the source map and exceptional ideal. `paperFourfoldProducts` uses
a single fourfold roof for all products with projective space.
`paperHigherDimensional` gives counterexamples in every dimension ≥ 4.

The [threefold proof](DKInequality/ThreefoldCounterexample.lean) establishes
`paperThreefold` without geometric hypotheses. In `threefold_family_avoiding`
one smooth integral Σ in |3H| on E³ works for **every** complex point o of Σ,
every m ≡ 1 modulo 3, and every generating pair on the exceptional curve.
Lean proves such pairs exist, identifies both blowup maps and the ideal
of the prime discrepancy divisor, and excludes the derived embedding.
The surface can be chosen outside any prescribed countable list of zero
sets of nonzero polynomials in section coordinates.

The proof keeps the manuscript's elementary transformation and modulo-three
obstruction. It proves [Picard surjectivity](#picard-restriction-on-the-cubic-surface-section)
directly on the chosen member and uses [a shorter Euler pairing argument](#a-shorter-threefold-obstruction-modulo-three).
It does not assert the general theorem for every polarized abelian threefold.

## Verification

- `lake build` and `lake test` run the [statement checks](DKInequalityChecks.lean).
  They compare the full types of selected theorems with independent reference
  propositions and check transitive axiom dependencies against Lean's standard
  allowlist of `propext`, `Classical.choice` and `Quot.sound`.
  The statement comparison includes the hypotheses. The default checks
  also fix the meanings of the three completion propositions, the discrepancy
  predicate, and the derived embedding and exceptional object predicates.
- `lake env leanchecker DKInequality.ThreefoldCounterexample DKInequality.FourfoldCounterexample`
  replays the declarations in those modules with Lean's bundled kernel checker. The [Lean proof validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
  also documents `lake comparator` for sandboxed challenge/solution comparison on Linux.
- `lake build DKInequalityCompletion` is the opt-in check for the manuscript's
  projective existence results. It requires the three named proofs in
  [DKInequalityCompletion.lean](DKInequalityCompletion.lean), using the reference
  propositions in [ManuscriptStatements](DKInequality/ManuscriptStatements.lean).
  Those propositions quantify over actual smooth projective complex schemes,
  use top exterior powers of relative differentials for canonical sheaves,
  track the product exceptional subscheme, and use bounded coherent derived
  objects for the categorical conclusions. All three proofs pass these checks.

## Checked results

| Manuscript result | Checked Lean development |
| --- | --- |
| The abelian bases in the threefold and fourfold constructions | The cubic `y² = x³ - x` has discriminant `64` and gives an elliptic curve over ℂ. Lean checks the dimensions and projectivity of its powers `E³` and `E⁶`. The chosen product hyperplane bundles are ample and globally generated. In particular `𝒪(3H)` on `E³` has a nonzero global section, and its restriction to the zero scheme is ample. [AbelianBases](DKInequality/AbelianBases.lean) · [AbelianPolarizations](DKInequality/AbelianPolarizations.lean) · [ThreefoldProjective](DKInequality/ThreefoldProjective.lean) |
| The projective fourfold construction | Given a matrix of sections on `E⁶`, Lean constructs the vertex and determinantal loci, both incidence schemes, their simultaneous incidence, the center and its blowup, and the blowup of the schematic strict transform. Both incidence schemes, their simultaneous incidence, the center, its blowup, and the candidate roof are projective over ℂ. The candidate roof has a proper map to the row incidence. For the chosen general matrix, Lean proves the flag ideal identity and constructs the lift on the selected component. [FourfoldProjective](DKInequality/FourfoldProjective.lean) · [ExampleProjectivity](DKInequality/ExampleProjectivity.lean) |
| The projective threefold construction | The surface is the zero scheme of a section of the cube of the hyperplane bundle on `E³`. Lean constructs a nonzero section with a nonempty smooth projective surface and a rational point by taking a general linear combination with a unit absolute derivative on each chart. Translation on the abelian variety proves connectedness, hence integrality. For the chosen member the Picard restriction is surjective. For a nonzero section its ideal is effective Cartier of class `𝒪(-3H)`. The surface, its point blowup, the source `Σ × ℙ¹`, and the elementary-transform target are projective. For an integral smooth surface member and a rational point, each positive parameter yields an integral smooth projective target. The point blowup is a smooth surface and the actual target projection is smooth of relative dimension one. The source projection has structure sheaf direct image equal to the surface structure sheaf and vanishing positive higher direct images. [ThreefoldProjective](DKInequality/ThreefoldProjective.lean) · [ThreefoldSmoothMember](DKInequality/ThreefoldSmoothMember.lean) · [ExampleProjectivity](DKInequality/ExampleProjectivity.lean) · [ThreefoldSource](DKInequality/ThreefoldSource.lean) |
| (local-ideal), (ideal), and the elementary transformation charts | The local ideal identities and the scheme-level lift to the blowup. The lift and the exceptional pullback use TauCeti's blowup and effective Cartier divisor results. [LocalAlgebra](DKInequality/LocalAlgebra.lean) · [Blowup](DKInequality/Blowup.lean) |
| (locals) near a nonzero pivot and over the vertex | For a matrix over any commutative ring with invertible upper-left pivot, both affine incidence charts are isomorphic to the determinantal locus over the base. The row chart ideal is generated by the six incidence minors. On the first projective chart the global coordinate sections have coefficients `xᵢ/x₀`, and the incidence monomial coefficients are products of the matrix coefficients and these ratios. The actual affine image-incidence chart is isomorphic to the determinantal locus given the indicated frame normalization and polynomial chart comparison. Scheme-theoretic base change of the global section zero ideals gives the products with `ℙ¹` and `ℙ²` over the matrix-zero subscheme, their fiber product for the simultaneous incidence, and the product with `ℙ¹` for the center. [FourfoldPivot](DKInequality/FourfoldPivot.lean) · [FourfoldPivotGlobal](DKInequality/FourfoldPivotGlobal.lean) · [FourfoldVertexFiber](DKInequality/FourfoldVertexFiber.lean) |
| (local-centre) on the incidence charts | Both affine center charts are smooth planes inside smooth four-dimensional incidence charts. The center ideals and incidence maps agree on the overlap. Their equations give bases of the conormal modules, and Lean checks their transition and the polynomial associated graded rings. In the first center chart the vertex is effective Cartier. Lean constructs the actual blowup of the first chart, proves it is a proper birational modification, and identifies its exceptional ideal as effective Cartier. [FourfoldCenter](DKInequality/FourfoldCenter.lean) · [FourfoldNormal](DKInequality/FourfoldNormal.lean) · [FourfoldChartBlowup](DKInequality/FourfoldChartBlowup.lean) |
| (lem:affine-support), (lem:normal-euler), (lem:euler-divisibility), and (prop:criterion) | The action of affine base functions extends to derived endomorphisms and induces multiplication on homology. The residue character determines one closed fiber containing the stalk support of every cohomology sheaf of an exceptional bounded coherent object. This applies to the actual blowup of the first incidence chart. The fiber normal Euler calculation gives the categorical obstruction once the Euler pairing formula is supplied. [DerivedAffineSupport](DKInequality/DerivedAffineSupport.lean) · [Fourfold](DKInequality/Fourfold.lean) |
| (lem:plane-exceptional) and (thm:local)/(thm:global) | Exceptionality of the vertex plane on the projective fourfold via its Koszul resolution, preservation of exceptionality and Euler pairings via mathlib's linear functors with shift, and conditional non-embedding. [Plane](DKInequality/Plane.lean) · [Category](DKInequality/Category.lean) · [Fourfold](DKInequality/Fourfold.lean) |
| Products in (thm:global) and (thm:main) | For every integral smooth projective complex `n`-fold its product with `ℙᵐ` is integral, smooth of dimension `n + m`, and projective. The actual product maps are base changes and preserve modifications. The product of a prime effective Cartier divisor with `ℙᵐ` is cut out by the pulled-back ideal, and its divisor sheaf is the pullback of the original divisor sheaf. Lean proves the canonical product formula and transports a coefficient-one strict canonical difference to these roofs. [ProductCanonicalFormula](DKInequality/ProductCanonicalFormula.lean) Lean checks the degree-zero twisting sheaf cohomology on positive-dimensional projective factors and higher vanishing for all factors. [HigherDimensional](DKInequality/HigherDimensional.lean) · [ProductResolution](DKInequality/ProductResolution.lean) · [ManuscriptStatements](DKInequality/ManuscriptStatements.lean) |
| (lem:three-V) and the first blowup in (prop:three-resolution) | The free rank-two kernel in an affine trivialization and the reduction of its inclusion along the divisor. Lean obtains a cover with these local coordinates from the no-common-zero hypothesis and verifies rank two for the actual kernel. For a rational point on a smooth surface, its blowup's actual exceptional divisor is a projective line over the ground field. The Rees-algebra twisting sheaves restrict to the corresponding twists on the polynomial model of the fiber, where the coordinate powers generate `𝒪(m)`. The exceptional conormal is identified with `𝒪(1)`. Flat base change identifies the blowup of the product center and its exceptional divisor with the respective products with the projective line. [BlowupNormalCone](DKInequality/BlowupNormalCone.lean) · [ThreefoldExceptionalFiber](DKInequality/ThreefoldExceptionalFiber.lean) · [PolynomialProjectiveLine](DKInequality/PolynomialProjectiveLine.lean) · [ThreefoldResolution](DKInequality/ThreefoldResolution.lean) |
| The graph and graph blowups in (prop:three-resolution) | The kernel inclusion induces the elementary transform off the exceptional divisor. Lean constructs the scheme-theoretic closure of this open graph and proves that, for the complex construction over an integral smooth surface member, it is projective with modifications to the actual source and target. In the nontrivial affine model Lean identifies the blowup of `(x,t)` with the closure of `[x:t]` over `Spec R`, preserving both projections. The chart maps use `x=tu` and `xv=t`. In the regular affine model Lean identifies the closure with the graph of `[1:ty]`. [ThreefoldOpenGraph](DKInequality/ThreefoldOpenGraph.lean) · [ThreefoldGraph](DKInequality/ThreefoldGraph.lean) · [ThreefoldGraphEmbedding](DKInequality/ThreefoldGraphEmbedding.lean) · [ThreefoldGraphClosure](DKInequality/ThreefoldGraphClosure.lean) |
| The global center and first projection in (prop:three-resolution) | The quotient with coordinates `[σ₂ : −σ₁]` defines the closed section in `E × ℙ¹` and its scheme-theoretic ideal in `U`. Lean proves that the center is a smooth curve, its blowup `W` is integral and projective, and `W → X` is a modification. For any integral smooth member of the specified linear system, Lean obtains a complex point and uses one pair of sections for `m = 1` to construct both the smooth projective transform target and the blowup. [ThreefoldCenterSection](DKInequality/ThreefoldCenterSection.lean) · [ThreefoldFirstResolutionGeometry](DKInequality/ThreefoldFirstResolutionGeometry.lean) · [ExampleProjectivity](DKInequality/ExampleProjectivity.lean) |
| (three-chi), (prop:three-modular), and (thm:three-general) | The two projective bundle pushforward calculations and the resulting intersection number. The modular obstruction derives the primitive relation and the square condition from Euler data. The explicit congruence modulo three rules out a square. [ThreefoldIntersection](DKInequality/ThreefoldIntersection.lean) · [Threefold](DKInequality/Threefold.lean) |
| (local-prime), (prime), (three-prime), and (cor:sharp) | The canonical difference calculations and the strict comparisons on proper normal roofs. TauCeti's algebraic Hartogs theorem and mathlib's theorem on global functions rule out positive principal divisors on those roofs. For surfaces, the one-dimensional space of sections gives uniqueness of the effective discrepancy divisor and the inclusion of its support used in the dimension argument. [Discrepancy](DKInequality/Discrepancy.lean) · [ProjectiveDivisors](DKInequality/ProjectiveDivisors.lean) · [Threshold](DKInequality/Threshold.lean) |

The manuscript starts with a very ample bundle on each abelian base. The Lean
construction chooses an external tensor product on a power of an explicit
elliptic curve and proves ampleness by an affine cover of nonvanishing loci.
These same charts give ampleness of the bundles of incidence equations.
For projectivity, Lean constructs the Segre closed immersion by gluing the
polynomial coordinate maps on pairs of standard affine charts. It uses
Mathlib's scheme gluing and TauCeti's invariance of homogeneous coordinates
under unit rescaling. This proves projectivity of the products over the field.
[Segre](DKInequality/Segre.lean) · [ProjectiveProducts](DKInequality/ProjectiveProducts.lean)

The vertex-fiber proof uses exact base change of the global equations before the
étale-local calculations. It applies without assuming the vertex scheme is
reduced. [LineBundleProducts](DKInequality/LineBundleProducts.lean) ·
[FourfoldVertexFiber](DKInequality/FourfoldVertexFiber.lean)

The threefold proof computes the exceptional fiber at the surface point's stalk.
It uses flat base change for the blowup and identifies the reduction of its
Rees algebra with the associated graded algebra, which TauCeti presents as a
polynomial ring in two regular parameters. This supplies the exceptional-curve
identification used in the manuscript. [ThreefoldPointParameters](DKInequality/ThreefoldPointParameters.lean) ·
[ThreefoldExceptionalFiber](DKInequality/ThreefoldExceptionalFiber.lean)

The global center uses relative Proj applied to the quotient of a free
rank-two sheaf with the signed coordinates in the manuscript. Lean records the
actual induced graded map on each affine base chart and proves that the
kernel inclusion in the adapted bases has diagonal entries `1,t`. The actual
dual inclusion has those same diagonal entries, by naturality of the affine
dual comparison. [ThreefoldDualCoordinates](DKInequality/ThreefoldDualCoordinates.lean)

On the target, affine base change of relative Proj identifies the exceptional
fiber with the projectivization of the restricted dual. The cokernel of the
restricted dual inclusion is invertible when the two sections generate, so
its projectivization gives the section `C` of that fiber. Lean proves that `C`
is smooth and its actual ideal in the target has local equations forming a
weakly regular pair. The adapted dual bases are compatible with restriction to
the exceptional curve. In those bases, `C` is the section `[0:1]` and its
restricted ideal is `(X)` on the second polynomial chart of the exceptional
bundle. The affine projective-bundle comparison in the same coordinates
gives the ideal `(t,X)` on ambient target charts containing every point of `C`.
Blowup base change identifies the restriction of the actual target-center
blowup to each such chart with the affine graph closure for `[X:t]`.
[RelativeProjAffineMorphism](DKInequality/RelativeProjAffineMorphism.lean) ·
[ThreefoldTargetCenter](DKInequality/ThreefoldTargetCenter.lean) ·
[ThreefoldTargetAmbientChart](DKInequality/ThreefoldTargetAmbientChart.lean)

TauCeti's section theorem shows that the signed section is a relative effective Cartier
divisor in the exceptional product. The exceptional product is itself an
effective Cartier divisor in the intermediate threefold, and the blowup ideal
restricts to the signed section's ideal on this product. Affine neighbourhoods
of points on the signed section carry weakly regular pairs generating the
actual blowup ideal. [ThreefoldCenterRegular](DKInequality/ThreefoldCenterRegular.lean)

The associated map to the affine plane is smooth at the center point. The
proof uses the local flatness criterion for the pair and smoothness of the
fiber, identified with an affine open of the exceptional curve.
On these neighborhoods the actual blowup is a smooth base change of the
blowup of the plane at its origin. Away from the center it is isomorphic to
the corresponding open in the intermediate scheme. These opens prove
smoothness of `W` over the ground field. Birational invariance of Krull
dimension gives relative dimension three for the integral projective
construction, so `W` is available as a smooth projective complex threefold
for each integral smooth surface member.
[ThreefoldCenterSmoothChart](DKInequality/ThreefoldCenterSmoothChart.lean) ·
[ThreefoldFirstResolutionSmooth](DKInequality/ThreefoldFirstResolutionSmooth.lean) ·
[ExampleProjectivity](DKInequality/ExampleProjectivity.lean)

The strict transform of the exceptional product is an effective Cartier divisor
and is the closed image of that product in `W`. The restricted blowup is an
isomorphism because its center is Cartier. The pullback of the exceptional-product
ideal is the product of the strict-transform ideal and the new exceptional ideal. On the two affine plane
blowup charts the same exceptional equations are the factors of the pulled-back
wedges of differential bases. [ThreefoldStrictTransform](DKInequality/ThreefoldStrictTransform.lean) ·
[ThreefoldStrictTransformChart](DKInequality/ThreefoldStrictTransformChart.lean) ·
[ThreefoldStrictTransformCartier](DKInequality/ThreefoldStrictTransformCartier.lean) ·
[ThreefoldBlowupDifferentials](DKInequality/ThreefoldBlowupDifferentials.lean)

For the actual first resolution, the canonical sheaf map sends the local wedge
`db ∧ da ∧ dz` to `b db ∧ d(a/b) ∧ dz` on the blowup chart for `b`. The factor
`b` generates that chart's exceptional ideal. At each point of the center a
principal neighborhood of the intermediate threefold admits a differential
basis `da, db, dz` using the two generators of the center ideal. Flat base
change transports the transverse differential to both affine blowup algebras.
On those algebras the image of the affine top-differential map is the
exceptional ideal times the target differential line.
[ThreefoldCanonicalChart](DKInequality/ThreefoldCanonicalChart.lean) ·
[ThreefoldBlowupDifferentialFrame](DKInequality/ThreefoldBlowupDifferentialFrame.lean) ·
[ThreefoldCanonicalLocalImage](DKInequality/ThreefoldCanonicalLocalImage.lean)

On the complement of the exceptional divisor, the kernel inclusion is an isomorphism. Lean
restricts relative Proj by gluing TauCeti's affine base-change squares and uses
the dual of this inclusion to identify the two projective bundles there. The
free projective-bundle comparison now uses the specified graded base-change
map on affine charts. TauCeti's restriction theorem for ideals of quasi-compact
morphisms shows that the graph closure can be computed on these charts. For
strictness of the canonical comparison,
Lean uses TauCeti's principal Cartier criterion and mathlib's result that
global functions on a universally closed integral scheme over a field form
a field. This proves strictness from the canonical sheaf isomorphism and
the positive effective Cartier discrepancy. [ThreefoldCenterSection](DKInequality/ThreefoldCenterSection.lean) ·
[RelativeProjOpenRestriction](DKInequality/RelativeProjOpenRestriction.lean) ·
[ProductResolution](DKInequality/ProductResolution.lean) · [ManuscriptStatements](DKInequality/ManuscriptStatements.lean)

For smoothness, the manuscript uses the blowup of a smooth surface at a point.
Lean proves this by choosing étale plane coordinates, translating the point
to the origin, and shrinking the chart to isolate that point in the fiber.
The two affine charts of the plane blowup are polynomial rings, so flat base
change along the étale chart gives smoothness at the exceptional curve.
The same base-change lemma proves smoothness of the `(x,t)` blowup model
where a smooth coordinate map sends the plane's two coordinates to `x,t`.
[PlanePointBlowup](DKInequality/PlanePointBlowup.lean) · [ThreefoldPointBlowupSmooth](DKInequality/ThreefoldPointBlowupSmooth.lean)

The manuscript obtains generating pairs from `𝒪(m)` on the exceptional
projective line. The Lean proof pulls back the ideal generated by the two
regular parameters and uses its quotient onto the conormal bundle. It takes
tensor powers of the resulting pair and checks that their nonvanishing loci
are preserved. [ThreefoldExceptionalSections](DKInequality/ThreefoldExceptionalSections.lean)

The projectivity proofs use the symmetric algebra of the dual transform
kernel for the threefold target and the symmetric algebra of the degree-one
Rees sheaf for a blowup. On a projective base, Lean obtains finite global
generators after twisting by an ample line bundle, using TauCeti's extension
of sections from affine nonvanishing loci. The local projective comparisons
glue because rescaling a degree-`d` coordinate by a common unit to the
`d`th power leaves its projective chart map invariant. A finite free
presentation then gives a closed immersion into a product with projective
space. [ThreefoldAmpleGeneration](DKInequality/ThreefoldAmpleGeneration.lean) ·
[ProjectiveBundleTwist](DKInequality/ProjectiveBundleTwist.lean) ·
[ProjectiveSchemeBundles](DKInequality/ProjectiveSchemeBundles.lean)

For one general matrix on E⁶, `exists_abelian_simultaneous_resolution`
selects the incidence components through each vertex using a common base
open. Both components are integral smooth projective fourfolds. Their
simultaneous incidence is also integral, smooth and projective, and both
projections are modifications. The vertex ideal on the simultaneous
component defines an effective Cartier divisor. Both further blowups are smooth, integral and projective.
The theorem `exists_abelian_fourfold_roof` constructs the common resolution
with both modifications over ℂ and proves the total-transform identity
`q*D = μ*E + F` as an equality of ideal sheaves. Selecting components avoids
assuming connectedness of the whole incidence schemes.
[FourfoldModel](DKInequality/FourfoldModel.lean) ·
[FourfoldFlagIdentity](DKInequality/FourfoldFlagIdentity.lean) ·
[FourfoldRoofSmooth](DKInequality/FourfoldRoofSmooth.lean)

The universal polynomial charts give Jacobian ideals `(a)` and `(a)²` for the row
and image projections. Lean transfers these computations along étale maps,
glues them with the rank-one locus, and restricts to the chosen components.
Together with the blowup calculation, this proves all three canonical image
equalities. The resulting identity `q* K_Y = p* K_X + F` holds in the Picard
group. The effective Cartier divisor F is nonempty, so the K-inequality is
strict on the fourfold and on every product with projective space.
The divisor F is prime with coefficient one. The theorem
`AbelianFourfoldModel.prime_discrepancy` has no connectedness hypothesis.
[FourfoldPrimeDiscrepancy](DKInequality/FourfoldPrimeDiscrepancy.lean) ·
[FourfoldAbelianCanonical](DKInequality/FourfoldAbelianCanonical.lean) ·
[FourfoldStrictExamples](DKInequality/FourfoldStrictExamples.lean) ·
[FourfoldUniversalJacobian](DKInequality/FourfoldUniversalJacobian.lean) ·
[FourfoldStrictConnected](DKInequality/FourfoldStrictConnected.lean) ·
[FourfoldJacobianSheaf](DKInequality/FourfoldJacobianSheaf.lean) ·
[FourfoldComponentExceptional](DKInequality/FourfoldComponentExceptional.lean) ·
[FourfoldCanonicalImages](DKInequality/FourfoldCanonicalImages.lean)

At every matrix pivot, Lean identifies both
the image-incidence and row-incidence affine chart with the determinantal
pivot spectrum, using a generating base section and a unit pivot coefficient.
Each pivot chart covers the entire inverse image of its base open. The
comparisons glue over the base to give both global rank-one isomorphisms on the
complement of the support of the scheme-theoretic vertex.
The first image and row charts also have Cartesian comparisons with the
universal matrix charts that apply at the rank-zero points. The universal
center in the image chart has the same ideal as the local blowup model.
[FourfoldRankOne](DKInequality/FourfoldRankOne.lean) ·
[FourfoldVertexChart](DKInequality/FourfoldVertexChart.lean) ·
[FourfoldVertexRowChart](DKInequality/FourfoldVertexRowChart.lean)

Flatness of the affine matrix-classifying map identifies the actual first
image-chart blowup with the pullback of the local model blowup. In a
six-element differential frame on an affine chart of the smooth base, the
classifying map is étale where the residue-field determinant of the six
entry differentials is nonzero. The actual first image-chart blowup there
maps étale to the local model. TauCeti's conormal sequence gives the
determinant condition when the six entries generate the ideal of a reduced
rational point on the affine chart. Over an algebraically closed field, a
finite reduced vertex scheme gives such a chart around each of its points,
including the required six-element differential frame. On the fixed abelian
sixfold, Lean constructs a global matrix of sections of positive tensor
powers of the hyperplane bundle with the identity as an isolated reduced
vertex. The construction extends generators of the identity's ideal from a
principal neighborhood.
There is also an explicit product matrix on the fixed abelian sixfold. Its
six entries use the horizontal sections `Y − cZ` for `c = 0, …, 5`.
The horizontal zeros are pairwise disjoint on the elliptic curve. The vertex
support is exactly the union of the permutation loci obtained by assigning a
different elliptic factor to each horizontal section. On the chart `Z ≠ 0`,
the actual horizontal quotient ring is isomorphic to
`ℂ[x] / (x³ − x − c²)`. Each of the six horizontal zero schemes is contained
in this chart and hence is finite and reduced over ℂ. This explicit choice
addresses the vertex calculation in the paper's general matrix construction.
For the general matrix construction a single positive power of the hyperplane
bundle allows arbitrary first jets for all six entries at any one closed
point. This gives a matrix with an isolated reduced vertex at that point.
The matrix may depend on the point. Lean also proves that transversality at
all closed vertices is equivalent to finiteness and reducedness of the vertex
scheme.

For the original polarization, Lean constructs a single matrix transverse at
every vertex. The formal proof of this general choice uses absolute
differentials over ℚ and independent coefficients in ℂ. Nonemptiness holds
for every matrix. If one more section eliminated the common zeros of fewer
than six entries, the previous zero scheme would be proper and quasi-affine,
hence finite. Krull's height theorem rules this out at any point of that
scheme, whose ambient local ring has dimension six. Thus the chosen matrix
has a nonempty finite reduced vertex scheme. For this same matrix the two pivot minors give a regular quotient
of codimension two at every rank-one point. The rank-one stratum and the
two incidence schemes over that stratum are smooth of dimension four.
The étale vertex charts give smoothness on the entire incidence schemes.
Their rank-one opens are dense. Integrality of the whole schemes still
requires connectedness of the rank-one stratum.

For the explicit horizontal matrix each permutation locus is the support of a finite product over ℂ. Lean
proves that the matrix vertex scheme is nonempty, finite and reduced over ℂ. Its ideal
sheaf is the intersection of the permutation ideals, each of which defines
an iterated product of reduced elliptic slices over ℂ. Near every point of
this vertex, the actual image blowup chart admits an étale map to the
manuscript's local model. This matrix models the vertex calculation.
For example, take a point of the sixfold at which each of the three heights
in the first row occurs on two factors. The first row vanishes to second
order there and the second row has a nonzero pivot. The determinantal
equations therefore have zero linear part on this rank-one chart. This
observation is a mathematical limitation of the explicit choice. The
smooth fourfold construction uses a separate general matrix as above.
[FourfoldVertexBlowup](DKInequality/FourfoldVertexBlowup.lean) ·
[FourfoldIsolatedVertex](DKInequality/FourfoldIsolatedVertex.lean) ·
[FourfoldVertexConstruction](DKInequality/FourfoldVertexConstruction.lean) ·
[FourfoldJetEvaluation](DKInequality/FourfoldJetEvaluation.lean) ·
[FourfoldJetTransversality](DKInequality/FourfoldJetTransversality.lean) ·
[FourfoldGeneralCoefficients](DKInequality/FourfoldGeneralCoefficients.lean) ·
[FourfoldGeneralMatrix](DKInequality/FourfoldGeneralMatrix.lean) ·
[FourfoldRankOneTransverse](DKInequality/FourfoldRankOneTransverse.lean) ·
[FourfoldGeneralVertexNonempty](DKInequality/FourfoldGeneralVertexNonempty.lean) ·
[FourfoldEllipticPencil](DKInequality/FourfoldEllipticPencil.lean) ·
[FourfoldProductVertexFinite](DKInequality/FourfoldProductVertexFinite.lean) ·
[FourfoldProductVertexReduced](DKInequality/FourfoldProductVertexReduced.lean) ·
[FourfoldPermutationSubscheme](DKInequality/FourfoldPermutationSubscheme.lean) ·
[FourfoldProductVertexNonempty](DKInequality/FourfoldProductVertexNonempty.lean)

For the threefold, the actual open transform map used to define the graph
closure factors through the projectivized dual inclusion that defines the
target center. Using TauCeti's dehomogenization lemmas, Lean proves that
this projective bundle map has coordinates `[x : ty]` in the adapted bases
over the complement of the Cartier divisor. The actual open transform on
each adapted target chart pulls back to `D(C t)` with the same polynomial
coordinate. In that localization, the normalized `x/t` coordinate agrees
with the one in the affine graph model. Keeping the intermediate in its
projective-bundle presentation allows the same adapted bases to specify the
graph and the center ideal `(t,x)`. The resulting graph closure and the actual
target-center blowup have the same model on a neighborhood of each point of
the center. Lean also verifies the everywhere-defined `[1:ty]` graph on the
regular adapted chart, which lies outside the center. The two charts cover
the target over every adapted affine base chart. The blowup universal
property glues the comparisons to a global isomorphism between the ambient
graph closure and the blowup of the target center, over the target. Lean
identifies the ambient projective bundle with the original intermediate
scheme over the blown-up base. The graph projections are modifications of
the target and intermediate, and composing the latter with the base blowup
gives a modification of the original source. For the complex abelian
construction, the resulting roof is projective by the target-side blowup
isomorphism. For the opposite projection Lean checks that the open transform
pulls back to the Cartier complement on both ambient charts. In one pair of
adapted bases the inverse coordinates are `X/t` and `tX`, respectively.
The two inverse charts of the closed graph are the Rees blowup and the
identity, with both projections specified. In the same bases the signed section has ideal
`(t,X)` on chart zero and the unit ideal on chart one. The comparisons glue
to an isomorphism with the blowup of the signed section over the ambient
bundle. The theorem `threefoldAmbientTransformGraph_doubleBlowup` gives both
blowup descriptions and identifies the two projections.
The ambient signed section agrees with the original section of the product.
This identifies the graph with the first resolution over the intermediate
scheme. For each smooth integral surface member and each positive twist,
`threefoldExample_commonResolution` produces a smooth projective common
resolution over ℂ. This argument uses the global projectivized dual bundle
presentation of the elementary transformation. It does not require comparing
a separate trivialization chosen only on the complement.

The unconditional theorem `exists_threefoldExample_resolutions` fixes a
single nonzero section of `3H` and point, then constructs all these roofs.
It also identifies each exceptional divisor with the strict transform from
the other side and gives the scheme-theoretic product of their ideals.
The proof of connectedness supplements the paper's choice of a very general
member. For disjoint components of the smooth surface, their difference
image in the abelian threefold is closed, irreducible and misses zero. Its
dimension forces it to equal any translate of the first component by the
negative of a point of the second. The group law then gives a translate of
the second component missing the entire surface. On this translated surface
the defining section trivializes the polarization, forcing the surface to
be both proper and quasi-affine, hence finite. This contradiction proves
connectedness. The [Picard restriction proof](#picard-restriction-on-the-cubic-surface-section)
uses the additional choice of a member with independent variations.

On affine schemes the canonical pullback morphism is the associated sheaf
map of the affine top-differential map. Lean checks the compatibility with
restriction to a commutative square of affine open charts and verifies the
projection square on the principal refinements of actual blowup charts. The
two localized charts cover the blowup over the principal open, and the plane
differential frames compute the canonical image there as the associated
sheaf of the extended exceptional ideal times the top forms. Every point
of the actual first resolution above the center lies in one of these
charts. The canonical map is invertible off the center. The image comparison
glues to a global equality between the image of canonical pullback and the
image of the extended exceptional ideal acting on the canonical sheaf.

The same calculation applies to smooth curve centers cut out locally by
regular pairs. For the product blowup the pair comes from an étale chart
of the surface at the rational point by flat base change. For the target
blowup it comes from the section inside the exceptional projective bundle.
Lean converts all three image equalities into Picard class identities.
The total transform of the first exceptional divisor is P + F. The two
maps to the intermediate variety and to the target contribute F and P,
respectively, leaving 2F in the difference.
`exists_threefoldExample_canonicalDifferences` proves this strict difference
for a single smooth integral surface and point for every positive twist.
The divisor F is the specified prime exceptional divisor.
`threefold_primeDifference_for_sections` gives the same conclusion for
any smooth integral surface member, rational point and pair of sections
with no common zero. This proves the
geometric conjunct of `PaperThreefold`. The [modulo-three argument](#a-shorter-threefold-obstruction-modulo-three) supplies derived nonembedding for the chosen surface.
[ThreefoldProductCanonicalImage](DKInequality/ThreefoldProductCanonicalImage.lean) ·
[ThreefoldTargetCanonicalImage](DKInequality/ThreefoldTargetCanonicalImage.lean) ·
[ThreefoldCanonicalPicard](DKInequality/ThreefoldCanonicalPicard.lean) ·
[ThreefoldCanonicalDiscrepancy](DKInequality/ThreefoldCanonicalDiscrepancy.lean) ·
[ThreefoldCanonicalExample](DKInequality/ThreefoldCanonicalExample.lean) ·
[ThreefoldTargetCenter](DKInequality/ThreefoldTargetCenter.lean) ·
[ThreefoldOpenTargetChart](DKInequality/ThreefoldOpenTargetChart.lean) ·
[ThreefoldAmbientGraphChart](DKInequality/ThreefoldAmbientGraphChart.lean) ·
[ThreefoldAmbientGraphBlowup](DKInequality/ThreefoldAmbientGraphBlowup.lean) ·
[ThreefoldAmbientInverseGraph](DKInequality/ThreefoldAmbientInverseGraph.lean) ·
[ThreefoldInverseGraphModels](DKInequality/ThreefoldInverseGraphModels.lean) ·
[ThreefoldAmbientSourceCenter](DKInequality/ThreefoldAmbientSourceCenter.lean) ·
[ThreefoldAmbientSourceCenterBasis](DKInequality/ThreefoldAmbientSourceCenterBasis.lean) ·
[ThreefoldAmbientDoubleBlowup](DKInequality/ThreefoldAmbientDoubleBlowup.lean) ·
[ThreefoldAmbientSourceCenterNaturality](DKInequality/ThreefoldAmbientSourceCenterNaturality.lean) ·
[ThreefoldCommonResolution](DKInequality/ThreefoldCommonResolution.lean) ·
[ThreefoldGraphDivisors](DKInequality/ThreefoldGraphDivisors.lean) ·
[AbelianDivisorTranslation](DKInequality/AbelianDivisorTranslation.lean) ·
[AbelianDivisorConnected](DKInequality/AbelianDivisorConnected.lean) ·
[AbelianExampleGeometry](DKInequality/AbelianExampleGeometry.lean) ·
[ThreefoldLocalizedCanonicalImage](DKInequality/ThreefoldLocalizedCanonicalImage.lean) ·
[ThreefoldCanonicalImageGluing](DKInequality/ThreefoldCanonicalImageGluing.lean)

The earlier conditional theorem `paperThreefold_of_picard_and_euler` uses the
actual pullback on Picard groups for the inclusion of the chosen surface
into E³. It applies the modular obstruction to functors of the bounded
coherent categories with the exactness predicate from `PaperThreefold`.
It assumes surjectivity of this pullback, the restriction formula for
intersections and the Euler and support data in `ThreefoldEulerComparison`.
The independent theorem `no_complex_embedding_of_exceptional` proves
nonembedding from the two exceptional-object conclusions in any dimension.
[DerivedObstructions](DKInequality/DerivedObstructions.lean)

For the threefold source, Lean constructs the structure sheaves of the
variety, section and fiber as coherent derived objects. It proves
`χ(𝒪_X,𝒪_fiber) = 1` and `χ(𝒪_section,𝒪_fiber) = -1`.
The second calculation uses the Cartier resolution of the section.
Writing F for the fiber sheaf and H for the section sheaf, Lean proves
`χ(F,F) = 0` and `χ(F,𝒪_X) = χ(F,H) = 1`. The self-Ext dimensions of F
are 1, 2, 1 in degrees 0 through 2 and vanish above degree 2. The section
self-pairing is zero. Lean proves the required finiteness by embedding
in projective space and using finite sums of twists. A cover by three
affine opens gives vanishing above degree two. All six source pairings
now follow from integrality, smoothness in dimension two and the chosen point.
[ThreefoldProjectiveFiniteness](DKInequality/ThreefoldProjectiveFiniteness.lean) ·
[ThreefoldSectionVanishing](DKInequality/ThreefoldSectionVanishing.lean) ·
[ThreefoldDerivedFiber](DKInequality/ThreefoldDerivedFiber.lean) ·
[ThreefoldDerivedMixed](DKInequality/ThreefoldDerivedMixed.lean) ·
[ThreefoldDerivedEuler](DKInequality/ThreefoldDerivedEuler.lean)

On the blown-up surface underlying the threefold target, Lean identifies
the exceptional ideal with the positive Rees twist. Under a single
isomorphism of the exceptional curve with ℙ¹, its conormal becomes 𝒪(1)
and the elementary transform quotient becomes 𝒪(m) for every m.
Computing the Euler degree of all signed powers and restricting pulled-back
surface classes shows that the coefficient a in a presentation g*D + aE
is unique. On the exceptional curve itself the restriction degrees give
E² = −1 and E · (g*D + aE) = −a. The quotient has degree m and Euler
characteristic m + 1. For the actual rank-two kernel V, Lean proves
det V ≅ 𝒪(−E) and χ([𝒪] − [V] + [det V]) = m. This computes the
Koszul Euler number directly from the elementary transform. The proof of nonembedding uses the Euler computation directly.
It needs neither a comparison with the Chow-theoretic second Chern number
nor a separate Picard decomposition theorem for the blowup.
[ThreefoldElementaryChern](DKInequality/ThreefoldElementaryChern.lean) ·
[ThreefoldExceptionalRees](DKInequality/ThreefoldExceptionalRees.lean) ·
[ThreefoldExceptionalConormal](DKInequality/ThreefoldExceptionalConormal.lean) ·
[ThreefoldExceptionalTwists](DKInequality/ThreefoldExceptionalTwists.lean) ·
[ThreefoldExceptionalDegree](DKInequality/ThreefoldExceptionalDegree.lean)

On the fourfold source, the scheme-theoretic fiber over the chosen vertex
is a closed projective plane. Its pushed-forward structure sheaf is exceptional.
Near that fiber the two row ideals are Cartier, their intersection equals
their product, and each restricts to 𝒪(1) on the plane. Lean uses the paper's
Koszul resolution, computing Ext by excision and two long exact sequences
in place of the local-to-global spectral sequence. The negative twists
𝒪(-1) and 𝒪(-2) are acyclic by TauCeti.
[FourfoldVertexPlane](DKInequality/FourfoldVertexPlane.lean) ·
[PlaneKoszul](DKInequality/PlaneKoszul.lean) ·
[FourfoldVertexExceptional](DKInequality/FourfoldVertexExceptional.lean)

For each m, flat pullback gives the same resolution on the product.
A Čech comparison over a finite affine cover identifies the cohomology
of the three twists with that of their pullbacks along the projection.
Thus the pushed-forward structure sheaf of the plane times ℙᵐ is exceptional
for every m. This computes the paper's external product directly.
[ProjectiveSpaceCech](DKInequality/ProjectiveSpaceCech.lean) ·
[PlaneKoszulBaseChange](DKInequality/PlaneKoszulBaseChange.lean) ·
[FourfoldProductExceptional](DKInequality/FourfoldProductExceptional.lean)

On the target, Lean identifies the scheme-theoretic fiber at the chosen
vertex as a smooth integral surface T with a smooth ruling over ℙ¹.
Write H for the pullback of 𝒪(-1) along that ruling and D for the
restriction of the exceptional divisor line bundle. The two coordinate
divisors yield a short exact sequence with terms H², H ⊕ H and 𝒪.
Using TauCeti's presentation of a Grothendieck group with the short
exact sequence relations for vector bundles, Lean proves that
`[𝒪] - [H²] - [D] + [D ⊗ H²]` is even on T and on its products.
This proves the divisibility needed in the paper without identifying
the half-class with a point. For the actual flag T ⊂ D ⊂ Y, the two normal
lines have the required classes. To compute the first one Lean uses the
traceless incidence equations to obtain a quadratic identity of ideals,
then restricts to the vertex line and pulls back along the ruling. This
replaces the chart transition calculation for the degree −2 factor.
Lean also constructs the flat pullback and bilinear tensor product on the
Grothendieck groups. It computes Euler characteristic by summing the
cohomology dimensions with alternating signs through degree 2 + m.
For every vertex in the image of the fixed target contraction and every
virtual bundle w on its product fiber, `all_vertex_products` proves that
the Euler characteristic of w times the pulled-back alternating class is even.
Lean applies the numerical Cartier self-intersection formula twice. For
a bundle E on a Cartier divisor i, choose a bundle surjecting onto i_*E.
Its kernel is locally free. Restricting this presentation to the divisor
gives a four-term exact sequence with left term (I/I²) ⊗ E. Additivity
then gives χ(i_*E,i_*F) = χ(E,F) − χ((I/I²) ⊗ E,F). Applying this to
both inclusions of the flag gives the required alternating class with
coefficient Eᵛ ⊗ F. This computes the Euler number without constructing
a splitting of a derived self-intersection.
[CartierKernelBundle](DKInequality/CartierKernelBundle.lean) ·
[CartierRestriction](DKInequality/CartierRestriction.lean) ·
[CartierSelfIntersection](DKInequality/CartierSelfIntersection.lean) ·
[FourfoldVertexSelfIntersection](DKInequality/FourfoldVertexSelfIntersection.lean) ·
[FourfoldCenterConormal](DKInequality/FourfoldCenterConormal.lean) ·
[FourfoldFlagEuler](DKInequality/FourfoldFlagEuler.lean) ·
[FourfoldTargetVertex](DKInequality/FourfoldTargetVertex.lean) ·
[FourfoldRulingKTheory](DKInequality/FourfoldRulingKTheory.lean) ·
[FourfoldBundleProduct](DKInequality/FourfoldBundleProduct.lean) ·
[BundleEuler](DKInequality/BundleEuler.lean) ·
[FourfoldVertexEuler](DKInequality/FourfoldVertexEuler.lean) ·
[FourfoldAllVertices](DKInequality/FourfoldAllVertices.lean)

Away from the vertices, every nonempty fiber is a point or a smooth
integral curve. Lean verifies the fiber squares after taking products
with ℙᵐ and works over arbitrary residue fields. For closed points, the
normal bundle of the point product is trivial of rank four. For a curve
product the normal bundle *inside the exceptional divisor product* is
trivial of rank two. Lean computes the alternating exterior powers of
both bundles in the Grothendieck group using TauCeti's exterior powers
of free bundles and the alternating binomial sum.
[FourfoldNonvertexFiber](DKInequality/FourfoldNonvertexFiber.lean) ·
[FourfoldNonvertexProduct](DKInequality/FourfoldNonvertexProduct.lean) ·
[FourfoldPointConormal](DKInequality/FourfoldPointConormal.lean) ·
[FourfoldNonvertexConormal](DKInequality/FourfoldNonvertexConormal.lean) ·
[FourfoldNonvertexEuler](DKInequality/FourfoldNonvertexEuler.lean)

The supported-object dévissage in the Euler divisibility lemma is proved
directly in the derived category. A long exact sequence gives additivity
in each variable, including finiteness and boundedness of the Hom groups.
Truncation reduces the pairing to homology sheaves. For set-theoretic
support on a closed subscheme, iterated kernels of restriction give the
ideal-adic filtration. A finite affine cover gives a uniform bound on its
length. Thus it suffices to compute the ambient pairing of two coherent
sheaves pushed forward from the subscheme. This approach avoids a separate
identification of the Grothendieck group with support.
[EulerLongExact](DKInequality/EulerLongExact.lean) ·
[EulerTriangle](DKInequality/EulerTriangle.lean) ·
[EulerDevissage](DKInequality/EulerDevissage.lean) ·
[EulerTruncation](DKInequality/EulerTruncation.lean) ·
[SupportedDevissage](DKInequality/SupportedDevissage.lean)

Lean proves Hom finiteness and boundedness for coherent derived objects
on positive-dimensional smooth projective varieties over infinite fields.
Global bundle covers and the projective dimension bound on affine opens
give finite resolutions. Thus it suffices to test the ambient pairing on
vector bundles on each smooth fiber.
[BundleResolution](DKInequality/BundleResolution.lean) ·
[BundleHomEuler](DKInequality/BundleHomEuler.lean) ·
[BundlePushforwardEuler](DKInequality/BundlePushforwardEuler.lean)

For a point times ℙᵐ the ambient Euler pairing vanishes for every m.
Instead of taking a codimension-four derived self-intersection, Lean
moves the second copy to a disjoint point. Bundles on the first factor
restrict to vector spaces of the same rank at both points. Flat base
change, tensoring with the bundle from ℙᵐ and resolution induction give
equal Euler pairings. The pairing with disjoint support vanishes.
[SheafEuler](DKInequality/SheafEuler.lean) ·
[PointEuler](DKInequality/PointEuler.lean) ·
[ExternalEuler](DKInequality/ExternalEuler.lean) ·
[PointProductEuler](DKInequality/PointProductEuler.lean)

The image-side center is connected for every matrix in the construction.
The proof follows the projection to three linear equations and one minor.
In place of the paper's Koszul and Kodaira argument, the complement has a
cover by four affine opens. Mayer–Vietoris and vanishing on the punctured
sixfold rule out a disconnection using a coherent sheaf M with H⁶(E⁶,M) ≠ 0.
Starting with the structure sheaf of a point, each elliptic factor raises
the nonvanishing degree by taking the kernel of restriction to sufficiently
many disjoint sections. This only needs finite-dimensional cohomology and
does not identify M with the structure sheaf of E⁶.
[FourfoldCenterCohomology](DKInequality/FourfoldCenterCohomology.lean) ·
[FourfoldPunctureSections](DKInequality/FourfoldPunctureSections.lean) ·
[AbelianTopSixfold](DKInequality/AbelianTopSixfold.lean)

For the curve fibers, Lean excises the complement of a product chart
in the exceptional divisor. In the chart the curve lies over a point
of the center. The same point calculation, followed by the Cartier
formula for the outer divisor, gives zero on the target.
[FourfoldCurveProductChart](DKInequality/FourfoldCurveProductChart.lean) ·
[AmbientEulerExcision](DKInequality/AmbientEulerExcision.lean) ·
[FourfoldCurveComparison](DKInequality/FourfoldCurveComparison.lean) ·
[FourfoldFiberEuler](DKInequality/FourfoldFiberEuler.lean)

### From the elliptic projections to nonembedding

The manuscript treats a general abelian base using admissibility and
Picard varieties. For this example the six projections of E⁶ give a
shorter argument. Lean uses the genus calculation for the elliptic
curve to construct a nonsplit extension of 𝒪 by 𝒪. After pullback
and tensoring with an exceptional complex Q, the connecting map
vanishes because Ext¹(Q,Q) = 0. Each cohomology sheaf therefore
gives a splitting after tensoring.
[EllipticSelfExtension](DKInequality/EllipticSelfExtension.lean) ·
[ExceptionalTwist](DKInequality/ExceptionalTwist.lean)

If the support of one such sheaf has infinite image in E, a closed
point of its generic fiber gives an integral curve finite and surjective
over E by taking its closure. Restricting the sheaf to this curve and
pushing forward gives a coherent sheaf with nonzero generic stalk.
The retraction survives both operations. Dualizing gives a nonzero
vector bundle on the smooth curve E. Taking trace and dividing by
the rank then splits the original extension, a contradiction.
[SupportMultisection](DKInequality/SupportMultisection.lean) ·
[SupportStalk](DKInequality/SupportStalk.lean) ·
[TwistTransport](DKInequality/TwistTransport.lean) ·
[TwistTrace](DKInequality/TwistTrace.lean) ·
[EllipticSupport](DKInequality/EllipticSupport.lean)

The six finite images and bounded cohomology place Q on a finite union
of closed fibers. Dévissage using products of the fiber ideals reduces
the pairing to the computations above. Terms on distinct fibers vanish.
Thus χ(Q,Q) is even, contradicting exceptionality. This avoids having
to show that exactly one fiber suffices. A fully faithful exact complex
linear functor would preserve the source exceptional object.
[FiniteFiberDevissage](DKInequality/FiniteFiberDevissage.lean) ·
[FourfoldFiniteSupport](DKInequality/FourfoldFiniteSupport.lean) ·
[FourfoldSupportAssembly](DKInequality/FourfoldSupportAssembly.lean) ·
[FourfoldCounterexample](DKInequality/FourfoldCounterexample.lean)

### A shorter threefold obstruction modulo three

The paper locates the image of a fiber using autoequivalences and
then applies Riemann–Roch. For the example with m ≡ 1 modulo 3,
`ThreefoldModular.no_embedding` bypasses that support classification.
Its target pairing has two triples of coordinates over ℤ/3, one for
each projective bundle summand. The reference classes on the surface are
the structure sheaf, the exceptional curve sheaf twisted by −1 and
a point. The cross term uses the elementary transform. The coefficient
in `paperThreefold_of_target` is computed on the actual bundle by
`threefoldElementaryBundle_koszulEuler`.

For a class of rank zero modulo three, the self-pairing is the sum of
the squares of the relative and exceptional coefficients. If it vanishes,
both coefficients vanish. Applied first to the image Q of the fiber,
the symmetric pairings with the structure sheaf and section force the
section image to have rank zero as well. Applying the same calculation
to the section image gives mixed pairing zero, contradicting −1.
[ThreefoldModular](DKInequality/ThreefoldModular.lean)

For the actual target, `InfinitesimalTwist.fiber_image_generic_zero`
proves that every cohomology sheaf of Q has zero generic stalk. It holds
for every smooth integral member defined by a nonzero section, every
source point and any fully faithful complex-linear additive functor
commuting with shifts. The proof uses the three independent first-order
twists from the elliptic factors of E³. Vanishing of H¹ of the negative
product line bundle preserves independence on the surface. A section
away from the blowup center and Hartogs extension preserve it on the
target. On the open set where a generically nonzero cohomology sheaf is
locally free, normalized trace detects a splitting. Hartogs extends it
over the complement. Thus a generically nonzero image would have first
self-Ext dimension at least three, whereas full faithfulness gives two.
[AbelianTwists](DKInequality/AbelianTwists.lean) ·
[NegativeProductDegree](DKInequality/NegativeProductDegree.lean) ·
[ThreefoldTwistDescent](DKInequality/ThreefoldTwistDescent.lean) ·
[HartogsTrace](DKInequality/HartogsTrace.lean) ·
[ThreefoldDeformation](DKInequality/ThreefoldDeformation.lean)

Truncation and finite resolutions give one integral expression in
vector bundles computing both Euler pairings of each complex.
A complex with zero generic stalks pairs to zero with some point,
and the pairing of a bundle with that point equals its rank. Hence
`paperThreefold_of_bundle_pairing` only asks for coordinates on vector
bundles with the indicated pairing and rank. It derives the corresponding
claims for complexes and combines them with the canonical discrepancy.
[BundleExpression](DKInequality/BundleExpression.lean) ·
[ThreefoldPointAvoidance](DKInequality/ThreefoldPointAvoidance.lean) ·
[ThreefoldPointRank](DKInequality/ThreefoldPointRank.lean) ·
[ThreefoldBundlePairing](DKInequality/ThreefoldBundlePairing.lean)

The two projective bundle blocks now give the coordinates on the actual
target. On an affine-line chart, a coherent sheaf has a presentation by
two pullbacks. The section at infinity and localization extend this to
the projective bundle. The same argument on the exceptional line and
resolution away from the center prove generation for the point blowup.
[AffineLineResolution](DKInequality/AffineLineResolution.lean) ·
[CoherentLocalization](DKInequality/CoherentLocalization.lean) ·
[ThreefoldTargetGeneration](DKInequality/ThreefoldTargetGeneration.lean) ·
[ThreefoldBlowupGeneration](DKInequality/ThreefoldBlowupGeneration.lean)

On the blown-up surface the three coordinates of a bundle are its rank,
minus its degree on the exceptional line, and its Euler characteristic
minus the rank times the Euler characteristic of the structure sheaf.
The diagonal block follows by resolving on the blowup and calculating
the Euler pairing on the original surface. The cross term follows over
ℤ from the elementary transform and the curve pairing. This computes
the necessary Euler entries without the manuscript's threefold
Riemann–Roch calculation.
[ThreefoldBlowupPairing](DKInequality/ThreefoldBlowupPairing.lean) ·
[ThreefoldCrossEuler](DKInequality/ThreefoldCrossEuler.lean) ·
[ThreefoldBasePairing](DKInequality/ThreefoldBasePairing.lean)

For the cubic system on E³, a third finite difference shows that all
restricted lines have the same Euler characteristic modulo three.
In particular, intersections of any two restricted classes are divisible
by three. On a surface the third difference vanishes, so twisting by
a cube preserves the index modulo three. Consequently, surjectivity of
Picard restriction modulo cubes suffices. The theorem
`ThreefoldModular.no_embedding_of_noetherLefschetz` applies to every
point, generating pair and m ≡ 1 modulo 3 on a smooth integral member
with surjective Picard restriction. The theorem
`ThreefoldModular.paperThreefold_of_noetherLefschetz` chooses a point
and a pencil for m = 1 and gives the complete `PaperThreefold` conclusion.
[ThreefoldSurfaceEulerRestriction](DKInequality/ThreefoldSurfaceEulerRestriction.lean) ·
[ThreefoldPicardCubes](DKInequality/ThreefoldPicardCubes.lean) ·
[ThreefoldPicardObstruction](DKInequality/ThreefoldPicardObstruction.lean)

### Picard restriction on the cubic surface section

The manuscript invokes
[Brevik–Nollet, Corollary 2](https://faculty.tcu.edu/snollet/research/Moishezon.pdf).
[ThreefoldNoetherLefschetz](DKInequality/ThreefoldNoetherLefschetz.lean)
verifies the closed immersion of E³ in ℙ²⁶, its hyperplane class, and
a nonzero section of the canonical bundle twisted by 3H. It gives the
whole family of threefold counterexamples conditional on the corollary.
The general corollary is an explicit proposition in that alternative proof.
The unconditional proof uses the following direct argument for surjectivity
of Pic(E³) → Pic(Σ).

* [VeryGeneralSurface](DKInequality/VeryGeneralSurface.lean) constructs a
  smooth integral member with compatible derivations varying the equation
  in all directions of a spanning set. It can avoid any given countable
  family of proper polynomial zero sets in the complete system.
* [ThreefoldNegativePowersInjective](DKInequality/ThreefoldNegativePowersInjective.lean)
  uses the elliptic pencils to show that the variations jointly detect
  classes in H² of each positive graded piece of the ideal filtration.
* [PicardLiftingRefinement](DKInequality/PicardLiftingRefinement.lean)
  proves that some smooth integral member admits a finite affine cover
  on every finite affine refinement of which invertible transition
  functions lift through all thickened surfaces. The proof differentiates
  the transition error, uses TauCeti's Čech comparison to find a primitive,
  and corrects the lifted transitions at the next order.
* [PicardLiftingExistence](DKInequality/PicardLiftingExistence.lean)
  chooses frames for a given line bundle on a subordinate cover and glues
  the lifted transitions. Every line bundle on Σ extends to nΣ for each n > 0.
* [PicardAlgebraizationLayer](DKInequality/PicardAlgebraizationLayer.lean)
  identifies the successive ideals with the direct images of 𝒪_Σ(−3iH).
  For fixed B on Σ the groups H¹(Σ, B(kH)) vanish outside finitely many k
  by [PicardAlgebraizationVanishing](DKInequality/PicardAlgebraizationVanishing.lean).
  The twists m − 3i are distinct. Summing their dimensions bounds the
  codimension of the liftable sections of B(mH) independently of m, n and
  the lift to nΣ. See [PicardAlgebraizationUniform](DKInequality/PicardAlgebraizationUniform.lean).
* [PicardAlgebraizationGeneration](DKInequality/PicardAlgebraizationGeneration.lean)
  proves that for large m these sections generate in codimension one.
  Apply the bound to B and its dual, choose m large enough for both, and
  then choose n = 2m + 1. A single lift and its dual suffice.
* [PicardAlgebraizationRestriction](DKInequality/PicardAlgebraizationRestriction.lean)
  extends sections of mH uniquely from the n-th thickening when m < 3n.
  [PicardAlgebraizationMatrix](DKInequality/PicardAlgebraizationMatrix.lean)
  extends a surface line bundle when sufficiently many products of twisted
  sections of the bundle and its dual lift to an ambient rank-one matrix.
  [PicardAlgebraizationThickening](DKInequality/PicardAlgebraizationThickening.lean)
  uses 4m < 3n to extend the products and prove that the two-by-two minors
  vanish on E³. The resulting ambient line bundle restricts to B.

The separate positive statement about dimensions at most two has not been
formalized here. It requires geometric factorization and derived pullback
arguments.
