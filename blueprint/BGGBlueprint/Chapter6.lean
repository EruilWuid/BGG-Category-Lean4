import Verso
import VersoManual
import VersoBlueprint
import BGG.CategoryO.ArbitraryPositiveVanishing
import BGG.CategoryO.ArbitraryVermaExtBounds
import BGG.CategoryO.BGGSelfExtShift
import BGG.CategoryO.BGGVermaDimension
import BGG.CategoryO.BlockDimensions
import BGG.CategoryO.DominantExtConcentration
import BGG.CategoryO.DominantSimpleSelfExt
import BGG.CategoryO.ExtEuler
import BGG.CategoryO.ExtFinite
import BGG.CategoryO.IntegralBlockGlobalDimension
import BGG.CategoryO.RegularLinkageDistance
import BGG.CategoryO.RegularProjectiveDimension
import BGG.CategoryO.RegularSimpleProjectiveDimension
import BGG.CategoryO.RelativeAmbientCohomology
import BGG.CategoryO.RelativeAmbientExt
import BGG.CategoryO.StandardFiltrationCriterion
import BGG.CategoryO.StandardFiltrationCriterionExt
import BGG.CategoryO.StandardFiltrationDualExt
import BGG.CategoryO.StandardFiltrationHigherExt
import BGG.CategoryO.StrongLinkageDistance
import BGG.CategoryO.VermaEulerCharacter
import BGG.CategoryO.VermaEulerExpansion
import BGG.CategoryO.VermaExtDominantCohomology
import BGG.CategoryO.VermaExtPositiveCohomology
import BGG.CategoryO.VermaExtPositiveNaturality
import BGG.CategoryO.VermaExtensionBruhat
import BGG.CategoryO.VermaExtensionLinkage
import BGG.CategoryO.VermaFiniteProjectiveDimension
import BGG.CategoryO.VermaHigherExtBounds
import BGG.CategoryO.VermaSimpleHigherExtBounds
import BGG.Examples.Sl3.ExteriorWeightTable
import BGG.Examples.Sl3.ExteriorWeylTable
import BGG.Examples.Sl4.ExtraPrimitive
import BGG.Examples.Sl4.SingularRadical
import BGG.Lie.CEFreeChain
import BGG.Lie.CEFreeExactness
import BGG.Lie.CEPBWBoundarySymbol
import BGG.Lie.PolynomialKoszulActiveContraction
import BGG.Verma.BGGCharacterEuler
import BGG.Verma.BottNegativeCohomology
import BGG.Verma.BottNegativeCohomologyCartan
import BGG.Verma.BottNegativeExt
import BGG.Verma.BottNegativeHom
import BGG.Verma.BottNegativeResolution
import BGG.Verma.BottNegativeSimple
import BGG.Verma.BottPositiveCohomology
import BGG.Verma.BottPositiveCohomologyCartan
import BGG.Verma.GabberJoseph
import BGG.Verma.NormalizedVermaMaps
import BGG.Verma.ParabolicRadical
import BGG.Verma.RealResolutionSigns
import BGG.Verma.ResolutionComparison
import BGG.Verma.ResolutionCovers
import BGG.Verma.ResolutionEdges
import BGG.Verma.ResolutionEntries
import BGG.Verma.ResolutionSquare
import BGG.Verma.SignedResolution
import BGG.Verma.WeakBGGAugmentation
import BGG.Verma.WeakBGGCanonicalBiproduct
import BGG.Verma.WeakBGGExteriorZero
import BGG.Verma.WeakBGGExtremalTensorWeight
import BGG.Verma.WeakBGGNegativeFree
import BGG.Verma.WeakBGGPrincipalResolution
import BGG.Verma.WeakBGGRegularResolution
import BGG.Verma.WeakBGGRegularSplitting
import BGG.Verma.WeakBGGRelativeBoundary
import BGG.Verma.WeakBGGRelativeChain
import BGG.Verma.WeakBGGRelativeExactness
import BGG.Verma.WeakBGGRelativePBW
import BGG.Verma.WeakBGGSquareSigns
import BGG.Verma.WeakBGGTensorMultiplicity
import BGG.Verma.WeakBGGTermBounds
import BGG.Verma.WeakBGGTermCategoryO
import BGG.Verma.WeakBGGTermPBW
import BGG.Verma.WeakBGGTerms
import BGG.Verma.WeakBGGTopTerm
import BGG.Weight.ExteriorRootWeights
import BGG.Weight.WeylBruhatGlobalPropagation
import BGG.Weight.WeylBruhatSigns
import BGG.Weight.WeylBruhatSquareTransport

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.numbering "global"
set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.externalCode.strictResolve true
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

#doc (Manual) "Chapter 6. Extensions and Resolutions" =>
%%%
tag := "book-chapter-6"
number := false
htmlSplit := .never
file := "chapter-6"
%%%

The identity for $`[L(\lambda)]` in Chapter 2 contains alternating signs, suggesting an exact sequence. This chapter constructs the sequence, studies its maps and then uses it to compute cohomology. The Verma modules in a BGG resolution are usually not projective in $`\mathcal O`. Their freeness after restriction to $`U^-` is what makes Bott's calculation possible.

Write $`m=|\Phi^+|=\ell(w_0)` and $`W_j=\{w\in W:\ell(w)=j\}`. In Sections 6.1 through 6.8 the finite-dimensional simple has highest weight $`\lambda\in P^+` unless a different hypothesis is stated.

# 6.1. BGG Resolution of a Finite Dimensional Module
%%%
tag := "book-6-1"
number := false
%%%

:::definition "bgg_resolution" (lean := "BGG.Verma.WeakBGGCanonicalBiproduct.Layer, BGG.Verma.WeakBGGCanonicalBiproduct.term, BGG.Verma.ResolutionMaps.Differentials, BGG.Verma.ResolutionMaps.Resolves") (uses := "weyl_length, verma_module")
A BGG resolution is an exact augmented sequence

$$`0\longrightarrow C_m\longrightarrow C_{m-1}\longrightarrow\cdots
\longrightarrow C_0\longrightarrow L(\lambda)\longrightarrow0,\qquad
C_j=\bigoplus_{w\in W_j}M(w\cdot\lambda).`

The end terms are single Verma modules and the augmentation is the simple-head quotient.
:::

:::lemma_ "bgg_row_nonzero" (lean := "BGG.Verma.ResolutionMaps.exists_nonzero_part") (uses := "bgg_resolution")
In any such resolution the differential out of a positive degree is nonzero on every Verma summand.
:::

:::proof "bgg_row_nonzero" (uses := "verma_unique_simple_quotient, hom_dimension")
If an entire summand were killed, exactness would force the preceding differential to surject onto that summand after projection. Every component into it comes from a distinct highest weight. Each image is proper and is contained in the unique maximal submodule. Even their sum cannot contain the top vector. At the left endpoint use injectivity directly.
:::

Displaying the summands in advance makes it easy to guess the first map from the singular powers in Section 2.6. Constructing a whole exact sequence is subtler. The next step postpones the choice of splittings.

# 6.2. Weak BGG Resolution
%%%
tag := "book-6-2"
number := false
%%%

:::definition "weak_terms" (lean := "BGG.Verma.WeakBGGTerms.Fiber, BGG.Verma.WeakBGGTerms.Term, BGG.Verma.WeakBGGTerms.exists_flag, BGG.Verma.WeakBGGTermCategoryO.term_mem") (uses := "finite_borel_induction")
Put $`E_j=\bigwedge^j(\mathfrak g/\mathfrak b)` with the Borel action induced by the adjoint representation and set $`D_j=U\otimes_{U(\mathfrak b)}E_j`. Its Verma flag has labels the weights of $`E_j`, counted with multiplicity.
:::

:::lemma_ "weak_endpoints" (lean := "BGG.Verma.WeakBGGExteriorZero.termZeroEquiv, BGG.Verma.WeakBGGTopTerm.topEquiv, BGG.Verma.WeakBGGTopTerm.length_eq_finrank, BGG.Verma.WeakBGGTerms.term_subsingleton_above") (uses := "weak_terms")
One has $`D_0\simeq M(0)` and $`D_m\simeq M(-2\rho)`. The terms above $`m` vanish.
:::

:::proof "weak_endpoints" (uses := "triangular_decomposition, verma_induced")
The exterior degree zero line is trivial. On the top exterior line the Cartan character is the sum of all negative roots, namely $`-2\rho`, and the positive root spaces act by zero. Exterior powers above the dimension vanish. Induce the two lines.
:::

:::theorem "weak_bgg" (lean := "BGG.Verma.WeakBGGPrincipalResolution.exists_principalFlag, BGG.Verma.WeakBGGRegularResolution.exact_succ, BGG.Verma.WeakBGGRegularResolution.exact_zero, BGG.Verma.WeakBGGRegularResolution.augmentation_surjective, BGG.Verma.WeakBGGRegularSplitting.exists_regularFlag") (uses := "weak_terms")
There is a finite exact augmented sequence ending in $`L(\lambda)` in which the $`j`th term $`D_j^\lambda` has exactly one standard factor $`M(w\cdot\lambda)` for each $`w\in W_j` and no other factors.
:::

:::proof "weak_bgg" (uses := "relative_bgg_exact, exterior_extremal, finite_tensor_o, central_decomposition")
Start with the exact relative sequence of Section 6.3. Tensor by $`L(\lambda)` and take the generalized summand with character $`\chi_\lambda`. Both operations preserve exactness, and the endpoint becomes $`L(\lambda)`. Tensor identity identifies the unprojected term with induction of $`E_j\otimes L(\lambda)`. Filter this finite Borel module by weight lines. The extremal-weight calculation of Section 6.4 identifies the lines retained by projection with the stated labels, each once. At $`\lambda=0` this is projection onto the principal block.
:::

:::corollary "bgg_euler" (lean := "BGG.BGGCharacterEuler.weight_euler, BGG.BGGCharacterEuler.term_character, BGG.BGGCharacterEuler.kostant_weight") (uses := "weak_bgg")
For each weight $`\nu` the dimension of $`L(\lambda)_\nu` is the alternating sum of the dimensions of the $`\nu`-weight spaces of the $`D_j^\lambda`. Thus

$$`\operatorname{ch}L(\lambda)
   =\sum_{w\in W}(-1)^{\ell(w)}\operatorname{ch} M(w\cdot\lambda).`
:::

:::proof "bgg_euler" (uses := "category_character")
Break the exact sequence at each image and add the resulting weight dimensions with alternating signs. Adjacent copies of the same image cancel. Each flag contributes the sum of the corresponding Verma characters. This argument works before the flags split.
:::

# 6.3. Exactness of the Sequence
%%%
tag := "book-6-3"
number := false
%%%

Use bars for classes modulo $`\mathfrak b`. In a wedge of $`r` representatives let $`\xi_{\widehat{i}}` denote the wedge with the $`i`th class omitted, and likewise for two omissions.

:::definition "relative_boundary" (lean := "BGG.Verma.WeakBGGRelativeBoundary.differential, BGG.Verma.WeakBGGRelativeBoundary.intertwines, BGG.Verma.WeakBGGRelativeBoundary.squared") (uses := "weak_terms")
The relative Chevalley–Eilenberg boundary is given on $`u\otimes\bar z_1\wedge\cdots\wedge\bar z_r` by

$$`\begin{aligned}
&\sum_i(-1)^{i+1}u z_i\otimes\xi_{\widehat i}\\
&\quad+\sum_{i<j}(-1)^{i+j}u\otimes
 \overline{[z_i,z_j]}\wedge\xi_{\widehat i\widehat j}.
\end{aligned}`

The bracket terms and the balancing relations cancel the change under replacing a representative by one differing by an element of $`\mathfrak b`.
:::

:::lemma_ "free_ce_exact" (lean := "BGG.CEAugmentation.freeBoundaryU_squared, BGG.CEFreeExactness.freeBoundaryU_exact, BGG.CEPBWSymbol.symbol_freeBoundaryU, BGG.PolynomialKoszulFiber.exact_admissible") (uses := "pbw_basis")
For a finite-dimensional Lie algebra the free Chevalley–Eilenberg resolution of the trivial module is exact in positive degrees. Its differential squares to zero.
:::

:::proof "free_ce_exact"
In the square, two multiplication terms combine to a commutator and cancel the matching bracket term. Disjoint bracket insertions cancel in pairs. The remaining triples vanish by Jacobi. Filter by enveloping degree plus exterior degree. Multiplication contributes the leading part and bracket terms lower the filtration. The induced differential on symbols is the polynomial Koszul boundary.

In a nonzero multidegree choose an active index. Inserting that index into the wedge and removing one copy of its variable from the polynomial gives a contracting homotopy, with the sign determined by its position. Lift a primitive of the leading symbol of a cycle and subtract its boundary. The remainder has smaller degree. Finite induction gives an actual primitive.
:::

:::theorem "relative_bgg_exact" (lean := "BGG.Verma.WeakBGGRelativeChain.exact_at_succ, BGG.Verma.WeakBGGRelativeChain.exact_at_zero, BGG.Verma.WeakBGGAugmentation.augmentation_surjective, BGG.Verma.WeakBGGRelativePBW.exact_iff_negative, BGG.Verma.WeakBGGTermPBW.termEquiv") (uses := "relative_boundary")
The augmented complex of the $`D_j` resolves the trivial module.
:::

:::proof "relative_bgg_exact" (uses := "free_ce_exact, verma_triangular_factorization")
Project the free boundary onto the induced terms. The projection commutes with the differentials and is surjective, so their square is zero. In negative PBW coordinates and with representatives from $`\mathfrak n^-` the terms become $`U^-\otimes\bigwedge^j\mathfrak n^-`. The boundary is precisely the free one for $`\mathfrak n^-`. This gives positive exactness. At degree zero its image is the augmentation ideal, and the augmentation takes the empty word to one.
:::

# 6.4. Weights of the Exterior Powers
%%%
tag := "book-6-4"
number := false
%%%

:::theorem "inversion_subset" (lean := "BGG.Weight.rootSubsetSum_inverse_inversions_rho, BGG.Weight.positive_subset_sum_rho_unique, BGG.Weight.positive_subset_sum_rho_card") (uses := "integral_length_inversions, weyl_vector")
Let $`I(w)=\{\alpha>0:w^{-1}\alpha<0\}`. Among all subsets of the positive roots the only one with sum $`\rho-w\rho` is $`I(w)`. Its cardinality is $`\ell(w)`.
:::

:::proof "inversion_subset"
The formula for the sum follows from separating the positive and negative terms of $`w\rho`. If another subset gives the same sum, cancel the common roots and apply $`w^{-1}`. On one side the remaining roots are negative and on the other they are positive. Applying a strictly positive height function shows both sides must be empty.
:::

:::corollary "exterior_extremal" (lean := "BGG.WeakBGGExtremalTensorWeight.extremal_decomposition, BGG.WeakBGGTensorMultiplicity.finrank_dot_tensor_weightSpace") (uses := "weak_terms, inversion_subset")
The weight $`w\cdot0` occurs in $`E_j` exactly once for $`j=\ell(w)` and never otherwise. More generally the weight $`w\cdot\lambda` has this same multiplicity in $`E_j\otimes L(\lambda)`.
:::

:::proof "exterior_extremal" (uses := "finite_weyl_test, finite_strings")
A wedge of negative root vectors is indexed by a subset $`A` of the positive roots. Its weight is minus the sum of $`A`. For the tensor assertion let the other weight be $`\xi`. Then $`\xi-w\lambda` is the sum over $`A` minus the sum over $`I(w)`. After applying $`w^{-1}` the surplus and the negated missing roots are all positive, so $`w^{-1}\xi\geq\lambda`. Weyl symmetry and the highest-weight bound force equality. Thus $`A=I(w)` and the tensor weight is the extremal line at $`w\lambda`.
:::

:::corollary "a2_exterior" (lean := "BGG.Examples.Sl3.exterior_weight_table, BGG.Examples.Sl3.special_weight_table, BGG.Examples.Sl3.negative_gamma_not_dot_zero") (uses := "inversion_subset")
In type $`A_2` put $`\gamma=\alpha+\beta`. In degree one the three weights are $`-\alpha,-\beta,-\gamma`. In degree two they are $`-\gamma,-2\alpha-\beta,-\alpha-2\beta`. The repeated weight $`-\gamma` lies outside the dot orbit of zero. Degrees zero and three have weights $`0` and $`-2\gamma`.
:::

:::proof "a2_exterior"
List the subsets of $`\{\alpha,\beta,\gamma\}` by size. The weight $`-\gamma=-\rho` is fixed by the dot action, whereas zero is regular. The other six subset weights are the six special labels predicted by the inversion calculation.
:::

# 6.5. Extensions of Verma Modules
%%%
tag := "book-6-5"
number := false
%%%

:::theorem "verma_ext_one" (lean := "BGG.VermaExtensionLinkage.strongLinkage_and_ne_of_verma_ext_one_ne_zero, BGG.VermaExtensionBruhat.strict_bruhat_of_verma_ext_one_ne_zero") (uses := "linkage_chain, category_abelian")
If $`\operatorname{Ext}^1(M(\mu),M(\nu))\ne0`, then $`\mu\uparrow\nu` and $`\mu\ne\nu`. With $`\mu=y\cdot\lambda`, $`\nu=x\cdot\lambda` for dominant integral $`\lambda`, this implies $`x<y` in Bruhat order.
:::

:::proof "verma_ext_one" (uses := "cover_flag_shape, proj_reciprocity, bgg_criterion, dominant_bruhat")
Lift $`P(\mu)\twoheadrightarrow M(\mu)` through a nonsplit extension. The kernel of the cover-to-Verma map must have nonzero image in $`M(\nu)`, since otherwise the lift would descend to a section. Choose the first standard layer of this kernel on which the induced map is nonzero. Its label $`\eta` satisfies $`\mu\uparrow\eta` by reciprocity and the BGG theorem, with a strict increase by the kernel flag. The nonzero map $`M(\eta)\to M(\nu)` gives $`\eta\uparrow\nu`. Concatenation proves the result.
:::

:::theorem "bgg_exact" (lean := "BGG.Verma.WeakBGGRegularSplitting.exists_orderedSum, BGG.Verma.WeakBGGCanonicalBiproduct.splitIso, BGG.Verma.ResolutionMaps.canonical_resolves") (uses := "bgg_resolution, weak_bgg")
For each dominant integral $`\lambda` there is an exact BGG resolution with the actual direct sums $`C_j` of Section 6.1.
:::

:::proof "bgg_exact" (uses := "verma_ext_one")
Two distinct labels of a fixed length cannot be strictly comparable in Bruhat order. First extensions between all standard factors at one degree vanish, including self-extensions. Induct on the flag and split one quotient at a time. Transport differentials and augmentation across these isomorphisms. Their kernels and images still agree.
:::

:::theorem "singular_obstruction" (lean := "BGG.Examples.Sl4.Singular.primitive_genuine, BGG.Examples.Sl4.Singular.radical_not_generated, BGG.Examples.Sl4.Singular.no_first_differential") (uses := "verma_unique_simple_quotient")
For $`\mathfrak{sl}_4` at $`\lambda=-\varpi_1-\varpi_3=\varpi_2-\rho`, the maximal submodule is larger than the sum of all proper Verma submodules. No map from a direct sum of Vermas to $`M(\lambda)` can give exactness at the canonical projection to $`L(\lambda)`.
:::

:::proof "singular_obstruction" (uses := "bgg_criterion, hom_dimension")
Every downward reflection chain starting at this weight and ending strictly below it factors, at the level of embeddings, through the image generated by $`f_2v_\lambda`. The vector $`(f_1 f_2 f_3-f_3 f_2 f_1)v_\lambda` is outside that image by negative PBW coordinates, but its class modulo the image is maximal of lower weight. Hence it lies in the radical. A direct sum mapping into the radical can contribute only the proper Verma images and cannot contain this vector.
:::

:::theorem "gabber_joseph" (lean := "BGG.GabberJoseph.resolution, BGG.GabberJoseph.parabolic_radical") (uses := "integral_root_system, linkage_embedding")
Let $`a` be regular antidominant, possibly nonintegral. Choose a subset $`I` of the simple roots of its integral subsystem. Let $`W_I` be the parabolic subgroup with longest element $`w_I` and let $`t=\ell(w_I)`. There is an exact sequence

$$`0\longrightarrow C_0\longrightarrow\cdots\longrightarrow C_t
 \longrightarrow L(w_I\cdot a)\longrightarrow0,\qquad
C_j=\bigoplus_{\substack{x\in W_I\\\ell(x)=j}}M(x\cdot a).`

The radical of the longest standard is generated by its proper Verma submodules.
:::

The proof in {ref "appendix-f"}[Appendix F] uses a signed Bruhat differential and translation to the individual walls. In this convention the arrows increase length since the initial label is antidominant. The empty set of generators gives the simple antidominant Verma itself.

# 6.6. Application: Bott’s Theorem
%%%
tag := "book-6-6"
number := false
%%%

A free resolution can be useful even when its differential is difficult to write. Here all entries disappear after applying the trivial character of the negative nilradical.

:::lemma_ "bott_free" (lean := "BGG.Verma.WeakBGGNegativeFree.regular_basis, BGG.Verma.WeakBGGNegativeFree.principal_basis, BGG.Verma.WeakBGGNegativeFree.regular_free, BGG.Verma.BottNegativeResolution.term_projective") (uses := "weak_bgg, verma_negative_realization")
On restriction to $`U^-=U(\mathfrak n^-)`, the weak resolution in degree $`j` is free on an index set $`W_j`. This already gives the rank before splitting the flag in $`\mathcal O`.
:::

:::proof "bott_free"
Each standard quotient is free of rank one over $`U^-`. Lift its generator. The map from the free module on this lift splits the quotient as a $`U^-`-module map. Adjoin the lift to the basis of the preceding submodule and iterate. Relabel the basis by the Weyl elements of length $`j`.
:::

:::lemma_ "bott_coordinates" (lean := "BGG.Verma.BottNegativeHom.homDifferential_zero, BGG.Verma.BottNegativeExt.homExtEquiv, BGG.Verma.BottNegativeCohomology.finrank_eq_card_layer, BGG.Verma.BottNegativeCohomologyCartan.coordinate_operator") (uses := "bgg_exact, bott_free")
For the ordinary dual $`L(\lambda)^*`, the group $`H^j(\mathfrak n^-,L(\lambda)^*)` has one coordinate for each $`w\in W_j`. On this coordinate $`h\in\mathfrak h` acts by $`-(w\cdot\lambda)(h)`.
:::

:::proof "bott_coordinates" (uses := "verma_universal_property, free_ce_exact")
Compute $`\operatorname{Ext}^j_{U^-}(L(\lambda),k)` by applying $`\operatorname{Hom}_{U^-}(-,k)` to the restricted BGG resolution. A functional is determined by its values at the highest vectors. The image of each highest vector under the differential has zero constant term in every target summand, since its weight differs from the target highest weight. The induced differential vanishes. The free Chevalley–Eilenberg resolution and tensor–Hom adjunction identify this computation with the indicated cohomology. On functionals the Cartan action is negative precomposition. Comparing the actions on representatives gives the claimed sign on cohomology.
:::

:::theorem "bott_theorem" (lean := "BGG.Verma.BottPositiveCohomology.finrank_eq_card_layer, BGG.Verma.BottPositiveCohomologyCartan.eigenbasis_lie, BGG.Verma.BottPositiveCohomologyCartan.finrank_weightSpace, BGG.Verma.BottNegativeSimple.bott") (uses := "finite_simple_criterion")
For $`\lambda\in P^+` and $`j\geq0` the two nilradicals give

$$`H^j(\mathfrak n^+,L(\lambda))\simeq
   \bigoplus_{w\in W_j} k_{w\cdot\lambda},
\qquad \dim H^j(\mathfrak n^-,L(\lambda))=|W_j|.`

The first is an isomorphism of $`\mathfrak h`-modules. Each displayed weight has multiplicity one.
:::

:::proof "bott_theorem" (uses := "bott_coordinates, duality_simple")
The negative of the Cartan-fixing transposition exchanges the two nilradicals and negates the Cartan. Pull back cochains and use the contravariant form on the finite simple to identify the resulting coefficients with $`L(\lambda)`. This reverses the coordinate signs. Regularity of $`\lambda+\rho` makes the labels distinct. For the second formula apply the dual-coefficient calculation to the dominant weight $`-w_0\lambda`. Its ordinary dual has highest weight $`-w_0(-w_0\lambda)=\lambda`. Transport along this coefficient isomorphism gives the dimension with the original simple as coefficients.
:::

In rank one the two nonzero positive cohomology groups lie in degrees zero and one, of weights $`\lambda` and $`s\cdot\lambda`. The shift by $`\rho` in degree one comes from the dual of the root space in the cochain group.

# 6.7. Squares
%%%
tag := "book-6-7"
number := false
%%%

Write $`x\lessdot y` for a Bruhat cover. Use arrows from the longer element to the shorter one when indexing the resolution by the dominant weight.

:::lemma_ "square_transport" (lean := "BGG.Weight.square_transport") (uses := "bruhat_thin, weyl_descent")
Suppose $`s=s_i`, $`\beta>0` is different from $`\alpha_i`, $`v=s_\beta su`, and $`\ell(u)=\ell(v)`. Then $`s\beta>0`, $`sv=s_{s\beta}u`, and $`su` is shorter than $`u` exactly when $`sv` is longer than $`v`.
:::

:::proof "square_transport" (uses := "simple_positivity")
Use conjugacy of root reflections. The roots testing the orientations of the two reflected edges agree since $`(sv)^{-1}s\beta=v^{-1}\beta`. The lengths along the two simple edges change by one. The equality of the middle lengths now gives the assertion.
:::

:::lemma_ "normalized_arrows" (lean := "BGG.Verma.NormalizedMaps.existsUnique_factor, BGG.Verma.NormalizedMaps.normalized_comp, BGG.Verma.NormalizedMaps.unique_scalar") (uses := "hom_dimension, dominant_bruhat")
Choose embeddings of all the summands into $`M(\lambda)`. For every comparable pair the unique map commuting with these embeddings is nonzero. Its composite with a second such map is the normalized map for the two endpoints. Every component of a differential is a scalar times the corresponding normalized map when it exists.
:::

:::proof "normalized_arrows" (uses := "verma_nonzero_maps_injective")
Compose a nonzero map with the embedding of its target. The result is a nonzero multiple of the source embedding. Divide by the multiple, then use injectivity of the target embedding for uniqueness and compatibility with composition.
:::

:::theorem "square_signs" (lean := "BGG.Verma.ResolutionMaps.square_relation, BGG.Verma.ResolutionMaps.edges_anticommute, BGG.Verma.WeakBGGSquareSigns.signs_of_two_paths, BGG.Verma.WeakBGGSquareSigns.real_edge_signs") (uses := "normalized_arrows, bgg_resolution")
For $`x\lessdot y,z\lessdot u` with $`y\ne z`, let $`a_{xy}` be the scalar of the arrow from $`y` to $`x`. In any resolution,

$$`a_{xy}a_{yu}+a_{xz}a_{zu}=0.`

If the four coefficients are nonzero and come from real numbers, one path has two equal signs and the other has opposite signs.
:::

:::proof "square_signs" (uses := "bruhat_thin")
Take the component from $`u` to $`x` of two successive differentials. Thinness leaves precisely the displayed paths. Both normalized composites are the same nonzero map, so their scalar coefficients sum to zero. Opposite nonzero real products have opposite signs.
:::

# 6.8. Maps in a BGG Resolution
%%%
tag := "book-6-8"
number := false
%%%

:::theorem "cover_support" (lean := "BGG.Verma.ResolutionMaps.nonzero_part_iff, BGG.Verma.ResolutionMaps.edge_ne_of_cover, BGG.Weight.nonzero_all_covers") (uses := "bgg_resolution")
The component from $`M(y\cdot\lambda)` to $`M(x\cdot\lambda)` in adjacent degrees is nonzero if and only if $`x\lessdot y`.
:::

:::proof "cover_support" (uses := "bgg_row_nonzero, square_signs, square_transport, dominant_bruhat")
Nonzero maps require comparability. In the converse direction each positive-degree summand has at least one outgoing nonzero arrow. Induct from the augmentation end. Once arrows of lower degree are known to be nonzero, a square with two possible outgoing arrows forces one to be nonzero if the other is. The Bruhat lifting argument with simple descents propagates this conclusion to every cover. In the code the auxiliary edge functions use the order reversed by the longest element, so the vertex fixed by the augmentation is indexed there by $`w_0`.
:::

:::theorem "bgg_uniqueness" (lean := "BGG.Verma.ResolutionMaps.unique_vertex_factors, BGG.Verma.ResolutionMaps.resolution_comparison, BGG.Verma.ResolutionMaps.resolves_iff_cover_conditions, BGG.Verma.ResolutionMaps.existsUnique_prescribed_resolution") (uses := "normalized_arrows, square_signs")
On the prescribed terms, a differential gives a resolution exactly when every cover coefficient is nonzero and the square relations hold. Any such assignment on covers gives a unique differential. Two resolutions are related by a diagonal change of basis, unique after fixing degree zero.
:::

:::proof "bgg_uniqueness" (uses := "bgg_exact, cover_support")
Divide the two systems of coefficients edge by edge. The products of these ratios agree on both paths of each square. Starting from scalar one at the augmentation, propagate vertex factors by these ratios. The lifting property and the square identities give the same answer for all choices of a last edge. This constructs the conjugating diagonal maps, and propagation also proves uniqueness. Conversely compare any proposed system with the known exact one. Conjugation preserves kernels and images, and the degree-zero normalization preserves the augmentation.
:::

:::corollary "signed_bgg" (lean := "BGG.Verma.ResolutionMaps.signed_bgg_resolution, BGG.Verma.ResolutionMaps.real_normalized_resolution, BGG.Weight.WeylBruhatGauge.exists_sign_rescaling") (uses := "bgg_uniqueness")
One may take every nonzero scalar to be $`1` or $`-1`. If all the scalars are in the image of a fixed embedding of $`\mathbb R`, their ordinary signs work.
:::

:::proof "signed_bgg"
For real coefficients replace $`a` by $`a/|a|` on each edge. The square equations persist since opposite products have the same absolute value. Over the algebraically closed ground field, compare the coefficients with their cubes. Cubing preserves anticommutation, so the squares of the original coefficients are ratios of vertex factors. Choose square roots of these factors and normalize at degree zero. Rescaling by them gives coefficients whose squares are one.
:::

# 6.9. Homological Dimension
%%%
tag := "book-6-9"
number := false
%%%

The following estimates use the convention $`\operatorname{pd}0=-\infty`. Keeping the shift on the left avoids a subtraction from the dimension of a projective object.

:::lemma_ "pd_bounds" (lean := "BGG.BlockDimensions.inequalities, BGG.RegularProjectiveDimension.verma_projectiveDimension_le, BGG.RegularProjectiveDimension.simple_projectiveDimension_le") (uses := "enough_both")
For a short exact sequence $`0\to A\to B\to C\to0`, write $`p_X=\operatorname{pd}X`. Then

$$`p_A+1\leq\max(p_B+1,p_C),\qquad
p_B\leq\max(p_A,p_C),\qquad
p_C\leq\max(p_A+1,p_B).`

In a regular integral block these imply $`p_{M(w\cdot\lambda)}\leq\ell(w)` and $`p_{L(w\cdot\lambda)}\leq 2m-\ell(w)`, with $`\lambda\in P^+`.
:::

:::proof "pd_bounds" (uses := "cover_flag_shape, proj_reciprocity, dominant_bruhat")
Read the three inequalities from the long exact Ext sequence in the source. For the standard use induction on length. The kernel of the projective-cover map has a flag by standards with strictly shorter Weyl labels. For the simple use descending induction on length. The radical of the corresponding Verma has composition factors with strictly longer labels. Both strict inequalities use strong linkage, which controls the lengths even when an ordinary comparison of weights would be insufficient.
:::

:::lemma_ "dominant_ext_degree" (lean := "BGG.DominantExt.rank, BGG.DominantExt.off_length, BGG.BGGVermaDimension.exists_ext_ne_zero") (uses := "bgg_exact")
With $`\lambda\in P^+` one has

$$`\dim\operatorname{Ext}^j_{\mathcal O}(M(w\cdot\lambda),L(\lambda))
  =\begin{cases}1&j=\ell(w),\\0&j\ne\ell(w).\end{cases}`
:::

:::proof "dominant_ext_degree" (uses := "higher_orthogonality, degree_one_orthogonality, duality_simple")
Dualize the BGG resolution to obtain a coresolution of $`L(\lambda)`. Each term is acyclic for Hom from the indicated Verma by Section 6.12. The resulting Hom complex is zero except for the single matching costandard summand in degree $`\ell(w)`, where it is one dimensional. In Lean this computation uses successive long exact sequences for the kernels of the coresolution.
:::

:::theorem "pd_regular" (lean := "BGG.BGGVermaDimension.projectiveDimension_eq, BGG.RegularSimpleProjectiveDimension.top_ext_nonzero, BGG.RegularSimpleProjectiveDimension.simple_projectiveDimension_eq, BGG.BlockDimensions.orbit_dimensions, BGG.BlockDimensions.principal_dimensions, BGG.IntegralBlockGlobalDimension.globalDimension_eq") (uses := "regular_dominant_labels")
For $`\lambda\in P^+` the equalities in the regular integral block are

$$`\begin{aligned}
\operatorname{pd} M(w\cdot\lambda)&=\ell(w),\\
\operatorname{pd} L(w\cdot\lambda)&=2m-\ell(w),\\
\operatorname{gl.dim}\mathcal O_{\chi_\lambda}&=2m.
\end{aligned}`

The first two values agree with the ambient projective dimensions in $`\mathcal O`. In particular these formulas apply to the principal block.
:::

:::proof "pd_regular" (uses := "pd_bounds, dominant_ext_degree, simple_verma, wall_support, block_orthogonality")
The preceding nonvanishing gives the missing lower bound for standards. To detect the top Ext of a simple use the target $`L(\lambda)` and descend from $`w_0`, where the simple is standard. Choose an ascent $`v=ws` of $`w`. The simple at $`v` embeds in its wall crossing. This middle object has no Ext into $`L(\lambda)` by adjunction since translation to that wall kills the dominant simple. The connecting homomorphism therefore gives nonzero Ext from the quotient one degree higher. Section 7.14 shows that the only possible contributing label is $`w`. Every other label has strictly greater length and hence too small a projective dimension. This gives the lower bound for simples. Exact projection and inclusion compare dimensions in the block and the full category. A composition series bounds the dimension of any object by the largest simple dimension, attained at $`w=1`.
:::

:::corollary "dominant_self_ext" (lean := "BGG.BGGGlobalDimension.cycle_ext_even, BGG.BGGGlobalDimension.cycle_ext_odd, BGG.BGGGlobalDimension.self_ext_all_degrees, BGG.BGGGlobalDimension.top_self_ext_rank") (uses := "bgg_resolution")
For $`S=L(\lambda)` with $`\lambda\in P^+`, the odd self-Ext groups vanish and $`\dim\operatorname{Ext}^{2r}(S,S)=|W_r|`. In particular the top group in degree $`2m` has dimension one.
:::

:::proof "dominant_self_ext" (uses := "bgg_exact, dominant_ext_degree")
Put $`Z_0=S` and split the augmented resolution into short exact rows $`0\to Z_{j+1}\to C_j\to Z_j\to0`. The Ext of $`C_j` into $`S` is concentrated in degree $`j`, with dimension $`|W_j|`. Starting at the terminal zero object, the rows give vanishing below degree $`j` for $`Z_j` and identify its degree $`j` group with that of $`C_j`. Above the diagonal, each shift from $`Z_j` to $`Z_{j+1}` reduces the excess degree by two. Excess one gives zero. Excess $`2r` gives the diagonal term at $`j+r`.
:::

This calculates the graded vector-space dimensions. The comparison of the Yoneda product with the cup product on a flag variety belongs to the geometric literature and is outside this calculation.

# 6.10. Higher Ext Groups
%%%
tag := "book-6-10"
number := false
%%%

Ext groups below are the native abelian-category Ext groups. The zero group is often expressed in Lean by the assertion that its underlying type is a subsingleton. This formulation distinguishes actual vanishing from a zero value of a dimension function on a possibly infinite-dimensional space.

:::theorem "finite_ext" (lean := "BGG.ExtFinite.categoryO_ext_finite, BGG.ExtFinite.finite_of_hom_finite") (uses := "category_abelian")
For $`X,Y\in\mathcal O` every $`\operatorname{Ext}^n(X,Y)` is finite dimensional.
:::

:::proof "finite_ext" (uses := "hom_finiteness, enough_both")
Choose an epimorphism from a projective onto $`X`. The first Ext is a quotient of Hom out of its kernel. All higher degrees shift to lower degrees for that kernel, which is again an object of $`\mathcal O`. Induction reduces the problem to finite-dimensional Hom.
:::

:::lemma_ "verma_pd_finite" (lean := "BGG.VermaFiniteProjectiveDimension.upperFiber, BGG.VermaFiniteProjectiveDimension.upperFiber_finite, BGG.VermaFiniteProjectiveDimension.ext_above_card, BGG.VermaFiniteProjectiveDimension.verma_hasProjectiveDimensionLE") (uses := "center_character, weight_order")
Put $`F_\mu=\{\nu\geq\mu:\chi_\nu=\chi_\mu\}`. Without any regularity or integrality assumption, $`\operatorname{Ext}^n(M(\mu),Y)=0` for $`n>|F_\mu|`.
:::

:::proof "verma_pd_finite" (uses := "center_character_orbits, cover_flag_shape, proj_reciprocity")
The central fiber is finite. Passing from $`M(\mu)` to a standard factor in the kernel of its projective cover increases the label strictly while preserving the central character. Its upper fiber omits at least $`\mu`. The long exact sequences for the cover and for the flag therefore reduce both the degree and the available bound. This uniform bound in $`Y` will allow us to stop an Euler sum at a common degree.
:::

# 6.11. Vanishing Criteria for $`\operatorname{Ext}^n`
%%%
tag := "book-6-11"
number := false
%%%

:::theorem "higher_support" (lean := "BGG.VermaHigherExtBounds.verma_ext_support, BGG.VermaSimpleHigherExtBounds.simple_ext_support") (uses := "regular_dominant_labels, bruhat_order")
Fix $`x,w\in W`, $`\lambda\in P^+`, and $`Y=M(x\cdot\lambda)` or $`L(x\cdot\lambda)`. Then

$$`\operatorname{Ext}^n(M(w\cdot\lambda),Y)\ne0
 \quad\Longrightarrow\quad
 x\leq w\ \text{in Bruhat order},\qquad
 \ell(x)+n\leq\ell(w).`

For positive degrees the comparison is strict.
:::

:::proof "higher_support" (uses := "dominant_bruhat, cover_flag_shape, proj_reciprocity, hom_dimension")
In degree zero a nonzero map into a standard gives an embedding, while a nonzero map onto a simple determines the source head. In positive degree, pass to the kernel of the cover of $`M(w\cdot\lambda)`. Nonvanishing requires a nonzero group one degree lower on some standard factor of this kernel. Its label $`v` satisfies $`v<w` by reciprocity and the BGG theorem. Induction gives $`x\leq v` and $`\ell(x)+n-1\leq\ell(v)`. The last step of strict comparison supplies the extra unit of length.
:::

# 6.12. Computation of $`\operatorname{Ext}^n_{\mathcal O}(M(\mu),M(\lambda)^\vee)`
%%%
tag := "book-6-12"
number := false
%%%

:::theorem "higher_orthogonality" (lean := "BGG.StandardFiltration.verma_ext_succ_dualVerma_subsingleton, BGG.StandardFiltration.ext_succ_dualVerma_subsingleton, BGG.StandardFiltration.ext_succ_dual_standardFiltration_subsingleton") (uses := "proj_verma_flag, duality_restricted")
If $`X` and $`Y` have standard filtrations, then $`\operatorname{Ext}^n(X,DY)=0` for every $`n>0`. In particular this applies to any standard and any costandard, with no restriction on their labels.
:::

:::proof "higher_orthogonality" (uses := "degree_one_orthogonality, cover_flag_shape, dual_exact_components")
First fix a costandard target. Degree one for a standard source is Section 3.3, and the long exact sequence extends it to all standard-filtered sources. In higher degree shift a standard source to the kernel of its projective cover. That kernel has a standard filtration, so induction in the degree applies. Extend through the source flag at each step. Finally dualize a flag of $`Y` and use the exact sequences in the target variable.
:::

For example the dual of the BGG resolution consists entirely of targets acyclic for Hom from a fixed standard. This is the vanishing needed in the computation in Section 6.9.

# 6.13. Ext Criterion for Standard Filtrations
%%%
tag := "book-6-13"
number := false
%%%

:::lemma_ "standard_quotient" (lean := "BGG.StandardFiltrationCriterion.exists_verma_quotient_of_ext_one_vanish, BGG.StandardFiltrationCriterion.hom_lift_of_target_ext_one") (uses := "dual_verma_socle")
If $`X\ne0` and $`\operatorname{Ext}^1(X,DM(\nu))=0` for all $`\nu`, then $`X` has a Verma quotient.
:::

:::proof "standard_quotient" (uses := "center_category_o_finite_length, duality_simple, verma_unique_simple_quotient")
Choose a minimal label $`\mu` of a simple quotient of $`X`. For $`\nu<\mu` the quotient of $`DM(\nu)` by its simple socle has composition factors with labels below $`\mu`. There can be no nonzero map from $`X` to this quotient, since its image would have a simple quotient of forbidden label. The long exact sequence gives $`\operatorname{Ext}^1(X,L(\nu))=0`. Apply this to a composition series of the radical of $`M(\mu)`. The quotient map $`X\to L(\mu)` lifts through $`M(\mu)`, and the lift is onto since its image is not contained in the unique maximal submodule.
:::

:::theorem "flag_ext_test" (lean := "BGG.StandardFiltrationCriterion.standardFiltration_criterion, BGG.StandardFiltrationCriterion.kernel_ext_one_subsingleton") (uses := "proj_verma_flag")
For $`X\in\mathcal O` the following conditions are equivalent. The object $`X` has a standard filtration. All $`\operatorname{Ext}^n(X,DM(\nu))` vanish for $`n>0` and all $`\nu`. The same vanishing holds for $`n=1` and all $`\nu`.
:::

:::proof "flag_ext_test" (uses := "standard_quotient, higher_orthogonality")
Only the last implication back to a filtration needs work. Take a Verma quotient as above. The first Ext of its kernel against each costandard lies between the vanishing first Ext for $`X` and the vanishing second Ext for the quotient. The kernel has smaller composition length. Apply induction and append the quotient to its filtration. The zero object starts the induction with an empty flag.
:::

# 6.14. Characters in Terms of $`\operatorname{Ext}^\bullet_{\mathcal O}`
%%%
tag := "book-6-14"
number := false
%%%

A module with a standard filtration has nonnegative Verma coordinates. For a general object, higher Ext measures the corrections to the degree-zero Hom formula.

:::lemma_ "euler_additive" (lean := "BGG.ExtEuler.rank_defect, BGG.ExtEuler.prefix_additive, BGG.VermaEulerCharacter.verma_coordinate_eq_euler") (uses := "finite_ext, verma_pd_finite")
For fixed $`\mu` the integer

$$`e_\mu(N)=\sum_{n\geq0}(-1)^n
          \dim\operatorname{Ext}^n(M(\mu),N)`

is additive in short exact sequences of $`N`. It is the coefficient of $`\operatorname{ch} M(\mu)` in $`\operatorname{ch} N`.
:::

:::proof "euler_additive" (uses := "degree_one_orthogonality, higher_orthogonality, two_character_bases, duality_character")
Truncate above $`|F_\mu|`. At each degree the defect of dimension additivity is the sum of the ranks of the adjacent connecting maps. Their alternating sum cancels, including the last term since its target vanishes. Evaluate the resulting additive functional on costandards. All positive degrees vanish, and degree zero is the Kronecker delta. Costandards and standards have the same character, so these values determine the coordinate functional.
:::

:::theorem "delorme_character" (lean := "BGG.VermaEulerExpansion.eulerCoefficient_eq_repr, BGG.VermaEulerExpansion.finite_euler_support, BGG.VermaEulerExpansion.character_eq_euler_expansion") (uses := "euler_additive")
For every $`N\in\mathcal O` the equality

$$`\operatorname{ch} N=\sum_{\mu} e_\mu(N)\operatorname{ch} M(\mu)`

is a finite expansion.
:::

:::proof "delorme_character" (uses := "two_character_bases")
The coordinates in the Verma basis have finite support by the definition of a basis of the character group. Substitute the preceding formula for the coordinates in the reconstruction identity. In the case $`N=L(\lambda)` for $`\lambda\in P^+`, the isolated Ext degrees in Section 6.9 explain the alternating signs.
:::

# 6.15. Comparison of $`\operatorname{Ext}^\bullet_{\mathcal O}` and Lie Algebra Cohomology
%%%
tag := "book-6-15"
number := false
%%%

The inclusion of $`\mathcal O` into all modules would allow extensions whose Cartan action is not semisimple. Retaining the weight condition is essential for the following comparison.

:::theorem "category_o_relative_ext" (lean := "BGG.CategoryO.RelativeAmbientExt.extEquiv, BGG.CategoryO.RelativeAmbientCohomology.nativeExtEquiv") (uses := "category_o, pbw_basis")
For objects $`M,N` of $`\mathcal O` and each $`n\geq0`, inclusion into
the category of Cartan-weight modules induces the relative Ext isomorphism.
The relative group is computed by relative Lie algebra cohomology:
$$`\operatorname{Ext}^n_{\mathcal O}(M,N)
   \simeq \operatorname{Ext}^n_{(\mathfrak g,\mathfrak h)}(M,N)
   \simeq H^n(\mathfrak g,\mathfrak h;\operatorname{Hom}_k(M,N)).`
:::

:::proof "category_o_relative_ext"
The ambient weight category contains free projective modules representing
the individual Cartan weight-space functors. The direct sum indexed by the
exterior weight basis of $`\bigwedge^n(\mathfrak g/\mathfrak h)` represents
relative cochains. The represented differential gives a projective chain
with an augmentation to the trivial representation. Cartan-last PBW
coordinates identify its leading boundary with the polynomial Koszul
boundary on $`\mathfrak g/\mathfrak h`. Lifting a Koszul primitive and
subtracting its boundary lowers the degree of a relative cycle. Degree
induction gives exactness in positive degrees, and the augmentation is
exact in degree zero.

The tensor and weight-part Hom functors are an exact adjoint pair in the
ambient category. The relative cochains take the same values with the full
internal Hom as coefficients, because the source exterior power has its
ordinary Cartan weight decomposition. This reduces Ext between arbitrary
objects to the resolution of the trivial representation. For the first
isomorphism, use relative Borel induction on the Verma terms in projective
filtrations and dimension shifting for the inclusion of $`\mathcal O`.
:::

:::theorem "verma_positive_cohomology" (lean := "BGG.VermaExtPositiveCohomology.extEquiv, BGG.VermaExtPositiveCohomology.extEquiv_natural") (uses := "verma_module, category_o_relative_ext")
For a highest weight $`\mu`, a target $`N\in\mathcal O`, and every
$`n\geq0`, there is an isomorphism natural in $`N`
$$`\operatorname{Ext}^n_{\mathcal O}(M(\mu),N)
   \simeq H^n(\mathfrak n^+,N)_\mu.`
:::

:::proof "verma_positive_cohomology"
The comparison with relative Borel Ext uses the induced highest-weight
line. The Hom complex of its relative Borel projective resolution has the
ordinary positive-nilradical cochains of weight $`\mu`. The comparison
commutes with the coboundaries. Exactness of taking a Cartan weight on a
weight module identifies the resulting quotient with the indicated weight
space of ordinary cohomology. Postcomposition commutes with these maps on
closed representatives and with the native Ext comparison, giving
naturality in the target.
:::

:::corollary "ext_bott" (lean := "BGG.VermaExtDominantCohomology.equiv, BGG.VermaExtDominantCohomology.finrank_weight") (uses := "verma_positive_cohomology, bott_theorem")
For $`\lambda\in P^+` the weight $`w\cdot\lambda` part of $`H^n(\mathfrak n^+,L(\lambda))` computes the Ext from $`M(w\cdot\lambda)` to $`L(\lambda)`. Both spaces have dimension one at $`n=\ell(w)` and zero elsewhere.
:::

:::proof "ext_bott" (uses := "dominant_ext_degree")
The comparison applies to the actual simple quotient. Its distinguished weight coordinate occurs exactly once in the indicated degree by the eigenbasis of Section 6.6. The resolution computation gives the same dimension independently.
:::

:::definition "chain_distance" (lean := "BGG.StrongLinkageDistance.hasChain, BGG.StrongLinkageDistance.distance, BGG.StrongLinkageDistance.distance_attained") (uses := "linkage_chain")
Write $`d(\mu,\nu)` for the greatest number of strict strong-linkage steps from $`\mu` to $`\nu`, taking zero if no chain exists. Every label stays in one finite central fiber and a strict step cannot revisit a label.
:::

:::theorem "arbitrary_distance_bound" (lean := "BGG.StrongLinkageDistance.vanish_above_distance, BGG.StrongLinkageDistance.cohomology_above_distance, BGG.StrongLinkageDistance.regular_distance_eq") (uses := "chain_distance")
For $`Y=M(\nu)` or $`L(\nu)` and $`n>d(\mu,\nu)`, both $`\operatorname{Ext}^n(M(\mu),Y)` and $`H^n(\mathfrak n^+,Y)_\mu` vanish. When $`\mu=y\cdot\lambda`, $`\nu=x\cdot\lambda`, $`\lambda\in P^+` and $`x\leq y`, the distance is $`\ell(y)-\ell(x)`.
:::

:::proof "arbitrary_distance_bound" (uses := "verma_positive_cohomology, proj_reciprocity, bgg_criterion, dominant_bruhat, bruhat_subword")
Each dimension shift with a nonzero group forces a standard in the kernel flag whose label is strictly higher in strong linkage. Degree zero supplies the final comparison to the target. Concatenating produces at least $`n` strict steps, a contradiction. Transfer the result to cohomology. For the regular formula, strict Bruhat steps give the upper bound, and a saturated chain attains it.
:::

This formulation specifies the distance by chains of weights. The bound does not require identifying this definition with every filtration-based convention for distance in the literature.
