import Verso
import VersoManual
import VersoBlueprint
import BGG.CategoryO.Abelian
import BGG.CategoryO.Basic
import BGG.CategoryO.BlockLinkage
import BGG.CategoryO.Category
import BGG.CategoryO.CentralBlock
import BGG.CategoryO.CentralCategory
import BGG.CategoryO.CentralGrothendieckBasis
import BGG.CategoryO.CentralStandardBases
import BGG.CategoryO.CentralVermaChain
import BGG.CategoryO.Character
import BGG.CategoryO.CharacterExpansion
import BGG.CategoryO.Closure
import BGG.CategoryO.ExtOneBlockLinkage
import BGG.CategoryO.FiniteBorelInduction
import BGG.CategoryO.FiniteLengthTheorem
import BGG.CategoryO.FiniteWeights
import BGG.CategoryO.Grothendieck
import BGG.CategoryO.HighestWeight
import BGG.CategoryO.HighestWeightFiltration
import BGG.CategoryO.HomFinite
import BGG.CategoryO.HomFiniteCategory
import BGG.CategoryO.IndecomposableWeightSupport
import BGG.CategoryO.KrullSchmidt
import BGG.CategoryO.LoewyNaturality
import BGG.CategoryO.LoewyRadicalSeries
import BGG.CategoryO.LoewySeriesComparison
import BGG.CategoryO.LoewySocleSeries
import BGG.CategoryO.Multiplicity
import BGG.CategoryO.NegativeFinite
import BGG.CategoryO.Predicates
import BGG.CategoryO.RelativeBorelInductionAdjunction
import BGG.CategoryO.Simple
import BGG.CategoryO.Subobjects
import BGG.CategoryO.TensorFinite
import BGG.CategoryO.TranslationFunctors
import BGG.CategoryO.VermaCharacterBasis
import BGG.CategoryO.VermaFrobenius
import BGG.CategoryO.WeightSubmodule
import BGG.Center.Blocks
import BGG.Center.CentralCharacterSpectrum
import BGG.Center.CentralizerKernel
import BGG.Center.CentralizerProjection
import BGG.Center.ChangePositiveSystem
import BGG.Center.CharacterFiniteness
import BGG.Center.ChevalleyDegrees
import BGG.Center.DotInvariant
import BGG.Center.DotOrbit
import BGG.Center.HarishChandra
import BGG.Center.Injective
import BGG.Center.RootCosetBlocks
import BGG.Center.RootCosetCompatibility
import BGG.Center.SimpleCharacter
import BGG.Center.SimpleReflection
import BGG.Center.Surjective
import BGG.Center.TransposeProjection
import BGG.Center.TwistedHarishChandra
import BGG.Center.VermaCharacter
import BGG.Enveloping.SimplePowerCommutators
import BGG.Enveloping.TensorExact
import BGG.Examples.Sl2.HarishChandra
import BGG.Examples.Sl2.IntegralLattice
import BGG.Examples.Sl2.RootVerma
import BGG.Examples.Sl2.Simplicity
import BGG.Examples.Sl2.Stage2
import BGG.Examples.Sl2.TensorNotInO
import BGG.Jantzen.CentralSelfAdjoint
import BGG.Verma.Character
import BGG.Verma.CharacterIndependence
import BGG.Verma.CharacterSymmetryCriterion
import BGG.Verma.CharacterTranslation
import BGG.Verma.CompositionSupport
import BGG.Verma.Dominant
import BGG.Verma.DominantFinite
import BGG.Verma.FiniteSimpleOrdinaryDual
import BGG.Verma.HighestQuotient
import BGG.Verma.HighestWeight
import BGG.Verma.InCategoryO
import BGG.Verma.Indecomposable
import BGG.Verma.InductionCharacter
import BGG.Verma.IntegrableHighestQuotient
import BGG.Verma.IntegrableWeights
import BGG.Verma.IntegralReflection
import BGG.Verma.Irreducible
import BGG.Verma.OrbitSimplicity
import BGG.Verma.PBW
import BGG.Verma.SimpleSchur
import BGG.Verma.SubmoduleMultiplicity
import BGG.Verma.WeakBGGExteriorZero
import BGG.Verma.Weights
import BGG.Weight.FiniteCharacter
import BGG.Weight.FiniteModuleCharacter
import BGG.Weight.FiniteRootStrings
import BGG.Weight.FormalRing
import BGG.Weight.IntegralModuleCharacter
import BGG.Weight.TensorCharacter

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.numbering "global"
set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.externalCode.strictResolve true
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

#doc (Manual) "Chapter 1. Category O: Basics" =>
%%%
tag := "book-chapter-1"
number := false
htmlSplit := .never
file := "chapter-1"
%%%

A finite-dimensional representation has only finitely many weights. A Verma module can have infinitely many, yet its highest vector controls the entire representation. Category $`\mathcal O` allows this second kind of module while retaining finite weight spaces, finite length and a useful notion of character.

The first construction below produces a filtration by cyclic highest-weight modules. These factors need not be simple or free over the negative enveloping algebra. Keeping that distinction in mind helps explain the role of the stronger Verma flags in Chapter 3.

# 1.1. Axioms and Consequences
%%%
tag := "book-1-1"
number := false
%%%

Set $`U=U(\mathfrak g)` and $`U^\pm=U(\mathfrak n^\pm)`. Unless a different algebra is specified, all module maps commute with the $`U`-action.

:::definition "ordinary_weight_spaces" (lean := "BGG.WeightSemisimple")
For a $`\mathfrak g`-module $`V` and $`\mu\in\mathfrak h^*`, its ordinary
weight space is
$$`V_\mu=\{v\in V:hv=\mu(h)v\text{ for every }h\in\mathfrak h\}.`
The module is *a weight module* if
$$`V=\bigoplus_{\mu\in\mathfrak h^*}V_\mu.`
Every vector in this direct sum has finitely many nonzero components.
Finite-dimensional weight spaces are not part of this definition.
:::

:::lemma_ "weight_submodules" (lean := "BGG.WeightSemisimple.submodule") (uses := "ordinary_weight_spaces")
Every $`\mathfrak h`-stable subspace of a weight module is a weight module.
In particular, every $`\mathfrak g`-submodule is the sum of its ordinary
weight spaces.
:::

:::proof "weight_submodules"
Write a vector of the stable subspace as a finite sum of distinct weight
components. In the quotient by the stable subspace, their images are still
weight vectors of the same distinct weights, and their sum is zero.
Distinct ordinary weight spaces are linearly independent. Each image is
therefore zero, so every component already belongs to the subspace.
Spanning and independence now give the required direct-sum decomposition.
:::

:::definition "category_o" (lean := "BGG.IsInCategoryO, BGG.CategoryO, BGG.categoryOInclusion") (uses := "ordinary_weight_spaces, lie_and_uea")
The full subcategory $`\mathcal O` consists of the $`U`-modules $`M` satisfying three conditions.

1. Finitely many vectors generate $`M` over $`U`.
2. The Cartan action makes $`M` a weight module.
3. For each $`v\in M` the space $`U^+v` is finite dimensional over $`k`.

The third condition is local. The dimension bound may depend on $`v`, and $`\mathfrak n^+` need not annihilate the whole module.
:::

:::theorem "category_abelian" (lean := "BGG.categoryOAbelian_of_finiteDimensional, BGG.IsInCategoryO.submodule, BGG.IsInCategoryO.quotient, BGG.IsInCategoryO.prod") (uses := "category_o")
The category $`\mathcal O` is abelian. Its objects are noetherian and it is closed under submodules, quotients and finite direct sums. Kernels and cokernels can be computed in $`U`-modules.
:::

:::proof "category_abelian" (uses := "pbw_noetherian, weight_submodules")
Every finitely generated $`U`-module is noetherian, so submodules remain finitely generated. Restricting the action preserves local finiteness. Weight decompositions pass to submodules by the preceding lemma and to quotients by taking images. Finite sums preserve the three conditions term by term. The ambient kernel and cokernel therefore have the full subcategory's universal properties.
:::

:::theorem "finite_tensor_o" (lean := "BGG.IsInCategoryO.tensor_finite_weight, BGG.TranslationFunctors.tensorFunctor, BGG.tensorEnvelopingMap_exact_left") (uses := "category_o, finite_cartan_splitting")
For $`E` finite dimensional, the diagonal action gives an exact functor $`M\mapsto E\otimes_k M` on $`\mathcal O`.
:::

:::proof "finite_tensor_o"
The tensor products of a basis of $`E` and generators of $`M` generate the whole module. To move one Lie operator onto the second factor use $`e\otimes xm=x(e\otimes m)-xe\otimes m`. Weights add on simple tensors. Every vector belongs to $`E\otimes V` for some finite-dimensional $`\mathfrak n^+`-stable subspace $`V` of $`M`. Tensoring over the field preserves exactness.
:::

:::theorem "negative_generation" (lean := "BGG.IsInCategoryO.negative_finite") (uses := "category_o, verma_triangular_factorization")
Every object of $`\mathcal O` is finitely generated as a module over $`U^-`.
:::

:::proof "negative_generation"
Replace a finite generating set by all its Cartan components. The positive cyclic subspace of each resulting weight vector is finite dimensional and stable under the Cartan, since commuting a Cartan element through a positive word preserves its span of translates. Their sum is a finite-dimensional Borel-stable generating space. The triangular factorization now moves the remaining operators into $`U^-`.
:::

:::theorem "center_o_weight_spaces" (lean := "BGG.IsInCategoryO.weightSpace_finite") (uses := "category_o")
Every weight space of an object of $`\mathcal O` is finite-dimensional.
:::

:::proof "center_o_weight_spaces" (uses := "verma_finite_weight_spaces")
Start with the zero submodule. If a constructed submodule is proper, its nonzero
quotient remains in $`\mathcal O` and has a nonzero highest-weight vector.
The cyclic submodule generated by this vector is a quotient of a Verma module,
so its weight spaces are finite-dimensional. Its inverse image enlarges the
constructed submodule and still has finite-dimensional weight spaces, by
exactness of weight spaces for weight-semisimple modules. The original module
is finitely generated over the noetherian enveloping algebra. The strictly
ascending construction therefore terminates at the whole module.
:::

:::corollary "central_local_finiteness" (lean := "BGG.Center.centralOrbit_finite, BGG.Center.centralAction_range_finite") (uses := "category_o")
Each vector has a finite-dimensional orbit span under the center $`Z=Z(U)`. In fact, the image of $`Z` in the endomorphism algebra of $`M` is finite dimensional.
:::

:::proof "central_local_finiteness" (uses := "center_o_weight_spaces")
A central element preserves each weight space. The finitely many weight components of a given vector lie in a finite sum of finite-dimensional spaces. To obtain the stronger conclusion, evaluate a central operator on a finite set of generators. The resulting tuple determines the operator.
:::

:::theorem "coset_decomposition" (lean := "BGG.rootCosetSubmodule_finite_decomposition, BGG.CategoryO.indecomposable_weight_coset") (uses := "category_o, weight_order")
Write $`M_{[a]}=\bigoplus_{\mu\in a+Q}M_\mu`. Then $`M` is the direct sum of finitely many nonzero modules $`M_{[a]}`. For an indecomposable object exactly one coset occurs.
:::

:::proof "coset_decomposition" (uses := "triangular_decomposition")
Root operators move a weight by a root and the Cartan preserves it. A coset sum is therefore a submodule. The weight decomposition gives directness, and a finite set of generating weight vectors meets only finitely many cosets. If two or more occur, splitting off one gives a nontrivial direct decomposition.
:::

# 1.2. Highest Weight Modules
%%%
tag := "book-1-2"
number := false
%%%

:::definition "maximal_vector" (lean := "BGG.HighestWeightQuotient.IsHighestWeight, BGG.HighestWeightStep") (uses := "triangular_parts")
A maximal vector of weight $`\lambda` is a nonzero vector $`v` satisfying $`hv=\lambda(h)v` and $`\mathfrak n^+v=0`. A highest-weight module is generated by such a vector. The Lean predicate records the equations, with nonvanishing supplied separately. This convention also describes the zero homomorphism in Section 1.3.
:::

:::theorem "highest_filtration" (lean := "BGG.IsInCategoryO.exists_highestWeightVector, BGG.IsInCategoryO.exists_highestWeightFiltration") (uses := "maximal_vector, category_o")
Every nonzero object of $`\mathcal O` has a maximal vector. Each object admits a finite filtration whose nonzero factors are cyclic highest-weight modules.
:::

:::proof "highest_filtration" (uses := "category_abelian")
Begin with a nonzero weight vector $`v`. The finite-dimensional space $`U^+v` is Cartan-stable. At a maximal weight of this space every positive root operator must vanish. Adjoin the cyclic module of the chosen vector. As long as the quotient is nonzero, repeat the construction there and take inverse images. Noetherianity terminates the strictly ascending chain.
:::

:::theorem "cyclic_top" (lean := "BGG.Verma.HighestQuotient.presentation, BGG.Verma.HighestQuotient.spanning, BGG.Verma.HighestQuotient.top_rank, BGG.Verma.weight_le_highest_of_surjective, BGG.Verma.HighestQuotient.further_quotient") (uses := "maximal_vector")
If $`X=Uv` has highest weight $`\lambda`, then $`X` is spanned by the ordered negative monomials applied to $`v`. Its weights are at most $`\lambda`, its weight spaces are finite dimensional and $`X_\lambda=kv`. It belongs to $`\mathcal O` and every nonzero quotient still has highest weight $`\lambda`.
:::

:::proof "cyclic_top" (uses := "verma_universal_property, verma_weight_basis, verma_finite_weight_spaces, verma_in_category_o, category_abelian")
Section 1.3 supplies a surjection $`M(\lambda)\to X` taking the canonical generator to $`v`. Transport the monomial spanning set along it. A surjective map of weight modules is surjective at every weight, as one sees by decomposing a preimage. Thus the top weight space has dimension at most one. A nonzero quotient cannot kill the generator, which proves equality and the assertion about further quotients.
:::

:::theorem "cyclic_head" (lean := "BGG.Verma.HighestQuotient.lower_proper, BGG.Verma.HighestQuotient.unique_maximal, BGG.Verma.HighestQuotient.head_equiv, BGG.Verma.quotient_indecomposable, BGG.Verma.HighestQuotient.end_scalar") (uses := "cyclic_top")
A highest-weight module $`X` of weight $`\lambda` has a unique maximal proper submodule, with simple quotient $`L(\lambda)`. It is indecomposable and each endomorphism is scalar. A maximal vector of weight different from $`\lambda` generates a proper submodule.
:::

:::proof "cyclic_head" (uses := "verma_unique_simple_quotient")
The inverse image of every proper submodule of $`X` is contained in the maximal submodule of $`M(\lambda)`. Its image in $`X` is still proper, since the kernel is contained in it. The quotient is unchanged by the third isomorphism theorem. A decomposition into two proper summands would contradict this maximality. An endomorphism acts by a scalar on the top line, so it acts by the same scalar everywhere. Two generating highest weights would bound one another and hence coincide.
:::

# 1.3. Verma Modules and Simple Modules
%%%
tag := "book-1-3"
number := false
%%%

The line $`k_\lambda` is a Borel module on which $`\mathfrak n^+` acts by zero and $`h` acts as $`\lambda(h)`. The universal construction has two useful presentations. In the first one it suffices to check a list of relations.

:::definition "verma_module" (lean := "BGG.Verma.Space, BGG.Verma.generator")
For $`\lambda\in\mathfrak h^*`, let $`I_\lambda` be the left ideal of
$`U(\mathfrak g)` generated by the elements of $`\mathfrak n^+` and by
$`h-\lambda(h)1`, for $`h\in\mathfrak h`. The *Verma module* of highest
weight $`\lambda` is
$$`M(\lambda)=U(\mathfrak g)/I_\lambda.`
Write $`v_\lambda` for the image of $`1`. This vector generates the module
and satisfies
$$`\mathfrak n^+v_\lambda=0,\qquad h v_\lambda=\lambda(h)v_\lambda\quad(h\in\mathfrak h).`
:::

:::lemma_ "verma_universal_property" (lean := "BGG.HighestWeightQuotient.existsUnique_lift") (uses := "verma_module")
Let $`V` be a $`\mathfrak g`-module and let $`v\in V` satisfy
$`\mathfrak n^+v=0` and $`hv=\lambda(h)v` for all $`h\in\mathfrak h`.
There is a unique $`U(\mathfrak g)`-linear map $`M(\lambda)\to V` sending
$`v_\lambda` to $`v`.
:::

:::proof "verma_universal_property"
The map $`U(\mathfrak g)\to V`, $`u\mapsto uv`, is linear over
$`U(\mathfrak g)`. Its kernel contains every generator of $`I_\lambda`,
hence contains the entire left ideal. It descends to the quotient.
Every element of the quotient is generated by $`v_\lambda`, so the image
of this vector determines the map uniquely. The assertion also allows
$`v=0`.
:::

:::theorem "verma_induced" (lean := "BGG.Verma.inducedBorelEquiv, BGG.Verma.inducedBorelEquiv_generator, BGG.RelativeBorel.frobenius, BGG.RelativeBorel.frobenius_natural") (uses := "verma_module")
There is an isomorphism $`U\otimes_{U(\mathfrak b)}k_\lambda\simeq M(\lambda)` matching the two cyclic vectors. For $`X\in\mathcal O` this gives a natural identification

$$`\operatorname{Hom}_{\mathfrak g}(M(\lambda),X)
\simeq\operatorname{Hom}_{\mathfrak b}(k_\lambda,X)
\simeq\{x\in X_\lambda:\mathfrak n^+x=0\}.`
:::

:::proof "verma_induced" (uses := "verma_universal_property")
Send $`u\otimes1` to $`uv_\lambda`. The Borel relations give precisely the balancing relation for the tensor product. In the other direction the vector $`1\otimes1` satisfies the highest-weight equations. Both composites fix a generator. Evaluating a map on that generator commutes with postcomposition, which proves naturality.
:::

:::theorem "verma_negative_realization" (lean := "BGG.Verma.pbwEquiv") (uses := "verma_module")
The map
$$`U(\mathfrak n^-)\longrightarrow M(\lambda),\qquad u\longmapsto uv_\lambda,`
is a $`k`-linear isomorphism.
:::

:::proof "verma_negative_realization" (uses := "verma_triangular_factorization, verma_universal_property")
Extend $`\lambda` to the character of $`\mathfrak b` which vanishes on
$`\mathfrak n^+`, and then to an algebra homomorphism
$`\chi_\lambda:U(\mathfrak b)\to k`. The defining left ideal of the
Verma module is precisely the ideal imposing the relations
$`b v_\lambda=\chi_\lambda(b)v_\lambda`.

Under the PBW factorization, imposing these relations evaluates the second
tensor factor by $`\chi_\lambda`. The first factor remains
$`U(\mathfrak n^-)`. The resulting mutually inverse linear maps identify
$`u` with $`uv_\lambda`, as asserted.
:::

:::corollary "verma_generator_nonzero" (lean := "BGG.Verma.generator_ne_zero") (uses := "verma_module")
For every highest weight $`\lambda`, the vector $`v_\lambda` is nonzero. In particular, $`M(\lambda)\ne0`.
:::

:::proof "verma_generator_nonzero" (uses := "verma_negative_realization, pbw_domain")
The inverse of the displayed isomorphism sends $`v_\lambda` to $`1\in U(\mathfrak n^-)`.
This unit is nonzero, so $`v_\lambda` cannot vanish.
:::

:::theorem "verma_weight_basis" (lean := "BGG.Verma.monomialBasis, BGG.Verma.monomialBasis_weight") (uses := "verma_module")
Choose an ordered root-vector basis $`y_1,\ldots,y_N` of
$`\mathfrak n^-`, with respective negative-root weights
$`\beta_1,\ldots,\beta_N`. The vectors
$$`y_{i_1}\cdots y_{i_m}v_\lambda\qquad(i_1\leq\cdots\leq i_m)`
form a basis of $`M(\lambda)`. Such a vector has weight
$`\lambda+\beta_{i_1}+\cdots+\beta_{i_m}`.
:::

:::proof "verma_weight_basis" (uses := "verma_negative_realization, pbw_basis")
Transport the PBW basis of $`U(\mathfrak n^-)` through the negative
realization. For the weight assertion, commute $`h\in\mathfrak h` past
the root vectors. Each commutator contributes $`\beta_{i_j}(h)`, while
the final action on $`v_\lambda` contributes $`\lambda(h)`.
:::

:::proposition "verma_finite_weight_spaces" (lean := "BGG.Verma.weightSpace_finite, BGG.Verma.highestWeightSpace_eq_span, BGG.Verma.highestWeightSpace_finrank") (uses := "verma_module")
Every weight space of $`M(\lambda)` is finite dimensional. Its highest
weight space is exactly $`k v_\lambda` and has dimension one.
:::

:::proof "verma_finite_weight_spaces" (uses := "verma_weight_basis, verma_generator_nonzero")
A weight difference occurring in a PBW monomial is a sum of negative roots.
If $`\lambda-\mu` is not a nonnegative integral combination of simple
roots, no monomial has weight $`\mu`. Otherwise let $`d` be the sum of
its simple-root coefficients. Every negative-root factor contributes at
least one to this sum, so a monomial of weight $`\mu` has length at most
$`d`. There are finitely many words of bounded length in a finite alphabet.

When $`\mu=\lambda`, the bound is zero. The only monomial is the empty
one, whose vector is the nonzero vector $`v_\lambda`.
:::

:::theorem "verma_in_category_o" (lean := "BGG.Verma.isInCategoryO") (uses := "verma_module, category_o")
For every $`\lambda\in\mathfrak h^*`, the Verma module
$`M(\lambda)` belongs to $`\mathcal O`.
:::

:::proof "verma_in_category_o" (uses := "verma_weight_basis, pbw_basis")
The highest weight vector generates $`M(\lambda)`, proving finite
generation. The negative PBW basis consists of ordinary weight vectors,
which proves the weight-module condition.

For local finiteness, first take a PBW weight vector whose distance below
$`\lambda`, measured by simple-root height, is $`d`. Every positive-root
operator raises the weight by a root of positive height. A product of
more than $`d` such operators must therefore act by zero because its resulting
weight would lie outside $`\lambda-Q_+`, since its height deficit is negative.
PBW for the finite-dimensional algebra $`\mathfrak n^+` now shows that
the positive cyclic subspace is spanned by finitely many products of
length at most $`d`. For a general vector, use its finite weight
decomposition and take the sum of the corresponding finite-dimensional
cyclic subspaces. This proves all three conditions.
:::

:::theorem "verma_unique_simple_quotient" (lean := "BGG.Verma.existsUnique_maximal, BGG.Verma.SimpleQuotient, BGG.Verma.simpleQuotient_isSimple") (uses := "verma_module")
The module $`M(\lambda)` has a unique maximal proper submodule
$`N(\lambda)`. Its quotient
$$`L(\lambda)=M(\lambda)/N(\lambda)`
is nonzero and simple.
:::

:::proof "verma_unique_simple_quotient" (uses := "verma_weight_basis, verma_finite_weight_spaces, weight_submodules")
A proper submodule cannot contain a nonzero vector of the highest weight
space since that line is spanned by the cyclic generator. Every submodule is
a sum of its weight spaces by the weight-submodule lemma in Section 1.1, so every proper submodule has zero highest
weight component. The sum of all proper submodules therefore still has
zero highest weight component and is proper. It contains every proper
submodule, which proves both maximality and uniqueness. A quotient by
this submodule is nonzero and has no nonzero proper submodule.
:::

:::theorem "simple_classification" (lean := "BGG.IsInCategoryO.existsUnique_simpleQuotient_equiv, BGG.Verma.simpleQuotient_equiv_iff, BGG.Verma.finrank_simple_hom") (uses := "verma_unique_simple_quotient, category_o")
Each simple object is isomorphic to exactly one $`L(\lambda)`. Moreover,

$$`\dim_k \operatorname{Hom}_{\mathcal O}(L(\mu),L(\lambda))=\delta_{\mu,\lambda}.`
:::

:::proof "simple_classification" (uses := "highest_filtration, cyclic_head")
A maximal vector generates any simple module containing it. The universal map therefore has simple image and its kernel must be the unique maximal submodule. An isomorphism would send the highest weights to occurring weights in both directions. Antisymmetry gives equality of the labels. Nonzero maps between simples are isomorphisms and the endomorphisms are scalar.
:::

:::theorem "finite_borel_induction" (lean := "BGG.RelativeBorelInduction.induced_in_categoryO, BGG.RelativeBorelInduction.induced_negative_basis, BGG.RelativeBorelInduction.induce_exact") (uses := "triangular_parts, category_o")
If $`E` is a finite-dimensional $`\mathfrak b`-module with semisimple Cartan action, then $`\operatorname{Ind} E=U\otimes_{U(\mathfrak b)} E` belongs to $`\mathcal O`. It is free over $`U^-` of rank $`\dim_k E`. Induction preserves exact sequences.
:::

:::proof "finite_borel_induction" (uses := "pbw_blocks")
PBW identifies the underlying space with $`U^-\otimes_k E`, with the negative algebra acting on the first factor. Tensoring over $`k` preserves exactness, and tensors of weight vectors give the Cartan decomposition. In the quotient presentation the images of $`1\otimes E` generate. Each image of $`F_d U\otimes E` is finite dimensional. For $`x\in\mathfrak n^+` the identity

$$`x(u\otimes v)=[x,u]\otimes v+u\otimes xv`

preserves this image because $`\operatorname{ad}x` preserves word degree. The images exhaust the module, proving local finiteness.
:::

# 1.4. Maximal Vectors in Verma Modules
%%%
tag := "book-1-4"
number := false
%%%

Fix a simple root $`\alpha_i`. We write $`e_i,f_i,h_i` for its triple and denote their images in $`U` by the same symbols. The powers used here are ordinary powers.

:::lemma_ "simple_powers" (lean := "BGG.Enveloping.SimplePowers.distinct_raise, BGG.Enveloping.SimplePowers.cartan, BGG.Enveloping.SimplePowers.matching_raise") (uses := "root_triples")
For $`r\geq1` and $`j\ne i` the identities in $`U` are

$$`\begin{aligned}
[e_j,f_i^r]&=0,\\
[h,f_i^r]&=-r\alpha_i(h)f_i^r,\\
[e_i,f_i^r]&=r f_i^{r-1}(h_i-r+1).
\end{aligned}`
:::

:::proof "simple_powers"
Use $`[x,ab]=[x,a]b+a[x,b]`. For $`j\ne i`, the difference of distinct simple roots is not a root, so each commutator with $`e_j` vanishes. For $`h` the $`r` contributions agree. For $`e_i` move each resulting $`h_i` to the right using $`h_i f_i=f_i(h_i-2)` and sum the resulting arithmetic progression.
:::

:::theorem "singular_power" (lean := "BGG.Center.lowerVector_ne_zero, BGG.Center.lowerVector_isHighestWeight, BGG.Center.reflectionVermaHom_generator") (uses := "simple_powers, verma_module")
If $`\lambda(h_i)=m\in\mathbb N`, the vector $`f_i^{m+1}v_\lambda` is nonzero and maximal. Its weight is $`\lambda-(m+1)\alpha_i=s_i(\lambda+\rho)-\rho`.
:::

:::proof "singular_power" (uses := "verma_negative_realization, weyl_vector")
PBW makes this pure power nonzero. The factor $`h_i-m` kills the top vector, and all other simple raising operators commute with the power. The simple raising operators generate $`\mathfrak n^+`. Commuting the Cartan through the power gives the stated weight.
:::

:::theorem "finite_lowering_relation" (lean := "BGG.Verma.simpleGenerator_lowering_relation") (uses := "verma_unique_simple_quotient")
If $`\lambda(h_i)=n\in\mathbb N`, then the highest vector of $`L(\lambda)`
satisfies $`f_i^{n+1}v_\lambda=0`.
:::

:::proof "finite_lowering_relation"
For the simple raising operator with index $`i`, the rank-one commutator formula gives zero. For $`j\ne i`, the relation $`[e_j,f_i]=0` gives zero as well. The simple positive root vectors generate $`\mathfrak n^+`, so these identities make $`f_i^{n+1}v_\lambda` a highest-weight
vector of weight $`\nu=\lambda-(n+1)\alpha_i`. If it were nonzero, simplicity
would make the resulting map $`M(\nu)\to L(\lambda)` surjective. Every weight
of this quotient would then lie below $`\nu`, including $`\lambda`. But
$`\nu<\lambda` in the positive-root order, contradicting antisymmetry.
:::

In the next two statements $`s_i\cdot\mu=s_i(\mu+\rho)-\rho`. The existence of the map is already visible in the singular vector. Section 4.2 explains why it is injective.

:::theorem "linkage_simple_positive" (lean := "BGG.Verma.embeds_simpleDot_of_nat") (uses := "linkage_embedding")
If $`\langle\mu,\alpha_i^\vee\rangle=n\in\mathbb N`, then $`M(s_i\mathbin{\cdot}\mu)\hookrightarrow M(\mu)`.
:::

:::proof "linkage_simple_positive" (uses := "verma_nonzero_maps_injective")
The rank-one singular vector is $`f_i^{n+1}v_\mu`. It has weight $`\mu-(n+1)\alpha_i=s_i\mathbin{\cdot}\mu` and defines the reflection homomorphism. Its nonvanishing and injectivity give the required embedding.
:::

:::theorem "linkage_simple_negative" (lean := "BGG.Verma.embeds_simpleDot_of_nonpositive") (uses := "linkage_simple_positive")
If $`\langle\mu,\alpha_i^\vee\rangle=z\in\mathbb Z` and $`z\leq-1`, then $`M(\mu)\hookrightarrow M(s_i\mathbin{\cdot}\mu)`.
:::

:::proof "linkage_simple_negative" (uses := "linkage_simple_positive")
For $`z=-1` the reflection fixes the weight. Otherwise its reflected coroot value is $`-z-2\geq0`. Apply the positive case to the reflected weight, and use involutivity of the dot reflection.
:::

# 1.5. Example: $`\mathfrak{sl}_2(\mathbb C)`
%%%
tag := "book-1-5"
number := false
%%%

Use the unscaled vectors $`v_i=f^iv_\lambda` of Section 0.9. The eigenvalues $`\lambda-2i` are distinct. Hence every nonzero submodule contains a weight vector and one can choose its smallest index.

:::theorem "sl2_verma_sequence" (lean := "BGG.Sl2.vermaComparison, BGG.Sl2.Verma.delta_isSimple_iff, BGG.Sl2.Verma.verma_short_exact, BGG.Sl2.Verma.integral_submodule_trichotomy") (uses := "sl2_string, verma_module")
Over $`\mathbb C`, $`M(\lambda)` is simple exactly when $`\lambda\notin\mathbb N`. For $`m\in\mathbb N` there is an exact sequence

$$`0\longrightarrow M(-m-2)\longrightarrow M(m)\longrightarrow L(m)\longrightarrow0.`

The first term is simple and its image is the only nonzero proper submodule.
:::

:::proof "sl2_verma_sequence" (uses := "sl2_finite, weight_submodules")
A minimal-index vector in a nonzero submodule is killed by $`e`. Besides $`v_0` this can happen only for $`i=m+1` when $`\lambda=m`. In this case the whole tail is generated by $`v_{m+1}` and is a Verma module of highest weight $`-m-2`. Its quotient is the finite simple from Section 0.9. The same coefficient test proves simplicity of the tail.
:::

:::theorem "sl2_infinite_tensor" (lean := "BGG.Sl2.Verma.TensorFiltration.detector_lower, BGG.Sl2.Verma.TensorFiltration.stage_lt_succ, BGG.Sl2.Verma.TensorFiltration.tensor_not_in_categoryO") (uses := "sl2_string, category_o")
For every $`\lambda,\mu\in\mathbb C` the tensor product $`M(\lambda)\otimes M(\mu)` with diagonal action fails finite generation. Thus the finite-dimensional assumption on the tensor factor in Section 1.1 matters.
:::

:::proof "sl2_infinite_tensor" (uses := "pbw_noetherian")
Let $`F_n` be generated by $`v_i\otimes v_0` for $`0\le i\le n`. Commuting the raising and Cartan operators to the right shows that downward translates already span it. On total index $`d` take the functional that sends $`v_i\otimes v_j` to $`(-1)^j` for $`i+j=d` and to zero otherwise. The two summands in a diagonal lowering have opposite signs. At $`d=n+1` the functional therefore kills $`F_n` and is one on $`v_{n+1}\otimes v_0`. This strictly ascending chain is impossible in a finitely generated $`U`-module.
:::

# 1.6. Finite Dimensional Modules
%%%
tag := "book-1-6"
number := false
%%%

There are three useful tests for a simple highest-weight module to be finite dimensional. One uses its highest weight, the second tests nilpotence of lowering operators, and the third uses symmetry of weight multiplicities.

:::theorem "finite_highest_necessary" (lean := "BGG.dominantIntegral_of_finite_highestWeight") (uses := "finite_dominant_integral")
A nonzero highest-weight vector in a finite-dimensional $`\mathfrak g`-module
has dominant integral weight.
:::

:::proof "finite_highest_necessary"
Restrict the representation to each simple-root $`\mathfrak{sl}_2` triple.
The given vector is killed by its raising operator and is an eigenvector for
its coroot. The finite-dimensional $`\mathfrak{sl}_2` highest-weight argument
shows that this eigenvalue is a natural number. Doing this for every simple
root gives precisely dominant integrality.
:::

:::theorem "finite_integrability" (lean := "BGG.Verma.simpleQuotient_lowering_locallyNilpotent, BGG.Verma.simpleQuotient_raising_locallyNilpotent") (uses := "finite_dominant_integral, verma_unique_simple_quotient")
If $`\lambda` is dominant integral, every simple raising and lowering operator
acts locally nilpotently on $`L(\lambda)`.
:::

:::proof "finite_integrability" (uses := "finite_lowering_relation")
The raising operators kill the highest vector, and the lowering relation makes
each lowering operator nilpotent on that vector. Each root vector has nilpotent
adjoint action on $`\mathfrak g`. The commutator expansion for its powers acting
on $`uv_\lambda` consequently transfers local nilpotence from the highest
vector to every vector generated from it. The highest vector generates
$`L(\lambda)`, which proves the claim.
:::

:::theorem "finite_simple_criterion" (lean := "BGG.Verma.simpleQuotient_weyl_weight, BGG.Verma.simpleQuotient_weightSupport_finite, BGG.Verma.simpleQuotient_finite_iff_dominantIntegral") (uses := "finite_dominant_integral, verma_unique_simple_quotient")
The simple highest-weight module $`L(\lambda)` is finite-dimensional if and
only if $`\lambda` is dominant integral.
:::

:::proof "finite_simple_criterion" (uses := "finite_highest_necessary, finite_integrability, verma_finite_weight_spaces")
Necessity follows by applying the highest-weight criterion in this section to its
nonzero highest vector. For sufficiency, local nilpotence and the rank-one
weight-string argument show that the weight support is stable under simple
reflections, hence under the Weyl group. Every weight $`\nu` thus satisfies
$`w\nu\leq\lambda` for every Weyl element $`w`. The set of weights satisfying
all these positive-root bounds is finite. Each weight space is finite-dimensional,
since the module is a quotient of a Verma module. The weight decomposition is
therefore a finite direct sum of finite-dimensional spaces.
:::

:::theorem "finite_weyl_test" (lean := "BGG.Verma.simple_finite_iff_weyl, BGG.Verma.integrable_highestWeight_equiv") (uses := "finite_dominant_integral, cyclic_top")
The simple $`L(\lambda)` is finite dimensional exactly when its multiplicities satisfy $`\dim L(\lambda)_\mu=\dim L(\lambda)_{w\mu}` for every $`\mu,w`. More generally, suppose $`X=Uv` is a nonzero highest-weight module and for each $`i` some power of $`f_i` kills $`v`. Then $`\lambda` is dominant integral and $`X\simeq L(\lambda)` is finite dimensional.
:::

:::proof "finite_weyl_test" (uses := "finite_complete_reducibility, finite_simple_criterion, finite_lowering_relation")
A finite-dimensional module splits into finite strings for each simple triple. Reflection reverses each string, preserving multiplicities. Conversely, symmetry confines the support to the finite intersection of the Weyl translates of the downward cone based at $`\lambda`. For the cyclic assertion the first vanishing power forces the simple coroot value by the raising formula. Local nilpotence extends from the generator by commuting powers through products. Reflection stability then gives the same finite support argument. Complete reducibility and the one-dimensional top force the cyclic module to be simple.
:::

:::corollary "finite_strings" (lean := "BGG.Verma.extremal_root_alternative, BGG.FiniteRootStrings.intermediate_integer, BGG.Verma.FiniteSimpleOrdinaryDual.dual_equiv_simple") (uses := "finite_simple_criterion")
If $`\lambda` is dominant integral, a root string through an extremal weight $`w\lambda` cannot extend to both sides. Any two weights differing by an integral multiple of a root contain all intervening points of that string in the support. The ordinary contragredient dual satisfies $`L(\lambda)^*\simeq L(-w_0\lambda)`.
:::

:::proof "finite_strings" (uses := "finite_weyl_test")
Move an extremal weight to $`\lambda` and use the downward support bound on the positive root of the two possible signs. For intermediate weights, restrict to the corresponding rank-one algebra and decompose the string into symmetric intervals sharing a midpoint. Finally duality negates the weights and preserves simplicity, so the negative of the lowest weight is the highest weight of the dual.
:::

The ordinary dual here uses $`(x\varphi)(v)=-\varphi(xv)`. Section 3.2 will use a different duality, built with an anti-involution fixing the Cartan, which preserves weights.

:::corollary "trivial_simple" (lean := "BGG.Verma.WeakBGGExteriorZero.trivialEquivSimple") (uses := "verma_unique_simple_quotient")
The simple quotient $`L(0)` is the one-dimensional trivial representation.
:::

:::proof "trivial_simple" (uses := "verma_universal_property")
The trivial line has highest vector $`1` of weight zero. The universal map from $`M(0)` to the line is onto. Its target is simple, so this gives precisely the simple head of $`M(0)`.
:::

# 1.7. Action of the Center
%%%
tag := "book-1-7"
number := false
%%%

Write $`Z=Z(U)`. A central element induces an endomorphism of every highest-weight module, so its scalar there can be read on one vector. To calculate the scalar, keep just the Cartan part of a triangular PBW expansion. We use $`\operatorname{pr}` for this linear operation on $`U` and $`\operatorname{HC}` for its restriction to $`Z`.

:::definition "center_projection" (lean := "BGG.Center.harishChandraProjection")
The Cartan projection $`\operatorname{pr}:U\to U(\mathfrak h)` is the linear map
which, under the negative-Borel PBW factorization, augments the negative factor
and projects the Borel factor onto $`U(\mathfrak h)`.
:::

:::lemma_ "center_projection_formula" (lean := "BGG.Center.harishChandraProjection_triangular") (uses := "center_projection")
For $`x\in U(\mathfrak n^-)`, $`h\in U(\mathfrak h)`, and
$`y\in U(\mathfrak n^+)`, one has
$$`\operatorname{pr}(xhy)=\varepsilon(x)\varepsilon(y)h.`
Here the factors are mapped into $`U` and $`\varepsilon` is augmentation.
:::

:::proof "center_projection_formula" (uses := "pbw_basis")
Ordered PBW words separate into negative, Cartan, and positive factors.
The Borel quotient kills every positive Lie generator and fixes every Cartan
generator. Augmentation kills every nonconstant negative word. Applying these
maps to each ordered word gives the formula, and linearity gives it for all factors.
:::

:::theorem "center_multiplicativity" (lean := "BGG.Center.harishChandraProjection_mul_of_central") (uses := "center_projection")
For $`z\in Z` and $`a\in U`,
$$`\operatorname{pr}(za)=\operatorname{pr}(z)\operatorname{pr}(a).`
Consequently restriction defines an algebra homomorphism
$`\operatorname{HC}:Z\to U(\mathfrak h)`.
:::

:::proof "center_multiplicativity" (uses := "center_projection_formula")
The kernel of the projection is spanned by PBW terms with a nonconstant root
factor. To see why left multiplication by a central element preserves this kernel,
commute the central element past a negative factor or leave a positive
factor on the right. Cartan multiplication respects projection. Decomposing $`a` into its
Cartan part and its kernel part therefore gives the asserted identity.
The projection fixes the unit, so its restriction is an algebra homomorphism.
:::

:::theorem "centralizer_hc" (lean := "BGG.Center.CartanCentralizer.projection, BGG.Center.CartanCentralizer.projection_center, BGG.Center.CartanCentralizer.intersections_equal, BGG.Center.CartanCentralizer.cartan_decomposition") (uses := "center_projection")
On $`U_0=\{u\in U:[h,u]=0\ \forall h\in\mathfrak h\}` the projection is a surjective algebra homomorphism extending $`\operatorname{HC}`. Its kernel is

$$`U_0\cap U\mathfrak n^+=U_0\cap\mathfrak n^- U.`

Consequently $`U_0` is the direct sum of $`U(\mathfrak h)` and this two-sided ideal as a vector space.
:::

:::proof "centralizer_hc" (uses := "center_projection_formula, triangular_decomposition")
The zero-weight part of an ordered monomial either has no root letters or has roots of both signs. The positive and negative one-sided ideals therefore have the same intersection with $`U_0`. This common intersection is stable under multiplication from either side in $`U_0`. The Cartan part maps identically to itself and supplies the complementary subalgebra.
:::

:::definition "center_character" (lean := "BGG.Center.cartanEvaluation, BGG.Center.centralCharacter") (uses := "center_multiplicativity")
For $`\lambda\in\mathfrak h^*`, evaluation extends $`h\mapsto\lambda(h)`
to an algebra homomorphism $`\operatorname{ev}_\lambda:U(\mathfrak h)\to k`.
Define $`\chi_\lambda=\operatorname{ev}_\lambda\circ\operatorname{HC}:Z\to k`.
This convention uses the unshifted Cartan projection.
:::

:::theorem "center_verma_action" (lean := "BGG.Center.central_smul_generator, BGG.Center.central_smul") (uses := "center_character, verma_module")
Every $`z\in Z` acts on $`M(\lambda)` by the scalar $`\chi_\lambda(z)`.
:::

:::proof "center_verma_action" (uses := "verma_weight_basis, center_projection_formula")
Centrality implies that $`zv_\lambda` has weight $`\lambda`. This weight space
is the line spanned by $`v_\lambda`. Its coefficient is obtained by Cartan
projection followed by evaluation at $`\lambda`, hence equals
$`\chi_\lambda(z)`. Every vector is of the form $`uv_\lambda`. Commuting $`z`
past $`u` proves the assertion on the entire module.
:::

:::corollary "center_quotient_action" (lean := "BGG.Center.central_smul_of_surjective") (uses := "center_character, verma_module")
Every quotient of $`M(\lambda)` has central character $`\chi_\lambda`.
In particular this holds for its simple quotient $`L(\lambda)`.
:::

:::proof "center_quotient_action" (uses := "center_verma_action, verma_unique_simple_quotient")
Lift a vector through the quotient map and apply the scalar-action identity
in the Verma module. Equivariance carries the identity to the quotient.
:::

:::corollary "simple_central_character" (lean := "BGG.Center.existsUnique_centralCharacter") (uses := "simple_classification, center_quotient_action")
Every simple object of $`\mathcal O` has a unique algebra homomorphism $`\chi:Z\to k` through which $`Z` acts.
:::

:::proof "simple_central_character"
Transport the scalar action from $`L(\lambda)` along an isomorphism. Evaluating two proposed scalar actions at any nonzero vector shows their equality.
:::

# 1.8. Central Characters and Linked Weights
%%%
tag := "book-1-8"
number := false
%%%

:::definition "dot_action" (lean := "BGG.Center.dotAction, BGG.Center.dotAction_one, BGG.Center.dotAction_mul, BGG.Center.dotAction_simpleReflection, BGG.Verma.dotAction_neg_rho") (uses := "weyl_vector")
Define $`w\cdot\lambda=w(\lambda+\rho)-\rho`. Two weights are linked if they lie in one dot orbit. In particular $`s_i\cdot\lambda=\lambda-(\lambda(h_i)+1)\alpha_i`. The weight $`-\rho` is fixed by all of $`W`.
:::

:::lemma_ "affine_dot" (lean := "BGG.Center.dotAction_add_weight, BGG.Center.dotAction_sub_dotAction") (uses := "dot_action")
The dot action is affine, with linear part the ordinary action. Thus

$$`w\cdot(\lambda+\mu)=w\cdot\lambda+w\mu,\qquad
w\cdot\lambda-w\cdot\mu=w(\lambda-\mu).`
:::

:::proof "affine_dot"
Expand both terms using $`\rho` and distribute the ordinary action over addition. The translation by $`w\rho-\rho` appears once in the first identity and cancels in the second.
:::

In the first identity it is essential to transform $`\mu` as well. In rank one $`s\cdot(\lambda+\mu)=-\lambda-\mu-2`.

:::lemma_ "integral_central_invariance" (lean := "BGG.Center.centralCharacter_simple_integral, BGG.CategoryO.centralVermaChain_of_integral") (uses := "center_character, dot_action")
When $`\lambda` is integral, all the modules $`M(w\cdot\lambda)` have the same central character.
:::

:::proof "integral_central_invariance" (uses := "linkage_simple_positive, linkage_simple_negative, center_verma_action")
For each simple reflection there is a nonzero map in at least one direction between the two Verma modules. On its image the two scalar actions agree. Iterate along a word in the simple reflections, observing that the dot action preserves integrality.
:::

# 1.9. Harish-Chandra Homomorphism
%%%
tag := "book-1-9"
number := false
%%%

:::theorem "dot_invariance" (lean := "BGG.Center.centralPolynomial_simpleDotSubstitution, BGG.Center.centralCharacter_weyl_dotAction") (uses := "dot_action, center_character")
For every $`\lambda\in\mathfrak h^*` and every $`w\in W` one has $`\chi_{w\cdot\lambda}=\chi_\lambda`.
:::

:::proof "dot_invariance" (uses := "integral_central_invariance")
For fixed $`z` and a simple reflection the difference between the two evaluations is a polynomial in the simple coroot coordinates. It vanishes on the grid of nonnegative integers. Successively regarding it as a polynomial in one coordinate shows that every coefficient vanishes, since $`k` has characteristic zero. The simple reflections generate $`W`.
:::

:::definition "twisted_hc" (lean := "BGG.Center.twistedHarishChandraHom, BGG.Center.twisted_eval, BGG.Center.centralCharacter_twisted_eval") (uses := "center_multiplicativity, weyl_vector")
Put $`\psi(z)(\xi)=\operatorname{HC}(z)(\xi-\rho)` using polynomial coordinates on $`U(\mathfrak h)`. Thus $`\chi_\lambda(z)=\psi(z)(\lambda+\rho)`.
:::

:::theorem "positive_independence" (lean := "BGG.Center.twisted_mem, BGG.Center.twistedHarishChandraHom_change_base, BGG.Center.centralCharacter_change_base_all") (uses := "twisted_hc")
Each $`\psi(z)` is invariant under the ordinary Weyl action. The algebra homomorphism $`\psi` is unchanged when the positive system changes. With bases $`\Delta,\Gamma` one has

$$`\chi^\Delta_\lambda=\chi^\Gamma_{\lambda+\rho_\Delta-\rho_\Gamma}.`
:::

:::proof "positive_independence" (uses := "dot_invariance, finite_simple_criterion")
The first assertion is the evaluation formula after conjugating the dot action by the shift. For the second, compare the highest weights of one finite-dimensional simple under two bases related by a Weyl element. Its central action is intrinsic. Ordinary Weyl invariance therefore identifies the two twisted polynomials on the shifted dominant integral grid. Polynomial interpolation gives equality everywhere. Evaluating at $`\lambda+\rho_\Delta` gives the last identity.
:::

:::corollary "casimir_rank_one" (lean := "BGG.Sl2.casimir_unshifted_image, BGG.Sl2.casimir_twisted_polynomial, BGG.Sl2.character_eq_iff_casimir") (uses := "twisted_hc")
For $`\mathfrak{sl}_2`, the element $`c=h^2+2h+4fe` has Cartan projection $`h^2+2h` and twisted image $`h^2-1`. The scalar is $`\lambda(\lambda+2)`, so equality of Casimir eigenvalues is equivalent to equality of central characters.
:::

:::proof "casimir_rank_one" (uses := "dot_invariance")
The term $`fe` disappears under projection and the shift sends $`h` to $`h-1`. Equal eigenvalues amount to $`(\lambda-\mu)(\lambda+\mu+2)=0`, precisely the two ways for $`\mu` to lie in the dot orbit of $`\lambda`.
:::

# 1.10. Harish-Chandra’s Theorem
%%%
tag := "book-1-10"
number := false
%%%

The two equivalent formulations use different actions on the polynomial ring. With the unshifted projection the image consists of dot invariants. After translation it consists of ordinary invariants.

:::theorem "center_hc_injective" (lean := "BGG.Center.harishChandraHom_injective") (uses := "center_multiplicativity")
The Harish-Chandra homomorphism is injective.
:::

:::proof "center_hc_injective" (uses := "pbw_basis, center_invariant_restriction")
Suppose a nonzero central element has zero projection. Choose its highest
nonzero PBW symbol. Centrality makes this symbol invariant under the adjoint
Lie algebra action. Its restriction to the Cartan is the corresponding highest
symbol of the projection, hence zero. Injectivity of Cartan restriction on
adjoint invariant symbols forces the symbol to vanish, a contradiction.
In degree zero the projection is the identity on scalars. Applying this argument
to the difference of two central elements proves injectivity.
:::

:::theorem "center_hc_isomorphism" (lean := "BGG.Center.harishChandraInvariantHom_surjective, BGG.Center.harishChandraEquiv") (uses := "center_multiplicativity")
Put $`\rho=\frac12\sum_{\alpha>0}\alpha` and
$`w\mathbin{\cdot}\lambda=w(\lambda+\rho)-\rho`.
Identifying $`U(\mathfrak h)` with polynomial functions on $`\mathfrak h^*`,
the Harish-Chandra map is an algebra isomorphism
$$`Z\simeq k[\mathfrak h^*]^{W,\mathrm{dot}}.`
:::

:::proof "center_hc_isomorphism" (uses := "center_hc_injective, finite_simple_criterion, center_trace_generation")
Simple-reflection identities for central characters show that the image is
invariant under the dot action. For surjectivity, use the degree filtration.
The highest homogeneous component of a dot invariant is an ordinary Weyl
invariant. Finite-dimensional dominant-integral highest-weight representations
supply weight trace polynomials. The trace-generation argument spans the
homogeneous ordinary invariants by these polynomials. Central trace lifts
realize them as highest components of Harish-Chandra images. Subtract such a
lift from the prescribed dot invariant. Its degree decreases, so induction
produces a preimage of the full polynomial. Injectivity completes the proof.
:::

:::theorem "twisted_isomorphism" (lean := "BGG.Center.twistedHarishChandraEquiv, BGG.Center.twisted_surjective") (uses := "twisted_hc, positive_independence")
The twisted map $`\psi` induces an algebra isomorphism $`Z\simeq S(\mathfrak h)^W`.
:::

:::proof "twisted_isomorphism" (uses := "center_hc_isomorphism")
Translation by $`\rho` on polynomial arguments is invertible. It takes the ordinary invariant condition to the dot invariant condition. Apply the unshifted isomorphism and translate back.
:::

:::theorem "center_character_orbits" (lean := "BGG.Center.centralCharacter_eq_iff_weylDotOrbit") (uses := "center_character, center_hc_isomorphism")
For weights $`\lambda,\mu`,
$$`\chi_\lambda=\chi_\mu\quad\Longleftrightarrow\quad
\lambda=w\mathbin{\cdot}\mu\text{ for some }w\in W.`
:::

:::proof "center_character_orbits" (uses := "center_hc_isomorphism")
Dot-invariant polynomials have equal values on each dot orbit, giving one
implication. Conversely, equal central characters and surjectivity imply equal
values for all dot-invariant polynomials. To separate two disjoint finite orbits, interpolate a polynomial taking
values zero and one on them and average it over the group. Characteristic
zero ensures that the averaging denominator is invertible. The two orbits must therefore coincide.
:::

:::theorem "all_central_characters" (lean := "BGG.Center.centralCharacter_surjective, BGG.Center.centralCharacter_fiber_orbit") (uses := "center_character, twisted_isomorphism")
Every algebra character $`\chi:Z\to k` is $`\chi_\lambda` for some weight. For each $`\chi` the set of all such weights is exactly one nonempty dot orbit.
:::

:::proof "all_central_characters" (uses := "center_character_orbits, invariant_free_basis")
Transport the character to the ordinary invariant ring. Its kernel is maximal since every ground-field scalar is in the image. The polynomial ring is finite over the invariant ring. Hence there is a maximal ideal above the kernel. The weak Nullstellensatz identifies it with evaluation at some $`\xi`. For every invariant $`p`, the difference $`p-\chi(p)` lies in the extended ideal, so $`p(\xi)=\chi(p)`. Take $`\lambda=\xi-\rho` and use the orbit criterion.
:::

:::corollary "center_polynomial_generators" (lean := "BGG.Center.WeylReflectionPolynomial.Chevalley.centerPolynomial, BGG.Center.WeylReflectionPolynomial.Chevalley.center_degrees, BGG.Center.WeylReflectionPolynomial.Chevalley.invariant_generators") (uses := "twisted_isomorphism")
If $`r=\dim\mathfrak h`, then $`Z` is a polynomial algebra on $`r` generators. Their twisted images can be chosen homogeneous of degrees $`d_i` with $`\prod_i d_i=|W|`. In positive rank $`\min_i d_i=2`.
:::

:::proof "center_polynomial_generators" (uses := "invariant_generator_degrees")
Use the homogeneous generators of the invariant algebra constructed in {ref "appendix-b"}[Appendix B]. Pull them back through $`\psi`. Algebraic independence and generation transfer along the isomorphism, and the degrees are measured in the twisted polynomial image.
:::

:::corollary "center_transpose" (lean := "BGG.Center.harishChandraProjection_rootTranspose, BGG.CoefficientEnveloping.rootTranspose_center_fixed") (uses := "center_hc_injective")
The transpose anti-involution of Section 3.14 fixes the center pointwise.
:::

:::proof "center_transpose" (uses := "center_projection_formula")
It preserves the center, fixes Cartan generators and exchanges the two root factors while reversing their order. The Cartan projection is therefore unchanged. Injectivity on the center proves equality.
:::

# 1.11. Category O is Artinian
%%%
tag := "book-1-11"
number := false
%%%

Finite generation supplied an ascending chain condition. To obtain the descending chain condition we use a finite set of weights that detects every nonzero subquotient.

:::theorem "center_finite_subquotient_characters" (lean := "BGG.Center.exists_centralCharacter_annihilator, BGG.Center.exists_finite_subquotient_characters") (uses := "category_o, center_character")
For $`M\in\mathcal O` there is a finite list of weights
$`\lambda_1,\ldots,\lambda_r` such that every scalar central character of
every nonzero subquotient of $`M` is one of the $`\chi_{\lambda_i}`.
No finite-length assumption is needed.
:::

:::proof "center_finite_subquotient_characters" (uses := "center_quotient_action")
Grow submodules of $`M` by highest-weight cyclic layers, using a highest-weight
vector in each nonzero quotient. Noetherianity terminates this ascending process.
Each layer is a Verma quotient, so for every $`z\in Z` it is annihilated by
$`z-\chi_{\lambda_i}(z)`. Multiplying these commuting factors yields a single
list with $`\prod_i(z-\chi_{\lambda_i}(z))M=0` for every $`z`. This identity
passes to every subquotient. On a nonzero subquotient with scalar character
$`\chi` it gives $`\prod_i(\chi(z)-\chi_{\lambda_i}(z))=0`.
Thus the vector space $`Z` is the union of the kernels of these finitely many
linear differences. Over an infinite field it cannot be a finite union of
proper linear subspaces. One difference therefore vanishes identically,
proving $`\chi=\chi_{\lambda_i}` for a single index independent of $`z`.
:::

:::theorem "center_category_o_finite_length" (lean := "BGG.IsInCategoryO.isFiniteLength") (uses := "category_o")
Every object of category $`\mathcal O` has finite length as a $`U`-module.
:::

:::proof "center_category_o_finite_length" (uses := "center_character_orbits, center_quotient_action, center_o_weight_spaces, center_finite_subquotient_characters")
Finite generation and local finiteness in category $`\mathcal O` give finitely
many possible central characters of simple subquotients. Each simple subquotient
has a nonzero highest-weight vector and is therefore a quotient of a Verma
module. The orbit criterion bounds its highest weight to a finite union of
finite Weyl dot orbits. Weight spaces in category $`\mathcal O` are
finite-dimensional. The sum of their dimensions over this finite set bounds
the number of simple factors because each one contributes a nonzero highest
weight space, and weight-space dimensions are additive in exact sequences.
Together with noetherianity of the finitely generated $`U`-module, this bound
forces termination of successive simple quotients and hence finite length.
:::

:::corollary "hom_finiteness" (lean := "BGG.IsInCategoryO.hom_finite, BGG.categoryO_hom_finite") (uses := "category_o, center_o_weight_spaces")
For $`M,N\in\mathcal O`, the space $`\operatorname{Hom}_{\mathfrak g}(M,N)` is finite dimensional.
:::

:::proof "hom_finiteness"
Take a finite set of generating weight vectors of $`M`. Evaluation embeds the Hom space into the finite product of the corresponding weight spaces of $`N`. The vectors can be chosen homogeneous because each generator has a finite weight decomposition.
:::

:::definition "composition_numbers" (lean := "BGG.characterMultiplicity, BGG.characterMultiplicity_eq_count, BGG.characterMultiplicity_submodule_add_quotient") (uses := "center_category_o_finite_length, simple_classification")
Write $`[M:L(\mu)]` for the number of copies of $`L(\mu)` in a composition series. The number is independent of the series. In Lean this is the coordinate of the character in the simple basis, identified with the count in any finite expansion by simple characters. It is additive in short exact sequences.
:::

:::corollary "verma_top_multiplicity" (lean := "BGG.Verma.characterMultiplicity_highest, BGG.Verma.neg_rho_isSimple") (uses := "composition_numbers, verma_module")
One has $`[M(\lambda):L(\lambda)]=1` and $`M(-\rho)=L(-\rho)` up to isomorphism.
:::

:::proof "verma_top_multiplicity" (uses := "verma_finite_weight_spaces, center_character_orbits")
The head contributes one copy of the top weight space and thereby exhausts it. Any other factor has lower highest weight in the same dot orbit. For $`-\rho` there is no other point of that orbit.
:::

:::theorem "krull_schmidt" (lean := "BGG.KrullSchmidt.in_categoryO, BGG.KrullSchmidt.unique_in_categoryO") (uses := "category_o")
Every object of $`\mathcal O` is a finite direct sum of indecomposable objects. Two such decompositions have a bijection of their index sets and isomorphic corresponding summands. The zero object corresponds to the empty family.
:::

See {ref "appendix-e"}[Appendix E] for the exchange and cancellation argument. A direct sum of finitely many modules is implemented by the product of their underlying modules.

:::definition "grothendieck_group" (lean := "BGG.GrothendieckGroup, BGG.GrothendieckGroup.classOf_add_of_exact, BGG.GrothendieckGroup.existsUnique_lift") (uses := "category_abelian")
The group $`K_0(\mathcal O)` is generated by isomorphism classes with relation $`[B]=[A]+[C]` for every short exact sequence $`0\to A\to B\to C\to0`. An additive assignment invariant under isomorphism and respecting these relations extends uniquely to the group.
:::

:::theorem "radical_and_socle" (lean := "BGG.LoewyRadicalSeries.head_semisimple, BGG.LoewyRadicalSeries.radicalWithin_le_of_semisimple_quotient, BGG.LoewySocleSeries.socle_semisimple, BGG.LoewySocleSeries.semisimple_le_socle") (uses := "center_category_o_finite_length")
The radical of a finite-length module is the least submodule with semisimple quotient. Its socle is the largest semisimple submodule.
:::

:::proof "radical_and_socle"
Choose finitely many maximal submodules whose intersection is the radical, using the descending chain condition. The head embeds into the product of the corresponding simple quotients. Conversely, pulling back the simple projections of any semisimple quotient shows that its kernel contains the radical. The sum of the simple submodules is semisimple and contains every semisimple submodule.
:::

One should distinguish the sum of all simple submodules from a chosen internal direct sum decomposition of that sum. For example, the diagonal in $`L\oplus L` is a third simple submodule, and the sum of these three copies is not direct.

# 1.12. Subcategories $`\mathcal O_\chi`
%%%
tag := "book-1-12"
number := false
%%%

:::definition "central_subcategory" (lean := "BGG.Center.centralCharacterSpace, BGG.Center.mem_centralCharacterSpace, BGG.CategoryO.CentralCategory") (uses := "category_o, center_character")
For $`\chi:Z\to k` define $`M^\chi` by requiring that for every $`z\in Z` some power of $`z-\chi(z)` kills the vector in question. Write $`\mathcal O_\chi` for the full subcategory of $`M` with $`M^\chi=M`. A generalized scalar action allows nonzero nilpotent parts.
:::

:::theorem "central_decomposition" (lean := "BGG.Center.centralCharacterSpace_finite_decomposition, BGG.Center.centralCharacterSpace_isInCategoryO, BGG.CategoryO.indecomposable_central_character, BGG.CategoryO.centralCategoryAbelian") (uses := "central_subcategory")
There is a functorial decomposition $`M=\bigoplus_\chi M^\chi` with finite support. Each summand lies in its corresponding abelian subcategory. An indecomposable module belongs to exactly one such subcategory.
:::

:::proof "central_decomposition" (uses := "central_local_finiteness, all_central_characters")
The image of the center is a commuting finite-dimensional algebra. Split each central orbit span into simultaneous generalized eigenspaces over $`k`. Their eigenvalues on joint eigenlines define algebra homomorphisms. A difference of central elements separating two characters makes the corresponding generalized spaces disjoint, and the simultaneous decomposition is respected by every morphism. Only finitely many summands are needed for a finite set of module generators. Each character that occurs has a highest-weight label by Section 1.10.
:::

:::theorem "central_triangular_basis" (lean := "BGG.CentralGrothendieck.basis, BGG.CentralGrothendieck.simpleBasis, BGG.CentralGrothendieck.vermaBasis") (uses := "central_decomposition, grothendieck_group")
For each weight $`\lambda` with $`\chi_\lambda=\chi` choose $`V(\lambda)\in\mathcal O_\chi` with top weight $`\lambda` of multiplicity one and all weights at most $`\lambda`. Their classes form a $`\mathbb Z`-basis of $`K_0(\mathcal O_\chi)`. This applies to both the simple and the Verma families.
:::

:::proof "central_triangular_basis" (uses := "center_character_orbits, composition_numbers")
The label set is finite. The simple classes span by successively taking composition factors. Reading the coefficient at any maximal weight in a relation proves independence. In any linear extension of the order the weight coordinates of the proposed classes have a triangular matrix with diagonal one. Integral triangular elimination now gives the claim.
:::

# 1.13. Blocks
%%%
tag := "book-1-13"
number := false
%%%

:::definition "extension_linkage" (lean := "BGG.ExtOneBlockLinkage.Linked, BGG.CategoryO.IndecomposableLinkage") (uses := "simple_classification")
Connect two simple objects if there is a nonsplit extension of one by the other. The equivalence classes generated by these edges are the simple labels of blocks. An object lies in a given block when all its composition factors have labels there.
:::

:::theorem "joint_decomposition" (lean := "BGG.Center.rootCentralComponent_finite_decomposition, BGG.ExtOneBlockLinkage.linked_of_indecomposable") (uses := "extension_linkage")
An object splits into its finitely many nonzero simultaneous root-coset and generalized central summands. The simple factors of any indecomposable module belong to one extension-linkage class.
:::

:::proof "joint_decomposition" (uses := "coset_decomposition, central_decomposition, center_category_o_finite_length")
Central operators preserve each root-coset submodule, so the two decompositions can be applied successively. To see the assertion about extensions, partition the factors into a class and its complement. Degree-one Ext across the partition vanishes first for simples and then by induction along their composition series. The two parts consequently split. An indecomposable cannot have two nonzero parts.
:::

:::theorem "integral_block" (lean := "BGG.CategoryO.linkage_weyl_dotAction, BGG.CategoryO.centralVermaChain_of_integral, BGG.CategoryO.integral_centralBlock_naturalProjection_trivial") (uses := "extension_linkage, central_subcategory")
If $`\lambda` is integral, $`\mathcal O_{\chi_\lambda}` is one block. The case $`\lambda=0` gives the principal block.
:::

:::proof "integral_block" (uses := "joint_decomposition, linkage_simple_positive, linkage_simple_negative, center_character_orbits, cyclic_head")
Simple-reflection steps connect all the weights of the dot orbit by nonzero Verma embeddings. Each Verma is indecomposable. Its own head and the head of any embedded Verma occur as factors, so the extension relation connects these labels. All simple labels of the central subcategory occur in this orbit.
:::

In rank one a nonintegral $`\lambda` and $`-\lambda-2` have the same central character but their difference is outside $`2\mathbb Z`. The two simples therefore lie in different blocks. Section 4.9 proves that the two simultaneous labels are sufficient in general.

# 1.14. Formal Characters of Finite Dimensional Modules
%%%
tag := "book-1-14"
number := false
%%%

:::definition "finite_character" (lean := "BGG.FiniteCharacter.exp, BGG.FiniteCharacter.latticeCharacter, BGG.FiniteCharacter.latticeCharacter_coeff") (uses := "integral_lattice, finite_cartan_splitting")
For a finite-dimensional representation $`E` write

$$`\operatorname{ch}E=\sum_{\lambda\in P}\dim_k E_\lambda\, e^\lambda\in\mathbb Z[P],\qquad e^\lambda e^\mu=e^{\lambda+\mu}.`

The symbol $`e^\lambda` denotes a basis element of the group ring. Its exponent records the weight.
:::

:::theorem "finite_character_laws" (lean := "BGG.FiniteCharacter.latticeCharacter_tensor, BGG.FiniteCharacter.latticeCharacter_invariant, BGG.FiniteCharacter.character_dual_coeff") (uses := "finite_character")
Tensor products multiply characters. Finite-dimensional characters are invariant under the ordinary Weyl action, and passing to the ordinary dual replaces $`e^\lambda` by $`e^{-\lambda}`.
:::

:::proof "finite_character_laws" (uses := "sl2_string, finite_complete_reducibility")
Use weight bases of the factors. A tensor of basis vectors has weight the sum of the two weights. Dual basis vectors have the opposite weights. On restriction to a simple triple the finite strings have symmetric multiplicities, which gives invariance under the generating reflections.
:::

# 1.15. Formal Characters of Modules in O
%%%
tag := "book-1-15"
number := false
%%%

:::definition "bounded_characters" (lean := "BGG.BoundedSupport, BGG.FormalCharacter, BGG.convolution, BGG.FormalCharacter.exponential") (uses := "weight_order")
Let $`\mathcal X` consist of integer-valued functions on $`\mathfrak h^*` supported in finite unions of cones $`\lambda-Q_+`, where $`Q_+=\sum_i\mathbb N\alpha_i`. The coefficient of $`e^\xi` in $`a*b` is $`\sum_\mu a(\mu)b(\xi-\mu)`.
:::

:::lemma_ "convolution_ring" (lean := "BGG.BoundedSupport.convolution_finite, BGG.BoundedSupport.triple_finite, BGG.convolution_assoc, BGG.FormalCharacter.commRing") (uses := "bounded_characters")
The convolution coefficients are finite sums and convolution makes $`\mathcal X` a commutative ring with unit $`e^0`.
:::

:::proof "convolution_ring"
Fix a pair of upper bounds $`\lambda,\nu` and an output $`\xi`. Then $`\lambda+\nu-\xi` must split into two sums of simple roots with nonnegative integral coefficients. Simplicity of the root basis gives a finite list of choices in each coordinate. The same argument for three cones justifies changing the order of summation in the associative law. The delta function at zero acts as the identity.
:::

:::theorem "category_character" (lean := "BGG.IsInCategoryO.formalCharacter_boundedSupport, BGG.IsInCategoryO.formalCharacter_add_of_exact, BGG.weightCharacter_tensor_convolution") (uses := "bounded_characters, category_o")
The character of every object of $`\mathcal O` lies in $`\mathcal X`. It is additive on short exact sequences. For $`E` finite dimensional and $`M\in\mathcal O` one has $`\operatorname{ch}(E\otimes M)=\operatorname{ch}E*\operatorname{ch}M`.
:::

:::proof "category_character" (uses := "highest_filtration, cyclic_top, center_o_weight_spaces, convolution_ring")
Use the finitely many highest-weight bounds of a cyclic filtration. Maps in an exact sequence preserve weights, and decomposing a preimage gives exactness in each weight space. For the tensor formula choose a weight basis of the finite factor and take the direct sum of the corresponding translates of weight spaces of $`M`.
:::

:::theorem "character_group" (lean := "BGG.GrothendieckGroup.characterEquiv, BGG.GrothendieckGroup.characterEquiv_classOf, BGG.GrothendieckGroup.simpleBasis") (uses := "grothendieck_group, category_character")
The character map identifies $`K_0(\mathcal O)` with the subgroup $`\mathcal X_0` generated by the characters of objects of $`\mathcal O`. The classes $`[L(\lambda)]` form an integral basis, with coordinates $`[M:L(\lambda)]` on the class of $`M`.
:::

:::proof "character_group" (uses := "center_category_o_finite_length, simple_classification")
A composition series expresses each class as a finite sum of simple classes. In any relation among the simple characters choose a maximal label in its finite support. Only its own character contributes to its top weight with coefficient one, forcing the corresponding coefficient to be zero. Thus the map sending each simple character back to its class is a well-defined inverse.
:::

# 1.16. Formal Characters of Verma Modules
%%%
tag := "book-1-16"
number := false
%%%

:::theorem "verma_character_coefficients" (lean := "BGG.Verma.negativePartition, BGG.Verma.negativePartition_finite, BGG.Verma.character_formula") (uses := "verma_module")
Let $`p_-(\nu)` be the number of ordered negative-root PBW words of total
weight $`\nu`. Then
$$`\dim_k M(\lambda)_\mu=p_-(\mu-\lambda).`
The number $`p_-(\nu)` is finite. This convention records negative-root
weights. In the usual positive-root convention it is $`p(-\nu)`.
:::

:::proof "verma_character_coefficients" (uses := "verma_weight_basis, verma_finite_weight_spaces")
The weight space has a basis consisting precisely of the members of the
PBW basis whose total weight is $`\mu`. Their negative-root part must
have weight $`\mu-\lambda`. Counting this finite basis gives the formula.
:::

:::theorem "verma_series" (lean := "BGG.Verma.formalCharacter_eq_partition_convolution, BGG.Verma.formalCharacter_zero, BGG.Verma.characterElement_eq_partition_mul") (uses := "bounded_characters, verma_module")
Put $`p=\operatorname{ch}M(0)`. For all $`\lambda`,

$$`\operatorname{ch}M(\lambda)=p*e^\lambda.`
:::

:::proof "verma_series" (uses := "verma_character_coefficients, convolution_ring")
Multiplication by $`e^\lambda` translates the coefficient function by $`\lambda`. The PBW count depends only on the difference of the two weights, which is exactly this translation.
:::

:::theorem "two_character_bases" (lean := "BGG.Verma.exists_lower_simple_character_expansion, BGG.Verma.formalCharacter_linearIndependent, BGG.vermaCharacterBasis, BGG.GrothendieckGroup.vermaBasis") (uses := "character_group, verma_series")
The classes of all Verma modules also form a $`\mathbb Z`-basis of $`K_0(\mathcal O)`, and their characters form a basis of $`\mathcal X_0`. The expansion of $`\operatorname{ch}M(\lambda)` into simple characters and its inverse are unitriangular within the dot orbit of $`\lambda`.
:::

:::proof "two_character_bases" (uses := "center_character_orbits, verma_top_multiplicity, central_triangular_basis")
The leading simple factor occurs once. Every other factor has a strictly lower highest weight and the same central character. Inverting the finite triangular matrix for each central character gives the inverse with integral entries and the same support restriction. Distinct simple characters are independent, so combining these blocks gives an integral basis of the full group.
:::

For $`m\in\mathbb N` in type $`A_1` the inverse is particularly short.

$$`\operatorname{ch}L(m)=\operatorname{ch}M(m)-\operatorname{ch}M(-m-2).`

For a singular weight elsewhere in the theory several Weyl elements may give the same label. The triangular basis indexes distinct weights, so equal labels must be combined before reading off coefficients.
