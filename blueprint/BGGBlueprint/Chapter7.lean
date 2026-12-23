import Verso
import VersoManual
import VersoBlueprint
import BGG.CategoryO.CentralCosetGlue
import BGG.CategoryO.DominantWallWord
import BGG.CategoryO.JointBasisTranslation
import BGG.CategoryO.JointCharacterFibers
import BGG.CategoryO.JointTranslation
import BGG.CategoryO.JointWallIndependence
import BGG.CategoryO.JointWeightExpansion
import BGG.CategoryO.TensorCategoryAdjunction
import BGG.CategoryO.TranslationAdjunction
import BGG.CategoryO.TranslationBottomLayers
import BGG.CategoryO.TranslationCharacterTest
import BGG.CategoryO.TranslationCosetFormula
import BGG.CategoryO.TranslationDuality
import BGG.CategoryO.TranslationFiberIndex
import BGG.CategoryO.TranslationFunctors
import BGG.CategoryO.TranslationGrothendieck
import BGG.CategoryO.TranslationHomological
import BGG.CategoryO.TranslationIntegralFacet
import BGG.CategoryO.TranslationLargeShift
import BGG.CategoryO.TranslationLinkage
import BGG.CategoryO.TranslationLocalComparison
import BGG.CategoryO.TranslationLongestFlag
import BGG.CategoryO.TranslationNaturalTransitivity
import BGG.CategoryO.TranslationNestedFaces
import BGG.CategoryO.TranslationOnCategory
import BGG.CategoryO.TranslationProjectiveNonzero
import BGG.CategoryO.TranslationReturnCharacter
import BGG.CategoryO.TranslationRootCosetAntidominantFlag
import BGG.CategoryO.TranslationRootCosetAntidominantMultiplicity
import BGG.CategoryO.TranslationRootCosetBlock
import BGG.CategoryO.TranslationRootCosetCharacters
import BGG.CategoryO.TranslationRootCosetCompatibleWall
import BGG.CategoryO.TranslationRootCosetDominant
import BGG.CategoryO.TranslationRootCosetEquivalence
import BGG.CategoryO.TranslationRootCosetFacet
import BGG.CategoryO.TranslationRootCosetFiberUniqueness
import BGG.CategoryO.TranslationRootCosetFlag
import BGG.CategoryO.TranslationRootCosetHeadSocle
import BGG.CategoryO.TranslationRootCosetLongest
import BGG.CategoryO.TranslationRootCosetProjective
import BGG.CategoryO.TranslationRootCosetRadicalExt
import BGG.CategoryO.TranslationRootCosetSelfDual
import BGG.CategoryO.TranslationRootCosetSingleWall
import BGG.CategoryO.TranslationRootCosetSurvival
import BGG.CategoryO.TranslationRootCosetUpperClosure
import BGG.CategoryO.TranslationRootCosetVerma
import BGG.CategoryO.TranslationRootCosetWallAction
import BGG.CategoryO.TranslationRootCosetWallChain
import BGG.CategoryO.TranslationRootCosetWallChainSplit
import BGG.CategoryO.TranslationRootCosetWallChainStart
import BGG.CategoryO.TranslationRootCosetWallInvariance
import BGG.CategoryO.TranslationRootCosetWallMultiplicity
import BGG.CategoryO.TranslationRootCosetWallVerma
import BGG.CategoryO.TranslationShuffling
import BGG.CategoryO.TranslationSimple
import BGG.CategoryO.TranslationSimpleWallCrossing
import BGG.CategoryO.TranslationSingleWall
import BGG.CategoryO.TranslationSurvivingMultiplicity
import BGG.CategoryO.TranslationTransitivity
import BGG.CategoryO.TranslationVermaDetection
import BGG.CategoryO.TranslationWallBound
import BGG.CategoryO.TranslationWallExt
import BGG.CategoryO.TranslationWallIndependence
import BGG.CategoryO.TranslationWallVanish
import BGG.CategoryO.TranslationWallWord
import BGG.CategoryO.WallCrossingSimpleSupport
import BGG.Examples.Sl2.IntegralPartSum
import BGG.Examples.Sl2.ShufflingTable
import BGG.Examples.Sl2.TranslationFromWall
import BGG.Examples.Sl2.TranslationKillsUpper
import BGG.Examples.Sl2.TranslationToWall
import BGG.Examples.Sl3.DominantWallWord
import BGG.Examples.Sl3.PrincipalCharacters
import BGG.Examples.Sl3.SingularBetaCharacters
import BGG.Examples.Sl3.SingularVermaChain
import BGG.Examples.Sl3.WallWordProjectives
import BGG.Examples.Sl4.FacetOrder
import BGG.Verma.FiniteSimpleRationalNorm
import BGG.Weight.FacetChambers
import BGG.Weight.FacetSigns
import BGG.Weight.FacetTopology
import BGG.Weight.IntegralFacetFixed
import BGG.Weight.IntegralPartAddition
import BGG.Weight.IntegralPartDot
import BGG.Weight.RootCosetIntegralPart
import BGG.Weight.RootCosetRationalPart
import BGG.Weight.RootCosetSubsystemDistance
import BGG.Weight.WeylChamberAction

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.numbering "global"
set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.externalCode.strictResolve true
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

#doc (Manual) "Chapter 7. Translation Functors" =>
%%%
tag := "book-chapter-7"
number := false
htmlSplit := .never
file := "chapter-7"
%%%

A translation changes the central character in a controlled way. Its effect on a Verma module is read from the extremal weights of a finite-dimensional representation. Its effect on a simple depends on which side of a wall the label occupies. We retain two distinctions throughout. A generalized central character can contain several root-lattice blocks, and the source of a translation can be either an entire category or the indicated summand.

Unless otherwise specified, $`a` will denote an antidominant weight. Thus longer elements of the integral Weyl group generally move $`a` *up* in the highest-weight order. This reverses the direction used for a dominant label in Chapter 6.

# 7.1. Translation Functors
%%%
tag := "book-7-1"
number := false
%%%

:::definition "translation" (lean := "BGG.TranslationFunctors.representative, BGG.TranslationFunctors.representative_dominant, BGG.TranslationFunctors.translation, BGG.TranslationOnCategory.functor") (uses := "finite_simple_criterion, central_decomposition")
Call $`\lambda,\mu` compatible when $`\nu=\mu-\lambda\in P`. Write $`\nu^+` for the dominant member of the ordinary orbit $`W\nu` and $`\operatorname{pr}_\lambda` for projection onto generalized central character $`\chi_\lambda`. The global translation is

$$`T_\lambda^\mu X
  =\operatorname{pr}_\mu\bigl(L(\nu^+)\otimes\operatorname{pr}_\lambda X\bigr).`

On the source central category omit its redundant initial projection. For compatible parameters the integral root systems coincide since the difference pairs integrally with every coroot.
:::

:::theorem "translation_exact" (lean := "BGG.TranslationOnCategory.exact_pair, BGG.TranslationOnCategory.dualIso, BGG.TranslationOnCategory.preserves_projectives, BGG.TranslationDuality.translationDualIso, BGG.TranslationHomological.translation_projective") (uses := "translation")
Translation is exact and linear, commutes naturally with restricted duality, and sends projectives to projectives. These assertions hold for the global functor and for translation between central categories.
:::

:::proof "translation_exact" (uses := "finite_tensor_o, restricted_tensor, duality_simple, translation_adjunction")
Central projection is exact on the direct-sum decomposition. Tensoring over the field is exact, with the finite-dimensional tensor factor ensuring that the result remains in $`\mathcal O`. The restricted dual distributes over this tensor product and fixes the finite simple up to isomorphism. It commutes with the central decomposition. For projectivity move translation across Hom by the adjunction in Section 7.2 and use exactness of the reverse translation.
:::

# 7.2. Adjoint Functor Property
%%%
tag := "book-7-2"
number := false
%%%

:::lemma_ "tensor_adjoint" (lean := "BGG.TensorCategoryAdjunction.homEquiv, BGG.TensorCategoryAdjunction.dualTensorIso, BGG.TensorCategoryAdjunction.adjunction") (uses := "finite_tensor_o")
For finite-dimensional $`E` and $`X,Y\in\mathcal O` there is a natural linear isomorphism

$$`\operatorname{Hom}_{\mathcal O}(E\otimes X,Y)
   \simeq\operatorname{Hom}_{\mathcal O}(X,E^*\otimes Y).`

Here $`E^*` is the ordinary dual with action $`(x f)(v)=-f(xv)`.
:::

:::proof "tensor_adjoint"
Curry a map on the tensor product and identify $`\operatorname{Hom}_k(E,Y)` with $`E^*\otimes Y` by evaluation on a basis and its dual basis. Equivariance of a curried map is exactly equivariance for the action $`x f=x_Y f-f x_E`. The evaluation and coevaluation identities give inverse maps, natural in both variables.
:::

:::theorem "translation_adjunction" (lean := "BGG.TranslationAdjunction.representative_reverse, BGG.TranslationAdjunction.adjunction, BGG.TranslationOnCategory.adjunction, BGG.TranslationHomological.translationExt, BGG.TranslationOnCategory.extEquiv") (uses := "translation, tensor_adjoint")
The translations $`T_\lambda^\mu` and $`T_\mu^\lambda` are adjoint in both orders. For all $`n\geq0` there is a linear isomorphism

$$`\operatorname{Ext}^n(T_\lambda^\mu X,Y)
   \simeq \operatorname{Ext}^n(X,T_\mu^\lambda Y).`

It holds on the indicated central categories and on $`\mathcal O`.
:::

:::proof "translation_adjunction" (uses := "central_decomposition")
The highest weight of $`L(\nu^+)^*` is $`-w_0\nu^+`, the dominant representative of $`-\nu`. Central projection is both adjoints to inclusion. Compose these adjunctions with tensor adjunction and interchange the parameters to obtain the two directions. Both composites are exact, so the exact adjunction gives the Ext comparison in every degree.
:::

:::corollary "opposite_translation" (lean := "BGG.Sl2.Translation.opposite_cover, BGG.Sl2.Translation.opposite_not_verma, BGG.Sl2.Translation.one_to_minus_three") (uses := "translation")
In $`\mathfrak{sl}_2`, for $`m\in\mathbb N`, the translation from $`m` to $`-m-2` sends $`M(m)` to $`P(-m-2)`. In particular $`T_1^{-3}M(1)` is not a Verma module.
:::

:::proof "opposite_translation" (uses := "sl2_regular_cover, translation_exact, proj_tensor_flag")
The tensor factor has highest weight $`2m+2`. Its weight string contributes the two retained factors $`M(m)` and $`M(-m-2)` exactly once. The result is projective, so these flag multiplicities identify the larger indecomposable projective. Its character differs from that of any single standard. The two parameters are compatible but their shifted coordinates have opposite signs.
:::

# 7.3. Weyl Group Geometry
%%%
tag := "book-7-3"
number := false
%%%

:::definition "facet" (lean := "BGG.Weight.FacetSigns.facet, BGG.Weight.FacetSigns.weak, BGG.Weight.FacetSigns.upper, BGG.Weight.FacetSigns.lower, BGG.Weight.FacetSigns.regular") (uses := "dot_action")
In an ordered root space record the signs of $`\langle x,\alpha^\vee\rangle` for all positive roots, using shifted points $`x=\lambda+\rho`. A facet consists of all points with one sign pattern. A chamber has no zero signs. In the weak closure zeros remain zero, and nonzero signs may become zero. In the upper closure $`\widehat F` only negative signs may become zero. In the lower closure only positive signs may become zero.
:::

:::theorem "closure_geometry" (lean := "BGG.Weight.FacetSigns.closure_eq_weak, BGG.Weight.FacetSigns.closure_union, BGG.Weight.FacetSigns.upper_union, BGG.Weight.FacetSigns.upper_trans, BGG.Weight.FacetSigns.exists_upper_chamber, BGG.Weight.FacetSigns.unique_upper_chamber, BGG.Weight.WeylFacet.unique_chamber_translate") (uses := "facet")
For real root spaces the weak closure equals the topological closure. Both weak and upper closures are unions of the facets allowed by their sign rules. Each facet lies in the upper closure of a unique chamber $`C`, and $`\widehat F\subseteq\widehat C`. The chambers are the distinct Weyl translates of the dominant chamber.
:::

:::proof "closure_geometry" (uses := "weyl_descent")
Weak inequalities give a closed set. For the other inclusion, approach a point satisfying the weak inequalities along the segment from a point of the facet. Every interior point has the original signs. Upper closure is transitive by inspection of signs. Move a point of $`F` a sufficiently small distance in a strictly negative direction to obtain a regular point. This leaves the nonzero signs unchanged and turns every zero into a negative sign. These signs also prove uniqueness. To classify chambers, reflect negative simple coordinates toward the dominant chamber. On a regular orbit the dominant point is unique and no nonidentity Weyl element fixes it.
:::

:::theorem "facet_linkage" (lean := "BGG.TranslationExercises.linkage_in_closure, BGG.TranslationExercises.strict_in_same_facet") (uses := "linkage_chain, facet")
For compatible weights with target in the closure of the source facet in the integral subsystem, strong linkage of two source labels specializes to strong linkage of their corresponding target labels. For a common facet strict linkage remains strict.
:::

:::proof "facet_linkage" (uses := "integral_stabilizer_theorem")
Each step is controlled by one integral coroot. At specialization a positive shifted value remains positive or becomes zero, in which case the reflection step disappears. Transport the remaining steps by the same Weyl elements. Within a common facet the reverse specialization is also allowed, so distinct endpoints cannot merge.
:::

:::corollary "facet_order_failure" (lean := "BGG.Examples.Sl4.facet_weight_order_counterexample, BGG.Examples.Sl4.first_difference, BGG.Examples.Sl4.second_difference") (uses := "weight_order, facet")
An ordinary root-order comparison between two Weyl translates can fail at another point of the same chamber. In type $`A_3` take shifted coordinates $`x=(5,-3,0,-2)` and $`y=(3,-5,2,0)` and let $`u=s_2s_3s_2s_1s_2`. Then $`u\cdot(x-\rho)<x-\rho`, whereas $`u\cdot(y-\rho)\nleq y-\rho`.
:::

:::proof "facet_order_failure"
Both lists are strictly decreasing in positions $`1,3,4,2`. Hence all coroot signs agree. In the simple root basis, $`x-ux` has coordinates $`(5,4,7)` and $`y-uy` has coordinates $`(1,-4,3)`. The negative middle coordinate rules out the second comparison. This distinction matters when using the order remark in Section 7.3.
:::

# 7.4. Nonintegral Weights
%%%
tag := "book-7-4"
number := false
%%%

The coefficient field need not be ordered. The signs just used can be read in the rational span of the integral roots, where the relevant coroot values are integers.

:::definition "integral_part" (lean := "BGG.Weight.RootCosetIntegralPart.project, BGG.Weight.RootCosetIntegralPart.project_coroot, BGG.Weight.RootCosetIntegralPart.project_mem_rational, BGG.Weight.RootCosetIntegralPart.integralPart") (uses := "integral_root_system")
Write $`p_\Psi` for projection to the span of a root subsystem $`\Psi` preserving the pairings with its coroots. Set $`\lambda^\natural=p_{\Phi_\lambda}(\lambda)`. Its remainder annihilates every integral coroot. For the dot action, use the projected shift $`p_{\Phi_\lambda}(\rho)`.
:::

:::theorem "integral_part_geometry" (lean := "BGG.Weight.RootCosetIntegralPart.integralPart_dot, BGG.Weight.RootCosetIntegralPart.dot_displacement, BGG.Weight.RootCosetIntegralPart.full_dot_stabilizer, BGG.Weight.IntegralFacet.pointwise_dot, BGG.Weight.IntegralFacet.pointwise_dot_closure") (uses := "integral_part")
For $`w\in W_{[\lambda]}` one has

$$`\lambda-w\cdot\lambda=\lambda^\natural-w\cdot\lambda^\natural,\qquad
(w\cdot\lambda)^\natural=w\cdot\lambda^\natural.`

The dot stabilizer $`W_\lambda^\circ` is the pointwise stabilizer of the integral facet containing the projected label, equivalently of its closure.
:::

:::proof "integral_part_geometry" (uses := "integral_stabilizer_theorem, closure_geometry")
The integral reflections fix the remainder, so projection preserves displacements. Translation by a root-lattice difference preserves the integral subsystem. Together these observations give equivariance. Move the projected point to a closed chamber. Its stabilizer is generated by the simple reflections in the vanishing walls. Each fixes the whole closed facet, and any element fixing that set fixes the original point.
:::

:::theorem "integral_part_addition" (lean := "BGG.Weight.RootCosetIntegralPart.projected_sum, BGG.Weight.RootCosetIntegralPart.integralPart_add, BGG.Weight.RootCosetIntegralPart.integralPart_add_iff, BGG.Sl2.integral_part_additivity_counterexample") (uses := "integral_part")
Suppose $`\Phi_\lambda=\Phi_\mu=\Psi`. Then $`p_\Psi(\lambda+\mu)=\lambda^\natural+\mu^\natural`. Equality with $`(\lambda+\mu)^\natural` holds exactly when the remainder $`\lambda+\mu-\lambda^\natural-\mu^\natural` kills every coroot integral for the sum. In particular it holds if the integral subsystem has not grown.
:::

:::proof "integral_part_addition"
Fixed projection is linear. The integral subsystem of the sum contains $`\Psi`. The proposed sum of projections thus lies in the larger span, where the required coroot values determine a unique vector. For a rank-one counterexample to unconditional additivity, take both weights to have simple-coroot value $`1/2`. Both integral parts vanish, but the sum has value one and is its own integral part. This is why the proof uses fixed projections when adding weights.
:::

# 7.5. Key Lemma
%%%
tag := "book-7-5"
number := false
%%%

:::definition "face_condition" (lean := "BGG.TranslationRootCosetFacet.InFace, BGG.TranslationRootCosetFacet.rational_face") (uses := "facet, integral_part")
For compatible $`\lambda,\mu`, choose a simple system of the common integral root system on which both shifted labels are nonnegative. Require that every zero simple coordinate of the shifted source is also zero for the shifted target. This expresses membership of the target in the closed source facet.
:::

:::lemma_ "translation_key" (lean := "BGG.TranslationRootCosetFacet.key, BGG.TranslationIntegralFacet.key") (uses := "face_condition, translation")
Under this condition, if $`\theta` is a weight of $`L((\mu-\lambda)^+)` and $`\lambda+\theta\in W_{[\lambda]}\cdot\mu`, then $`\theta=\mu-\lambda`.
:::

:::proof "translation_key" (uses := "integral_part_geometry, weight_diagram, orbit_distance")
Work with rational representatives $`x,y` of the shifted labels preserving their integral Weyl displacements and satisfying $`y-x=\mu-\lambda`. This choice retains the common fixed directions as needed. For some integral Weyl element $`v` one has $`x+\theta=vy`. Use a positive Weyl-invariant form. The weight bound and the closed-chamber inequality give

$$`\|vy-x\|^2=\|\theta\|^2\leq\|y-x\|^2\leq\|vy-x\|^2.`

For the second inequality, making a negative simple coordinate of $`vy` positive can only increase its inner product with $`x`. Equality means that only walls fixing $`x` were needed. Each of them fixes $`y` by the face condition. Thus $`vy=y`, giving the asserted displacement.
:::

:::corollary "orbit_distance" (lean := "BGG.Weight.RootCosetRationalPart.exists_shifted_rationalParts, BGG.Weight.RootCosetSubsystemDistance.orbit_distance, BGG.Verma.FiniteSimpleRationalNorm.simple_weight_norm_le") (uses := "face_condition")
In the distance calculation, the nearest point of the integral Weyl orbit of $`y` to $`x` is $`y` itself, even when either label has nontrivial stabilizer.
:::

:::proof "orbit_distance" (uses := "integral_part_geometry")
A reflection reducing the distance strictly is forced whenever a wrong sign occurs at a nonzero simple coordinate of $`x`. If all the corrections have zero cost, they belong to the stabilizer of $`x`, a subgroup of the stabilizer of $`y`. This proves uniqueness of the nearest point without requiring uniqueness of its Weyl representative.
:::

# 7.6. Translation Functors and Verma Modules
%%%
tag := "book-7-6"
number := false
%%%

For the next sections assume compatibility and the face condition of Section 7.5. Use $`F=T_\lambda^\mu`, $`R=T_\mu^\lambda`. Write $`M_w^\lambda=M(w\cdot\lambda)` and use the same subscript convention for simples and projective covers.

:::theorem "translated_standards" (lean := "BGG.TranslationRootCosetVerma.translated_verma, BGG.TranslationRootCosetVerma.translated_dual_verma, BGG.TranslationRootCosetFlag.translation_flag, BGG.TranslationBlockClasses.carries_block") (uses := "translation, face_condition")
For $`w\in W` in the full central categories one has

$$`F M_w^\lambda\simeq M_w^\mu,\qquad
F D M_w^\lambda\simeq D M_w^\mu.`

Translation preserves standard filtrations. It sends the joint block of $`\lambda` into the joint block of $`\mu`. On these blocks the labels may be taken in $`W_{[\lambda]}`.
:::

:::proof "translated_standards" (uses := "proj_tensor_flag, translation_key, translation_exact, integral_orbit")
The tensor flag has labels $`w\cdot\lambda+\theta`, with multiplicity the weight multiplicity of $`\theta` in the tensor factor. All weights of that factor are congruent to $`\mu-\lambda` modulo $`Q`. Comparing with $`w\cdot\mu` puts any retained label in the corresponding root-lattice coset. Undo $`w` and apply the key lemma. The only possible displacement is $`w(\mu-\lambda)`, which does occur with multiplicity one as an extremal weight. Projection leaves one flag term. Duality gives the second formula, exactness gives the assertion about flags, and the same congruence proves the block statement.
:::

The rank-one example of Section 7.2 explains why the location of the target relative to the source facet was needed. A translation in the opposite direction out of a wall can leave several standard terms.

# 7.7. Translation Functors and Simple Modules
%%%
tag := "book-7-7"
number := false
%%%

:::theorem "simple_translation" (lean := "BGG.TranslationRootCosetEquivalence.isZero_or_simple, BGG.TranslationSimple.isZero_or_simple_of_verma_iso") (uses := "translated_standards")
For every $`w`, the object $`F L_w^\lambda` is zero or isomorphic to $`L_w^\mu`.
:::

:::proof "simple_translation" (uses := "degree_one_orthogonality, translation_exact")
Translate the maps $`M_w^\lambda\twoheadrightarrow L_w^\lambda\hookrightarrow DM_w^\lambda`. They remain an epimorphism followed by a monomorphism. If the middle term is nonzero it is the image of a nonzero map from the standard of label $`w\cdot\mu` to its costandard. Such an image is the simple socle.
:::

:::corollary "surviving_count" (lean := "BGG.TranslationExercises.projection_multiplicity, BGG.TranslationExercises.block_multiplicity, BGG.TranslationExercises.surviving_multiplicity") (uses := "simple_translation")
If $`w\in W_{[\lambda]}` and $`F L_w^\lambda\ne0`, then for arbitrary $`X\in\mathcal O` the global translation satisfies

$$`[X:L_w^\lambda]=[T_\lambda^\mu X:L_w^\mu].`
:::

:::proof "surviving_count" (uses := "reverse_projective, proj_hom_multiplicity, translation_adjunction")
Projecting onto the source central character preserves the indicated multiplicity. Measure the target multiplicity by Hom from $`P_w^\mu`. Move translation to the projective by adjunction. The reverse translation of this projective is $`P_w^\lambda` by Section 7.11, giving the source count.
:::

:::corollary "rank_one_wall" (lean := "BGG.Sl2.Translation.upper_verma_to_wall, BGG.Sl2.Translation.lower_verma_to_wall, BGG.Sl2.Translation.lower_simple_to_wall, BGG.Sl2.Translation.upper_simple_killed") (uses := "translated_standards")
For $`m\geq0` integral in rank one, the translation to $`-1` sends both $`M(m)` and $`M(-m-2)` to $`M(-1)`. It kills $`L(m)` and sends $`L(-m-2)` to $`L(-1)`.
:::

:::proof "rank_one_wall" (uses := "sl2_verma_sequence, translation_exact")
The lower standard and the wall standard are simple. Translate the inclusion of the lower standard into the upper one. This gives an injective endomorphism of the wall simple, hence an isomorphism. Its cokernel is the translated upper simple.
:::

# 7.8. Application: Category Equivalences
%%%
tag := "book-7-8"
number := false
%%%

:::theorem "facet_equivalence" (lean := "BGG.TranslationRootCosetEquivalence.simple_iso, BGG.TranslationRootCosetEquivalence.equivalence, BGG.TranslationRootCosetBlock.equivalence") (uses := "face_condition")
If the face condition holds in both directions, the translations are inverse equivalences on the generalized central categories and restrict to inverse equivalences of the joint blocks. Each $`L_w^\lambda` goes to $`L_w^\mu`.
:::

:::proof "facet_equivalence" (uses := "translated_standards, simple_translation, translation_adjunction, center_category_o_finite_length")
Both composites take each Verma to an isomorphic Verma. The adjunction unit there is nonzero since its adjoint is the identity on the nonzero translated standard. It is an isomorphism by the scalar endomorphism property. Equivalently one can test the two composites on the two Verma character bases. Exactness then rules out a killed simple. On simples the adjunction maps are nonzero maps between isomorphic simples and are invertible. Induct on a composition series, applying the short five lemma to the unit and counit. The coset calculation of Section 7.6 restricts the equivalence.
:::

:::corollary "translated_bases" (lean := "BGG.TranslationBlockClasses.jointTranslation, BGG.TranslationBlockClasses.push_class, BGG.TranslationBlockClasses.action_simple, BGG.TranslationBlockClasses.action_verma, BGG.TranslationBlockClasses.action_bases") (uses := "facet_equivalence")
The induced isomorphism of the two joint Grothendieck groups takes the basis of simple classes to the corresponding basis of simple classes and does the same for the standard bases.
:::

:::proof "translated_bases" (uses := "two_character_bases")
The equivalence is exact, so its action on classes respects the defining relations. The equality of stabilizers makes the map on distinct weight labels bijective. Apply the formulas for individual objects.
:::

:::theorem "translation_transitivity" (lean := "BGG.TranslationExercises.inFace_trans, BGG.TranslationExercises.two_step_character, BGG.TranslationExercises.two_step_multiplicity, BGG.TranslationComposition.transitive, BGG.TranslationComposition.joint_transitive") (uses := "face_condition")
For three compatible parameters with $`\mu` in the closed facet of $`\lambda` and $`\nu` in the closed facet of $`\mu`, every object $`X` of the source central category satisfies

$$`\operatorname{ch} T_\mu^\nu T_\lambda^\mu X
   = \operatorname{ch} T_\lambda^\nu X.`

For a regular antidominant source $`\lambda` the two functors are naturally isomorphic on this central category and on the corresponding joint block.
:::

:::proof "translation_transitivity" (uses := "translated_standards, facet_equivalence, translation_comparison")
The composite and the direct functor agree on standard characters, and these form a basis. For the natural assertion, split the source by root-lattice coset and choose its lowest label. Move within the same regular facet to a sufficiently deep label so that the required finite tensor factors have aligned extremal directions. Use the tensor comparison below there and cancel the auxiliary equivalence. Gluing along the central category's coset decomposition gives a natural isomorphism.
:::

:::lemma_ "translation_comparison" (lean := "BGG.TranslationComposition.deep_dominant, BGG.TranslationComposition.local_comparison, BGG.TranslationComposition.iso_of_verma_test, BGG.TranslationComposition.glue") (uses := "translated_standards")
On a fixed coset, after a sufficiently deep compatible shift as above, comparison of the two tensor constructions gives an isomorphism. It suffices to check a natural comparison on the Verma modules generating the coset.
:::

:::proof "translation_comparison" (uses := "simple_verma, verma_nonzero_maps_injective, center_category_o_finite_length")
The shift grows linearly in a strictly dominant direction after applying the chosen Weyl element. Finitely many inequalities make one bound suffice. The distinguished extremal tensor component defines the comparison after projection. Evaluate it at the lowest Verma on the corresponding extremal vector. Its retained component is nonzero. The embeddings from that simple Verma into the other standards propagate nonvanishing by naturality. Each resulting map between isomorphic Vermas is a scalar isomorphism. Use a standard filtration on projectives and then a projective presentation to pass to all objects.
:::

# 7.9. Translation to Upper Closures
%%%
tag := "book-7-9"
number := false
%%%

:::definition "upper_fiber" (lean := "BGG.TranslationRootCosetSurvival.MaximalInFiber, BGG.TranslationRootCosetUpperClosure.upperWalls") (uses := "linkage_chain, face_condition")
In the fiber over $`w\cdot\mu` consider the distinct source weights $`v\cdot\lambda` with $`v\cdot\mu=w\cdot\mu`. The condition named `MaximalInFiber` in Lean means that no *strictly lower* strongly linked source weight belongs to the same fiber. This convention tracks the order of embeddings as well as that of highest weights.
:::

:::theorem "upper_survival" (lean := "BGG.TranslationRootCosetSurvival.nonzero_iff, BGG.TranslationRootCosetUpperClosure.nonzero_iff_upperWalls, BGG.TranslationWallVanish.isZero_of_collapsed_linkage") (uses := "upper_fiber, simple_translation")
For $`w\in W_{[\lambda]}` the following are equivalent. The simple $`L_w^\lambda` survives translation. Its source label satisfies the preceding fiber condition. The shifted target lies in the upper closure of the translated source facet. In particular every strictly positive integral coroot coordinate at the translated source must remain positive at the target, with signs tested on positive roots.
:::

:::proof "upper_survival" (uses := "bgg_criterion, translated_standards, facet_linkage, hom_dimension")
If a proper embedded standard has the same translated label, its translated inclusion is an isomorphism. The simple quotient of the larger standard is killed. Conversely, if that simple is killed, the radical must supply the target head after translation. Some lower composition factor maps to it, giving a collapsed linkage by the BGG theorem. Along such a chain the endpoints specialize to the same weight. Every step must therefore collapse. A collapsed first descent is exactly a positive coordinate becoming zero. Reflecting across such a wall constructs the converse obstruction.
:::

:::corollary "projected_cover_nonzero" (lean := "BGG.TranslationExercises.projective_verma_quotient, BGG.TranslationExercises.projective_nonzero") (uses := "translation")
No projective cover $`P_w^\lambda` is killed under the face condition, even if its simple head is killed.
:::

:::proof "projected_cover_nonzero" (uses := "translated_standards, proj_surjects_verma")
Translate the quotient $`P_w^\lambda\twoheadrightarrow M_w^\lambda`. Its target remains a nonzero Verma module, so its source cannot vanish.
:::

# 7.10. Character Formulas
%%%
tag := "book-7-10"
number := false
%%%

:::theorem "fiber_coefficients" (lean := "BGG.TranslationRootCosetCharacters.simple_character_eq_sum, BGG.TranslationRootCosetCharacters.simple_coordinate_eq_fiber_sum, BGG.TranslationExercises.translation_character_map") (uses := "upper_survival")
Suppose $`L_w^\lambda` survives, and write its character as $`\sum_i b_i\operatorname{ch} M_{v_i}^\lambda`. Then the coefficient of $`\operatorname{ch} M(\eta)` in $`\operatorname{ch} L_w^\mu` is

$$`\sum_{\{i\,:\,v_i\cdot\mu=\eta\}} b_i .`

In a common facet no distinct labels merge. For a regular source the indices over $`v\cdot\mu` form the coset $`vW_\mu^\circ` when all Weyl labels are included.
:::

:::proof "fiber_coefficients" (uses := "translated_standards, translated_bases")
Apply the additive character map to the given finite sum. Each standard goes to the corresponding standard, and the simple survives by hypothesis. Read the indicated coordinate in the target basis. The stabilizer describes exactly when two translated labels coincide.
:::

:::theorem "joint_fiber_sum" (lean := "BGG.TranslationBlockClasses.expansion, BGG.TranslationBlockClasses.coefficient_outside, BGG.TranslationBlockClasses.verma_coordinates, BGG.TranslationBlockClasses.fiber_sum, BGG.TranslationBlockClasses.same_facet_coefficient, BGG.TranslationBlockClasses.push_surjective") (uses := "translated_standards, upper_survival")
There is a canonical version of this rule on the joint Grothendieck groups. Let $`\pi` send a distinct source weight to its target weight. Write $`b_\lambda(x,z)` for the coefficient of the standard class at $`z` in the simple class at $`x`. Then

$$`\sum_{\pi(z)=y}b_\lambda(x,z)=
  \begin{cases}
  b_\mu(\pi(x),y)&\text{if the simple at }x\text{ survives},\\
  0&\text{if it is killed}.
  \end{cases}`

The map on Grothendieck groups is surjective, and in a common facet the coefficients are unchanged.
:::

:::proof "joint_fiber_sum" (uses := "translated_bases, fiber_coefficients")
Expand any class in the standard basis of the source joint summand and apply the homomorphism induced by translation. Taking the coordinate at $`y` leaves precisely the indices over $`y`. For a simple class, the left side is computed by this sum and the right side by the simple translation test. The formula includes all cancellations for killed simples. Every target weight has a lift, so lifting standard basis vectors proves surjectivity. In a common facet the weight map is bijective, making the sum a single term.
:::

:::corollary "a2_fiber" (lean := "BGG.Examples.Sl3.simple_character_table, BGG.Examples.Sl3.betaWallMultiplicity_table, BGG.Examples.Sl3.singular_chain_table") (uses := "fiber_coefficients")
In type $`A_2` let the source be regular antidominant, and translate to the single $`\beta`-wall in its closure. For $`w=s_\beta s_\alpha` one obtains

$$`\operatorname{ch} L_w^\mu
=\operatorname{ch} M_w^\mu-\operatorname{ch} M_{s_\alpha}^\mu .`
:::

:::proof "a2_fiber" (uses := "a2_layers")
The four source terms have labels $`w,s_\alpha,s_\beta,1` with signs $`+,-,-,+`. The element $`w` is shortest in its right stabilizer coset and survives. The last two labels become equal on the wall and their coefficients cancel. The two remaining labels are distinct. The rank-two tables also compute the singular chain by its composition multiplicities.
:::

# 7.11. Translation Functors and Projective Modules
%%%
tag := "book-7-11"
number := false
%%%

:::lemma_ "fiber_unique" (lean := "BGG.TranslationRootCosetUpperClosure.source_eq_of_common_target, BGG.TranslationRootCosetProjective.existsUnique_surviving_weight") (uses := "upper_survival")
Over each target label in the joint block there is exactly one surviving source *weight*. Different elements of the source stabilizer can give the same weight.
:::

:::proof "fiber_unique" (uses := "integral_part_geometry, closure_geometry")
In the subsystem fixing the target, choose the source representative on the nonpositive side of its positive walls. Such a representative exists by the chamber decomposition. It is the unique point of that orbit in the closed antidominant chamber of this subsystem. These are precisely the extra signs in the upper-closure test. Repetitions from source walls leave the weight unchanged.
:::

:::theorem "reverse_projective" (lean := "BGG.TranslationRootCosetProjective.finrank_hom_simple, BGG.TranslationRootCosetProjective.projective_iso") (uses := "fiber_unique")
Let $`w\in W_{[\lambda]}` represent the survivor. Then $`R P_w^\mu\simeq P_w^\lambda`.
:::

:::proof "reverse_projective" (uses := "proj_classification, proj_hom_multiplicity, translation_adjunction, translation_exact")
The translated object is projective. To find its indecomposable summands, compute Hom to each source simple by moving $`R` across the pairing. Killed simples give zero. Of the survivors, only the one over $`w\cdot\mu` contributes, and it contributes one dimension. The decomposition of projectives identifies the object.
:::

The direction of translation is important. For example a translation into a wall can send a projective to several copies of a projective, whereas the displayed functor translates away from the closed face.

# 7.12. Translation From a Facet Closure
%%%
tag := "book-7-12"
number := false
%%%

:::theorem "reverse_flag" (lean := "BGG.TranslationFiber.reverse_labels, BGG.TranslationFiber.cosetWeight_range, BGG.TranslationFiber.reverse_coset_flag, BGG.TranslationFiber.reverse_coset_character, BGG.TranslationFiber.all_reverse_flags") (uses := "face_condition")
The inclusion $`W_\lambda^\circ\subseteq W_\mu^\circ` gives a coset set of size $`N=[W_\mu^\circ:W_\lambda^\circ]`. The reverse translation $`R M_w^\mu` has a standard filtration. Its character is

$$`\operatorname{ch} R M_w^\mu =
  \sum_{z W_\lambda^\circ\in W_\mu^\circ/W_\lambda^\circ}
     \operatorname{ch} M_{w z}^\lambda .`

Every displayed standard occurs once in every standard filtration. The quotient notation denotes cosets, without any normality assumption.
:::

:::proof "reverse_flag" (uses := "flag_hom, translation_adjunction, translated_standards, degree_one_orthogonality")
Reverse translation carries a standard flag to a standard flag by tensoring and projection. Test the multiplicity at a given source label by Hom to its costandard. Adjunction moves that costandard to its forward translate, so the answer is one precisely when the labels match on the target. Equality of target labels is indexed by $`W_\mu^\circ`, and equalities of source labels identify the right factors differing by $`W_\lambda^\circ`. This gives the asserted coset count.
:::

:::corollary "round_trip" (lean := "BGG.TranslationFiber.index, BGG.TranslationFiber.return_verma, BGG.TranslationFiber.round_trip, BGG.TranslationFiber.projected_round_trip") (uses := "reverse_flag")
In the central category of $`\mu` the character of $`F R Y` equals $`N\operatorname{ch}Y`. For arbitrary $`Y\in\mathcal O` the global statement is

$$`\operatorname{ch} T_\lambda^\mu T_\mu^\lambda Y
    = N\operatorname{ch}(\operatorname{pr}_\mu Y).`
:::

:::proof "round_trip" (uses := "translated_standards, central_triangular_basis")
Translate every standard in the reverse flag forward. All $`N` labels collapse to the same target label. Extend by the standard character basis. The global functor first projects to the prescribed source central character, so a summand of another character contributes zero.
:::

# 7.13. Example
%%%
tag := "book-7-13"
number := false
%%%

:::theorem "longest_translation" (lean := "BGG.TranslationRootCosetDominant.reverse_dominant_verma, BGG.TranslationRootCosetSingleWall.longest_product_projective, BGG.TranslationFiber.longest_projective_flags") (uses := "face_condition")
Suppose $`\lambda` is regular antidominant and $`\mu` antidominant. Write $`u` for the longest element of $`W_{[\lambda]}` and $`t` for the longest element of $`W_\mu^\circ`. Then

$$`R M_u^\mu\simeq P_{ut}^\lambda,\qquad
(P_{ut}^\lambda:M_z^\lambda)=
  \begin{cases}1&z\in uW_\mu^\circ,\\0&z\notin uW_\mu^\circ.\end{cases}`

The projective in the flag assertion has the same label $`ut` as in the isomorphism.
:::

:::proof "longest_translation" (uses := "projective_criterion, reverse_projective, reverse_flag, upper_survival")
The weight $`u\cdot\mu` is shifted dominant. Its standard is already its projective cover. Inside the stabilizer coset of $`u`, multiplication by the longest stabilizer element places the source on the required side of every collapsed wall. Apply the reverse-projective formula at this representative. Regularity makes the source stabilizer trivial, so the reverse flag has one term for each element of $`uW_\mu^\circ`.
:::

For integral regular $`\lambda` take $`\mu=-\rho`. The stabilizer is then all of $`W`, so $`ut=1`. The result recovers the large projective in Section 4.10.

# 7.14. Translation From a Wall
%%%
tag := "book-7-14"
number := false
%%%

Let $`\lambda` be regular antidominant. Suppose $`\mu` is antidominant and lies on just one wall in the indicated closed chamber. Write $`s` for its simple reflection in the integral Weyl group, and choose $`w` with $`\ell(ws)=\ell(w)+1` in that group. Thus $`w` is the surviving representative.

:::theorem "wall_verma" (lean := "BGG.TranslationRootCosetSingleWall.fiber_iff, BGG.TranslationRootCosetSingleWall.paired_isZero, BGG.TranslationRootCosetSingleWall.reverse_verma_sequence, BGG.TranslationRootCosetSingleWall.reverse_verma_head") (uses := "reverse_flag, upper_survival")
There is a nonsplit short exact sequence

$$`0\longrightarrow M_{ws}^\lambda\longrightarrow R M_w^\mu
  \longrightarrow M_w^\lambda\longrightarrow0.`

The middle term has simple head $`L_w^\lambda` and is indecomposable.
:::

:::proof "wall_verma" (uses := "flag_maximum, translation_adjunction, fiber_unique")
The fiber consists of $`w` and $`ws`. The larger highest weight belongs to the latter, so its standard embeds as the first flag term. By adjunction the only simple quotient of the middle term is $`L_w^\lambda`, with Hom dimension one. This forces the head assertion and prevents a direct-sum splitting.
:::

:::theorem "wall_simple" (lean := "BGG.TranslationRootCosetReverseSimple.head_and_socle, BGG.TranslationRootCosetSingleWall.reverse_simple_self_dual, BGG.TranslationRootCosetSingleWall.surviving_multiplicity_two, BGG.TranslationRootCosetSingleWall.paired_multiplicity_one, BGG.TranslationRootCosetSingleWall.other_factor_isZero") (uses := "wall_verma")
The module $`Z=R L_w^\mu` is self-dual and indecomposable. Its head and socle are both $`L_w^\lambda`, and

$$`[Z:L_w^\lambda]=2,\qquad [Z:L_{ws}^\lambda]=1 .`

Every other constituent with label $`v\cdot\lambda\ne w\cdot\lambda`, including the partner, is killed by $`F`. Equivalently $`vs\cdot\lambda<v\cdot\lambda` for those labels.
:::

:::proof "wall_simple" (uses := "translation_exact, duality_simple, round_trip, surviving_count")
Adjunction determines all maps to and from simples. These give the asserted head and socle. Duality commutes with translation, and a simple head rules out a nontrivial direct sum. The twofold character formula for $`FZ` gives multiplicity two at the survivor and excludes any other surviving label. The partner occurs at most once in the two-step standard flag above $`Z`. If its submodule mapped to zero in $`Z`, then $`Z` would be a quotient of $`M_w^\lambda`, which has the surviving label only once. Thus the image is nonzero and has the partner as a simple quotient.
:::

:::corollary "wall_ext" (lean := "BGG.TranslationRootCosetReverseSimple.extOne_equiv_radicalHom, BGG.TranslationWallExt.ext_subsingleton_of_compatible_forward_isZero, BGG.TranslationExercises.reverse_simple_le_twice") (uses := "wall_simple")
For any source simple $`S` killed by $`F`,

$$`\operatorname{Ext}^1_{\mathcal O}(L_w^\lambda,S)
 \simeq\operatorname{Hom}_{\mathcal O}(\operatorname{Rad} Z,S).`

For every source simple $`S` in the block one has $`[Z:S]\leq 2[M_{ws}^\lambda:S]`.
:::

:::proof "wall_ext" (uses := "translation_adjunction, linkage_embedding")
Hom and first Ext from $`Z` to a killed simple vanish by adjunction. Apply the long exact sequence to the head quotient of $`Z`. For the estimate, $`Z` is a quotient of the translated Verma and $`M_w^\lambda` embeds into its partner. Each of the two standard terms therefore contributes at most the partner's multiplicity.
:::

:::corollary "bottom_layers" (lean := "BGG.TranslationRootCosetSingleWall.bottom_extension, BGG.TranslationRootCosetSingleWall.bottom_three_layers") (uses := "wall_simple")
At the antidominant end $`w=1` the three nonzero radical layers of $`R L_1^\mu`, from the head downwards, are $`L_1^\lambda,L_s^\lambda,L_1^\lambda`.
:::

:::proof "bottom_layers" (uses := "simple_verma, bgg_criterion")
Here $`L_1^\mu=M_1^\mu` and $`L_1^\lambda=M_1^\lambda`. The kernel in the preceding Verma sequence is the radical, namely $`M_s^\lambda`. Only the bottom label can occur below $`s`. Its multiplicity in this kernel is one by subtraction from the two copies in the middle term. Thus the radical of the kernel is the simple bottom module. With antidominant indexing the surviving element is $`1`, while $`s` is killed.
:::

:::corollary "wall_support" (lean := "BGG.WallCrossingSimpleSupport.support, BGG.TranslationSingleWall.nonzero_iff_length_decreases, BGG.TranslationSimpleWallCrossing.exists_mono_epi") (uses := "wall_simple")
In the dominant integral indexing of Chapter 6, put $`d\in P^+` and $`\ell(vs)=\ell(v)+1`. The wall crossing of $`L(vs\cdot d)` contains that simple as a submodule and as a quotient. Any constituent $`L(t\cdot d)` either has $`t=v` or satisfies $`\ell(t)>\ell(v)`.
:::

:::proof "wall_support" (uses := "dominant_bruhat")
In this indexing it is the longer element $`vs` which survives. The two standards over the wall bound the support of the crossing. Their composition factors have Weyl labels above $`v` in Bruhat order. Equality of lengths on that interval forces equality of labels.
:::

# 7.15. Wall-Crossing Functors
%%%
tag := "book-7-15"
number := false
%%%

:::definition "wall_crossing" (lean := "BGG.TranslationRootCosetSingleWall.wallCrossing, BGG.TranslationShuffling.globalCrossing, BGG.TranslationRootCosetSingleWall.wall_verma_character") (uses := "translation, wall_verma")
Write $`\Theta_s=R F` for crossing the wall. It is an exact self-adjoint endofunctor. On standards the character rule is $`[\Theta_s M_w^\lambda]=[M_w^\lambda]+[M_{ws}^\lambda]`.
:::

:::theorem "wall_independence" (lean := "BGG.TranslationComposition.block_change_target, BGG.TranslationComposition.wall_independence, BGG.TranslationComposition.joint_wall_independence") (uses := "wall_crossing")
For a regular antidominant source, two compatible antidominant targets on the same single wall in its closed chamber yield naturally isomorphic crossing functors. This holds on the central category, on its joint block and for the global endofunctors of $`\mathcal O`.
:::

:::proof "wall_independence" (uses := "translation_transitivity, facet_equivalence, translation_adjunction")
Let $`E` be the equivalence from the first wall category to the second. Natural transitivity identifies the second forward translation with $`E F`. Uniqueness of right adjoints identifies its reverse with $`R E^{-1}`. Contract the middle equivalence in the composite. The construction respects the joint summands. Inserting projection and inclusion gives the global comparison.
:::

:::definition "shuffle" (lean := "BGG.TranslationShuffling.unit_is_adjoint, BGG.TranslationShuffling.shuffle, BGG.TranslationShuffling.sequence, BGG.TranslationShuffling.globalShuffle, BGG.TranslationShuffling.global_sequence") (uses := "wall_crossing")
The identity on $`F X` corresponds under adjunction to the unit $`\eta_X:X\to\Theta_s X`. The shuffling functor is the cokernel, so

$$`X\xrightarrow{\eta_X}\Theta_s X\longrightarrow\operatorname{Sh}_s X
  \longrightarrow0`

is exact. There is no initial zero in this display.
:::

:::corollary "rank_one_shuffle" (lean := "BGG.TranslationShuffling.unit_zero_iff, BGG.Sl2.Translation.upper_unit_not_mono, BGG.Sl2.Translation.wall_and_shuffle") (uses := "shuffle")
In rank one put $`a=-m-2` with $`m\in\mathbb N`. On $`M(m),M(a)=L(a),L(m)` respectively, the two functors give

$$`\begin{array}{c|ccc}
 & M(m)&L(a)&L(m)\\ \hline
\Theta_s & P(a)&P(a)&0\\
\operatorname{Sh}_s & L(a)&DM(m)&0
\end{array}`
:::

:::proof "rank_one_shuffle" (uses := "rank_one_wall, sl2_regular_cover")
Translation onto the wall sends the first two objects to its simple standard and kills the last. Translation back gives the large projective. The unit is nonzero on each surviving object since it corresponds to an identity. On $`M(m)` its image is the standard submodule of $`P(a)` and on $`L(a)` it is the simple socle. The respective quotients are $`L(a)` and $`DM(m)`. The killed nonzero simple has zero unit, which gives the failure of injectivity.
:::

# 7.16. Self-Dual Projectives
%%%
tag := "book-7-16"
number := false
%%%

We now allow an arbitrary antidominant weight $`a`. Neither regularity nor integrality in the ambient root system will be imposed on the final result.

:::lemma_ "bottom_once" (lean := "BGG.TranslationRootCosetSingleWall.exists_compatible_target, BGG.TranslationRootCosetSingleWall.neighbor_multiplicity_eq, BGG.TranslationRootCosetSingleWall.regular_antidominant_multiplicity_one") (uses := "antidominance")
If $`a` is regular, then $`[M(w\cdot a):L(a)]=1` for every $`w\in W_{[a]}`.
:::

:::proof "bottom_once" (uses := "wall_verma, surviving_count, round_trip")
For each simple reflection of the integral subsystem choose a compatible target on its wall and on no other. This uses a weight pairing to one with the chosen coroot and a sufficiently large integral displacement parallel to the wall. The bottom simple survives. The two standards indexed by $`v` and $`vs` translate to the same standard, so their multiplicities at the bottom agree by the surviving multiplicity formula. Equivalently compute the sum of those two multiplicities by translation back. Connect $`w` to $`1` by a word in the integral simple reflections. At $`1` the assertion follows from the simple top.
:::

:::theorem "arbitrary_antidominant_flag" (lean := "BGG.TranslationRootCosetSingleWall.exists_regular_antidominant_source, BGG.TranslationRootCosetSingleWall.antidominant_multiplicity_one, BGG.TranslationRootCosetSingleWall.antidominant_projective_flag") (uses := "antidominance, proj_verma_flag")
For any antidominant $`a` and any $`\nu` one has

$$`(P(a):M(\nu))=[M(\nu):L(a)]
 =\begin{cases}
 1 & \nu\in W_{[a]}\cdot a,\\
 0 & \text{otherwise}.
 \end{cases}`

The factors of the standard flag are indexed by distinct weights, including on singular faces.
:::

:::proof "arbitrary_antidominant_flag" (uses := "bottom_once, surviving_count, translated_standards, proj_reciprocity, actual_blocks")
Choose a compatible regular antidominant source by moving sufficiently far into the chamber. Translate to $`a`. The bottom simple survives and the standards specialize to all the desired standards, preserving the bottom multiplicity. Outside the joint block that multiplicity is zero. Apply BGG reciprocity. This is the general multiplicity-one assertion used in the length calculation of Section 5.3.
:::

:::lemma_ "wall_chain" (lean := "BGG.TranslationRootCosetSingleWall.wallChain_of_word, BGG.TranslationRootCosetSingleWall.wallChain_flag_pos, BGG.TranslationRootCosetSingleWall.wallChain_cover_injective") (uses := "wall_crossing")
For regular antidominant $`a` there are objects $`Y\subseteq X` with $`X` projective and standard-filtered, $`Y` self-dual, and $`[Y:L(a)]=[X:L(a)]`. They can be chosen with $`M(a)` occurring in a standard flag of $`X`. Consequently $`P(a)` is injective.
:::

:::proof "wall_chain" (uses := "bottom_once, simple_verma, dominant_projective, flag_hom")
Start with the embedding of $`L(a)` into the dominant standard. Apply a sequence of wall crossings whose product takes the dominant label to the bottom. Each crossing doubles the list of standard characters, preserving projectivity on the larger object and self-duality on the smaller. Both lists have equal length, so the bottom multiplicities agree by the preceding calculation. The prescribed path ensures that the larger flag contains $`M(a)`.

Since $`DM(a)=L(a)`, there is a surjection $`X\to L(a)`. Its restriction to $`Y` is nonzero, for otherwise the quotient $`X/Y` would contain $`L(a)`. Lift the map on $`X` through $`P(a)` by projectivity. The induced map $`Y\to P(a)` surjects by essentiality of the cover. Dualizing embeds $`DP(a)` in $`Y` and hence in $`X`. This injective subobject splits off the projective $`X`. Its dual $`P(a)` is injective.
:::

:::theorem "self_dual_cover" (lean := "BGG.TranslationRootCosetSingleWall.antidominant_cover_injective, BGG.TranslationRootCosetSingleWall.antidominant_cover_self_dual, BGG.TranslationRootCosetSingleWall.projective_self_dual_iff") (uses := "proj_simple_cover, duality_restricted")
A projective cover $`P(\lambda)` is self-dual exactly when $`\lambda` is antidominant.
:::

:::proof "self_dual_cover" (uses := "wall_chain, projective_socle, translation_exact, upper_survival, injective_hulls")
The regular case gives an injective cover. Translate it to a possibly singular antidominant label. The resulting object is projective and injective by exact biadjunction, and it surjects onto the surviving bottom simple. Its projective cover splits off, hence is injective. This indecomposable injective has only the bottom simple as a possible socle, so it is the injective hull of that simple, the dual of the cover. The converse follows from the socle calculation in Section 4.8.
:::

:::corollary "a2_wall_words" (lean := "BGG.TranslationWallWord.word_vermaFlag_length, BGG.TranslationWallWord.word_kills_dominant, BGG.Examples.Sl3.two_wall_words_antidominantSimple_flags, BGG.Examples.Sl3.dominantWallWord_projective_sum, BGG.Examples.Sl3.wall_word_comparison") (uses := "wall_crossing")
In type $`A_2` let $`d\in P^+`, $`a=w_0\cdot d`, and take the crossing word $`iji` for $`\{i,j\}=\{1,2\}` in the dominant indexing. Applied to $`M(d)` it gives $`P(a)\oplus P(s_i\cdot d)`. Both the image of $`M(d)` and that of $`L(a)` have eight standard factors. The image of $`L(d)` is zero.
:::

:::proof "a2_wall_words" (uses := "arbitrary_antidominant_flag, a2_layers, upper_survival")
Starting at the identity, replace each Weyl label $`v` by $`v,vs` at the next letter $`s`. The eight labels consist of all six elements plus another $`1` and $`s_i`. Reciprocity identifies these last two terms with the flag of the extra projective. Starting at the opposite end gives a flag of the same length since the bottom simple is a Verma. The dominant simple is killed at the very first wall. Thus the eight-term assertion on the dominant side must use the dominant standard.
:::
