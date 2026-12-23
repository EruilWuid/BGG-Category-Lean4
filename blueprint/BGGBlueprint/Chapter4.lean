import Verso
import VersoManual
import VersoBlueprint
import BGG.CategoryO.AntidominantEndomorphism
import BGG.CategoryO.AntidominantProjectiveDuality
import BGG.CategoryO.BlockOrthogonality
import BGG.CategoryO.ExtOneBlockLinkage
import BGG.CategoryO.ProjectiveSelfDualConverse
import BGG.CategoryO.ProjectiveSocleSum
import BGG.CategoryO.StroppelSocle
import BGG.Enveloping.EssentialPrincipalIdeal
import BGG.Enveloping.NilpotentOre
import BGG.Enveloping.NoetherianIntersection
import BGG.Examples.Sl3.NonSimpleRootExample
import BGG.Examples.Sl3.PrincipalCharacters
import BGG.Examples.Sl3.RankTwoProducts
import BGG.Examples.Sl3.RankTwoWall
import BGG.Examples.Sl3.SingularBetaCharacters
import BGG.Examples.Sl3.SingularCharacters
import BGG.Examples.Sl3.UniformGammaElement
import BGG.Examples.TypeD4.GeneratorActions
import BGG.Examples.TypeD4.InfiniteSubmodules
import BGG.Verma.AntidominantIntegralFlag
import BGG.Verma.DominantRootCoset
import BGG.Verma.Hom
import BGG.Verma.HomDimension
import BGG.Verma.IntegralReflection
import BGG.Verma.IntegralRootEmbedding
import BGG.Verma.OrbitSimplicity
import BGG.Verma.RaisingMatrix
import BGG.Verma.ReflectionDichotomy
import BGG.Verma.ReflectionTransfer
import BGG.Verma.RootCosetSocle
import BGG.Verma.RootEmbeddingDensity
import BGG.Verma.RootOrderEmbedding
import BGG.Verma.RootWallDensity
import BGG.Verma.ShapovalovElement
import BGG.Verma.ShapovalovElementExistence
import BGG.Verma.ShapovalovElementOrder
import BGG.Verma.ShapovalovElementPolynomial
import BGG.Verma.ShapovalovElementRootStep
import BGG.Verma.ShapovalovElementTransfer
import BGG.Verma.ShapovalovElementUniqueness
import BGG.Verma.ShiftedDominantEmbeddings
import BGG.Verma.SimplicityCriterion
import BGG.Verma.Socle
import BGG.Verma.SocleIdentification
import BGG.Verma.VermaSubmoduleFiniteness
import BGG.Weight.IntegralSimpleSigns

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.numbering "global"
set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.externalCode.strictResolve true
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

#doc (Manual) "Chapter 4. Highest Weight Modules I" =>
%%%
tag := "book-chapter-4"
number := false
htmlSplit := .never
file := "chapter-4"
%%%

A Verma module is cyclic at the top and has only one simple submodule at the bottom. Between these extremes its lattice of submodules can be large. This chapter separates three questions. When is a map between Verma modules injective? When does a map exist? Can we choose its singular vector uniformly as the highest weight varies?

In this chapter $`\leq` on weights is the ordinary root order. A positive root need not be simple. We use $`s_\alpha\cdot\lambda=\lambda-\langle\lambda+\rho,\alpha^\vee\rangle\alpha`.

# 4.1. Simple Submodules of Verma Modules
%%%
tag := "book-4-1"
number := false
%%%

:::lemma_ "essential_principal" (lean := "BGG.Enveloping.principal_essential, BGG.Enveloping.left_submodule_inf_ne_bot")
Let $`R` be left noetherian and suppose right multiplication by $`x` is injective. The left ideal $`Rx` meets every nonzero left ideal. In particular any two nonzero left ideals of a left noetherian domain meet nontrivially.
:::

:::proof "essential_principal"
If $`J\cap Rx=0`, the map $`(a,b)\mapsto a+bx` embeds $`J\oplus R` into $`R`. Iterating the embedding gives independent copies of $`J` in the regular module. If $`J` were nonzero the increasing sequence of finite partial sums would contradict noetherianity. For the last assertion choose any nonzero $`x` in the other ideal.
:::

:::theorem "verma_socle" (lean := "BGG.Verma.submodule_inf_ne_bot, BGG.Verma.exists_least_simple_submodule") (uses := "verma_module")
The socle of $`M(\lambda)` is simple. It is contained in every nonzero submodule.
:::

:::proof "verma_socle" (uses := "verma_negative_realization, pbw_domain, pbw_noetherian, essential_principal, center_category_o_finite_length")
Choose a simple submodule by the descending chain condition. Under the negative PBW coordinates it and every other nonzero submodule are nonzero left ideals of $`U^-`. Their intersection is nonzero and so contains the entire simple submodule.
:::

:::corollary "nondegenerate_submodule" (lean := "BGG.Verma.submodule_simple_of_nondegenerate, BGG.Verma.injective_of_surjective_from_verma_submodule") (uses := "contravariant_form, verma_socle")
If a nonzero submodule $`X\subseteq M(\lambda)` admits a nondegenerate contravariant form, then $`X` is this simple socle.
:::

:::proof "nondegenerate_submodule" (uses := "simple_socle_verma, common_left_multiple, duality_simple")
The form pairs $`X` with the simple socle, yielding a nonzero map to its restricted dual. Thus $`X` surjects onto a simple Verma module by Section 4.2. Such a map is injective. Indeed, if a nonzero kernel vector and a vector with nonzero image are written in negative PBW coordinates, a common nonzero left multiple of those coordinates would give a nonzero negative operator killing a nonzero vector in a free rank-one module over a domain. This is impossible.
:::

# 4.2. Homomorphisms Between Verma Modules
%%%
tag := "book-4-2"
number := false
%%%

:::definition "linkage_embedding" (lean := "BGG.Verma.Embeds")
Write $`M(\mu)\hookrightarrow M(\lambda)` when there exists an injective $`U(\mathfrak g)`-linear map between these actual Verma modules.
:::

:::theorem "verma_nonzero_maps_injective" (lean := "BGG.Verma.hom_injective") (uses := "verma_module")
Every nonzero $`U(\mathfrak g)`-linear map
$`M(\nu)\to M(\lambda)` is injective.
:::

:::proof "verma_nonzero_maps_injective" (uses := "verma_negative_realization, pbw_domain")
Such a map is determined by the image of $`v_\nu`. Nonvanishing means
that this image is nonzero. In negative PBW coordinates, write it as
$`u v_\lambda` with $`u\ne0` in $`U(\mathfrak n^-)`.
The map sends $`a v_\nu` to $`a u v_\lambda`. Since
$`U(\mathfrak n^-)` has no zero divisors, $`au=0` implies $`a=0`.
The negative realizations of source and target now give injectivity.
:::

:::theorem "hom_dimension" (lean := "BGG.Verma.hom_eq_scalar_of_ne_zero, BGG.Verma.finrank_hom_le_one, BGG.Verma.range_eq_of_verma_homs") (uses := "linkage_embedding")
The dimension of $`\operatorname{Hom}(M(\mu),M(\lambda))` is at most one. Two nonzero maps have the same image.
:::

:::proof "hom_dimension" (uses := "verma_socle, verma_nonzero_maps_injective, simple_classification")
Both maps carry the simple socle of the source isomorphically to the simple socle of the target. Their restrictions are proportional since a simple highest-weight module has scalar endomorphisms. Subtract the corresponding multiple. The difference has a nonzero kernel, so it must vanish.
:::

:::corollary "simple_socle_verma" (lean := "BGG.Verma.simple_submodule_is_verma") (uses := "verma_socle")
The simple submodule of $`M(\lambda)` is itself a Verma module.
:::

:::proof "simple_socle_verma" (uses := "simple_classification, verma_nonzero_maps_injective")
A maximal vector in the simple submodule gives a surjection from a Verma module. Compose with inclusion in $`M(\lambda)`. This nonzero map is injective, so the surjection is an isomorphism.
:::

# 4.3. Special Case: Dominant Integral Weights
%%%
tag := "book-4-3"
number := false
%%%

:::theorem "reduced_embeddings" (lean := "BGG.Verma.ShiftedDominantEmbeddings.reduced_step_coroot, BGG.Verma.ShiftedDominantEmbeddings.reduced_step_embeds, BGG.Verma.ShiftedDominantEmbeddings.reduced_word_embeds, BGG.Verma.ShiftedDominantEmbeddings.reduced_step_proper") (uses := "dot_action, weyl_length")
Suppose $`\lambda+\rho\in P^+`. Along a reduced expression $`w=s_{i_m}\cdots s_{i_1}`, the weights $`\lambda_j=s_{i_j}\cdots s_{i_1}\cdot\lambda` give a chain

$$`M(w\cdot\lambda)\hookrightarrow M(\lambda_{m-1})\hookrightarrow\cdots\hookrightarrow M(\lambda).`

Each inclusion is proper when $`\lambda` itself is dominant integral.
:::

:::proof "reduced_embeddings" (uses := "weyl_descent, singular_power, verma_nonzero_maps_injective")
At each step the inverse prefix sends the next simple root to a positive root. The shifted coroot value is the pairing of $`\lambda+\rho` with the corresponding positive coroot. If it is zero, the label is unchanged. For a positive value the singular power gives the embedding. All these pairings are positive when $`\lambda` is dominant integral, and distinct top weights rule out a surjective embedding.
:::

:::corollary "longest_socle" (lean := "BGG.Verma.ShiftedDominantEmbeddings.longest_socle, BGG.Verma.ShiftedDominantEmbeddings.longest_antidominant") (uses := "reduced_embeddings")
For $`\lambda+\rho\in P^+` the simple socle of $`M(\lambda)` is $`M(w_0\cdot\lambda)`.
:::

:::proof "longest_socle" (uses := "orbit_extrema, integral_orbit, verma_socle")
The longest element takes every positive root to a negative root, so the resulting label is antidominant. Its Verma is simple. The preceding theorem embeds it and the socle is unique.
:::

In type $`A_2` put $`s=s_\alpha`, $`t=s_\beta` and $`\gamma=\alpha+\beta`. Starting at $`s\cdot\lambda` the desired next reflection can be $`s_\gamma`, giving $`st\cdot\lambda` since $`s_\gamma s=st`. For a regular label no simple reflection performs this move in one step. Section 4.6 returns to this example.

# 4.4. Simplicity Criterion: Integral Case
%%%
tag := "book-4-4"
number := false
%%%

:::theorem "integral_simplicity" (lean := "BGG.Verma.simple_of_dot_minimal, BGG.Weight.antidominant_iff_simple_nonpos, BGG.Verma.not_simple_of_positive_wall") (uses := "antidominance")
At an integral highest weight $`\lambda`, $`M(\lambda)` is simple exactly when every simple coroot has nonpositive shifted value.
:::

:::proof "integral_simplicity" (uses := "orbit_extrema, singular_power, integral_orbit")
If a shifted simple coroot value is positive, the corresponding singular power generates a proper nonzero submodule. If all values are nonpositive the label is least in its orbit and no lower composition factor is possible.
:::

:::corollary "integral_projective_socle" (lean := "BGG.ProjectiveAntidominantSocle.integral_socle_direct_sum") (uses := "integral_simplicity, proj_simple_cover")
For integral antidominant $`a`, every simple summand of the socle of $`P(w\cdot a)` is isomorphic to $`L(a)`. The socle is a finite nonzero direct sum of these copies.
:::

:::proof "integral_projective_socle" (uses := "proj_all_flags, simple_socle_verma, center_category_o_finite_length")
A simple submodule meets a first nonzero stage of a Verma flag, and hence embeds in its quotient by the preceding stage. This identifies the simple as a simple Verma in the same integral central character. Only the antidominant label can occur. Finite length gives existence and finiteness of the sum.
:::

# 4.5. Existence of Embeddings: Preliminaries
%%%
tag := "book-4-5"
number := false
%%%

:::lemma_ "nilpotent_ore" (lean := "BGG.Enveloping.nilpotent_ore, BGG.Enveloping.pow_mul_right_divisible_of_inner_ad")
For a nilpotent Lie algebra $`\mathfrak a`, $`x\in\mathfrak a`, $`u\in U(\mathfrak a)` and $`n\geq0`, there exist $`t\geq n` and $`v\in U(\mathfrak a)` with $`x^tu=vx^n`.
:::

:::proof "nilpotent_ore" (uses := "power_commutator")
The adjoint action of $`x` kills each Lie generator after finitely many iterations. The product rule for derivations extends this local nilpotence to $`u`. If $`(\operatorname{ad}x)^q u=0`, expand $`x^tu` with $`t\geq n+q`. Every surviving summand has at least $`n` copies of $`x` on the right.
:::

:::theorem "reflection_transfer" (lean := "BGG.Verma.reflection_dichotomy, BGG.Verma.exists_reflection_transfer, BGG.Verma.embeds_simpleDot_transfer") (uses := "linkage_embedding, dot_action")
Let $`s=s_i` and suppose $`n=(\lambda+\rho)(h_i)\in\mathbb Z`. Given embeddings $`M(s\cdot\mu)\hookrightarrow M(\mu)\hookrightarrow M(\lambda)`, one has

$$`\begin{aligned}
n\leq0&\ \Longrightarrow\ M(\lambda)\hookrightarrow M(s\cdot\lambda),\\
n>0&\ \Longrightarrow\ M(s\cdot\mu)\hookrightarrow M(s\cdot\lambda)\hookrightarrow M(\lambda).
\end{aligned}`
:::

:::proof "reflection_transfer" (uses := "linkage_simple_positive, linkage_simple_negative, nilpotent_ore, root_primitivity")
The first embedding condition forces $`m=(\mu+\rho)(h_i)` to be a nonnegative integer by the root order. The nonpositive target case follows immediately by reversing the reflection. In the positive case write the image of the second generator as $`uv_\lambda`. A large power of $`f_i` moves this vector into $`U^- f_i^n v_\lambda`. Apply $`e_i` repeatedly to descend to the $`m`th power. The intervening raising coefficients do not vanish because the first possible stop is precisely $`m`. The resulting singular vector therefore belongs to the reflected target, as required. The case $`m=0` gives the same conclusion for the original vector.
:::

# 4.6. Existence of Embeddings: Integral Case
%%%
tag := "book-4-6"
number := false
%%%

:::theorem "integral_root_embedding" (lean := "BGG.Verma.embeds_integral_root_pair, BGG.Verma.embeds_positive_root_of_weightLE") (uses := "linkage_embedding, weight_order")
Suppose $`\lambda` is integral and $`\alpha` is a positive root. If $`s_\alpha\cdot\lambda\leq\lambda`, then $`M(s_\alpha\cdot\lambda)\hookrightarrow M(\lambda)`.
:::

:::proof "integral_root_embedding" (uses := "reflection_transfer, simple_positivity, reduced_embeddings")
Induct upwards on the source $`\mu=s_\alpha\cdot\lambda` in its finite dot orbit. Equality gives the identity. If the source is already maximal, the assumed order forces equality. Otherwise choose a simple reflection $`s_i` increasing $`\mu`. If $`\alpha=\alpha_i` the singular power suffices. In the remaining case $`s_i\alpha` is positive and the transformed difference is the same nonnegative multiple of that root. Apply the induction hypothesis to the higher source. If the transformed target lies below $`\lambda`, compose the inclusions. If it lies above, use reflection transfer to return to the original pair.
:::

:::corollary "nonsimple_a2" (lean := "BGG.Examples.Sl3.nonsimple_embedding_through_alpha, BGG.Examples.Sl3.embedding_chain_through_beta, BGG.Examples.Sl3.no_simple_step_through_alpha") (uses := "integral_root_embedding")
In the example of Section 4.3 both $`M(s\cdot\lambda)` and $`M(t\cdot\lambda)` contain the Verma labelled by $`st\cdot\lambda`. For dominant integral $`\lambda`, the inclusion through the first label is not a single simple-reflection step.
:::

:::proof "nonsimple_a2"
The shifted $`\gamma`-pairing at $`s\cdot\lambda` is the shifted $`\beta`-pairing at $`\lambda` and is positive. Use the root embedding theorem with $`\gamma`. The route through $`t` consists of simple steps. Regularity makes the labels distinct, and $`s_\gamma` is neither simple reflection.
:::

# 4.7. Existence of Embeddings: General Case
%%%
tag := "book-4-7"
number := false
%%%

:::lemma_ "root_primitivity" (lean := "BGG.Verma.lattice_coordinate, BGG.Verma.primitive_root, BGG.Verma.wall_of_reflection_le") (uses := "integral_lattice, weight_order")
If $`c\alpha\in Q` for a root $`\alpha` and $`c\in k`, then $`c` is integral. For $`\alpha>0` the condition $`s_\alpha\cdot\lambda\leq\lambda` therefore forces $`(\lambda+\rho)(h_\alpha)\in\mathbb N`, even when $`\lambda` has nonintegral coordinates.
:::

:::proof "root_primitivity"
For a simple root read its own coordinate in the simple-root basis. All root-lattice coordinates are integers. Transport the assertion through reflections, which preserve the lattice and carry every root to a simple root after a suitable sequence. In the order comparison the difference is a scalar multiple of a positive root. A negative scalar would give the reverse inequality as well and hence equality, which forces the scalar to vanish.
:::

:::lemma_ "raising_matrix" (lean := "BGG.Verma.raisingMatrix, BGG.Verma.raisingMatrix_kernel_iff, BGG.Verma.raisingMatrix_kernel_of_embeds, BGG.Verma.embeds_of_raisingMatrix_kernel") (uses := "verma_weight_basis")
Fix a deficit $`\nu`. In PBW coordinates the simultaneous action of the simple raising operators on $`M(\lambda)_{\lambda-\nu}` is represented by a finite matrix with polynomial entries in $`\lambda`. An embedding of $`M(\lambda-\nu)` exists exactly when its specialized kernel is nonzero.
:::

:::proof "raising_matrix" (uses := "verma_universal_property, verma_nonzero_maps_injective")
Move each raising generator through a negative word and keep the surviving Cartan factors as polynomial variables. Their evaluation gives the action on the chosen weight space. Finitely many words occur at each fixed deficit and there are finitely many simple roots. A nonzero kernel vector is a maximal vector. Conversely a Verma embedding sends the highest vector into this kernel.
:::

:::theorem "root_embedding" (lean := "BGG.Verma.polynomial_matrix_kernel_on_root_wall, BGG.Verma.embeds_positive_root, BGG.Verma.reflected_embedding_iff") (uses := "linkage_embedding")
For any positive root $`\alpha` and any weight $`\lambda`,

$$`M(s_\alpha\cdot\lambda)\hookrightarrow M(\lambda)
\quad\Longleftrightarrow\quad s_\alpha\cdot\lambda\leq\lambda .`
:::

:::proof "root_embedding" (uses := "integral_root_embedding, root_primitivity, raising_matrix")
An embedding implies the weight inequality. Conversely set $`r=(\lambda+\rho)(h_\alpha)\in\mathbb N`. For $`r=0` take the identity. For fixed $`r>0` the existence of a kernel on the wall is expressed by vanishing of maximal minors of the raising matrix at deficit $`r\alpha`. The integral points on the wall are Zariski dense. Indeed, move the root to a simple root, fix its coordinate, and vary the other integral coordinates independently. The integral case makes all these minors vanish, so they vanish on the entire wall. This proves existence with no global integrality assumption.
:::

:::theorem "integral_dominant_embeddings" (lean := "BGG.Verma.embeds_dominant_rootCosetStabilizer_orbit, BGG.Verma.embeds_dominant_rootCoset_orbit") (uses := "integral_shifted_dominance, integral_coset_stabilizer, verma_module")
If $`\lambda` is shifted dominant and $`w\in W_{[\lambda]}`, then
$$`M(w\mathbin{\cdot}\lambda)\hookrightarrow M(\lambda).`
:::

:::proof "integral_dominant_embeddings" (uses := "integral_stabilizer_theorem, integral_rho_shift, linkage_embeds")
Use the stabilizer equality and the shift lemma to regard $`w` as an element
of the integral reflection group for $`\lambda+\rho`. Shifted dominance
makes all its positive integral-root coroot values nonnegative integers.
The dominant integral-subsystem argument expresses the orbit descent as
a chain of positive integral reflection steps. Each step gives a Verma
embedding, and their composite gives the asserted map. The stabilizer equality and shift lemma of Section 3.4 identify the unshifted coset
stabilizer with the shifted integral reflection group used in this argument.
:::

# 4.8. Simplicity Criterion: General Case
%%%
tag := "book-4-8"
number := false
%%%

:::theorem "simple_verma" (lean := "BGG.Verma.simple_iff_no_positive_wall, BGG.Verma.existsUnique_simple_in_joint_fiber") (uses := "antidominance")
For any highest weight $`\lambda`, the Verma module $`M(\lambda)` is simple exactly when $`\lambda` is antidominant. In a nonempty simultaneous central and root-coset fiber exactly one label gives a simple Verma.
:::

:::proof "simple_verma" (uses := "root_embedding, orbit_extrema, center_character_orbits, coset_decomposition")
A strictly positive integral shifted pairing gives a proper Verma embedding. In the absence of such a pairing the label is the least one in its integral orbit. Every composition factor is in that orbit and below the label. The top occurs once, leaving a simple module.
:::

:::corollary "projective_socle" (lean := "BGG.ProjectiveAntidominantSocle.socle_direct_sum, BGG.ProjectiveSelfDualConverse.antidominant_of_self_dual") (uses := "simple_verma")
For antidominant $`a` and $`\mu\in W_{[a]}\cdot a`, the socle of $`P(\mu)` is a nonempty finite direct sum of copies of $`L(a)`. Thus $`P(\mu)\simeq DP(\mu)` implies $`\mu=a`.
:::

:::proof "projective_socle" (uses := "proj_all_flags, cover_flag_shape, simple_socle_verma, injective_hulls")
Every flag label lies in the same central character and root coset as $`\mu`. A simple submodule embeds into some Verma factor, whose unique simple submodule must be the one labelled by $`a`. Dualizing the head of a self-dual projective produces a socle copy of $`L(\mu)`, so $`\mu=a`. Section 7.16 gives the converse.
:::

:::theorem "stroppel_socle" (lean := "BGG.SocleCount.multiplicity, BGG.SocleCount.stroppel") (uses := "projective_socle, proj_reciprocity")
Suppose in addition that $`a` is integral. Let $`d` be the shifted dominant label in the orbit. Then

$$`\operatorname{Soc} P(\mu)\simeq L(a)^{\oplus r},\qquad
r=(P(\mu):M(d))=[M(d):L(\mu)] .`
:::

This refinement is cited in the discussion of Section 4.8. The argument in {ref "appendix-e"}[Appendix E] computes the number of copies by extending maps from the simple socle of a dominant Verma.

# 4.9. Blocks of O Revisited
%%%
tag := "book-4-9"
number := false
%%%

:::theorem "actual_blocks" (lean := "BGG.ExtOneBlockLinkage.linked_iff_central_and_coset, BGG.ExtOneBlockLinkage.existsUnique_antidominant, BGG.Verma.central_and_coset_eq_iff_stabilizer_dot") (uses := "extension_linkage")
Two simple labels $`\lambda,\mu` are in the same block if and only if

$$`\chi_\lambda=\chi_\mu\quad\text{and}\quad\lambda-\mu\in Q.`

Equivalently, $`\lambda\in W_{[\mu]}\cdot\mu`. The blocks are parametrized by antidominant weights.
:::

:::proof "actual_blocks" (uses := "joint_decomposition, simple_socle_verma, simple_verma, orbit_extrema")
Different simultaneous summands split extensions, which proves necessity. For sufficiency, both Verma modules have the same simple socle. Each Verma is indecomposable and connects its head to that socle. This connects the two heads through a common label. The orbit description follows from the affine identity for the dot action, and each orbit has one least label.
:::

:::corollary "block_orthogonality" (lean := "BGG.ContravariantForm.block_orthogonal, BGG.ContravariantForm.coset_orthogonal, BGG.ContravariantForm.block_restriction_nondegenerate") (uses := "actual_blocks, contravariant_form")
Distinct block summands are orthogonal for any contravariant form. The restriction of a nondegenerate form to each block summand is nondegenerate.
:::

:::proof "block_orthogonality" (uses := "contravariant_orthogonality")
Different central characters are already orthogonal. For equal central characters in distinct blocks no two vectors in the respective weight decompositions have the same weight. Orthogonality therefore holds term by term. A vector in the radical of a restriction is consequently orthogonal to the entire object.
:::

# 4.10. Example: Antidominant Projectives
%%%
tag := "book-4-10"
number := false
%%%

Assume $`d+\rho\in P^+` and put $`a=w_0\cdot d`. The shifted dominant label $`d` and the antidominant label $`a` can have nontrivial stabilizer. In counting the standard factors we count distinct weights, even when several Weyl elements give the same one.

:::theorem "integral_big_projective" (lean := "BGG.Verma.antidominantIntegral_projective_flag, BGG.Verma.antidominantIntegral_multiplicity_eq_one, BGG.AntidominantProjectiveDuality.self_dual_of_integral_antidominant") (uses := "integral_simplicity, proj_simple_cover")
The projective cover $`P(a)` is self-dual and is an injective hull of $`L(a)`. Each distinct $`M(w\cdot d)` occurs exactly once in a standard flag of $`P(a)`, and there are no other factors. In particular $`[M(w\cdot d):L(a)]=1`.
:::

:::proof "integral_big_projective" (uses := "projective_finite_tensor, proj_tensor_flag, proj_reciprocity, simple_verma, injective_hulls")
Start at $`M(-\rho)`, which is simple, projective and self-dual. Tensor with $`L(d+\rho)` and keep the generalized central summand of $`d`. The surviving factors are precisely the translates of the extremal weights of the finite module, each of multiplicity one. The lowest extremal weight supplies a quotient $`M(a)=L(a)`. Projectivity splits off its cover. Every Verma factor in the block already contains $`L(a)` in its socle, so reciprocity forces the cover to use all those factors. The tensor summand equals the cover. Being a summand of an injective it is injective, and its simple socle identifies it with $`Q(a)`.
:::

:::corollary "big_end_dimension" (lean := "BGG.AntidominantEndomorphism.finrank_end_eq_card_orbit, BGG.AntidominantEndomorphism.finrank_end_regular") (uses := "integral_big_projective")
The endomorphism algebra of $`P(a)` has dimension $`|W\cdot a|`. At a regular integral weight the dimension is $`|W|`.
:::

:::proof "big_end_dimension" (uses := "proj_hom_multiplicity")
Count $`L(a)` in the flag. Each of the distinct factors contributes exactly one. Apply the projective Hom formula to $`P(a)` itself.
:::

# 4.11. Application to $`\mathfrak{sl}_3(\mathbb C)`
%%%
tag := "book-4-11"
number := false
%%%

Take $`\mathfrak g=\mathfrak{sl}_3(\mathbb C)` with simple reflections $`s,t` and antidominant integral label $`a`. The longest Weyl element has length three.

:::theorem "a2_short_labels" (lean := "BGG.Examples.Sl3.simple_character_table, BGG.Examples.Sl3.verma_simple_character_expansion") (uses := "integral_big_projective")
For a regular $`a` the two neighbors of the bottom label satisfy

$$`\operatorname{ch} L(s\cdot a)=\operatorname{ch}M(s\cdot a)-\operatorname{ch}M(a)`

and the analogous formula for $`t`.
:::

:::proof "a2_short_labels" (uses := "integral_block, simple_verma")
The only linked label strictly below a simple neighbor is $`a`. The head occurs once and so does the socle label by the preceding theorem. Their contributions exhaust the possible factors. Section 5.4 gives the rest of the table.
:::

:::theorem "a2_singular" (lean := "BGG.Examples.Sl3.singularMultiplicity_table, BGG.Examples.Sl3.betaWallMultiplicity_table, BGG.Examples.Sl3.singularMultiplicity_eq_zero_off_orbit, BGG.Examples.Sl3.betaWallMultiplicity_off_orbit") (uses := "integral_big_projective")
On one simple wall the orbit has three elements. Number them $`a_0<a_1<a_2` in increasing order. When $`s` fixes $`a`, these are $`a,t\cdot a,st\cdot a`. Interchange $`s,t` for the other wall. The matrix of $`[M(a_i):L(a_j)]` is

$$`\begin{pmatrix}1&0&0\\1&1&0\\1&1&1\end{pmatrix}.`
:::

:::proof "a2_singular" (uses := "root_embedding")
The reflection chain embeds each lower Verma in the next. The lowest simple occurs once in each row, and every top occurs once. To read the remaining middle multiplicity in the top row, take its weight space. The deficit from the top to the middle is a positive multiple of a simple root, so its PBW multiplicity is one. The embedded middle Verma accounts for it entirely. Off the orbit the central character excludes all other factors.
:::

# 4.12. Shapovalov Elements
%%%
tag := "book-4-12"
number := false
%%%

For a fixed positive root $`\gamma` and $`r\in\mathbb Z_{>0}` let $`H_{\gamma,r}` be the affine wall $`(\lambda+\rho)(h_\gamma)=r`. Existence of a singular vector at each point is weaker than a common formula valid on the wall. The simplest nonsimple root shows how the Cartan coefficients enter.

:::theorem "a2_uniform_vector" (lean := "BGG.Examples.Sl3.raising_first_left, BGG.Examples.Sl3.raising_first_right, BGG.Examples.Sl3.gamma_wall_unique, BGG.Examples.Sl3.no_fixed_coefficients, BGG.Examples.Sl3.uniformGamma_embedding") (uses := "raising_matrix")
In type $`A_2` take $`\gamma=\alpha+\beta` and coordinates $`a=\lambda(h_\alpha)`, $`b=\lambda(h_\beta)`. On $`H_{\gamma,1}`, given by $`a+b=-1`, a singular vector is

$$`(f_\alpha f_\beta-f_\gamma h_\beta)v_\lambda.`

Its two scalar coefficients in the negative PBW model cannot be chosen as a fixed nonzero pair on the entire wall.
:::

:::proof "a2_uniform_vector" (uses := "simple_powers")
In the root-vector convention of the matrix model, raising $`(u f_\alpha f_\beta+v f_\gamma)v_\lambda` gives the equations $`u(a+1)-v=0` and $`bu+v=0`. On the wall these have solutions $`(u,-bu)`. The ordered pair $`(1,0)` works at $`(-1,0)` and $`(1,1)` at $`(0,-1)`, but the two kernel lines are different. Writing $`h_\beta` to the right of $`f_\gamma` evaluates the needed coefficient before lowering.
:::

:::theorem "uniform_element" (lean := "BGG.Verma.exists_normalized_shapovalov_element, BGG.Verma.exists_normalized_shapovalov_element_prescribed_word, BGG.Verma.normalized_shapovalov_unique_mod_rootWall") (uses := "universal_pairing, singular_power")
Write $`\gamma=\sum_i a_i\alpha_i`, $`D=r\sum_i a_i` and $`H=h_\gamma+\rho(h_\gamma)-r`. There is $`\theta_{\gamma,r}\in U(\mathfrak b^-)_{-r\gamma}` with

$$`[\mathfrak n^+,\theta_{\gamma,r}]\subseteq U H+U\mathfrak n^+ .`

In negative-then-Cartan PBW order its leading negative term is $`\prod_i f_i^{r a_i}` with coefficient one, in any chosen order of the simple factors. The remaining terms have negative degree strictly less than $`D`. With this normalization the element is unique modulo $`U(\mathfrak b^-)H`.
:::

The degree bound counts negative factors. Cartan coefficients do not contribute to this degree. Sections 4.13 and 5.9 use this distinction in different ways.

# 4.13. Proof of Shapovalov’s Theorem
%%%
tag := "book-4-13"
number := false
%%%

:::lemma_ "reflection_identity" (lean := "BGG.Verma.shapovalov_root_descent, BGG.Verma.shapovalov_reflected_parameters, BGG.Verma.exists_shapovalov_reflection_identity") (uses := "reflection_transfer")
If $`\gamma` is nonsimple there is a simple root $`\alpha_i` such that $`p=\gamma(h_i)>0` and $`\beta=s_i\gamma` is positive of smaller height. Suppose $`(\lambda+\rho)(h_i)=-q` with $`q` a positive integer. On the wall for $`\gamma` the reflected construction compares negative representatives by an identity of the form

$$`u_\gamma f_i^q=f_i^{q+rp}u_\beta.`

The representative for $`\beta` is evaluated at $`s_i\cdot\lambda`.
:::

:::proof "reflection_identity" (uses := "verma_negative_realization")
The root-height descent follows by pairing $`\gamma` with itself and choosing a simple root with positive pairing. Reflection takes the $`\gamma` wall to the $`\beta` wall. The shifted simple-coroot values on the two reflected weights are $`q` and $`q+rp`. Transfer gives a commuting square of embeddings. Evaluating it on the highest generator and expressing the two composites in $`U^-` gives the identity.
:::

:::lemma_ "polynomial_transfer" (lean := "BGG.Verma.enveloping_family_ad_cutoff, BGG.Verma.fixedRightDivision, BGG.Verma.quotientCoefficientPolynomial_eval, BGG.Verma.normalized_root_family_reflection, BGG.Verma.exists_normalized_root_family") (uses := "reflection_identity, raising_matrix")
One can choose the negative PBW coordinates of the singular vector as polynomials in the Cartan parameters on the whole wall. The highest negative symbol is the prescribed product of simple lowering operators.
:::

:::proof "polynomial_transfer" (uses := "power_commutator, leading_product")
For a simple root use $`f_i^r`. In the induction step the smaller root has a finite list of negative coefficients. Choose a uniform cutoff for iterated $`\operatorname{ad}f_i` on them. Expand the right side of the reflection identity by the binomial commutator formula for $`q` beyond the cutoff. The binomial coefficients are polynomial in $`q`, and the unbounded right power cancels, leaving only a fixed right division. This division is a linear inverse on the image of multiplication by a fixed nonzero power, extended to the full space. The transfer identity guarantees that it is being applied in its image at the required specializations.

Project to the prescribed root weight and compare leading symbols. The extra $`rp` copies of the simple generator raise the negative degree by exactly $`rp`. The raising equations and the top normalization hold on the dense family of these slices. Polynomial vanishing extends both to the entire wall.
:::

:::proof "uniform_element" (uses := "polynomial_transfer, hom_dimension, pbw_basis")
Place the polynomial coefficients on the right as elements of $`U(\mathfrak h)`. Subtract the prescribed leading word, retain the lower-degree part, then restore that word with coefficient one. This produces the normalized lift. Permuting the simple factors changes the word by lower-degree terms. At every wall point the positive operators kill the specialized vector. Reducing the commutators modulo $`U\mathfrak n^+`, each Cartan coefficient must therefore be divisible by the linear wall equation. This proves the ideal condition.

Two normalized lifts specialize to proportional singular vectors by the Hom bound. Their identical nonzero leading term forces the proportionality scalar to be one. The difference vanishes on the wall, so each right-hand Cartan coefficient has the wall equation as a factor. Factoring it out on the right proves uniqueness modulo the stated left ideal.
:::

# 4.14. A Look Back at Verma’s Thesis
%%%
tag := "book-4-14"
number := false
%%%

Knowing which Verma modules occur as submodules does not determine the entire submodule lattice. The distinction between maximal vectors in a module and maximal vectors that appear only after taking a quotient is essential.

:::lemma_ "finitely_generated_choices" (lean := "BGG.Verma.finite_vermaSubmodules, BGG.Verma.finite_generatedByVermaSubmodules") (uses := "hom_dimension")
In a fixed Verma module there are finitely many distinct embedded Verma submodules. Consequently only finitely many submodules are sums of embedded Verma submodules.
:::

:::proof "finitely_generated_choices" (uses := "center_character_orbits")
Every source label lies in one finite dot orbit. The Hom bound makes the image unique for each label. There are finitely many subsets of this finite set, hence finitely many possible sums.
:::

:::theorem "d4_counterexample" (lean := "BGG.Examples.TypeD4.Diagram.highestWeight_add_rho_coroot, BGG.Examples.TypeD4.Diagram.primitivePlane_injective, BGG.Examples.TypeD4.Diagram.primitivePlane_isHighest, BGG.Examples.TypeD4.Diagram.infinite_submodules_not_generated") (uses := "finitely_generated_choices")
In type $`D_4` label the central node by zero and its three neighbors by $`1,2,3`. Take $`\lambda+\rho` to be the fundamental weight of the central node. Infinitely many submodules of $`M(\lambda)` are not generated by the Verma submodules they contain.
:::

:::proof "d4_counterexample" (uses := "verma_weight_basis, cyclic_top")
Pass to the quotient by the Verma submodule generated by $`f_0v_\lambda`. Write $`v_{ijk\ell}=f_i f_j f_k f_\ell v_\lambda`. In that quotient the two differences

$$`v_{2301}-v_{1203},\qquad v_{1302}-v_{1203}`

are maximal vectors of the same weight. Commuting the simple raisers through the words shows that the terms cancel or end in $`f_0`. An ordered negative basis with $`f_0` last supplies two PBW coefficient functionals detecting these two differences independently. Each line in this plane generates a cyclic submodule with that line as its top weight space. Distinct lines give distinct inverse images upstairs. There are infinitely many such lines over $`k`, while only finitely many submodules are sums of embedded Vermas.
:::
