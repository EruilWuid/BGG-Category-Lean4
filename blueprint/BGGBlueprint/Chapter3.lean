import Verso
import VersoManual
import VersoBlueprint
import BGG.CategoryO.BGGReciprocity
import BGG.CategoryO.CentralAlgebra
import BGG.CategoryO.CentralDuality
import BGG.CategoryO.CentralEquivalence
import BGG.CategoryO.ContravariantOrthogonality
import BGG.CategoryO.DominantTensorHom
import BGG.CategoryO.DualIndecomposable
import BGG.CategoryO.Duality
import BGG.CategoryO.DualityCharacter
import BGG.CategoryO.FiniteLengthProjectiveCover
import BGG.CategoryO.FiniteTensorInjective
import BGG.CategoryO.GeneratorEquivalence
import BGG.CategoryO.HighestWeightDuality
import BGG.CategoryO.HighestWeightDualityHom
import BGG.CategoryO.HighestWeightDualitySocle
import BGG.CategoryO.InjectiveHulls
import BGG.CategoryO.MaximalWeightFlag
import BGG.CategoryO.ProjectiveCentralBlock
import BGG.CategoryO.ProjectiveCharacterIso
import BGG.CategoryO.ProjectiveClassification
import BGG.CategoryO.ProjectiveCoverFlagConstraints
import BGG.CategoryO.ProjectiveCoverFlags
import BGG.CategoryO.ProjectiveCoverKernelFlags
import BGG.CategoryO.ProjectiveDecomposition
import BGG.CategoryO.ProjectiveEnough
import BGG.CategoryO.ProjectiveEnoughFlagged
import BGG.CategoryO.ProjectiveEnoughInjectives
import BGG.CategoryO.ProjectiveEnoughVerma
import BGG.CategoryO.ProjectiveFlags
import BGG.CategoryO.ProjectiveGlobal
import BGG.CategoryO.ProjectiveGrothendieckBasis
import BGG.CategoryO.ProjectiveMultiplicity
import BGG.CategoryO.ProjectiveSummandCount
import BGG.CategoryO.ProjectiveTensorCategory
import BGG.CategoryO.ProjectiveVermaCriterion
import BGG.CategoryO.RestrictedDualClosure
import BGG.CategoryO.RestrictedDualExt
import BGG.CategoryO.RestrictedDualTensor
import BGG.CategoryO.ReversedVermaExt
import BGG.CategoryO.StageFiveExt
import BGG.CategoryO.StandardFiltration
import BGG.CategoryO.StandardFiltrationCharacter
import BGG.CategoryO.StandardFiltrationHomMultiplicity
import BGG.CategoryO.StandardFiltrationSummandRetract
import BGG.CategoryO.TwoWeightCover
import BGG.CategoryO.VermaDualImage
import BGG.CategoryO.VermaFlagFree
import BGG.CategoryO.VermaFlagKernels
import BGG.CategoryO.VermaTruncation
import BGG.Center.Shapovalov
import BGG.Center.TransposeProjection
import BGG.Enveloping.ContravariantForm
import BGG.Enveloping.ContravariantTensor
import BGG.Examples.Sl2.Indecomposables
import BGG.Examples.Sl2.JordanExtension
import BGG.Examples.Sl2.OtherBlocks
import BGG.Examples.Sl2.ProjectiveCasimir
import BGG.Examples.Sl2.ProjectiveLayers
import BGG.Examples.Sl2.RegularBlock
import BGG.Examples.Sl2.SimpleExplicitForm
import BGG.Examples.Sl2.TensorProjectiveBlocks
import BGG.Examples.Sl2.VermaFlagCokernel
import BGG.Examples.TypeB2.IntegralBase
import BGG.Jantzen.IntegralSubsystemLength
import BGG.Lie.ChevalleyExistence
import BGG.Verma.DirectTensorExtremes
import BGG.Verma.DirectTensorFlag
import BGG.Verma.FiniteTensorMultiplicity
import BGG.Verma.HighestWeightContravariance
import BGG.Verma.HighestWeightForm
import BGG.Verma.NonintegralDominant
import BGG.Verma.OrbitSimplicity
import BGG.Verma.ShapovalovForm
import BGG.Verma.TensorIdentityNatural
import BGG.Verma.UniversalWeightPairing
import BGG.Weight.IntegralDotOrbit
import BGG.Weight.IntegralOrbitComparison
import BGG.Weight.IntegralOrbitExtrema
import BGG.Weight.IntegralRootBase
import BGG.Weight.IntegralRoots
import BGG.Weight.IntegralSimpleSigns
import BGG.Weight.RootCoset
import BGG.Weight.RootCosetRhoShift
import BGG.Weight.RootCosetStabilizer
import BGG.Weight.RootCosetStabilizerTheorem

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.numbering "global"
set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.externalCode.strictResolve true
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

#doc (Manual) "Chapter 3. Category O: Methods" =>
%%%
tag := "book-chapter-3"
number := false
htmlSplit := .never
file := "chapter-3"
%%%

The character of a module records how often each simple occurs. It forgets how those simples are joined. In this chapter we recover some of that information by testing against projectives, Verma modules and their restricted duals. BGG reciprocity is the point at which the three tests agree.

We write $`\operatorname{Ext}^n` for Ext in $`\mathcal O`. In a short exact sequence $`0\to Y\to E\to X\to0`, the first argument of the extension class is $`X`. Reversing this convention would reverse several of the inequalities below.

# 3.1. Hom and Ext
%%%
tag := "book-3-1"
number := false
%%%

A morphism between weight modules preserves individual weights. Consequently a map to a Verma module can often be lifted by lifting a single weight vector. For an extension in $`\mathcal O` the middle term must itself be a weight module.

:::theorem "verma_extension" (lean := "BGG.StageFiveExt.verma_highestQuotient_subsingleton, BGG.StageFiveExt.verma_simple_subsingleton, BGG.StageFiveExt.verma_self_subsingleton") (uses := "category_abelian, cyclic_top")
For a highest-weight module $`Y` of weight $`\mu`, if $`\lambda\not<\mu` then $`\operatorname{Ext}^1(M(\lambda),Y)=0`. This includes the self-extension of a Verma module and the case $`Y=L(\mu)` with $`\mu\leq\lambda`.
:::

:::proof "verma_extension" (uses := "verma_universal_property")
Lift $`v_\lambda` to a vector of weight $`\lambda` in the middle module. Applying a simple raising operator gives an element of $`Y` of strictly higher weight. Such a weight would force $`\lambda<\mu`, so every raising operator kills the lift. The universal property produces a section whose composite with the quotient fixes the generator.
:::

:::corollary "simple_extension" (lean := "BGG.StageFiveExt.simpleExtHomEquiv, BGG.StageFiveExt.simple_self_subsingleton") (uses := "verma_extension")
One has $`\operatorname{Ext}^1(L(\lambda),L(\lambda))=0`. If $`\mu<\lambda` then

$$`\operatorname{Ext}^1(L(\lambda),L(\mu))
  \simeq\operatorname{Hom}(N(\lambda),L(\mu)).`
:::

:::proof "simple_extension" (uses := "cyclic_head")
Apply the contravariant Hom sequence to the head sequence of $`M(\lambda)`. The next Ext group vanishes. For a lower label there is no nonzero map from $`M(\lambda)` to $`L(\mu)`, so the connecting map is an isomorphism. For the equal label the radical lacks the top weight, hence has no nonzero map to the top simple.
:::

:::theorem "jordan_extension" (lean := "BGG.Sl2.jordan_plane, BGG.Sl2.jordan_exact, BGG.Sl2.jordan_nonsplit, BGG.Sl2.jordan_not_in_O") (uses := "sl2_string")
For $`\mathfrak{sl}_2`, take the two-dimensional Borel module on which $`e=0` and $`h` has one Jordan block of eigenvalue $`\lambda`. Its induction is a nonsplit self-extension of $`M(\lambda)` in all $`U`-modules, with middle term outside $`\mathcal O`.
:::

:::proof "jordan_extension" (uses := "pbw_blocks")
The invariant line and its quotient have character $`\lambda`, and PBW preserves their short exact sequence under induction. At the top the lift of the quotient generator satisfies $`(h-\lambda)v=u` with $`u\ne0` in the embedded top line. Adding a vector of the embedded Verma cannot cancel this defect, because the top component of $`(h-\lambda)M(\lambda)` is zero. Thus no weight lift exists. This also shows precisely where the previous splitting proof would fail.
:::

# 3.2. Duality in O
%%%
tag := "book-3-2"
number := false
%%%

The Chevalley anti-involution $`\tau` fixes $`\mathfrak h` and exchanges the chosen simple raising and lowering operators. Dualizing an infinite-dimensional module requires care. A functional in the full vector space dual can be nonzero on infinitely many different weight spaces.

:::definition "duality_restricted" (lean := "BGG.CategoryODuality.obj, BGG.CategoryODuality.map") (uses := "category_o")
The restricted contravariant dual of $`V\in\mathcal O` is
$$`D V=\bigoplus_\gamma (V_\gamma)^*,\qquad (x f)(v)=f(\tau(x)v).`
A morphism $`a:V\to W` induces $`D a:D W\to D V` by precomposition.
The direct sum means that each functional has finite weight support.
:::

:::theorem "duality_closure" (lean := "BGG.IsInCategoryO.weightDual") (uses := "duality_restricted")
For every $`V\in\mathcal O`, its restricted dual is again in $`\mathcal O`. In particular it is finitely generated over $`U(\mathfrak g)`.
:::

:::proof "duality_closure" (uses := "center_category_o_finite_length, center_o_weight_spaces, weight_submodules")
Weightwise duality gives finite-dimensional weight spaces and the same
weight support. Each vector has finite weight support. The weights reachable
from this support by positive roots and lying below one of the finitely
many upper bounds for $`V` form a finite set. Their finite-dimensional
weight spaces contain its positive-nilpotent orbit, proving local finiteness.
For finite generation use the Artinian property of $`V`, supplied by its
finite length. An ascending chain of submodules of $`D V` gives a descending
chain of annihilators in $`V`. Submodules are weight decomposed, and
finite-dimensional weightwise double annihilators recover them. Thus the
annihilator chain stabilizes only when the original chain stabilizes.
Consequently $`D V` is Noetherian and hence finitely generated. This argument
does not infer finite generation from finite weight spaces alone.
:::

:::theorem "duality_equivalence" (lean := "BGG.CategoryODuality.equivalence, BGG.CategoryODuality.bidualIso") (uses := "duality_restricted")
Restricted duality is a contravariant equivalence of $`\mathcal O` with itself.
Evaluation gives a natural isomorphism $`V\cong D D V`.
:::

:::proof "duality_equivalence" (uses := "duality_closure")
The restricted dual is stable under the twisted action and satisfies the
finite-generation, weight-decomposition and local-finiteness conditions
of category O. On each finite-dimensional weight space, evaluation into
the double dual is an isomorphism. Their direct sum is equivariant because
$`\tau^2=1`. Precomposition is compatible with evaluation, giving naturality
and the two inverse-equivalence identities.
:::

:::theorem "dual_exact_components" (lean := "BGG.CategoryODuality.functor_preservesFiniteLimits, BGG.CategoryODuality.functor_preservesFiniteColimits, BGG.CentralDuality.projectDualIso, BGG.CategoryODuality.dualBiprod, BGG.CategoryODuality.dual_indecomposable") (uses := "duality_restricted")
Restricted duality is exact, with $`D(M^\chi)\simeq(DM)^\chi` and $`D(M\oplus N)\simeq DM\oplus DN`. It preserves indecomposability.
:::

:::proof "dual_exact_components" (uses := "duality_equivalence, center_transpose, central_decomposition")
Apply ordinary duality on each finite-dimensional weight space. The resulting exact sequences fit together because maps preserve weights. The transpose fixes central elements, so generalized scalar action survives dualization. Uniqueness of the central decomposition identifies the projected factor. A decomposition of $`DM` would dualize to a decomposition of $`M`.
:::

:::theorem "duality_character" (lean := "BGG.CategoryODuality.formalCharacter_obj, BGG.CategoryODuality.characterMultiplicity_obj") (uses := "duality_restricted")
Duality satisfies $`\operatorname{ch} D V=\operatorname{ch} V` and
$`[D V:L(\nu)]=[V:L(\nu)]`.
:::

:::proof "duality_character" (uses := "duality_equivalence, duality_simple, center_category_o_finite_length")
The weight space of weight $`\gamma` in the dual is the ordinary dual of
$`V_\gamma`, so its dimension is unchanged. Equivalently for multiplicities,
dualize a finite composition series. Exact contravariant duality reverses
the series and fixes each simple isomorphism class.
:::

:::theorem "dual_ext" (lean := "BGG.CategoryODuality.extDual, BGG.CategoryODuality.extDual_class, BGG.CategoryODuality.simpleExtSymmetry, BGG.CategoryODuality.dual_class") (uses := "dual_exact_components")
For all $`n\geq0` there is a $`k`-linear equivalence

$$`\operatorname{Ext}^n(M,N)\simeq\operatorname{Ext}^n(DN,DM).`

In degree one it sends an extension to its dual sequence. In particular the Ext dimensions between simples are symmetric. Also $`[DM]=[M]` in $`K_0(\mathcal O)`.
:::

:::proof "dual_ext" (uses := "duality_simple, duality_character, character_group")
Transpose the morphisms and reverse the short exact sequences. Exactness makes the connecting maps compatible with dualization, and the bidual isomorphism supplies the inverse. The formal construction first treats the connecting class in degree one and then uses dimension shifting. For simple endpoints use their self-duality. In the Grothendieck group equality follows from the equal characters.
:::

:::corollary "restricted_tensor" (lean := "BGG.RestrictedDualTensor.equiv, BGG.RestrictedDualTensor.comparison_tmul") (uses := "duality_restricted, finite_tensor_o")
For finite-dimensional $`E` and $`M\in\mathcal O`, $`D(E\otimes M)\simeq DE\otimes DM`.
:::

:::proof "restricted_tensor"
The product of two functionals gives the comparison on pure tensors. Evaluate a finite-support functional on a weight basis of $`E`. Each slice is supported on only finitely many weights of $`M` because the basis is finite. The dual basis reconstructs the functional, giving surjectivity and injectivity.
:::

# 3.3. Duals of Highest Weight Modules
%%%
tag := "book-3-3"
number := false
%%%

:::theorem "duality_simple" (lean := "BGG.Verma.simpleQuotient_dual_equiv") (uses := "duality_restricted, verma_unique_simple_quotient")
For every weight $`\lambda`, $`D L(\lambda)\cong L(\lambda)`.
:::

:::proof "duality_simple" (uses := "duality_equivalence")
Duality preserves simplicity. The functional on the highest-weight line,
extended by zero on other weights, is a highest-weight vector of weight
$`\lambda`. Indeed the action of a positive root operator on this functional
is computed by first lowering the argument, which gives zero on the top line. The universal property of the Verma
module gives a nonzero map to this simple dual. Its simple quotient is
therefore $`L(\lambda)`.
:::

:::theorem "dual_verma_socle" (lean := "BGG.Verma.dualVerma_existsUnique_simpleEnvelopingSubmodule, BGG.Verma.dualSocle_le_of_ne_bot") (uses := "duality_restricted, verma_unique_simple_quotient")
The costandard module $`DM(\lambda)` has a unique simple submodule, isomorphic to $`L(\lambda)`. It is contained in every nonzero submodule. All remaining composition factors have lower labels.
:::

:::proof "dual_verma_socle" (uses := "dual_exact_components, duality_simple, verma_top_multiplicity")
Dualize the simple-head projection. A simple submodule of the dual gives a simple quotient of the original Verma and hence has the prescribed label. The label occurs once. Every nonzero submodule contains a simple one by finite length. Character preservation gives the remaining assertion.
:::

:::theorem "degree_one_orthogonality" (lean := "BGG.Verma.finrank_hom_dualVerma, BGG.VermaDualImage.isZero_or_simple, BGG.StageFiveExt.verma_dualVerma_subsingleton") (uses := "dual_verma_socle")
A nonzero map $`M(\mu)\to DM(\lambda)` has image the simple socle. In particular

$$`\dim\operatorname{Hom}(M(\mu),DM(\lambda))=\delta_{\mu,\lambda},\qquad
\operatorname{Ext}^1(M(\mu),DM(\lambda))=0.`
:::

:::proof "degree_one_orthogonality" (uses := "verma_universal_property, verma_extension, dual_exact_components")
The source bounds the weights of the image by $`\mu`, while its socle forces $`\lambda\leq\mu`. The target bound gives $`\mu\leq\lambda`. For equal labels the map through the head and socle is nonzero and the target top space is one dimensional, proving the image and Hom assertions. To split an extension, lift a highest vector if the target has no higher weight. In the other case dualize and use the same lifting argument with the labels exchanged.
:::

:::corollary "reversed_ext" (lean := "BGG.Sl2.reversed_verma_ext, BGG.TwoWeight.Pair.reversed_ext") (uses := "degree_one_orthogonality")
Swapping the two types of modules can produce a nonzero first extension. In rank one, if $`m\in\mathbb N` and $`b=-m-2`, then $`\operatorname{Ext}^1(DM(b),M(m))\ne0`.
:::

:::proof "reversed_ext" (uses := "sl2_regular_cover")
Here $`M(b)` is simple and self-dual. The nonsplit projective-cover sequence in Section 3.12 has kernel $`M(m)` and quotient $`M(b)`. Transport its nonzero extension class along the self-duality isomorphism.
:::

# 3.4. The Reflection Group $`W_{[\lambda]}`
%%%
tag := "book-3-4"
number := false
%%%

Fix $`\lambda\in\mathfrak h^*`. A central character allows every label in $`W\cdot\lambda`, while the root lattice may exclude some of them from the block. The following subgroup records exactly which labels remain.

:::definition "integral_subsystem" (lean := "BGG.Weight.IntegralRoot, BGG.Weight.integralReflectionGroup")
For $`\xi\in\mathfrak h^*`, put
$$`\Phi_\xi=\{\alpha\in\Phi:\langle\xi,\alpha^\vee\rangle\in\mathbb Z\},\qquad W_{\mathrm{int}}(\xi)=\langle s_\alpha:\alpha\in\Phi_\xi\rangle\subseteq W.`
Here an integer is identified with its image in the characteristic-zero field.
The positive system on $`\Phi_\xi` is inherited from $`\Phi`.
:::

:::definition "integral_coset_stabilizer" (lean := "BGG.rootLattice, BGG.Weight.rootCosetStabilizer")
The root-coset stabilizer of a weight is the actual subgroup
$$`W_{[\xi]}=\{w\in W:w\xi-\xi\in Q\}.`
It stabilizes the class of $`\xi` in the additive quotient $`\mathfrak h^*/Q`.
:::

:::theorem "integral_root_system" (lean := "BGG.Weight.integralRootPairing, BGG.Weight.integralRootSystem_isRootSystem, BGG.Weight.integralAmbientBase_isPos_iff") (uses := "integral_subsystem")
The integral roots form a reduced crystallographic root system on their span. Its positive roots are precisely $`\Phi_\lambda\cap\Phi^+`.
:::

:::proof "integral_root_system"
If $`\alpha` and $`\beta` are integral, reflecting $`\beta^\vee` in $`\alpha` changes it by an integral multiple of $`\alpha^\vee`. Its pairing with $`\lambda` remains integral. Restrict the root pairing to the resulting stable subsystem and its span. The ambient positive height is nonzero on every root and selects the required base.
:::

:::theorem "integral_stabilizer_theorem" (lean := "BGG.Weight.integralReflectionGroup_eq_rootCosetStabilizer") (uses := "integral_subsystem, integral_coset_stabilizer")
For every weight $`\xi`,
$$`W_{\mathrm{int}}(\xi)=W_{[\xi]}.`
:::

:::lemma_ "integral_rho_shift" (lean := "BGG.Weight.rootCosetStabilizer_add_rho") (uses := "integral_coset_stabilizer")
The unshifted coset stabilizer satisfies
$$`W_{[\lambda+\rho]}=W_{[\lambda]}.`
:::

:::proof "integral_rho_shift"
For a simple reflection, $`s_i\rho-\rho=-\alpha_i` belongs to the root lattice.
The lattice is Weyl-stable, so induction on a reflection word gives
$`w\rho-\rho\in Q` for every $`w\in W`. Adding this lattice element does
not change whether $`w\lambda-\lambda` belongs to $`Q`.
:::

The reflection generation statement is proved in {ref "appendix-c"}[Appendix C]. In particular the same subgroup controls the dot translates of $`\lambda` lying in $`\lambda+Q`.

:::corollary "b2_short" (lean := "BGG.Examples.TypeB2.IsB2.integral_base, BGG.Examples.TypeB2.IsB2.card_integral, BGG.Examples.TypeB2.IsB2.new_simple") (uses := "integral_root_system")
In type $`B_2` let $`\alpha` be the short simple root and $`\beta` the long one. At $`\lambda=\alpha/2` the integral roots are the four short roots. The positive subsystem has base $`\{\alpha,s_\beta\alpha\}`, with $`s_\beta\alpha=\alpha+\beta`.
:::

:::proof "b2_short"
The two short positive roots are orthogonal. Their coroot values at $`\alpha/2` are one and zero. The two long roots have half-integral, nonintegral values. Negation preserves integrality. The two positive short roots are independent and exhaust the positive subsystem, so both must be simple there.
:::

# 3.5. Dominant and Antidominant Weights
%%%
tag := "book-3-5"
number := false
%%%

:::definition "integral_shifted_dominance" (lean := "BGG.Verma.ShiftedDominant")
A weight $`\lambda` is shifted dominant here if, for every positive root
$`\alpha`, the value $`\langle\lambda+\rho,\alpha^\vee\rangle` is not a
negative integer. This allows nonintegral and singular weights.
:::

:::definition "antidominance" (lean := "BGG.Weight.ShiftedAntidominant, BGG.Weight.integralDotOrbit") (uses := "integral_subsystem, dot_action")
A weight is antidominant when no positive root has a strictly positive integral pairing with $`\lambda+\rho`. Its integral dot orbit is $`W_{[\lambda]}\cdot\lambda`. Dominance and antidominance allow zero pairings.
:::

:::definition "integral_antidominance" (lean := "BGG.Jantzen.Deformation.ShiftedRegularAntidominant")
A weight $`\lambda` is shifted regular antidominant here if every integral
value $`\langle\lambda+\rho,\alpha^\vee\rangle`, for $`\alpha>0`, is a
strictly negative integer. No condition orders its nonintegral values.
:::

:::theorem "orbit_extrema" (lean := "BGG.Weight.antidominant_iff_simple_nonpos, BGG.Weight.antidominant_iff_le_simple, BGG.Weight.antidominant_iff_least, BGG.Weight.dominant_iff_greatest, BGG.Weight.unique_antidominant, BGG.Weight.unique_dominant") (uses := "antidominance, integral_shifted_dominance")
A weight $`\lambda` is antidominant precisely when its shifted pairings on the simple coroots of the integral subsystem are nonpositive. This is equivalent to $`\lambda\le s_\alpha\cdot\lambda` for those simple roots, and to $`\lambda` being least in its integral dot orbit. Dually there is a greatest, dominant label. Both extrema are unique.
:::

:::proof "orbit_extrema" (uses := "integral_stabilizer_theorem, integral_root_system, weyl_descent")
Every positive coroot of the subsystem is a nonnegative integral combination of its simple coroots. The formula for one reflection gives the simple inequalities. A reduced word for $`w` then expresses $`w\cdot\lambda-\lambda` as a sum of positive roots with nonnegative integral coefficients, by the length criterion. Starting anywhere in the finite orbit, successive descents terminate at a label satisfying the simple inequalities. Antisymmetry gives uniqueness. Reverse the inequalities for the greatest label.
:::

:::corollary "integral_orbit" (lean := "BGG.Weight.orbit_coset_iff, BGG.Weight.integralOrbitEquiv, BGG.Weight.integralOrbit_card, BGG.Verma.simple_of_dot_minimal") (uses := "orbit_extrema")
The intersection $`(W\cdot\lambda)\cap(\lambda+Q)` equals the integral dot orbit. The nonempty intersections of this central fiber with root-lattice cosets have the same size. At the least label $`\eta` the Verma module is simple.
:::

:::proof "integral_orbit" (uses := "affine_dot, center_character_orbits, coset_decomposition")
Transport differences by the ordinary Weyl action. It preserves $`Q`, giving bijections between the nonempty intersections. All labels of composition factors of $`M(\eta)` lie in the same intersection and are at most $`\eta`. At the least label no lower factor is possible, and the head occurs just once.
:::

# 3.6. Tensoring Verma Modules with Finite Dimensional Modules
%%%
tag := "book-3-6"
number := false
%%%

:::theorem "tensor_identity" (lean := "BGG.TensorIdentity.tensorIdentityNatIso, BGG.TensorIdentity.tensorIdentityIso_unit") (uses := "lie_and_uea")
For a Lie algebra homomorphism $`\mathfrak a\to\mathfrak g`, a $`\mathfrak g`-module $`E` and an $`\mathfrak a`-module $`V`, there is an isomorphism natural in both arguments

$$`\operatorname{Ind}(\operatorname{Res}E\otimes V)\simeq E\otimes\operatorname{Ind}V .`
:::

:::proof "tensor_identity"
Send $`1\otimes(e\otimes v)` to $`e\otimes(1\otimes v)`. The diagonal Lie action makes the seed compatible with the balancing equations, so induction extends it. For the inverse use the same seed in the reverse direction, curried into a Hom space with its commutator action. The composites agree with the identity on the generating tensors. Checking those tensors again proves both naturality identities.
:::

:::theorem "proj_tensor_flag" (lean := "BGG.Verma.exists_finite_tensorVermaFiltration_with_multiplicities") (uses := "proj_verma_flag")
If $`E` is any finite-dimensional $`\mathfrak g`-module, then
$`E\otimes M(\lambda)` has a Verma flag of length $`\dim E`, with
multiplicity $`\dim E_{\mu-\lambda}` at $`\mu`.
:::

:::proof "proj_tensor_flag"
Restrict $`E` to the Borel. Lie's theorem supplies a flag with
one-dimensional quotients, and Cartan semisimplicity counts those
quotients by ordinary weight-space dimension. Tensor this flag with the
one-dimensional Borel module of character $`\lambda`. Induction to
$`\mathfrak g` is exact because PBW makes its enveloping algebra free as
a right Borel enveloping module. The tensor identity identifies the
induced module with the stated tensor product. A Borel quotient of weight
$`\eta` induces $`M(\lambda+\eta)`, proving both assertions.
:::

:::theorem "direct_tensor_flag" (lean := "BGG.DirectVermaFlag.tensor_verma_flag, BGG.DirectVermaFlag.layerMap_bijective, BGG.DirectVermaFlag.right_contains_maximal, BGG.DirectVermaFlag.right_surjects_minimal") (uses := "proj_verma_flag")
There is a second construction of this flag by ordering a homogeneous basis of $`E`. The tensor product contains $`M(\lambda+\eta)` for any maximal weight $`\eta` of $`E`, and surjects onto $`M(\lambda+\zeta)` for any minimal weight $`\zeta`.
:::

:::proof "direct_tensor_flag" (uses := "category_character, verma_series, verma_universal_property")
Order the weight basis so larger weights enter first, breaking ties arbitrarily. Adjoin the tensors of the basis vectors with $`v_\lambda` successively. These tensors generate, by moving Lie operators between the two factors. The image of each new tensor is maximal modulo the preceding submodule and gives a Verma surjection onto that layer. The sum of the proposed Verma characters is the character of the tensor product. At each weight the sum of the kernel dimensions is therefore zero. Every layer map is an isomorphism. The ordering can start at any chosen maximal weight or end at a chosen minimal one.
:::

:::corollary "sl2_tensor_blocks" (lean := "BGG.Sl2.tensorZero_decomposition, BGG.Sl2.top_component, BGG.Sl2.singular_component, BGG.Sl2.paired_component") (uses := "proj_tensor_flag, central_decomposition")
For $`\mathfrak{sl}_2`, $`L(m)\otimes M(0)` has a top component $`M(m)`. For every $`j>0` with $`k=m-2j\geq0` it also has a component $`P(-k-2)`. When $`m` is odd there is in addition the singular component $`M(-1)`.
:::

:::proof "sl2_tensor_blocks" (uses := "sl2_regular_cover, projective_finite_tensor")
The Verma labels are $`m,m-2,\ldots,-m`. Pair those having equal Casimir eigenvalues. The top label has no mate, and $`-1` is fixed if present. Each two-label component has a flag containing each member once. The tensor product is projective, so these flag multiplicities and the rank-one cover calculation identify its summands.
:::

# 3.7. Standard Filtrations
%%%
tag := "book-3-7"
number := false
%%%

:::definition "proj_verma_flag" (lean := "BGG.StandardFiltration, BGG.VermaFiltration") (uses := "verma_module")
A Verma flag of $`V` is a finite chain of submodules
$`0=V_0\subset V_1\subset\cdots\subset V_r=V` together with weights
$`\lambda_i` and isomorphisms $`V_i/V_{i-1}\cong M(\lambda_i)`.
Its multiplicity at $`\mu` is the number of indices with $`\lambda_i=\mu`.
:::

:::theorem "flag_invariants" (lean := "BGG.StandardFiltration.verma_multiplicity_independent, BGG.StandardFiltration.verma_length_independent, BGG.StandardFiltration.verma_character") (uses := "proj_verma_flag")
The flag multiplicities $`(V:M(\mu))` and the total length are independent of the chosen Verma flag.
:::

:::proof "flag_invariants" (uses := "two_character_bases")
The character of the filtered object is the sum of its Verma characters. Their independence makes each multiplicity a coordinate. The sum of the multiplicities equals the flag length.
:::

:::theorem "flag_maximum" (lean := "BGG.StandardFiltration.extract_at_vector, BGG.StandardFiltration.extract_maximal") (uses := "proj_verma_flag")
At a maximal weight $`\mu` of a Verma-filtered module a nonzero highest vector generates a copy of $`M(\mu)` with Verma-filtered quotient.
:::

:::proof "flag_maximum" (uses := "verma_universal_property, cyclic_head")
Follow the map from $`M(\mu)` into the first step of the flag containing its image. Its projection to that step's Verma quotient is nonzero. Maximality forces equality of the two highest weights. The projection is a nonzero scalar endomorphism, hence an isomorphism. Split off that layer and pass the remaining flag to the quotient.
:::

:::theorem "proj_flag_retract" (lean := "BGG.StandardFiltration.of_retract") (uses := "proj_verma_flag")
Every module direct summand of a Verma-filtered object of category O
has a Verma flag.
:::

:::proof "proj_flag_retract"
Write the object as $`N\oplus N'` and induct on flag length. Choose a
maximal weight among the flag labels. It occurs as a nonzero highest-weight
vector, and at least one of its projections to the two summands is nonzero.
The maximal-label reduction theorem for Verma flags says that the resulting
map from the Verma module is injective, and quotienting its image in that
summand leaves a product with a Verma flag of strictly shorter length.
Apply induction to this product, then prepend the removed Verma submodule
to the flag of the affected summand. A retract is such a product via its
section and the kernel of its retraction, so the assertion follows.
:::

:::corollary "flag_free" (lean := "BGG.StandardFiltration.negativeBasis, BGG.StandardFiltration.free_negative") (uses := "proj_verma_flag")
A module with a Verma flag of length $`m` is free of rank $`m` over $`U^-`.
:::

:::proof "flag_free" (uses := "verma_negative_realization")
Each step is an extension with a free rank-one quotient after restriction to $`U^-`. Split there and concatenate the bases. No splitting over $`\mathfrak g` is required.
:::

:::theorem "flag_kernel" (lean := "BGG.StandardFiltrationCriterion.kernel_of_verma_quotient, BGG.StandardFiltrationCriterion.kernel_has_vermaFiltration, BGG.Sl2.Verma.reflected_cokernel_counterexample") (uses := "proj_verma_flag")
The kernel of a surjection between Verma-filtered modules has a Verma flag. A cokernel of an injection between such modules can fail to have one.
:::

:::proof "flag_kernel" (uses := "sl2_verma_sequence, flag_free, flag_ext_test")
Apply Hom into each dual Verma module. The vanishing in degrees one and two for the outer filtered modules gives degree-one vanishing for the kernel, so the criterion of Section 6.13 applies. In rank one the embedding $`M(-m-2)\to M(m)` has nonzero finite-dimensional cokernel. Such a module cannot be free of positive rank over the polynomial algebra $`U^-`.
:::

:::theorem "flag_hom" (lean := "BGG.StandardFiltration.finrank_hom_dualVerma_eq_multiplicity") (uses := "proj_verma_flag, duality_restricted")
For any Verma-filtered $`V` the multiplicity $`(V:M(\mu))` is $`\dim\operatorname{Hom}(V,DM(\mu))`.
:::

:::proof "flag_hom" (uses := "degree_one_orthogonality")
Apply Hom into $`DM(\mu)` to each short exact sequence of the flag. First Ext vanishing gives exactness at the last Hom space. A Verma factor contributes one for a matching label and zero otherwise.
:::

# 3.8. Projectives in O
%%%
tag := "book-3-8"
number := false
%%%

An object $`P` is projective if every map out of it lifts along every epimorphism. A good first candidate is a Verma module whose generator has no room to move upwards.

:::theorem "dominant_projective" (lean := "BGG.CategoryO.verma_projective_in_categoryO, BGG.CategoryO.boundedVerma_projective") (uses := "integral_shifted_dominance, verma_module")
A shifted dominant Verma module is projective in $`\mathcal O`. For any $`\lambda`, $`M(\lambda)` is projective in the full subcategory of objects supported on weights at most $`\lambda`.
:::

:::proof "dominant_projective" (uses := "orbit_extrema, central_decomposition, verma_universal_property")
In the truncated category lift the generator as a weight vector. The support bound makes the lift maximal. In the full category first project to the central character and root coset of the source. All simple labels there are at most the dominant label, so the same argument applies to the projected epimorphism. Compose the lift with the summand inclusion.
:::

:::theorem "projective_finite_tensor" (lean := "BGG.CategoryO.finiteTensorObject_projective, BGG.FiniteTensorInjective.rightTensor_projective, BGG.FiniteTensorInjective.tensor_injective, BGG.FiniteTensorInjective.rightTensor_injective") (uses := "finite_tensor_o")
Tensoring on either side by a finite-dimensional representation preserves projectives and injectives.
:::

:::proof "projective_finite_tensor"
Tensoring by the ordinary dual is both a left and a right adjoint of tensoring by the given finite module. Both functors are exact. Adjunction therefore turns the required lifting or extension problem into one for the original projective or injective. The tensor flip exchanges the two orders.
:::

:::theorem "proj_enough_flagged" (lean := "BGG.CategoryO.verma_projectivePresentation_with_filtration, BGG.CategoryO.projectivePresentation_with_filtration") (uses := "proj_verma_flag")
Every object of $`\mathcal O` is a quotient of a projective object with a
Verma flag.
:::

:::proof "proj_enough_flagged" (uses := "proj_tensor_flag, center_category_o_finite_length")
For a weight $`\lambda`, choose a sufficiently large dominant integral
shift $`\nu=n\rho` so that $`\lambda+\nu` is maximal in its Weyl dot orbit
for the root order. The maximal-weight projectivity theorem makes
$`M(\lambda+\nu)` projective in the full category O. The ordinary
contragredient dual $`E=L(\nu)^*` is finite dimensional, and tensor-Hom
adjunction shows that tensoring by $`E` preserves projectives. The Borel
character quotient of $`E` of weight $`-\nu`, together with the tensor
identity, gives a surjection
$`E\otimes M(\lambda+\nu)\twoheadrightarrow M(\lambda)`.
The tensor flag theorem supplies its source with a Verma flag. Composing
with simple-head quotients gives such presentations of simples. For the induction step along
a finite composition series, lift the projective presentation of
the quotient across the extension and add the presentation of the
subobject. The direct sum maps surjectively onto the extension, remains
projective, and has the concatenated Verma flag.
:::

:::corollary "enough_both" (lean := "BGG.CategoryO.enoughProjectives, BGG.CategoryO.enoughInjectives") (uses := "category_abelian")
The category has enough projectives and enough injectives.
:::

:::proof "enough_both" (uses := "proj_enough_flagged, dual_exact_components")
Use the preceding surjections. To embed $`X` into an injective, choose a projective surjecting onto $`DX` and dualize. The dual of a projective is injective by exact contravariant equivalence, and evaluation identifies $`X` with its bidual.
:::

# 3.9. Indecomposable Projectives
%%%
tag := "book-3-9"
number := false
%%%

:::definition "proj_cover" (lean := "BGG.FiniteLengthProjectiveCover.Cover") (uses := "category_o")
A projective cover of $`V` is a surjection $`q:P\to V` with $`P` projective
and $`q` essential, meaning that every submodule $`S\subseteq P` with $`q(S)=V`
equals $`P`. Projectivity means that maps from $`P` lift across surjections
in $`\mathcal O`.
:::

:::theorem "proj_covers_exist" (lean := "BGG.ProjectiveClassification.exists_cover") (uses := "proj_cover")
Every object of $`\mathcal O` has a projective cover.
:::

:::proof "proj_covers_exist" (uses := "proj_enough_flagged, center_category_o_finite_length")
The enough-projectives construction gives a projective object surjecting
onto the given object. Among its direct summands still surjecting, choose
one of minimal length. If the resulting surjection were not essential,
projectivity and the finite-length Fitting decomposition would produce a
proper direct summand still surjecting. This contradicts minimality.
The use of finite length here concerns objects of category O, not
finite-dimensionality as vector spaces.
:::

:::definition "proj_simple_cover" (lean := "BGG.ProjectiveClassification.P, BGG.ProjectiveClassification.simpleCover") (uses := "proj_cover, verma_unique_simple_quotient")
Choose a projective cover $`P(\lambda)\twoheadrightarrow L(\lambda)`.
The symbol $`P(\lambda)` denotes its source in the full category O.
:::

:::theorem "proj_indecomposable" (lean := "BGG.ProjectiveClassification.P_indecomposable, BGG.ProjectiveClassification.P_unique_maximal") (uses := "proj_simple_cover")
The module $`P(\lambda)` is indecomposable and has a unique maximal
submodule, namely the kernel of its simple-head quotient.
:::

:::proof "proj_indecomposable"
Every proper submodule has proper image in the simple head, since a
surjective restriction would contradict essentiality. Its image is
therefore zero, placing it in the kernel. This proves uniqueness of the
maximal submodule. In a decomposition into two proper summands both would
lie in that kernel, an impossibility.
:::

:::theorem "proj_classification" (lean := "BGG.ProjectiveClassification.existsUnique_projective_weight, BGG.ProjectiveClassification.P_iso_iff") (uses := "proj_simple_cover")
Every nonzero indecomposable projective object is isomorphic to
$`P(\lambda)` for exactly one weight $`\lambda`.
:::

:::proof "proj_classification" (uses := "proj_covers_exist, center_category_o_finite_length")
Choose a simple quotient of the finite-length projective. Fitting's lemma
makes the quotient essential when its source is indecomposable. Projective
covers of the same simple object are isomorphic by lifting their quotient
maps in both directions and using essentiality. Finally, isomorphic covers
have isomorphic simple heads, and simple highest-weight modules determine
their highest weights uniquely.
:::

:::theorem "proj_surjects_verma" (lean := "BGG.ProjectiveClassification.P_surjects_verma") (uses := "proj_simple_cover, verma_module")
The cover map lifts to a surjection $`P(\lambda)\twoheadrightarrow M(\lambda)`
whose composite with the simple-head quotient is the original cover.
:::

:::proof "proj_surjects_verma" (uses := "verma_unique_simple_quotient")
Projectivity gives a lift. If its image were proper, it would lie in the
unique maximal submodule of the Verma module. Its composite to the simple
head would then be zero, contradicting the surjectivity of the cover map.
:::

:::theorem "proj_central_membership" (lean := "BGG.ProjectiveClassification.P_hasGeneralizedCentralCharacter") (uses := "proj_simple_cover, center_character")
Let $`\chi_\lambda:Z(U(\mathfrak g))\to k` be the central character of
$`M(\lambda)`. Then $`P(\lambda)` has generalized central character
$`\chi_\lambda`. For each central element $`z` and vector $`v`, some power
of $`z-\chi_\lambda(z)` annihilates $`v`.
:::

:::proof "proj_central_membership"
Exactness of central projection shows that the generalized-character
component of the projective cover surjects onto its simple head. By
essentiality this component is the whole cover. This proves membership in
the full central-character subcategory, without presupposing that the
cover was chosen there.
:::

:::theorem "injective_hulls" (lean := "BGG.InjectiveClassification.Q_injective, BGG.InjectiveClassification.hull_essential, BGG.InjectiveClassification.existsUnique_injective_weight") (uses := "proj_simple_cover")
The restricted dual $`Q(\lambda)=DP(\lambda)` is an injective hull of $`L(\lambda)`. Each indecomposable injective occurs for exactly one label.
:::

:::proof "injective_hulls" (uses := "proj_classification, dual_exact_components, duality_simple")
Dualize the essential projection onto $`L(\lambda)`. Exactness gives a monomorphism and reverses the essentiality test. The dual equivalence preserves indecomposability and takes projectives to injectives. Applying it again recovers the cover.
:::

:::theorem "proj_hom_multiplicity" (lean := "BGG.ProjectiveMultiplicity.finrank_P_hom_eq_characterMultiplicity") (uses := "proj_simple_cover")
For $`V\in\mathcal O`,
$$`\dim_k\operatorname{Hom}(P(\nu),V)=[V:L(\nu)].`
:::

:::proof "proj_hom_multiplicity" (uses := "proj_indecomposable, center_category_o_finite_length")
On a simple object, the Hom space is zero unless its highest weight is
$`\nu`. For $`L(\nu)` it is one dimensional. Every map to a simple
factors through the unique simple head, and an
endomorphism of the simple highest-weight module is scalar because its
highest-weight line is one dimensional and generates it.
Projectivity makes Hom exact, and the Hom spaces are finite dimensional.
Induction on a composition series therefore adds one precisely for each
factor isomorphic to $`L(\nu)`.
:::

:::theorem "cover_counts" (lean := "BGG.ProjectiveClassification.finite_cover_sum, BGG.ProjectiveClassification.summand_count, BGG.ProjectiveClassification.cover_count") (uses := "proj_simple_cover")
A projective $`P` is a finite direct sum of covers. In any such decomposition the number of copies of $`P(\lambda)` is $`\dim\operatorname{Hom}(P,L(\lambda))`. In particular $`\dim\operatorname{End}P(\lambda)=[P(\lambda):L(\lambda)]`.
:::

:::proof "cover_counts" (uses := "krull_schmidt, proj_classification, proj_hom_multiplicity")
A summand of a projective is projective. Apply the classification and take maps into a simple module. Only summands with that simple head contribute, each by one dimension. The endomorphism formula is the projective Hom calculation applied to the cover itself.
:::

:::corollary "dominant_tensor_hom" (lean := "BGG.ProjectiveClassification.dominant_tensor_hom") (uses := "dominant_projective, proj_tensor_flag")
If $`\lambda` is shifted dominant and $`E` is finite dimensional, then

$$`\dim\operatorname{Hom}(M(\lambda)\otimes E,M(\mu))=\dim E_{\mu-\lambda}.`
:::

:::proof "dominant_tensor_hom" (uses := "proj_hom_multiplicity")
Move $`E` to the second argument as $`E^*`. The source is the projective cover $`M(\lambda)`, so Hom counts occurrences of $`L(\lambda)`. Among the Verma factors of $`E^*\otimes M(\mu)` only $`M(\lambda)` can contribute, since $`\lambda` is greatest in its block. Its multiplicity is the dimension of the weight $`\lambda-\mu` in $`E^*`.
:::

# 3.10. Standard Filtrations of Projectives
%%%
tag := "book-3-10"
number := false
%%%

:::theorem "proj_all_flags" (lean := "BGG.CategoryO.projective_has_vermaFiltration") (uses := "proj_verma_flag")
Every projective object of $`\mathcal O` admits a Verma flag.
:::

:::proof "proj_all_flags" (uses := "proj_enough_flagged, proj_flag_retract")
The flagged enough-projectives construction supplies a surjection from a
projective object already equipped with a Verma flag. Projectivity splits
this surjection. The direct-summand theorem for Verma-filtered objects
then transfers a flag to the retract. The last step is a specific theorem
about Verma filtrations. It is not a general property of arbitrary flags.
:::

:::theorem "cover_flag_shape" (lean := "BGG.ProjectiveClassification.P_flag_label_le, BGG.ProjectiveClassification.P_flag_self_multiplicity, BGG.ProjectiveClassification.P_verma_kernel_has_strict_vermaFiltration") (uses := "proj_simple_cover, proj_all_flags")
Every label $`\mu` of a Verma flag of $`P(\lambda)` satisfies $`\mu\ge\lambda`. The label $`\lambda` occurs once. The kernel of a surjection $`P(\lambda)\to M(\lambda)` has a flag with all labels strictly greater than $`\lambda`.
:::

:::proof "cover_flag_shape" (uses := "proj_hom_multiplicity, flag_hom, duality_character")
Test a flag against $`DM(\mu)`. Its Hom dimension counts occurrences of $`L(\lambda)` in this costandard object. The support bound and the single top line give the two constraints. To obtain the strict kernel flag, place the unique lowest label last using the splitting criterion for extensions of standards. A surjection to $`M(\lambda)` is zero on the earlier higher layers and induces an invertible map on the last quotient.
:::

:::theorem "projective_character" (lean := "BGG.GrothendieckGroup.projectiveClass_linearIndependent, BGG.GrothendieckGroup.projectiveBasis, BGG.ProjectiveClassification.projective_iso_iff_character") (uses := "cover_flag_shape")
The classes of indecomposable projectives form a basis of their span in $`K_0(\mathcal O)`. Two projective objects are isomorphic exactly when their formal characters agree.
:::

:::proof "projective_character" (uses := "two_character_bases, cover_counts")
In any finite relation among cover classes select a minimal label with nonzero coefficient. Its Verma coordinate receives only its own contribution, with coefficient one, a contradiction. Equality of projective characters now implies equality of the multiplicities of all covers, and matching those summands gives the isomorphism.
:::

# 3.11. BGG Reciprocity
%%%
tag := "book-3-11"
number := false
%%%

:::theorem "proj_reciprocity" (lean := "BGG.Reciprocity.bgg_reciprocity, BGG.Reciprocity.bgg_reciprocity_nat, BGG.Reciprocity.exists_reciprocal_projective_flag") (uses := "proj_simple_cover, proj_verma_flag")
For every $`\lambda,\mu\in\mathfrak h^*`, BGG reciprocity gives

$$`(P(\lambda):M(\mu))=[M(\mu):L(\lambda)] .`

The left side counts standard layers, while the right side counts simple factors.
:::

:::proof "proj_reciprocity" (uses := "proj_all_flags, flag_hom, proj_hom_multiplicity, duality_character")
A Verma flag exists by projectivity. Apply the two Hom calculations to the same vector space. The flag formula gives

$$`(P(\lambda):M(\mu))=\dim\operatorname{Hom}(P(\lambda),DM(\mu)).`

The cover formula identifies this dimension with $`[DM(\mu):L(\lambda)]`. Restricted duality preserves simple composition multiplicities. This gives the required identity and explains the reversed order of the labels.
:::

:::corollary "projective_criterion" (lean := "BGG.CategoryO.verma_projective_iff_shiftedDominant, BGG.CategoryO.exists_larger_verma_of_not_dominant") (uses := "dominant_projective")
The Verma module $`M(\lambda)` is projective if and only if $`\lambda` is shifted dominant.
:::

:::proof "projective_criterion" (uses := "proj_reciprocity")
If $`M(\lambda)` were projective it would be the cover of its simple head. For a nondominant label there is an embedding into a Verma module of a strictly higher label. Its image contributes $`L(\lambda)` as a factor, forcing an additional standard layer of $`P(\lambda)` by reciprocity. This is incompatible with the one-step flag of $`M(\lambda)`. The other implication was proved in Section 3.8.
:::

# 3.12. Example: $`\mathfrak{sl}_2(\mathbb C)`
%%%
tag := "book-3-12"
number := false
%%%

For the regular integral central character of $`\mathfrak{sl}_2`, use $`a=m\in\mathbb N`, $`b=-m-2` and $`c=m(m+2)`. There are two simple labels. The modules $`M(a)=P(a)` and $`M(b)=L(b)` are already known.

:::theorem "sl2_regular_cover" (lean := "BGG.Sl2.regular_pair, BGG.TwoWeight.Pair.cover_sequence, BGG.Sl2.lower_cover_self_dual, BGG.Sl2.projective_submodules") (uses := "sl2_verma_sequence, proj_reciprocity")
The remaining cover $`P(b)` is self-dual. There is a nonsplit sequence

$$`0\longrightarrow M(a)\longrightarrow P(b)\longrightarrow M(b)\longrightarrow0 .`

Its submodules form a chain, with simple layers $`L(b),L(a),L(b)` in order from head to socle.
:::

:::proof "sl2_regular_cover" (uses := "cover_flag_shape, injective_hulls")
Reciprocity gives one standard of each label, and the head forces $`M(b)` to be the quotient. A split sequence would contradict indecomposability. Every proper submodule lies in the unique maximal submodule $`M(a)`, whose only nonzero proper submodule is $`L(b)`. Thus the socle is essential. Embedding $`P(b)` into the injective hull of $`L(b)` and comparing their finite lengths shows that it is already that hull.
:::

:::theorem "sl2_dual_numbers" (lean := "BGG.Sl2.casimirEnd_ne, BGG.Sl2.casimirEnd_square, BGG.Sl2.endomorphismAlgebra, BGG.Sl2.endomorphismAlgebra_eps, BGG.Sl2.projective_socle, BGG.Sl2.projective_radical") (uses := "sl2_regular_cover, casimir_rank_one")
On $`P(b)` write $`\epsilon=h^2+2h+4fe-c`. Then $`\epsilon\ne0`, $`\epsilon^2=0`, and

$$`\operatorname{End}_{\mathcal O}(P(b))\simeq\mathbb C[\epsilon]/(\epsilon^2).`

The image of $`\epsilon` is the socle and its kernel is the radical.
:::

:::proof "sl2_dual_numbers" (uses := "cover_counts")
Both standard factors have Casimir scalar $`c`, so the defect maps the cover into the kernel of the quotient and kills that kernel. If it were zero, a weight lift of the lower generator would be maximal by the rank-one Casimir relation, giving a forbidden splitting. The defect is thus a nonzero square-zero endomorphism. The cover has two copies of $`L(b)`, so its endomorphism space is two dimensional. The identity and the defect are independent and form a basis. The submodule chain identifies the image and kernel.
:::

:::theorem "sl2_five" (lean := "BGG.Sl2.indecomposable_cases, BGG.Sl2.regular_distinct, BGG.Sl2.regular_members, BGG.Sl2.nonintegral_indecomposable, BGG.Sl2.singular_indecomposable") (uses := "sl2_regular_cover")
Up to isomorphism the five indecomposable objects of this regular integral block are

$$`L(a),\quad L(b),\quad M(a),\quad DM(a),\quad P(b).`

In a singular or nonintegral central category every indecomposable is simple.
:::

:::proof "sl2_five" (uses := "proj_classification, injective_hulls")
Take a simple quotient of an indecomposable $`X` and lift its projective cover to $`X`. For head $`L(a)`, the only nontrivial kernel possible in the small cover is its simple socle. If the lift is injective, extending along the inclusion into the large injective cover either gives a retraction or exhibits the large cover as a summand. This leaves $`L(a),M(a),P(b)`. For head $`L(b)` the three-step submodule chain in the large cover gives $`L(b)`, an embedded injective $`DM(a)` or an embedded injective $`P(b)`. An injective subobject splits off. The lengths and simple heads or socles distinguish the five. Outside the regular integral case the simples are projective, so a simple quotient splits immediately.
:::

# 3.13. Projective Generators and Finite Dimensional Algebras
%%%
tag := "book-3-13"
number := false
%%%

Even when most objects are infinite dimensional over $`k`, the endomorphism algebra of one projective generator is finite dimensional. The variance of Hom matters. An endomorphism $`a` acts on $`f:G\to M` by $`f\cdot a=f\circ a`, a right action.

:::theorem "proj_central_equivalence" (lean := "BGG.CategoryO.centralCategoryEquivalence, BGG.CategoryO.centralEndAlgebra_finite")
Fix $`\lambda` and put $`\chi=\chi_\lambda`. Let $`G` be the finite sum
of the chosen central-category projective covers of $`L(w\mathbin{\cdot}\lambda)`
over the Weyl group. Repeated weights are allowed. Set
$`A=\operatorname{End}(G)`. This is a finite-dimensional algebra, and
$`\operatorname{Hom}(G,-)` is an equivalence from the full generalized
central-character category $`\mathcal O_\chi` to finite-dimensional right
$`A`-modules. The right action is precomposition.
:::

:::proof "proj_central_equivalence" (uses := "proj_covers_exist, center_category_o_finite_length, center_character_orbits")
The classification of central characters places every simple object of
this category among the Weyl dot translates used in $`G`. Its projective
summands therefore detect every nonzero object. Induction on length gives
a surjection from finitely many copies of $`G` onto any object. Thus $`G`
is a projective generator, and Hom from it is faithful and full, as can
be checked on finite presentations by copies of $`G`. Hom finiteness in
category O makes both $`A` and each resulting Hom module finite dimensional.
Conversely a finite-dimensional right $`A`-module has a finite presentation
by finite free modules. Realize its matrix of relations as a map between
finite sums of $`G` and take its cokernel. Exactness of Hom realizes the
prescribed module, proving essential surjectivity and the equivalence.
:::

:::theorem "generator_choices" (lean := "BGG.CategoryO.Generator.of_cover_family, BGG.CategoryO.Generator.finite_copies, BGG.CategoryO.Generator.equivalence") (uses := "proj_simple_cover, central_subcategory")
More generally, choose any finite family of labels with character $`\chi` containing every distinct label at least once. The sum $`G` of their projective covers yields an equivalence with finite-dimensional right $`\operatorname{End}(G)`-modules. The same holds for any projective generator whose finite sums surject onto every object of $`\mathcal O_\chi`.
:::

:::proof "generator_choices" (uses := "proj_hom_multiplicity, hom_finiteness, center_category_o_finite_length")
Every nonzero object has a simple quotient. Its cover occurs in $`G` and lifts to give a nonzero map from $`G`. Repeat in the quotient by the image and lift again. Noetherianity produces a surjection from a finite sum of copies, and applying this to its kernel supplies a presentation. Hom is exact and faithful. A module map between two images lifts to the presentation by free modules, hence comes from a morphism of the presented objects. Every finite-dimensional module is finitely presented over the finite-dimensional endomorphism algebra. Its relation matrix can be interpreted between sums of $`G`, so taking a cokernel proves essential surjectivity.
:::

# 3.14. Contravariant Forms
%%%
tag := "book-3-14"
number := false
%%%

:::definition "contravariant_form" (lean := "BGG.ContravariantForm, BGG.IsContravariant, BGG.Chevalley.rootAntiInvolution") (uses := "lie_and_uea")
A contravariant form is a symmetric $`k`-bilinear form $`B` such that $`B(uv,w)=B(v,\tau(u)w)` for $`u\in U`. We use the Cartan-fixing Chevalley anti-involution of Section 3.2.
:::

:::theorem "contravariant_orthogonality" (lean := "BGG.ContravariantForm.root_weight_orthogonal, BGG.IsContravariant.orthogonal, BGG.ContravariantForm.central_orthogonal, BGG.Verma.form_zero_on_maximal") (uses := "contravariant_form")
Different weight spaces are orthogonal. The orthogonal complement of a submodule is a submodule. In $`\mathcal O`, distinct generalized central components are orthogonal. Any contravariant form on a highest-weight module pairs its maximal submodule to zero.
:::

:::proof "contravariant_orthogonality" (uses := "center_transpose, cyclic_head")
Move a Cartan element that separates two weights across the form. For a submodule transfer an enveloping element to the other argument using $`\tau`. For distinct central characters choose a separating $`z`. A large power of $`z-\chi(z)` kills the vector on one side and is invertible on the finite cyclic generalized space on the other. The center is fixed by $`\tau`, so the pairing vanishes. Finally a proper submodule has no component in the highest line. Transfer a negative word across the form to reduce every pairing with a proper submodule to that line.
:::

:::theorem "tensor_form" (lean := "BGG.ContravariantForm.tensor, BGG.ContravariantForm.tensor_apply, BGG.ContravariantForm.tensor_nondegenerate") (uses := "contravariant_form")
The rule $`B(v\otimes x,w\otimes y)=B_1(v,w)B_2(x,y)` gives a contravariant form. It is nondegenerate if both factors are nondegenerate, with no dimension restriction.
:::

:::proof "tensor_form"
The two terms of the diagonal Lie action transfer separately across the pairing. For nondegeneracy express a nonzero tensor using finitely many independent vectors in one factor. Pairing in the other factor gives a nonzero linear combination for a suitable test vector. A second test vector detects this combination. Symmetry gives both kernels.
:::

:::corollary "sl2_form" (lean := "BGG.Sl2.simple_pairing, BGG.Sl2.explicitSimpleForm_nondegenerate") (uses := "sl2_string, contravariant_form")
On the simple rank-one module the normalized form is diagonal on the surviving vectors $`f^i v_\lambda`, with diagonal entry $`\prod_{j=0}^{i-1}(j+1)(\lambda-j)`.
:::

:::proof "sl2_form" (uses := "contravariant_orthogonality")
Move one $`f` across as $`e` and use the raising formula. Iteration gives the product with initial value one. When $`\lambda=m\in\mathbb N` the first zero occurs at $`m+1`, precisely where the finite quotient starts killing vectors.
:::

# 3.15. Universal Construction
%%%
tag := "book-3-15"
number := false
%%%

:::definition "universal_pairing" (lean := "BGG.Shapovalov.universalPairing, BGG.Shapovalov.universalPairing_symmetric") (uses := "center_projection, contravariant_form")
For $`u,v\in U^-` define the Cartan-valued pairing $`C(u,v)=\operatorname{pr}(\tau(u)v)`. Evaluation at a weight gives a scalar pairing on the negative PBW model of its Verma module.
:::

:::definition "shap_form" (lean := "BGG.Verma.shapovalovForm, BGG.Verma.shapovalovBilin_generator") (uses := "verma_module, center_projection")
Let $`\tau` be the Chevalley anti-involution, fixing the Cartan and interchanging positive and negative generators, and let $`\operatorname{HC}:U(\mathfrak g)\to U(\mathfrak h)` be the triangular Cartan projection. The Shapovalov form on $`M(\mu)` is induced by
$$`B_\mu(uv_\mu,wv_\mu)=\operatorname{ev}_\mu\operatorname{HC}(\tau(u)w).`
The defining Verma relations lie in the kernels in both variables, so this is well defined. It is symmetric, satisfies $`B_\mu(ax,y)=B_\mu(x,\tau(a)y)`, and is normalized by $`B_\mu(v_\mu,v_\mu)=1`.
:::

:::theorem "shap_radical" (lean := "BGG.Verma.shapovalovForm_radical") (uses := "shap_form")
The radical of $`B_\mu` is the unique maximal proper submodule of $`M(\mu)`.
:::

:::proof "shap_radical" (uses := "verma_unique_simple_quotient")
Contravariance makes the radical a submodule. Normalization makes it proper. Every proper submodule has zero highest-weight space. If $`x` lies in such a submodule, pair it against a negative PBW monomial applied to the highest vector and transfer that monomial across the form by contravariance. The result remains in the proper submodule and has zero pairing with the highest vector by weight orthogonality, since its highest-weight component vanishes. PBW spanning then puts the entire proper submodule in the radical. Thus the radical contains every proper submodule and equals the unique maximal one.
:::

:::theorem "highest_form" (lean := "BGG.Verma.existsUnique_highestWeightQuotientForm, BGG.Verma.highestWeightQuotientForm_radical, BGG.Verma.nondegenerate_iff_simple, BGG.Verma.highestWeightQuotientForm_eq_smul") (uses := "contravariant_form, cyclic_top")
On a highest-weight module with chosen generator there is exactly one contravariant form taking value one on the generator paired with itself. Every other form is a scalar multiple. For each nonzero form its radical is the maximal proper submodule. The form is nondegenerate exactly when the module is simple.
:::

:::proof "highest_form" (uses := "shap_radical, contravariant_orthogonality")
Present the module as a nonzero quotient of a Verma module. The kernel is contained in the radical of the normalized Verma form, which therefore descends in both variables. Moving products to the second argument reduces all pairings to the top coefficient of a vector. This proves uniqueness from the normalization. The radical in the quotient is the image of the Verma radical, hence is the unique maximal submodule.
:::

:::theorem "universal_nondegeneracy" (lean := "BGG.Verma.negativePiece_finite, BGG.Verma.piecePairing_specialize, BGG.Verma.piecePairing_nondegenerate") (uses := "universal_pairing")
For every root deficit $`\nu\in Q_+` the restriction of $`C` to the finite-dimensional space $`U^-_{-\nu}` is nondegenerate as a polynomial-valued pairing. In particular its Gram determinant is a nonzero polynomial.
:::

:::proof "universal_nondegeneracy" (uses := "verma_top_multiplicity, highest_form")
Specialize at $`-\rho`. The corresponding Verma module is simple. Orthogonality of different weight spaces makes the form nondegenerate on each weight space separately. In a PBW basis the evaluated determinant is nonzero, so the original determinant cannot have been the zero polynomial. Chapter 5 determines every irreducible factor and its multiplicity.
:::
