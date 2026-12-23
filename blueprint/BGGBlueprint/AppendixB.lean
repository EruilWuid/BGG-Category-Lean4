import Verso
import VersoManual
import VersoBlueprint
import BGGBlueprint.Chapter0
import BGGBlueprint.Chapter1
import BGG.Center.FiniteSimpleTrace
import BGG.Center.PowerSpanCoordinates
import BGG.Center.QuantumTrace
import BGG.Center.RootRestriction
import BGG.Center.Surjective
import BGG.Center.SymmetricRestriction
import BGG.Center.TraceGeneration
import BGG.Center.TraceHarishChandra
import BGG.Center.TraceLift
import BGG.Center.TracePolynomial
import BGG.Center.TracePolynomialKilling
import BGG.Lie.FiniteRepresentationSemisimple
import BGG.Lie.FiniteRepresentationSl2
import BGG.Lie.FiniteRepresentationSplitting
import BGG.Weight.GradedPolynomialDegrees
import BGG.Weight.GradedPolynomialEquivalence
import BGG.Weight.GradedPolynomialEuler
import BGG.Weight.GradedPolynomialGeneration
import BGG.Weight.GradedPolynomialGradient
import BGG.Weight.GradedPolynomialHilbert
import BGG.Weight.GradedPolynomialIndependence
import BGG.Weight.GradedPolynomialSelection
import BGG.Weight.WeylCoinvariantBasis
import BGG.Weight.WeylDividedDifference
import BGG.Weight.WeylDividedDifferenceBraid
import BGG.Weight.WeylDividedDifferenceEvaluation
import BGG.Weight.WeylDividedDifferenceReduced
import BGG.Weight.WeylDividedDifferenceTop
import BGG.Weight.WeylHomogeneousFreeBasis
import BGG.Weight.WeylLowDegreeInvariants
import BGG.Weight.WeylPolynomialGenerators
import BGG.Weight.WeylPolynomialRootCongruence

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.numbering "global"
set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.externalCode.strictResolve true
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

#doc (Manual) "Appendix B. Finite representations and invariant polynomials" =>
%%%
tag := "appendix-b"
number := false
htmlSplit := .never
file := "appendix-b"
%%%

Section 1.10 uses two facts about polynomial invariants. Central symbols can be detected and lifted via the Cartan, and the invariant algebra itself is polynomial. The trace argument for the first fact requires the finite simple modules, whose existence in Section 1.6 is independent of complete reducibility. This order of dependence matters for the splitting argument at the start of this appendix.

# B.1. Splitting finite modules
%%%
tag := "book-b-1"
number := false
%%%

:::lemma_ "coroot_operator" (lean := "BGG.FiniteRepresentationSl2.highest_generalized_has_weight, BGG.FiniteRepresentationSl2.top_gen_has_weight, BGG.FiniteRepresentationSl2.gen_has_weight_of_casimir_spectrum, BGG.FiniteRepresentationSl2.isSemisimple_h") (uses := "root_triples")
On any finite-dimensional module for an $`\mathfrak{sl}_2`-triple over an algebraically closed field of characteristic zero, the operator $`H` of its coroot is diagonalizable.
:::

:::proof "coroot_operator"
The endomorphism $`C=H^2+2H+4FE` commutes with the triple. Work on one primary component for $`C`. Its eigenvalue is $`m(m+2)` for a nonnegative integer $`m`, found by moving an eigenvector up to a primitive vector. Distinct nonnegative integers give distinct eigenvalues. The possible $`H`-eigenvalues there lie in the string $`m,m-2,\ldots,-m`.

For a generalized vector $`v` at the top we have $`Ev=0` and $`F^{m+1}v=0` by the bounds on that string. Induct on the generalized exponent. If $`w=(H-m)v` is a nonzero eigenvector, applying $`E` to $`F^{m+1}v` gives $`(m+1)F^m w=0`, contradicting the nonzero bottom of the string of $`w`. Thus $`w=0`. The raising and lowering identities propagate the same conclusion down the generalized weight spaces. Finally sum over the primary components.
:::

:::lemma_ "cyclic_finite_simple" (lean := "BGG.FiniteRepresentation.dominant_eq_of_centralCharacter_eq, BGG.FiniteRepresentation.isSimple_of_verma_surjective") (uses := "finite_cartan_splitting")
Any nonzero finite-dimensional quotient of $`M(\mu)` is simple.
:::

:::proof "cyclic_finite_simple" (uses := "finite_highest_necessary, center_character_orbits, verma_universal_property")
Any nonzero submodule has a highest vector. Its label and the original top are both dominant integral. The center acts on both through the same character, so the two labels are in a common dot orbit. Uniqueness of the dominant representative makes them equal. The quotient has a one-dimensional top, so the submodule contains its generator.
:::

:::lemma_ "finite_complement" (lean := "BGG.FiniteRepresentation.exists_top_weight, BGG.FiniteRepresentation.exists_complement_of_dual_iso, BGG.FiniteRepresentation.exists_simple_complement") (uses := "cyclic_finite_simple")
Every nonzero finite-dimensional module contains a simple submodule with an invariant complement.
:::

:::proof "finite_complement" (uses := "coroot_operator")
Choose a maximal weight and a nonzero vector there. Its cyclic span $`S` is simple by the previous lemma. Restriction from the transpose dual of the whole module to that of $`S` is surjective, and a top functional lifts in its own weight. The lift generates a finite highest-weight submodule, again simple, mapping isomorphically to the dual of $`S`. Its annihilator in the original module is an invariant complement to $`S`.
:::

:::proof "finite_complete_reducibility" (uses := "finite_complement")
Split off this simple summand and repeat on the smaller complement. The zero module is the base case. The passage between Lie and enveloping actions preserves the invariant subspaces, so the conclusion applies in both descriptions.
:::

# B.2. Cartan restriction and trace lifts
%%%
tag := "book-b-2"
number := false
%%%

:::theorem "center_invariant_restriction" (lean := "BGG.Center.rootCartanRestriction_injective, BGG.Center.cartanRestriction_injective_on_adjoint_invariants") (uses := "triangular_parts")
Setting the root variables to zero gives an injection on Lie invariants $`S(\mathfrak g)^{\mathfrak g}\to S(\mathfrak h)`.
:::

:::proof "center_invariant_restriction" (uses := "root_triples")
Let an invariant with zero restriction have least nonzero root-variable degree $`j>0`. Work over the coefficient domain $`S(\mathfrak h)`. For the derivation of an opposite root vector, the only term reducing that degree differentiates in the chosen root variable and multiplies by a nonzero coroot linear form. All other terms preserve the filtration by powers of the root-variable ideal. The component in degree $`j-1` of the invariance equation therefore forces this partial derivative of the least component to vanish. Varying the root kills every partial derivative. In characteristic zero this contradicts its positive degree.
:::

:::theorem "trace_lift" (lean := "BGG.Center.tracePolynomial_invariant, BGG.Center.killingTracePolynomial_restriction, BGG.Center.quantumTrace_mem_center, BGG.Center.centralTrace_polynomialSymbol, BGG.Center.exists_central_harishChandra_top_trace") (uses := "center_projection, pbw_basis")
Let $`V` be a finite-dimensional representation with an ordered weight basis of weights $`\xi_j` counted with multiplicity. Identify $`\mathfrak h^*` with $`\mathfrak h` by the Killing form, writing $`\xi^\sharp` for the image of $`\xi`. For every $`d\geq0` there is $`z` in the center of PBW degree at most $`d` whose projected degree-$`d` component is

$$`\sum_j(\xi_j^\sharp)^d .`
:::

:::proof "trace_lift"
For a basis $`x_i` of $`\mathfrak g` and Killing-dual basis $`x^i`, form the matrix $`\sum_i \pi_V(x_i)\otimes x^i` over the enveloping algebra. Its covariance identity follows from invariance of the Killing pairing. Acting by a Lie generator on its $`d`-th power gives a commutator with a scalar matrix of representation coefficients. The trace of this commutator vanishes because those coefficients commute with every entry. This proves centrality without cyclically permuting arbitrary noncommuting entries. The degree-$`d` symbol is computed in the commutative polynomial ring. Restriction to Cartan variables diagonalizes the representation part and gives the displayed sum.
:::

# B.3. Spanning invariants by traces
%%%
tag := "book-b-3"
number := false
%%%

:::lemma_ "averaged_powers" (lean := "BGG.Center.invariant_homogeneous_mem_span_average_dual_nat_powers, BGG.Center.averagedWeightPower, BGG.Center.invariant_homogeneous_mem_of_traceFamilies") (uses := "finite_dominant_integral")
Let $`A_d(\xi)` be the Reynolds average of $`(\xi^\sharp)^d`. These averages for dominant integral $`\xi` span all ordinary homogeneous degree-$`d` invariants. They also lie in any subspace containing for each such $`\xi` a sum of averages of integral weights including $`\xi`, provided every Weyl translate of every weight in that sum is at most $`\xi`.
:::

:::proof "averaged_powers"
A functional on degree-$`d` polynomials vanishing on all $`d`-th powers of the natural-number grid of dominant weights gives a polynomial vanishing on that grid. Interpolation and the nonzero multinomial coefficients force the functional to vanish. Apply averaging to this spanning set. For the second assertion, induct over the finite Weyl-bounded set below $`\xi`. Bring each lower weight in the sum to its dominant representative. Subtract the already obtained lower averages. The remaining positive multiple of $`A_d(\xi)` can be divided out in characteristic zero.
:::

:::theorem "center_trace_generation" (lean := "BGG.Center.exists_finite_simple_weight_representation, BGG.Center.dominantIntegral_weylBounded, BGG.Center.homogeneous_invariant_mem_harishChandraTopImage") (uses := "trace_lift, averaged_powers")
Every ordinary homogeneous Weyl invariant of degree $`d` occurs as the degree-$`d` component of the Harish-Chandra projection of a central element of filtration degree at most $`d`.
:::

:::proof "center_trace_generation" (uses := "finite_simple_criterion, dot_invariance")
Use the subspace of top components of projected central elements of filtration degree at most $`d`. It consists of ordinary invariants because the translation part of the dot action does not change highest components. A finite simple of highest weight $`\xi` supplies a list of weights containing $`\xi` and satisfying all the orbit bounds. Its trace lift lies in the indicated filtration. Averaging the restriction of its symbol leaves it unchanged and writes it as a sum of averaged powers. The preceding lemma now applies. This is the degree-by-degree step used in Section 1.10.
:::

# B.4. Divided differences
%%%
tag := "book-b-4"
number := false
%%%

Let $`A=S(\mathfrak h)` and $`R=A^W` for the ordinary action. A coroot $`h_\alpha` is a linear polynomial on $`\mathfrak h^*`.

:::definition "divided_difference" (lean := "BGG.Center.WeylReflectionPolynomial.dividedDifference, BGG.Center.WeylReflectionPolynomial.line_mul_dividedDifference, BGG.Center.WeylReflectionPolynomial.rootLine_dvd_sub_action") (uses := "root_triples")
The operator $`\partial_i` on $`A` is characterized by $`h_i\partial_i f=f-s_i f`. The numerator vanishes on the reflection hyperplane and is divisible by $`h_i`. This operator is $`R`-linear and lowers positive homogeneous degree by one.
:::

:::theorem "nil_coxeter" (lean := "BGG.Center.WeylReflectionPolynomial.dividedDifference_squared, BGG.Center.WeylReflectionPolynomial.dividedDifference_mul, BGG.Center.WeylReflectionPolynomial.dividedDifference_braid, BGG.Center.WeylReflectionPolynomial.dividedDifferenceWord_eq_of_reduced, BGG.Center.WeylReflectionPolynomial.dividedDifferenceWord_eq_zero_of_not_reduced, BGG.Center.WeylReflectionPolynomial.weylDividedDifference_comp") (uses := "divided_difference, weyl_length")
Products of divided differences along reduced words depend only on $`w`. Write them as $`\partial_w`. A nonreduced word gives zero. Thus $`\partial_u\partial_v=\partial_{uv}` for additive lengths, and zero otherwise.
:::

:::proof "nil_coxeter" (uses := "integral_length_inversions")
The output of $`\partial_i` is fixed by $`s_i`, giving $`\partial_i^2=0`. The product rule is $`\partial_i(fg)=(\partial_i f)g+(s_i f)\partial_i g`. Apply it to a linear generator times a polynomial and compare the two alternating products in the dihedral subgroup. The shorter terms from deleting internal letters vanish through adjacent repeats. The endpoint terms agree by transport of the associated roots. Induction on products of generators proves the braid identities. Reduced words are connected by braid moves, while a nonreduced word can be brought to an adjacent repeat.
:::

# B.5. Freeness over the invariant algebra
%%%
tag := "book-b-5"
number := false
%%%

:::lemma_ "top_difference" (lean := "BGG.Center.WeylReflectionPolynomial.dividedDifferenceWord_ne_zero_of_reduced, BGG.Center.WeylReflectionPolynomial.longest_dividedDifference_discriminant_ne_zero, BGG.Center.WeylReflectionPolynomial.exists_normalized_discriminant") (uses := "nil_coxeter")
There is a polynomial $`p` of degree at most $`\ell(w_0)` with $`\partial_{w_0}p=1`. One may normalize the product of the positive coroot lines.
:::

:::proof "top_difference"
Evaluate on a regular Weyl orbit. An indicator polynomial for an endpoint of a reduced word detects the full-length term, since no shorter subword reaches that endpoint. Thus the longest operator is nonzero. Its alternating transformation rule permits testing it on alternating polynomials. Such a polynomial is divisible by every positive coroot line, and the quotient by their product is invariant. Invariant linearity forces the value on the product to be nonzero. The degree bound makes that value constant, so divide by it.
:::

:::theorem "invariant_free_basis" (lean := "BGG.Center.WeylReflectionPolynomial.Chevalley.homogeneousBasis, BGG.Center.WeylReflectionPolynomial.Chevalley.homogeneousBasis_degree, BGG.Center.WeylReflectionPolynomial.Chevalley.homogeneousBasis_one, BGG.Center.WeylReflectionPolynomial.Chevalley.homogeneous_independent, BGG.Center.WeylReflectionPolynomial.Chevalley.homogeneous_span, BGG.Center.WeylReflectionPolynomial.coinvariant_finrank") (uses := "top_difference")
The algebra $`A` is free over $`R` on homogeneous representatives $`b_w` of degree $`\ell(w)`, with $`b_1=1`. In particular the coinvariant algebra $`A/(R_+ A)` has dimension $`|W|`.
:::

:::proof "invariant_free_basis" (uses := "nil_coxeter")
Take $`b_w` to be the component of degree $`\ell(w)` in $`\partial_{w^{-1}w_0}p`. If $`\ell(u)\geq\ell(w)` then $`\partial_u b_w=\delta_{u,w}`. In an invariant-linear relation, applying the operator for an index of maximal active length isolates its coefficient. To span, start with the greatest length $`d` for which some $`\partial_w f\ne0`. All these top outputs are invariant, since another simple operator gives zero. Subtract the corresponding invariant multiples of $`b_w` and descend in $`d`. Reduction modulo positive-degree invariants leaves the asserted basis of the quotient.
:::

# B.6. From a free basis to polynomial generators
%%%
tag := "book-b-6"
number := false
%%%

:::definition "reduced_gradient" (lean := "BGG.GradedPolynomialExtension.gradient, BGG.GradedPolynomialExtension.gradient_support, BGG.GradedPolynomialExtension.exists_selection") (uses := "invariant_free_basis")
Expand every partial derivative of $`f\in R` in the $`R`-basis $`b_w` and evaluate its invariant coefficients at the origin. Denote the resulting finite vector by $`G(f)`. For a homogeneous $`f` of positive degree $`d`, only coordinates with $`\ell(w)=d-1` can contribute. Select positive homogeneous $`f_j` whose vectors form a basis for the span of these reduced gradients.
:::

:::theorem "basic_invariants" (lean := "BGG.GradedPolynomialExtension.gradient_kernel_mem, BGG.GradedPolynomialExtension.invariantEval_surjective, BGG.GradedPolynomialExtension.differentials_independent, BGG.GradedPolynomialExtension.invariantEval_injective, BGG.Center.WeylReflectionPolynomial.Chevalley.polynomialIsomorphism, BGG.Center.WeylReflectionPolynomial.Chevalley.independent, BGG.Center.WeylReflectionPolynomial.Chevalley.generates") (uses := "reduced_gradient")
The selected invariants freely generate $`R` as a polynomial algebra over $`k`.
:::

:::proof "basic_invariants"
Given a homogeneous invariant of degree $`d>0`, subtract a scalar combination of the selected invariants of that degree to arrange $`G(f)=0`. Expand Euler's identity $`df=\sum_i X_i\partial_i f` and take the coefficient of $`b_1`. Each surviving product has invariant factors of degrees strictly less than $`d`. Indeed a basis vector of degree $`d-1` in a partial derivative would have constant coefficient, which the vanishing gradient excludes. Induction on degree proves generation.

For independence consider an invariant-linear relation among the differentials $`df_j`. Take the largest generator degree with nonzero coefficient. In the corresponding basis degree one lower, the derivative coordinates are constants. Comparing each monomial coefficient gives a scalar dependence among the selected gradients, a contradiction. Differentiating a polynomial relation of minimal positive degree would now make every partial derivative of the relation vanish after substitution. Minimality and characteristic zero force a constant relation, necessarily zero.
:::

# B.7. The degrees of basic invariants
%%%
tag := "book-b-7"
number := false
%%%

:::theorem "invariant_generator_degrees" (lean := "BGG.GradedPolynomialExtension.numerator_polynomial, BGG.GradedPolynomialExtension.degree_formula, BGG.Center.WeylReflectionPolynomial.Chevalley.exists_system, BGG.Center.WeylReflectionPolynomial.Chevalley.degrees_length_identity, BGG.Center.WeylReflectionPolynomial.Chevalley.degrees_product, BGG.Center.WeylReflectionPolynomial.Chevalley.degrees_lower_bound, BGG.Center.WeylReflectionPolynomial.Chevalley.degrees_minimum, BGG.Center.WeylReflectionPolynomial.Chevalley.no_linear, BGG.Center.WeylReflectionPolynomial.Chevalley.quadratic_ne") (uses := "basic_invariants")
There are $`r=\dim\mathfrak h` basic invariants. Their degrees $`d_i` satisfy

$$`\sum_{w\in W}t^{\ell(w)}
   =\prod_{i=1}^{r}(1+t+\cdots+t^{d_i-1}),\qquad
\prod_{i=1}^r d_i=|W|.`

All degrees are at least two, and two occurs when $`r>0`.
:::

:::proof "invariant_generator_degrees" (uses := "invariant_free_basis")
Count a homogeneous basis of $`A` first by ordinary monomials, then by products of monomials in the $`f_i` with the $`b_w`. This gives
$$`\prod_i(1-t^{d_i})=(1-t)^r\sum_{w\in W}t^{\ell(w)}.`
The order of vanishing at $`1` counts the generators since the sum has nonzero value $`|W|`. Cancel the common power and evaluate at $`1`. A fixed linear form must vanish because the simple roots separate Cartan elements. In positive rank the sum of the squares of all coroot lines is a nonzero quadratic invariant. With no degree-one generators, some basic generator must have degree two.
:::
