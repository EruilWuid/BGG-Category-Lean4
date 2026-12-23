<a id="top"></a>

# Appendix B. Finite representations and invariant polynomials

[← Appendix A](appendix-a.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Appendix C →](appendix-c.md)

**Where do polynomial generators come from?**

Section 1.10 uses two facts about polynomial invariants. Central symbols can be detected and lifted via the Cartan, and the invariant algebra itself is polynomial. The trace argument for the first fact requires the finite simple modules, whose existence in Section 1.6 is independent of complete reducibility. This order of dependence matters for the splitting argument at the start of this appendix.

## In this appendix

- [B.1. Splitting finite modules](#book-b-1)
- [B.2. Cartan restriction and trace lifts](#book-b-2)
- [B.3. Spanning invariants by traces](#book-b-3)
- [B.4. Divided differences](#book-b-4)
- [B.5. Freeness over the invariant algebra](#book-b-5)
- [B.6. From a free basis to polynomial generators](#book-b-6)
- [B.7. The degrees of basic invariants](#book-b-7)

**Suggested reading order**

[Diagonalizing the coroot in rank one](appendix-b.md#stmt-coroot_operator) · [Every invariant top component lifts](appendix-b.md#stmt-center_trace_generation) · [The nil-Coxeter relations](appendix-b.md#stmt-nil_coxeter) · [A homogeneous basis over the invariants](appendix-b.md#stmt-invariant_free_basis) · [The degrees of basic invariants](appendix-b.md#stmt-invariant_generator_degrees)

[Verso source](../blueprint/BGGBlueprint/AppendixB.lean)

<a id="book-b-1"></a>

## B.1. Splitting finite modules

<a id="stmt-coroot_operator"></a>

### Diagonalizing the coroot in rank one

*Lemma*

On any finite-dimensional module for an $\mathfrak{sl}_2$-triple over an algebraically closed field of characteristic zero, the operator $H$ of its coroot is diagonalizable.

**Lean declarations**

- [`BGG.FiniteRepresentationSl2.highest_generalized_has_weight`](../BGG/Lie/FiniteRepresentationSl2.lean#L108)
- [`BGG.FiniteRepresentationSl2.top_gen_has_weight`](../BGG/Lie/FiniteRepresentationSl2.lean#L354)
- [`BGG.FiniteRepresentationSl2.gen_has_weight_of_casimir_spectrum`](../BGG/Lie/FiniteRepresentationSl2.lean#L414)
- [`BGG.FiniteRepresentationSl2.isSemisimple_h`](../BGG/Lie/FiniteRepresentationSl2.lean#L561)

Statement dependencies · [Root triples and coroots](chapter-0.md#stmt-root_triples)

<a id="proof-coroot_operator"></a>

**Proof**

The endomorphism $C=H^2+2H+4FE$ commutes with the triple. Work on one primary component for $C$. Its eigenvalue is $m(m+2)$ for a nonnegative integer $m$, found by moving an eigenvector up to a primitive vector. Distinct nonnegative integers give distinct eigenvalues. The possible $H$-eigenvalues there lie in the string $m,m-2,\ldots,-m$.

For a generalized vector $v$ at the top we have $Ev=0$ and $F^{m+1}v=0$ by the bounds on that string. Induct on the generalized exponent. If $w=(H-m)v$ is a nonzero eigenvector, applying $E$ to $F^{m+1}v$ gives $(m+1)F^m w=0$, contradicting the nonzero bottom of the string of $w$. Thus $w=0$. The raising and lowering identities propagate the same conclusion down the generalized weight spaces. Finally sum over the primary components.

<a id="stmt-cyclic_finite_simple"></a>

### A finite cyclic quotient is simple

*Lemma*

Any nonzero finite-dimensional quotient of $M(\mu)$ is simple.

**Lean declarations**

- [`BGG.FiniteRepresentation.dominant_eq_of_centralCharacter_eq`](../BGG/Lie/FiniteRepresentationSemisimple.lean#L24)
- [`BGG.FiniteRepresentation.isSimple_of_verma_surjective`](../BGG/Lie/FiniteRepresentationSemisimple.lean#L66)

Statement dependencies · [Cartan semisimplicity and integral weights](chapter-0.md#stmt-finite_cartan_splitting)

<a id="proof-cyclic_finite_simple"></a>

**Proof**

Any nonzero submodule has a highest vector. Its label and the original top are both dominant integral. The center acts on both through the same character, so the two labels are in a common dot orbit. Uniqueness of the dominant representative makes them equal. The quotient has a one-dimensional top, so the submodule contains its generator.

Proof dependencies · [Necessity of dominant integrality](chapter-1.md#stmt-finite_highest_necessary) · [Central characters and dot orbits](chapter-1.md#stmt-center_character_orbits) · [Its universal property](chapter-1.md#stmt-verma_universal_property)

<a id="stmt-finite_complement"></a>

### Splitting off one simple

*Lemma*

Every nonzero finite-dimensional module contains a simple submodule with an invariant complement.

**Lean declarations**

- [`BGG.FiniteRepresentation.exists_top_weight`](../BGG/Lie/FiniteRepresentationSplitting.lean#L19)
- [`BGG.FiniteRepresentation.exists_complement_of_dual_iso`](../BGG/Lie/FiniteRepresentationSplitting.lean#L113)
- [`BGG.FiniteRepresentation.exists_simple_complement`](../BGG/Lie/FiniteRepresentationSplitting.lean#L182)

Statement dependencies · [A finite cyclic quotient is simple](appendix-b.md#stmt-cyclic_finite_simple)

<a id="proof-finite_complement"></a>

**Proof**

Choose a maximal weight and a nonzero vector there. Its cyclic span $S$ is simple by the previous lemma. Restriction from the transpose dual of the whole module to that of $S$ is surjective, and a top functional lifts in its own weight. The lift generates a finite highest-weight submodule, again simple, mapping isomorphically to the dual of $S$. Its annihilator in the original module is an invariant complement to $S$.

Proof dependencies · [Diagonalizing the coroot in rank one](appendix-b.md#stmt-coroot_operator)

<a id="proof-finite_complete_reducibility"></a>

### Proof of [Weyl’s complete reducibility theorem](chapter-0.md#stmt-finite_complete_reducibility)

Split off this simple summand and repeat on the smaller complement. The zero module is the base case. The passage between Lie and enveloping actions preserves the invariant subspaces, so the conclusion applies in both descriptions.

Proof dependencies · [Splitting off one simple](appendix-b.md#stmt-finite_complement)

[Back to the top](#top)

<a id="book-b-2"></a>

## B.2. Cartan restriction and trace lifts

<a id="stmt-center_invariant_restriction"></a>

### Restriction of invariant symbols

*Theorem*

Setting the root variables to zero gives an injection on Lie invariants $S(\mathfrak g)^{\mathfrak g}\to S(\mathfrak h)$.

**Lean declarations**

- [`BGG.Center.rootCartanRestriction_injective`](../BGG/Center/RootRestriction.lean#L31)
- [`BGG.Center.cartanRestriction_injective_on_adjoint_invariants`](../BGG/Center/SymmetricRestriction.lean#L94)

Statement dependencies · [Positive and negative root spaces](chapter-0.md#stmt-triangular_parts)

<a id="proof-center_invariant_restriction"></a>

**Proof**

Let an invariant with zero restriction have least nonzero root-variable degree $j>0$. Work over the coefficient domain $S(\mathfrak h)$. For the derivation of an opposite root vector, the only term reducing that degree differentiates in the chosen root variable and multiplies by a nonzero coroot linear form. All other terms preserve the filtration by powers of the root-variable ideal. The component in degree $j-1$ of the invariance equation therefore forces this partial derivative of the least component to vanish. Varying the root kills every partial derivative. In characteristic zero this contradicts its positive degree.

Proof dependencies · [Root triples and coroots](chapter-0.md#stmt-root_triples)

<a id="stmt-trace_lift"></a>

### A central lift of a trace polynomial

*Theorem*

Let $V$ be a finite-dimensional representation with an ordered weight basis of weights $\xi_j$ counted with multiplicity. Identify $\mathfrak h^*$ with $\mathfrak h$ by the Killing form, writing $\xi^\sharp$ for the image of $\xi$. For every $d\geq0$ there is $z$ in the center of PBW degree at most $d$ whose projected degree-$d$ component is

$$
\sum_j(\xi_j^\sharp)^d .
$$

**Lean declarations**

- [`BGG.Center.tracePolynomial_invariant`](../BGG/Center/TracePolynomial.lean#L72)
- [`BGG.Center.killingTracePolynomial_restriction`](../BGG/Center/TracePolynomialKilling.lean#L79)
- [`BGG.Center.quantumTrace_mem_center`](../BGG/Center/QuantumTrace.lean#L84)
- [`BGG.Center.centralTrace_polynomialSymbol`](../BGG/Center/TraceLift.lean#L41)
- [`BGG.Center.exists_central_harishChandra_top_trace`](../BGG/Center/TraceHarishChandra.lean#L56)

Statement dependencies · [The Cartan projection](chapter-1.md#stmt-center_projection) · [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis)

<a id="proof-trace_lift"></a>

**Proof**

For a basis $x_i$ of $\mathfrak g$ and Killing-dual basis $x^i$, form the matrix $\sum_i \pi_V(x_i)\otimes x^i$ over the enveloping algebra. Its covariance identity follows from invariance of the Killing pairing. Acting by a Lie generator on its $d$-th power gives a commutator with a scalar matrix of representation coefficients. The trace of this commutator vanishes because those coefficients commute with every entry. This proves centrality without cyclically permuting arbitrary noncommuting entries. The degree-$d$ symbol is computed in the commutative polynomial ring. Restriction to Cartan variables diagonalizes the representation part and gives the displayed sum.

[Back to the top](#top)

<a id="book-b-3"></a>

## B.3. Spanning invariants by traces

<a id="stmt-averaged_powers"></a>

### Averaged powers span

*Lemma*

Let $A_d(\xi)$ be the Reynolds average of $(\xi^\sharp)^d$. These averages for dominant integral $\xi$ span all ordinary homogeneous degree-$d$ invariants. They also lie in any subspace containing for each such $\xi$ a sum of averages of integral weights including $\xi$, provided every Weyl translate of every weight in that sum is at most $\xi$.

**Lean declarations**

- [`BGG.Center.invariant_homogeneous_mem_span_average_dual_nat_powers`](../BGG/Center/PowerSpanCoordinates.lean#L97)
- [`BGG.Center.averagedWeightPower`](../BGG/Center/TraceGeneration.lean#L80)
- [`BGG.Center.invariant_homogeneous_mem_of_traceFamilies`](../BGG/Center/TraceGeneration.lean#L99)

Statement dependencies · [Dominant integral weights](chapter-0.md#stmt-finite_dominant_integral)

<a id="proof-averaged_powers"></a>

**Proof**

A functional on degree-$d$ polynomials vanishing on all $d$-th powers of the natural-number grid of dominant weights gives a polynomial vanishing on that grid. Interpolation and the nonzero multinomial coefficients force the functional to vanish. Apply averaging to this spanning set. For the second assertion, induct over the finite Weyl-bounded set below $\xi$. Bring each lower weight in the sum to its dominant representative. Subtract the already obtained lower averages. The remaining positive multiple of $A_d(\xi)$ can be divided out in characteristic zero.

<a id="stmt-center_trace_generation"></a>

### Every invariant top component lifts

*Theorem*

Every ordinary homogeneous Weyl invariant of degree $d$ occurs as the degree-$d$ component of the Harish-Chandra projection of a central element of filtration degree at most $d$.

**Lean declarations**

- [`BGG.Center.exists_finite_simple_weight_representation`](../BGG/Center/FiniteSimpleTrace.lean#L17)
- [`BGG.Center.dominantIntegral_weylBounded`](../BGG/Center/FiniteSimpleTrace.lean#L49)
- [`BGG.Center.homogeneous_invariant_mem_harishChandraTopImage`](../BGG/Center/Surjective.lean#L18)

Statement dependencies · [A central lift of a trace polynomial](appendix-b.md#stmt-trace_lift) · [Averaged powers span](appendix-b.md#stmt-averaged_powers)

<a id="proof-center_trace_generation"></a>

**Proof**

Use the subspace of top components of projected central elements of filtration degree at most $d$. It consists of ordinary invariants because the translation part of the dot action does not change highest components. A finite simple of highest weight $\xi$ supplies a list of weights containing $\xi$ and satisfying all the orbit bounds. Its trace lift lies in the indicated filtration. Averaging the restriction of its symbol leaves it unchanged and writes it as a sum of averaged powers. The preceding lemma now applies. This is the degree-by-degree step used in Section 1.10.

Proof dependencies · [The finite-dimensional simple modules](chapter-1.md#stmt-finite_simple_criterion) · [The central character is dot invariant](chapter-1.md#stmt-dot_invariance)

[Back to the top](#top)

<a id="book-b-4"></a>

## B.4. Divided differences

Let $A=S(\mathfrak h)$ and $R=A^W$ for the ordinary action. A coroot $h_\alpha$ is a linear polynomial on $\mathfrak h^*$.

<a id="stmt-divided_difference"></a>

### Divided differences

*Definition*

The operator $\partial_i$ on $A$ is characterized by $h_i\partial_i f=f-s_i f$. The numerator vanishes on the reflection hyperplane and is divisible by $h_i$. This operator is $R$-linear and lowers positive homogeneous degree by one.

**Lean declarations**

- [`BGG.Center.WeylReflectionPolynomial.dividedDifference`](../BGG/Weight/WeylDividedDifference.lean#L25)
- [`BGG.Center.WeylReflectionPolynomial.line_mul_dividedDifference`](../BGG/Weight/WeylDividedDifference.lean#L30)
- [`BGG.Center.WeylReflectionPolynomial.rootLine_dvd_sub_action`](../BGG/Weight/WeylPolynomialRootCongruence.lean#L78)

Statement dependencies · [Root triples and coroots](chapter-0.md#stmt-root_triples)

<a id="stmt-nil_coxeter"></a>

### The nil-Coxeter relations

*Theorem*

Products of divided differences along reduced words depend only on $w$. Write them as $\partial_w$. A nonreduced word gives zero. Thus $\partial_u\partial_v=\partial_{uv}$ for additive lengths, and zero otherwise.

**Lean declarations**

- [`BGG.Center.WeylReflectionPolynomial.dividedDifference_squared`](../BGG/Weight/WeylDividedDifference.lean#L62)
- [`BGG.Center.WeylReflectionPolynomial.dividedDifference_mul`](../BGG/Weight/WeylDividedDifference.lean#L67)
- [`BGG.Center.WeylReflectionPolynomial.dividedDifference_braid`](../BGG/Weight/WeylDividedDifferenceBraid.lean#L141)
- [`BGG.Center.WeylReflectionPolynomial.dividedDifferenceWord_eq_of_reduced`](../BGG/Weight/WeylDividedDifferenceReduced.lean#L65)
- [`BGG.Center.WeylReflectionPolynomial.dividedDifferenceWord_eq_zero_of_not_reduced`](../BGG/Weight/WeylDividedDifferenceReduced.lean#L76)
- [`BGG.Center.WeylReflectionPolynomial.weylDividedDifference_comp`](../BGG/Weight/WeylDividedDifferenceReduced.lean#L109)

Statement dependencies · [Divided differences](appendix-b.md#stmt-divided_difference) · [Length and reduced expressions](chapter-0.md#stmt-weyl_length)

<a id="proof-nil_coxeter"></a>

**Proof**

The output of $\partial_i$ is fixed by $s_i$, giving $\partial_i^2=0$. The product rule is $\partial_i(fg)=(\partial_i f)g+(s_i f)\partial_i g$. Apply it to a linear generator times a polynomial and compare the two alternating products in the dihedral subgroup. The shorter terms from deleting internal letters vanish through adjacent repeats. The endpoint terms agree by transport of the associated roots. Induction on products of generators proves the braid identities. Reduced words are connected by braid moves, while a nonreduced word can be brought to an adjacent repeat.

Proof dependencies · [The inversion formula for length](chapter-0.md#stmt-integral_length_inversions)

[Back to the top](#top)

<a id="book-b-5"></a>

## B.5. Freeness over the invariant algebra

<a id="stmt-top_difference"></a>

### Normalizing the top polynomial

*Lemma*

There is a polynomial $p$ of degree at most $\ell(w_0)$ with $\partial_{w_0}p=1$. One may normalize the product of the positive coroot lines.

**Lean declarations**

- [`BGG.Center.WeylReflectionPolynomial.dividedDifferenceWord_ne_zero_of_reduced`](../BGG/Weight/WeylDividedDifferenceEvaluation.lean#L160)
- [`BGG.Center.WeylReflectionPolynomial.longest_dividedDifference_discriminant_ne_zero`](../BGG/Weight/WeylDividedDifferenceTop.lean#L63)
- [`BGG.Center.WeylReflectionPolynomial.exists_normalized_discriminant`](../BGG/Weight/WeylDividedDifferenceTop.lean#L80)

Statement dependencies · [The nil-Coxeter relations](appendix-b.md#stmt-nil_coxeter)

<a id="proof-top_difference"></a>

**Proof**

Evaluate on a regular Weyl orbit. An indicator polynomial for an endpoint of a reduced word detects the full-length term, since no shorter subword reaches that endpoint. Thus the longest operator is nonzero. Its alternating transformation rule permits testing it on alternating polynomials. Such a polynomial is divisible by every positive coroot line, and the quotient by their product is invariant. Invariant linearity forces the value on the product to be nonzero. The degree bound makes that value constant, so divide by it.

<a id="stmt-invariant_free_basis"></a>

### A homogeneous basis over the invariants

*Theorem*

The algebra $A$ is free over $R$ on homogeneous representatives $b_w$ of degree $\ell(w)$, with $b_1=1$. In particular the coinvariant algebra $A/(R_+ A)$ has dimension $|W|$.

**Lean declarations**

- [`BGG.Center.WeylReflectionPolynomial.Chevalley.homogeneousBasis`](../BGG/Weight/WeylHomogeneousFreeBasis.lean#L125)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.homogeneousBasis_degree`](../BGG/Weight/WeylHomogeneousFreeBasis.lean#L133)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.homogeneousBasis_one`](../BGG/Weight/WeylHomogeneousFreeBasis.lean#L130)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.homogeneous_independent`](../BGG/Weight/WeylHomogeneousFreeBasis.lean#L73)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.homogeneous_span`](../BGG/Weight/WeylHomogeneousFreeBasis.lean#L117)
- [`BGG.Center.WeylReflectionPolynomial.coinvariant_finrank`](../BGG/Weight/WeylCoinvariantBasis.lean#L101)

Statement dependencies · [Normalizing the top polynomial](appendix-b.md#stmt-top_difference)

<a id="proof-invariant_free_basis"></a>

**Proof**

Take $b_w$ to be the component of degree $\ell(w)$ in $\partial_{w^{-1}w_0}p$. If $\ell(u)\geq\ell(w)$ then $\partial_u b_w=\delta_{u,w}$. In an invariant-linear relation, applying the operator for an index of maximal active length isolates its coefficient. To span, start with the greatest length $d$ for which some $\partial_w f\ne0$. All these top outputs are invariant, since another simple operator gives zero. Subtract the corresponding invariant multiples of $b_w$ and descend in $d$. Reduction modulo positive-degree invariants leaves the asserted basis of the quotient.

Proof dependencies · [The nil-Coxeter relations](appendix-b.md#stmt-nil_coxeter)

[Back to the top](#top)

<a id="book-b-6"></a>

## B.6. From a free basis to polynomial generators

<a id="stmt-reduced_gradient"></a>

### Reduced gradients

*Definition*

Expand every partial derivative of $f\in R$ in the $R$-basis $b_w$ and evaluate its invariant coefficients at the origin. Denote the resulting finite vector by $G(f)$. For a homogeneous $f$ of positive degree $d$, only coordinates with $\ell(w)=d-1$ can contribute. Select positive homogeneous $f_j$ whose vectors form a basis for the span of these reduced gradients.

**Lean declarations**

- [`BGG.GradedPolynomialExtension.gradient`](../BGG/Weight/GradedPolynomialGradient.lean#L31)
- [`BGG.GradedPolynomialExtension.gradient_support`](../BGG/Weight/GradedPolynomialGradient.lean#L40)
- [`BGG.GradedPolynomialExtension.exists_selection`](../BGG/Weight/GradedPolynomialSelection.lean#L28)

Statement dependencies · [A homogeneous basis over the invariants](appendix-b.md#stmt-invariant_free_basis)

<a id="stmt-basic_invariants"></a>

### Algebraically independent generators

*Theorem*

The selected invariants freely generate $R$ as a polynomial algebra over $k$.

**Lean declarations**

- [`BGG.GradedPolynomialExtension.gradient_kernel_mem`](../BGG/Weight/GradedPolynomialEuler.lean#L49)
- [`BGG.GradedPolynomialExtension.invariantEval_surjective`](../BGG/Weight/GradedPolynomialGeneration.lean#L65)
- [`BGG.GradedPolynomialExtension.differentials_independent`](../BGG/Weight/GradedPolynomialIndependence.lean#L68)
- [`BGG.GradedPolynomialExtension.invariantEval_injective`](../BGG/Weight/GradedPolynomialEquivalence.lean#L37)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.polynomialIsomorphism`](../BGG/Weight/WeylPolynomialGenerators.lean#L59)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.independent`](../BGG/Weight/WeylPolynomialGenerators.lean#L73)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.generates`](../BGG/Weight/WeylPolynomialGenerators.lean#L76)

Statement dependencies · [Reduced gradients](appendix-b.md#stmt-reduced_gradient)

<a id="proof-basic_invariants"></a>

**Proof**

Given a homogeneous invariant of degree $d>0$, subtract a scalar combination of the selected invariants of that degree to arrange $G(f)=0$. Expand Euler's identity $df=\sum_i X_i\partial_i f$ and take the coefficient of $b_1$. Each surviving product has invariant factors of degrees strictly less than $d$. Indeed a basis vector of degree $d-1$ in a partial derivative would have constant coefficient, which the vanishing gradient excludes. Induction on degree proves generation.

For independence consider an invariant-linear relation among the differentials $df_j$. Take the largest generator degree with nonzero coefficient. In the corresponding basis degree one lower, the derivative coordinates are constants. Comparing each monomial coefficient gives a scalar dependence among the selected gradients, a contradiction. Differentiating a polynomial relation of minimal positive degree would now make every partial derivative of the relation vanish after substitution. Minimality and characteristic zero force a constant relation, necessarily zero.

[Back to the top](#top)

<a id="book-b-7"></a>

## B.7. The degrees of basic invariants

<a id="stmt-invariant_generator_degrees"></a>

### The degrees of basic invariants

*Theorem*

There are $r=\dim\mathfrak h$ basic invariants. Their degrees $d_i$ satisfy

$$
\sum_{w\in W}t^{\ell(w)}
   =\prod_{i=1}^{r}(1+t+\cdots+t^{d_i-1}),\qquad
\prod_{i=1}^r d_i=|W|.
$$

All degrees are at least two, and two occurs when $r>0$.

**Lean declarations**

- [`BGG.GradedPolynomialExtension.numerator_polynomial`](../BGG/Weight/GradedPolynomialHilbert.lean#L58)
- [`BGG.GradedPolynomialExtension.degree_formula`](../BGG/Weight/GradedPolynomialDegrees.lean#L20)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.exists_system`](../BGG/Weight/WeylPolynomialGenerators.lean#L47)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.degrees_length_identity`](../BGG/Weight/WeylPolynomialGenerators.lean#L93)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.degrees_product`](../BGG/Weight/WeylPolynomialGenerators.lean#L83)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.degrees_lower_bound`](../BGG/Weight/WeylPolynomialGenerators.lean#L86)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.degrees_minimum`](../BGG/Weight/WeylPolynomialGenerators.lean#L89)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.no_linear`](../BGG/Weight/WeylLowDegreeInvariants.lean#L47)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.quadratic_ne`](../BGG/Weight/WeylLowDegreeInvariants.lean#L75)

Statement dependencies · [Algebraically independent generators](appendix-b.md#stmt-basic_invariants)

<a id="proof-invariant_generator_degrees"></a>

**Proof**

Count a homogeneous basis of $A$ first by ordinary monomials, then by products of monomials in the $f_i$ with the $b_w$. This gives

$$
\prod_i(1-t^{d_i})=(1-t)^r\sum_{w\in W}t^{\ell(w)}.
$$

The order of vanishing at $1$ counts the generators since the sum has nonzero value $|W|$. Cancel the common power and evaluate at $1$. A fixed linear form must vanish because the simple roots separate Cartan elements. In positive rank the sum of the squares of all coroot lines is a nonzero quadratic invariant. With no degree-one generators, some basic generator must have degree two.

Proof dependencies · [A homogeneous basis over the invariants](appendix-b.md#stmt-invariant_free_basis)

[Back to the top](#top)

---

[← Appendix A](appendix-a.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Appendix C →](appendix-c.md)
