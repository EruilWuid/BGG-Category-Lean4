<a id="top"></a>

# Chapter 0. Review of Semisimple Lie Algebras

[Contents](README.md) · [Lean guide](lean-guide.md) · [Chapter 1 →](chapter-1.md)

**Which structure will the representation theory use?**

A Verma module starts with a single vector. To make that sentence precise we need a choice of positive roots, a way to order products in an enveloping algebra and a convention for comparing weights. This chapter fixes all three. Later chapters use the shifted action of the Weyl group, so it is worth keeping track of which statements here use the ordinary action.

Throughout the main text $k$ is an algebraically closed field of characteristic zero and $\mathfrak g$ is a finite-dimensional semisimple Lie algebra. We choose a Cartan subalgebra $\mathfrak h$ and a base $\Delta$ of the corresponding root system $\Phi$. Some of the algebraic results apply over smaller fields or over a commutative ring. Their statements specify the extra generality.

## In this chapter

- [0.1. Cartan Decomposition](#book-0-1)
- [0.2. Root Systems](#book-0-2)
- [0.3. Weyl Groups](#book-0-3)
- [0.4. Chevalley–Bruhat Ordering of $W$](#book-0-4)
- [0.5. Universal Enveloping Algebras](#book-0-5)
- [0.6. Integral Weights](#book-0-6)
- [0.7. Representations](#book-0-7)
- [0.8. Finite Dimensional Modules](#book-0-8)
- [0.9. Simple Modules for $\mathfrak{sl}_2(\mathbb C)$](#book-0-9)

**Suggested reading order**

[Triangular decomposition](chapter-0.md#stmt-triangular_decomposition) · [Length and reduced expressions](chapter-0.md#stmt-weyl_length) · [The reduced subword criterion](chapter-0.md#stmt-bruhat_subword) · [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis) · [The negative and Borel factors](chapter-0.md#stmt-verma_triangular_factorization)

**Reading the Lean files**

The PBW construction takes an explicit finite basis indexed by Fin n over a commutative ring. The order lives on these indices. In the weight files, a base of the root system supplies the simple-root indices. Choosing either basis has mathematical consequences for the formulas, so both choices are visible arguments.

[Verso source](../blueprint/BGGBlueprint/Chapter0.lean)

<a id="book-0-1"></a>

## 0.1. Cartan Decomposition

Humphreys, p. 1 · [Verso source](../blueprint/BGGBlueprint/Chapter0.lean#L53)

Fixing $\mathfrak h$ turns the adjoint representation into a simultaneous eigenvalue problem. For $\alpha\in\mathfrak h^*$ put

$$
\mathfrak g_\alpha=\{x\in\mathfrak g:[h,x]=\alpha(h)x\text{ for every }h\in\mathfrak h\}.
$$

The zero space in this grading is $\mathfrak h$ itself. The nonzero weights that occur are the roots. Choosing positive roots separates operators that raise weights from operators that lower them.

<a id="stmt-triangular_parts"></a>

### Positive and negative root spaces

*Definition*

Write $\mathfrak n^+=\sum_{\alpha>0}\mathfrak g_\alpha$ and $\mathfrak n^-=\sum_{\alpha>0}\mathfrak g_{-\alpha}$. Our Borel subalgebra is $\mathfrak b=\mathfrak h+\mathfrak n^+$. In the formal development these are Lie subalgebras, so we can take their enveloping algebras and restrict representations along the inclusions.

**Lean declarations**

- [`BGG.Lie.RootTriangular.nNeg`](../BGG/Lie/RootTriangular.lean#L50)
- [`BGG.Lie.RootTriangular.nPos`](../BGG/Lie/RootTriangular.lean#L52)
- [`BGG.Lie.RootTriangular.bPos`](../BGG/Lie/RootTriangular.lean#L54)

<a id="stmt-triangular_decomposition"></a>

### Triangular decomposition

*Theorem*

Addition gives a vector space isomorphism

$$
\mathfrak n^-\oplus\mathfrak h\oplus\mathfrak n^+\simeq\mathfrak g.
$$

A basis of $\mathfrak h$ together with one nonzero vector in each root space gives a basis of $\mathfrak g$.

**Lean declarations**

- [`BGG.Lie.RootTriangular.triangularEquiv`](../BGG/Lie/RootTriangular.lean#L60)
- [`BGG.Lie.RootTriangular.fullRootBasis`](../BGG/Lie/FullRootBasis.lean#L116)
- [`BGG.Lie.RootTriangular.nPos_eq_rootSpace_sum`](../BGG/Lie/RootTriangular.lean#L67)
- [`BGG.Lie.RootTriangular.nNeg_eq_rootSpace_sum`](../BGG/Lie/RootTriangular.lean#L75)

Statement dependencies · [Positive and negative root spaces](chapter-0.md#stmt-triangular_parts)

<a id="proof-triangular_decomposition"></a>

**Proof**

The Cartan action on $\mathfrak g$ splits into its distinct weight spaces. Each nonzero root space is a line. Choose one generator on each line and partition these vectors according to the sign of the root. The resulting three spans are independent and exhaust the algebra. The identity $[\mathfrak g_\alpha,\mathfrak g_\beta]\subseteq\mathfrak g_{\alpha+\beta}$ makes both signed spans closed under brackets.

[Back to the top](#top)

<a id="book-0-2"></a>

## 0.2. Root Systems

Humphreys, p. 3 · [Verso source](../blueprint/BGGBlueprint/Chapter0.lean#L81)

The reflection associated with a root acts on weights by $s_\alpha(\xi)=\xi-\xi(h_\alpha)\alpha$. The coroot $h_\alpha$ is normalized by $\alpha(h_\alpha)=2$. In particular, changing the sign of a root preserves its reflection.

<a id="stmt-root_triples"></a>

### Root triples and coroots

*Lemma*

For each root choose opposite vectors $e_\alpha\in\mathfrak g_\alpha$ and $f_\alpha\in\mathfrak g_{-\alpha}$ with $[e_\alpha,f_\alpha]=h_\alpha$. Together with $h_\alpha$ they satisfy the three standard relations of $\mathfrak{sl}_2$.

**Lean declarations**

- [`BGG.Lie.RootTriangular.fullRootVector_mem`](../BGG/Lie/FullRootBasis.lean#L24)
- [`BGG.Lie.RootTriangular.fullRootOpposite_mem`](../BGG/Lie/FullRootBasis.lean#L27)
- [`BGG.Lie.RootTriangular.fullRootOpposite_lie`](../BGG/Lie/FullRootBasis.lean#L33)

<a id="proof-root_triples"></a>

**Proof**

Use the triple attached to the root and its coroot by the split semisimple root decomposition. Its opposite bracket is $[f_\alpha,e_\alpha]=-h_\alpha$. The two brackets with $h_\alpha$ follow by evaluating $\alpha$ and $-\alpha$ at $h_\alpha$.

<a id="stmt-simple_positivity"></a>

### Simple reflections and positivity

*Lemma*

A simple reflection $s_i$ sends a positive root to a positive root except when that root is $\alpha_i$.

**Lean declarations**

- [`BGG.RootWords.simple_isPos_iff`](../BGG/Weight/RootPairingWords.lean#L113)

<a id="proof-simple_positivity"></a>

**Proof**

Only the coefficient of $\alpha_i$ can change under $s_i$. If some other coefficient is positive the reflected root must remain positive, since a root cannot have coefficients of both signs. A reduced root system has just one positive root on the line of $\alpha_i$.

[Back to the top](#top)

<a id="book-0-3"></a>

## 0.3. Weyl Groups

Humphreys, p. 4 · [Verso source](../blueprint/BGGBlueprint/Chapter0.lean#L105)

An expression in simple reflections gives a path between chambers. A shortest expression crosses each separating wall once. We use both the resulting numerical length and explicit lists of simple generators.

<a id="stmt-weyl_length"></a>

### Length and reduced expressions

*Definition*

The Weyl group $W$ is generated by the simple reflections. The length $\ell(w)$ is the least number of letters in an expression for $w$. An expression attaining this number is reduced.

**Lean declarations**

- [`BGG.Weight.weylWord`](../BGG/Weight/WeylLength.lean#L31)
- [`BGG.Weight.weylLength`](../BGG/Weight/WeylLength.lean#L79)
- [`BGG.Weight.WeylReduced`](../BGG/Weight/WeylLength.lean#L83)
- [`BGG.RootWords.word_surjective`](../BGG/Weight/RootPairingWords.lean#L69)

<a id="stmt-integral_length_inversions"></a>

### The inversion formula for length

*Theorem*

For a finite reduced crystallographic root system with chosen simple roots, define
$\ell(w)$ as the least number of simple reflections in an expression for
$w$. Then

$$
\ell(w)=|\{\alpha>0:w\alpha<0\}|=|\{\alpha>0:w^{-1}\alpha<0\}|.
$$

[Proof in §D.1](appendix-d.md#proof-integral_length_inversions)

**Lean declarations**

- [`BGG.RootWords.length_eq_card_inverse_inversions`](../BGG/Weight/RootPairingLength.lean#L135)
- [`BGG.RootWords.length_eq_card_inversions`](../BGG/Weight/RootPairingLength.lean#L147)

The inversion count is proved in [Appendix D](appendix-d.md#top). For example, the simple transpositions of three coordinates generate the group of type $A_2$. Its longest element reverses the order of the coordinates, turning three positive roots negative.

<a id="stmt-weyl_descent"></a>

### Descent and strong exchange

*Theorem*

Right multiplication by $s_i$ changes the length by one. It decreases the length exactly when $w\alpha_i<0$. More generally, if $t$ is a reflection and $\ell(tw)<\ell(w)$, one can delete one letter from a reduced expression of $w$ to obtain an expression for $tw$.

**Lean declarations**

- [`BGG.Weight.weylLength_right_descent_iff`](../BGG/Weight/WeylInversions.lean#L80)
- [`BGG.Weight.weylLength_mul_simple`](../BGG/Weight/WeylInversions.lean#L110)
- [`BGG.Weight.weylWord_strong_exchange`](../BGG/Weight/WeylInversions.lean#L258)

Statement dependencies · [Length and reduced expressions](chapter-0.md#stmt-weyl_length)

<a id="proof-weyl_descent"></a>

**Proof**

In counting inversions for $ws_i$, the reflection $s_i$ permutes the positive roots other than $\alpha_i$. The remaining contribution changes by exactly one. For the deletion statement, follow the root of $t$ through the reduced word until its sign changes. At that step the root is simple. Conjugating its reflection back through the preceding letters cancels precisely the corresponding letter.

Proof dependencies · [Simple reflections and positivity](chapter-0.md#stmt-simple_positivity) · [The inversion formula for length](chapter-0.md#stmt-integral_length_inversions)

[Back to the top](#top)

<a id="book-0-4"></a>

## 0.4. Chevalley–Bruhat Ordering of $W$

Humphreys, p. 5 · [Verso source](../blueprint/BGGBlueprint/Chapter0.lean#L134)

<a id="stmt-bruhat_order"></a>

### Bruhat order

*Definition*

Bruhat order is generated by the moves $x\mapsto tx$ with $t$ a reflection and $\ell(tx)>\ell(x)$. We put $1$ at the bottom. A right reflection gives the same relation because conjugation takes reflections to reflections.

**Lean declarations**

- [`BGG.Weight.WeylBruhatStep`](../BGG/Weight/WeylBruhat.lean#L16)
- [`BGG.Weight.WeylBruhatLE`](../BGG/Weight/WeylBruhat.lean#L21)
- [`BGG.Weight.weylBruhatLE_antisymm`](../BGG/Weight/WeylBruhat.lean#L39)

Statement dependencies · [Length and reduced expressions](chapter-0.md#stmt-weyl_length)

<a id="stmt-bruhat_subword"></a>

### The reduced subword criterion

*Theorem*

Fix any reduced word for $y$. Then $x\leq y$ exactly when some subword, taken in the original order, is a reduced word for $x$.

**Lean declarations**

- [`BGG.Weight.weylBruhatLE_iff_reduced_subword`](../BGG/Weight/WeylBruhat.lean#L222)
- [`BGG.Weight.weylBruhatLE_simpleMax_mono`](../BGG/Weight/WeylBruhat.lean#L125)

Statement dependencies · [Bruhat order](chapter-0.md#stmt-bruhat_order)

<a id="proof-bruhat_subword"></a>

**Proof**

For the forward implication work backwards down a chain, using strong exchange to delete a letter and deleting redundant letters if necessary. In the other direction read the chosen word one letter at a time. When the last letter is retained, use monotonicity of the operation taking an element to the longer of it and its product with that simple reflection. When it is skipped, extend the upper bound by one step.

Proof dependencies · [Descent and strong exchange](chapter-0.md#stmt-weyl_descent)

<a id="stmt-bruhat_thin"></a>

### Thinness of two-step intervals

*Corollary*

If $x<z$ and $\ell(z)=\ell(x)+2$, exactly two elements lie strictly between them. The four edges of such an interval will form a square in the BGG complex.

**Lean declarations**

- [`BGG.Weight.rank_two_thin`](../BGG/Weight/WeylBruhatThinness.lean#L84)

Statement dependencies · [Bruhat order](chapter-0.md#stmt-bruhat_order)

<a id="proof-bruhat_thin"></a>

**Proof**

Choose a descent of the top element. The lifting property compares the two middle ranks before and after that descent. When it is also a descent of the bottom element, transport the middle elements to a shorter interval. In the remaining case the descent of the top and the ascent of the bottom give the two distinct possibilities. Section 6.7 uses this two-element description to control signs.

Proof dependencies · [The reduced subword criterion](chapter-0.md#stmt-bruhat_subword)

[Back to the top](#top)

<a id="book-0-5"></a>

## 0.5. Universal Enveloping Algebras

Humphreys, p. 6 · [Verso source](../blueprint/BGGBlueprint/Chapter0.lean#L160)

Set $U=U(\mathfrak g)$. The defining relation $xy-yx=[x,y]$ is a rule for moving generators past one another. A basis theorem must also show that all possible reorderings give the same answer. The argument in [Appendix A](appendix-a.md#top) resolves the only overlapping reductions by the Jacobi identity.

For the next three assertions take a Lie algebra with a finite ordered basis $e_0,\ldots,e_{r-1}$ over a commutative ring $R$. Write $\iota$ for its canonical map to the enveloping algebra.

<a id="stmt-pbw_words"></a>

### Ordered words

*Definition*

An *ordered word* is a finite sequence $i_1\leq\cdots\leq i_m$ in
$\{0,\ldots,r-1\}$. Its ordered monomial is

$$
e_{i_1}\cdots e_{i_m}:=\iota(e_{i_1})\cdots\iota(e_{i_m})\in U_R(\mathfrak g).
$$

The empty word represents $1$. Linear combinations of ordered words always
have finite support.

**Lean declarations**

- [`BGG.PBW.OrderedWord`](../BGG/Enveloping/PBW/NormalForm.lean#L11)

<a id="stmt-pbw_basis"></a>

### The Poincaré–Birkhoff–Witt theorem

*Theorem*

The ordered monomials form an $R$-basis of $U_R(\mathfrak g)$. Equivalently,
evaluation induces an $R$-linear isomorphism

$$
R^{(\mathrm{Ord}_r)}\;\xrightarrow{\ \sim\ }\;U_R(\mathfrak g),
$$

where $\mathrm{Ord}_r$ is the set of ordered words and the superscript denotes
finitely supported functions.

[Proof in §A.3](appendix-a.md#proof-pbw_basis)

**Lean declarations**

- [`BGG.PBW.orderedMonomialBasis`](../BGG/Enveloping/PBW/Basis.lean#L81)
- [`BGG.PBW.orderedMonomials_linearIndependent`](../BGG/Enveloping/PBW/Basis.lean#L89)

Statement dependencies · [Ordered words](chapter-0.md#stmt-pbw_words)

<a id="stmt-pbw_lie_injection"></a>

### The canonical Lie map is injective

*Corollary*

The canonical map $\iota:\mathfrak g\to U_R(\mathfrak g)$ is injective.

[Proof in §A.3](appendix-a.md#proof-pbw_lie_injection)

**Lean declarations**

- [`BGG.PBW.iota_injective_of_basis`](../BGG/Enveloping/PBW/Basis.lean#L122)

<a id="stmt-pbw_domain"></a>

### No zero divisors in the enveloping algebra

*Theorem*

If $R=k$ is a field, then the enveloping algebra of every finite-dimensional
$k$-Lie algebra has no zero divisors and is nonzero.

[Proof in §A.4](appendix-a.md#proof-pbw_domain)

**Lean declarations**

- [`BGG.enveloping_isDomain`](../BGG/Enveloping/Domain.lean#L40)

<a id="stmt-pbw_noetherian"></a>

### Left noetherianity

*Theorem*

Over a field, the enveloping algebra of a finite-dimensional Lie algebra is left noetherian.

**Lean declarations**

- [`BGG.enveloping_isNoetherianRing`](../BGG/Enveloping/Noetherian.lean#L22)

Statement dependencies · [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis)

<a id="proof-pbw_noetherian"></a>

**Proof**

Assign to a left ideal the commutative monomial ideal generated by its leading PBW exponents. A strict inclusion gives a strict inclusion of these initial ideals by leading-term cancellation. An infinite strictly increasing chain would therefore contradict noetherianity of a polynomial ring in finitely many variables.

Proof dependencies · [Leading ideals](appendix-a.md#stmt-initial_ideal)

<a id="stmt-verma_triangular_factorization"></a>

### The negative and Borel factors

*Lemma*

Multiplication induces a $k$-linear isomorphism

$$
U(\mathfrak n^-)\otimes_k U(\mathfrak b)\;\xrightarrow{\ \sim\ }\;U(\mathfrak g),\qquad u\otimes b\longmapsto ub.
$$

**Lean declarations**

- [`BGG.Enveloping.negativeBorelPBWEquiv`](../BGG/Enveloping/Triangular.lean#L32)

<a id="proof-verma_triangular_factorization"></a>

**Proof**

Order a basis of $\mathfrak g$ by putting a basis of $\mathfrak n^-$
before a basis of $\mathfrak b$. Every ordered PBW word then has a unique
negative part followed by a Borel part. Thus multiplication sends the
tensor-product PBW basis bijectively to the PBW basis of $U(\mathfrak g)$.
The assertion is a linear factorization. The two factors need not commute.

Proof dependencies · [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis)

[Back to the top](#top)

<a id="book-0-6"></a>

## 0.6. Integral Weights

Humphreys, p. 7 · [Verso source](../blueprint/BGGBlueprint/Chapter0.lean#L216)

<a id="stmt-weight_order"></a>

### Root order on weights

*Definition*

For weights $\mu,\lambda$ write $\mu\leq\lambda$ when $\lambda-\mu=\sum_i n_i\alpha_i$ with $n_i\in\mathbb N$. This is a partial order on the whole weight space. Comparability implies membership in one coset of the root lattice $Q$.

**Lean declarations**

- [`BGG.WeightLE`](../BGG/Weight/Order.lean#L32)
- [`BGG.positiveCombination`](../BGG/Weight/Order.lean#L16)
- [`BGG.weightLE_antisymm`](../BGG/Weight/Order.lean#L47)
- [`BGG.rootWeightOrder`](../BGG/Weight/Order.lean#L84)

<a id="stmt-finite_dominant_integral"></a>

### Dominant integral weights

*Definition*

A weight $\lambda$ is dominant integral if, for each simple coroot $h_i$,
there exists $n_i\in\mathbb N$ with $\lambda(h_i)=n_i$ in $k$.

**Lean declarations**

- [`BGG.DominantIntegral`](../BGG/Verma/Dominant.lean#L14)

<a id="stmt-weyl_vector"></a>

### The Weyl vector

*Lemma*

The Weyl vector $\rho=\tfrac12\sum_{\alpha>0}\alpha$ has $\rho(h_i)=1$ at every simple coroot. The longest element $w_0$ sends it to $-\rho$.

**Lean declarations**

- [`BGG.Center.rho_coroot`](../BGG/Center/DotOrbit.lean#L78)
- [`BGG.Weight.longest_smul_rho`](../BGG/Weight/LongestWeylRho.lean#L80)

<a id="proof-weyl_vector"></a>

**Proof**

On summing the positive roots, $s_i$ replaces just $\alpha_i$ by $-\alpha_i$. Thus $s_i\rho=\rho-\alpha_i$, which determines its coroot value. The inversion set of the longest element is the entire positive system, so every root in the sum changes sign.

Proof dependencies · [Simple reflections and positivity](chapter-0.md#stmt-simple_positivity) · [The inversion formula for length](chapter-0.md#stmt-integral_length_inversions)

<a id="stmt-integral_lattice"></a>

### Root and weight lattices

*Definition*

The integral weights form the lattice $P$ of weights taking integral values on the coroots. It suffices to test the simple coroots. This lattice is $W$-stable and contains $Q$. For $\mathfrak{sl}_2$, the coordinate $\lambda(h)$ identifies $P$ with $\mathbb Z$ and $Q$ with $2\mathbb Z$.

**Lean declarations**

- [`BGG.FiniteCharacter.integralLattice`](../BGG/Weight/IntegralCharacterLattice.lean#L29)
- [`BGG.FiniteCharacter.lattice_weyl`](../BGG/Weight/IntegralCharacterLattice.lean#L46)

[Back to the top](#top)

<a id="book-0-7"></a>

## 0.7. Representations

Humphreys, p. 8 · [Verso source](../blueprint/BGGBlueprint/Chapter0.lean#L243)

<a id="stmt-lie_and_uea"></a>

### Lie modules and enveloping actions

*Theorem*

A representation of $\mathfrak g$ extends to a left $U$-module. The action of $\iota(x)$ on a vector is the given Lie action of $x$. Restriction recovers the Lie action, and the two notions of submodule agree.

**Lean declarations**

- [`BGG.envelopingModule`](../BGG/Enveloping/Action.lean#L13)
- [`BGG.restrictEnveloping`](../BGG/Enveloping/Restriction.lean#L13)
- [`BGG.envelopingModule_ι_smul`](../BGG/Enveloping/Action.lean#L28)
- [`BGG.envelopingLieSubmoduleEquiv`](../BGG/Enveloping/Submodules.lean#L45)

<a id="proof-lie_and_uea"></a>

**Proof**

The map from $\mathfrak g$ to endomorphisms preserves the bracket, so it extends through the universal property of $U$. A subspace stable under all Lie generators is stable under every product of generators and every linear combination of those products. The converse follows by restriction.

A weight vector of weight $\mu$ satisfies $hv=\mu(h)v$ for every $h\in\mathfrak h$. Moving $h$ past $x\in\mathfrak g_\alpha$ gives $h(xv)=(\mu+\alpha)(h)xv$. This calculation controls all the support arguments in Chapter 1.

[Back to the top](#top)

<a id="book-0-8"></a>

## 0.8. Finite Dimensional Modules

Humphreys, p. 9 · [Verso source](../blueprint/BGGBlueprint/Chapter0.lean#L259)

<a id="stmt-finite_complete_reducibility"></a>

### Weyl’s complete reducibility theorem

*Theorem*

Every finite-dimensional $\mathfrak g$-module is a direct sum of simple modules.

[Proof in §B.1](appendix-b.md#proof-finite_complete_reducibility)

**Lean declarations**

- [`BGG.FiniteRepresentation.isSemisimpleModule_of_finite`](../BGG/Lie/FiniteRepresentationSplitting.lean#L314)
- [`BGG.FiniteRepresentation.enveloping_isSemisimpleModule`](../BGG/Lie/FiniteRepresentationSplitting.lean#L325)

Statement dependencies · [Lie modules and enveloping actions](chapter-0.md#stmt-lie_and_uea)

<a id="stmt-finite_cartan_splitting"></a>

### Cartan semisimplicity and integral weights

*Lemma*

On a finite-dimensional representation the Cartan acts semisimply. Every occurring weight is integral.

**Lean declarations**

- [`BGG.FiniteRepresentation.isSemisimple_cartan`](../BGG/Lie/FiniteRepresentationCartan.lean#L27)
- [`BGG.FiniteRepresentation.weightSemisimple`](../BGG/Lie/FiniteRepresentationCartan.lean#L44)
- [`BGG.FiniteCharacter.weight_integral`](../BGG/Weight/IntegralCharacterLattice.lean#L76)

Statement dependencies · [Root and weight lattices](chapter-0.md#stmt-integral_lattice)

<a id="proof-finite_cartan_splitting"></a>

**Proof**

Restrict to the triples attached to the simple roots. In each finite string the coroot acts diagonally with integral eigenvalues. The coroot operators commute and span the Cartan action. Simultaneous decomposition into their eigenspaces gives the weight decomposition for $\mathfrak h$.

Proof dependencies · [Root triples and coroots](chapter-0.md#stmt-root_triples) · [Diagonalizing the coroot in rank one](appendix-b.md#stmt-coroot_operator)

The proof of complete reducibility is supplied in [Appendix B](appendix-b.md#top). It uses the Casimir calculation in rank one, the existence of highest vectors and a splitting argument with central characters. The finite-dimensional classification in Section 1.6 does not require the complete character formula.

[Back to the top](#top)

<a id="book-0-9"></a>

## 0.9. Simple Modules for $\mathfrak{sl}_2(\mathbb C)$

Humphreys, p. 9 · [Verso source](../blueprint/BGGBlueprint/Chapter0.lean#L279)

Write $e,f,h$ for generators with $[h,e]=2e$, $[h,f]=-2f$ and $[e,f]=h$. If $v$ is killed by $e$ and $hv=\lambda v$, the useful basis for computation is $v_i=f^i v$.

<a id="stmt-sl2_string"></a>

### The rank-one string formulas

*Lemma*

In the rank-one model over $\mathbb C$,

$$
fv_i=v_{i+1},\qquad hv_i=(\lambda-2i)v_i,\qquad ev_{i+1}=(i+1)(\lambda-i)v_i,\qquad ev_0=0.
$$

**Lean declarations**

- [`BGG.Sl2.Verma.lower_v`](../BGG/Examples/Sl2/Model.lean#L23)
- [`BGG.Sl2.Verma.cartan_v`](../BGG/Examples/Sl2/Model.lean#L26)
- [`BGG.Sl2.Verma.raise_v_succ`](../BGG/Examples/Sl2/Model.lean#L36)
- [`BGG.Sl2.Verma.raise_v_zero`](../BGG/Examples/Sl2/Model.lean#L34)

<a id="proof-sl2_string"></a>

**Proof**

Move $h$ and $e$ past successive copies of $f$. Each passage of $h$ lowers the eigenvalue by two. Moving $e$ through $i+1$ copies sums the arithmetic progression $\lambda,\lambda-2,\ldots,\lambda-2i$. This gives the displayed coefficient. Dividing $v_i$ by $i!$ gives the alternate normalization with a factor $i+1$ in the lowering operator.

Proof dependencies · [Root triples and coroots](chapter-0.md#stmt-root_triples)

<a id="stmt-sl2_finite"></a>

### The finite simple quotient in rank one

*Theorem*

For $m\in\mathbb N$ the first $m+1$ vectors give a simple quotient of highest weight $m$ and dimension $m+1$. Its weights are $m,m-2,\ldots,-m$ with multiplicity one.

**Lean declarations**

- [`BGG.Sl2.Verma.finite_irreducible`](../BGG/Examples/Sl2/FiniteRepresentation.lean#L60)
- [`BGG.Sl2.Verma.finiteSpace_finrank`](../BGG/Examples/Sl2/FiniteRepresentation.lean#L75)
- [`BGG.Sl2.Verma.finite_simple`](../BGG/Examples/Sl2/FiniteQuotient.lean#L170)

Statement dependencies · [The rank-one string formulas](chapter-0.md#stmt-sl2_string)

<a id="proof-sl2_finite"></a>

**Proof**

The coefficient in $ev_{m+1}$ vanishes. The span of the tail beginning there is stable, so we can truncate. In the quotient any nonzero submodule contains a nonzero vector in the kernel of the nilpotent operator $e$. All the surviving raising coefficients are nonzero, so this kernel is the top line. Applying $f$ then recovers the whole quotient.

For example, the adjoint action on $e,h,f$ has weights $2,0,-2$. In this convention the adjoint module is $L(2)$, of dimension three. Section 1.5 keeps the whole infinite string and determines its submodules.

[Back to the top](#top)

---

[Contents](README.md) · [Lean guide](lean-guide.md) · [Chapter 1 →](chapter-1.md)
