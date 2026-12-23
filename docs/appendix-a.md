<a id="top"></a>

# Appendix A. Ordered words and the PBW theorem

[← Chapter 7](chapter-7.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Appendix B →](appendix-b.md)

**How is PBW proved by rewriting?**

The ordered basis theorem in Section 0.5 has two logically different parts. Spanning follows by exchanging adjacent letters. For independence we build an action on formal ordered words and apply it to the empty word. The hard step is proving that a prescribed normalization respects a relation at every position in a word.

Here $R$ is a commutative ring and $(e_i)_{0\leq i<r}$ is a basis of a finite free Lie algebra. No division by factorials enters the proof.

## In this appendix

- [A.1. Terminating exchanges](#book-a-1)
- [A.2. Two reductions of one word](#book-a-2)
- [A.3. Independence and triangular factors](#book-a-3)
- [A.4. Leading terms and left ideals](#book-a-4)

**Suggested reading order**

[Ordering an exchange](appendix-a.md#stmt-exchange_order) · [Resolving overlapping reductions](appendix-a.md#stmt-critical_pairs) · [The inverse on ordered words](appendix-a.md#stmt-normal_form_inverse) · [Leading terms of products](appendix-a.md#stmt-leading_product)

[Verso source](../blueprint/BGGBlueprint/AppendixA.lean)

<a id="book-a-1"></a>

## A.1. Terminating exchanges

<a id="stmt-exchange_order"></a>

### Ordering an exchange

*Lemma*

Whenever a word fails to be ordered, there is an adjacent pair $e_j e_i$ with $j>i$. Replacing that pair by $e_i e_j+[e_j,e_i]$ yields only smaller words in the order by length and then lexicographic order.

**Lean declarations**

- [`BGG.PBW.wordOrder_wf`](../BGG/Enveloping/PBW/NormalForm.lean#L42)
- [`BGG.PBW.Redex.swap_lt`](../BGG/Enveloping/PBW/NormalForm.lean#L45)
- [`BGG.PBW.Redex.correction_lt`](../BGG/Enveloping/PBW/NormalForm.lean#L50)
- [`BGG.PBW.exists_redex`](../BGG/Enveloping/PBW/NormalForm.lean#L22)

Statement dependencies · [Ordered words](chapter-0.md#stmt-pbw_words)

<a id="proof-exchange_order"></a>

**Proof**

Write the bracket as a linear combination of individual letters. Each such summand has lost one letter. The swapped word has the same length and its first changed letter has decreased. There are finitely many words at any bounded length, so recursion on this order terminates.

<a id="stmt-normalization_algorithm"></a>

### Recursion on inversions

*Definition*

Normalize a word by choosing a descent and normalizing the smaller summands in its exchange. Leave an ordered word fixed. Extend evaluation from the free module on ordered words by sending a word to the corresponding product in $U_R(\mathfrak g)$.

**Lean declarations**

- [`BGG.PBW.normalFormStep`](../BGG/Enveloping/PBW/NormalForm.lean#L57)
- [`BGG.PBW.normalFormEval`](../BGG/Enveloping/PBW/NormalForm.lean#L87)
- [`BGG.PBW.normalForm_sorted`](../BGG/Enveloping/PBW/NormalForm.lean#L76)

Statement dependencies · [Ordering an exchange](appendix-a.md#stmt-exchange_order)

[Back to the top](#top)

<a id="book-a-2"></a>

## A.2. Two reductions of one word

The recursive definition uses one chosen descent. To show that it is compatible with every adjacent relation, compare this choice with an arbitrary second descent. For a triple $xyz$ in decreasing order, both routes produce $zyx$ and lower terms. Their differences must be computed with the brackets in their original positions.

<a id="stmt-critical_pairs"></a>

### Resolving overlapping reductions

*Lemma*

Two exchanges in a word are identical, disjoint or overlapping on a triple. After evaluating the shorter exchanges, the two ordered results agree in all three cases.

**Lean declarations**

- [`BGG.PBW.redex_compare`](../BGG/Enveloping/PBW/RedexCompare.lean#L15)
- [`BGG.PBW.disjoint_diamond`](../BGG/Enveloping/PBW/Disjoint.lean#L22)
- [`BGG.PBW.overlap_jacobi`](../BGG/Enveloping/PBW/Confluence.lean#L45)
- [`BGG.PBW.overlap_diamond`](../BGG/Enveloping/PBW/Confluence.lean#L58)

Statement dependencies · [Recursion on inversions](appendix-a.md#stmt-normalization_algorithm)

<a id="proof-critical_pairs"></a>

**Proof**

Disjoint replacements commute by bilinearity. In the triple case subtract the two expansions after moving the three original letters into increasing order. The discrepancy is

$$
[x,y]z-z[x,y]+y[x,z]-[x,z]y+[y,z]x-x[y,z].
$$

Apply the exchange identity in the shorter contexts. This becomes $[[x,y],z]+[y,[x,z]]+[[y,z],x]$, which vanishes by Jacobi. The same computation works inside a fixed prefix and suffix.

<a id="stmt-pbw_normalization"></a>

### Compatibility of normalization

*Lemma*

Every word has a linear combination of ordered words as a normal form. The
normalization fixes ordered words and respects the enveloping-algebra relation

$$
\iota(x)\iota(y)-\iota(y)\iota(x)=\iota([x,y])
$$

inside every left and right word context. Evaluating the normal form gives
the same element of the enveloping algebra as evaluating the original word.

**Lean declarations**

- [`BGG.PBW.normalForm`](../BGG/Enveloping/PBW/NormalForm.lean#L67)
- [`BGG.PBW.normalForm_sound`](../BGG/Enveloping/PBW/NormalForm.lean#L109)
- [`BGG.PBW.normalForm_context_relation`](../BGG/Enveloping/PBW/Context.lean#L150)

<a id="proof-pbw_normalization"></a>

**Proof**

Induct on the word order. Compare a reduction at the requested position with the descent used by the recursive definition. The critical pair computation applies because all secondary reductions occur on smaller words. This proves the exchange identity in every context. For a pair in increasing order interchange the roles of the letters and use antisymmetry. Equal letters contribute a zero bracket. Evaluation is preserved since every replacement is a defining equality in the enveloping algebra.

Proof dependencies · [Ordering an exchange](appendix-a.md#stmt-exchange_order) · [Resolving overlapping reductions](appendix-a.md#stmt-critical_pairs)

[Back to the top](#top)

<a id="book-a-3"></a>

## A.3. Independence and triangular factors

<a id="stmt-normal_form_inverse"></a>

### The inverse on ordered words

*Lemma*

Let $F$ be the free module on ordered words. The maps $L_i$ that prepend $e_i$ and normalize define a Lie representation on $F$. For the induced action of $U_R(\mathfrak g)$, the map $u\mapsto u\cdot\varnothing$ is a left inverse to evaluation.

**Lean declarations**

- [`BGG.PBW.normalFormLeft_relation`](../BGG/Enveloping/PBW/BasisConstruction.lean#L69)
- [`BGG.PBW.normalFormRepresentation`](../BGG/Enveloping/PBW/Basis.lean#L20)
- [`BGG.PBW.normalFormFromEnveloping_leftInverse`](../BGG/Enveloping/PBW/Basis.lean#L49)

Statement dependencies · [Compatibility of normalization](appendix-a.md#stmt-pbw_normalization)

<a id="proof-normal_form_inverse"></a>

**Proof**

Normalization of an inner subword can be performed before normalization of the whole word. This follows by induction using contextual exchange. Hence on every basis vector $L_i L_j-L_j L_i$ agrees with the action of $[e_i,e_j]$. Bilinearity extends the identity to the Lie algebra. An ordered product applied to the empty word prepends its letters from right to left, and all intermediate words are ordered.

<a id="proof-pbw_basis"></a>

### Proof of [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis)

Evaluation is surjective since tensor words span the enveloping algebra and their normal forms have the same evaluation. The left inverse proves injectivity. Transporting the single-word basis along evaluation now gives the claimed PBW basis.

Proof dependencies · [The inverse on ordered words](appendix-a.md#stmt-normal_form_inverse)

<a id="proof-pbw_lie_injection"></a>

### Proof of [The canonical Lie map is injective](chapter-0.md#stmt-pbw_lie_injection)

The vectors $\iota(e_i)$ are the length-one members of the PBW basis.
They are linearly independent. Expanding an element of $\mathfrak g$ in
the chosen basis therefore shows that its image can vanish only when
the original element is zero.

Proof dependencies · [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis)

<a id="stmt-pbw_blocks"></a>

### Bases for the triangular factors

*Corollary*

If an ordered basis consists of two consecutive subalgebra bases, the product map identifies the tensor product of the two enveloping algebras with the whole enveloping algebra. This identification respects right multiplication by the second algebra.

**Lean declarations**

- [`BGG.PBW.blockPBWEquiv_tmul`](../BGG/Enveloping/PBW/Blocks.lean#L159)
- [`BGG.PBW.blockPBWEquiv_right_mul`](../BGG/Enveloping/PBW/Blocks.lean#L167)
- [`BGG.Enveloping.negativeBorelPBWEquiv_right_mul`](../BGG/Enveloping/Triangular.lean#L48)

Statement dependencies · [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis)

<a id="proof-pbw_blocks"></a>

**Proof**

Cut each ordered word at the first letter of the second block, allowing either segment to be empty. This matching of basis vectors gives the linear isomorphism. The compatibility with right multiplication follows on pure tensors by associativity and hence holds everywhere. It explains why one can tensor the triangular factorization over the Borel algebra.

[Back to the top](#top)

<a id="book-a-4"></a>

## A.4. Leading terms and left ideals

Return to a field $k$. Identify an ordered word with its exponent vector and hence with a commutative monomial as a vector space coordinate. This coordinate map remembers lower terms created by a swap.

<a id="stmt-leading_product"></a>

### Leading terms of products

*Lemma*

For the degree-compatible monomial order used in the proof, the leading exponent of a product of two nonzero elements is the sum of their leading exponents. The leading coefficient is the product of their leading coefficients.

**Lean declarations**

- [`BGG.PBW.polynomialCoordinates_mul_degree`](../BGG/Enveloping/PBW/LeadingMultiplication.lean#L12)
- [`BGG.PBW.polynomialCoordinates_mul_leadingCoeff`](../BGG/Enveloping/PBW/LeadingMultiplication.lean#L50)
- [`BGG.PBW.polynomialCoordinates_mul_top_coefficient`](../BGG/Enveloping/FiltrationMultiplication.lean#L39)

Statement dependencies · [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis)

<a id="proof-leading_product"></a>

**Proof**

Swaps preserve the exponents and bracket terms have smaller total degree. Thus the product of two ordered words has the expected top monomial with coefficient one. Compatibility of the monomial order with addition forces every other pair to have a strictly smaller exponent than the pair of leading monomials. Its contribution cannot cancel the top coefficient.

Proof dependencies · [Compatibility of normalization](appendix-a.md#stmt-pbw_normalization)

<a id="proof-pbw_domain"></a>

### Proof of [No zero divisors in the enveloping algebra](chapter-0.md#stmt-pbw_domain)

The product of two nonzero leading coefficients over a field is nonzero. The empty monomial shows that the unit is nonzero.

Proof dependencies · [Leading terms of products](appendix-a.md#stmt-leading_product)

<a id="stmt-initial_ideal"></a>

### Leading ideals

*Lemma*

Suppose monomial lifts shift leading exponents additively and preserve the leading coefficient. For left ideals $I\subseteq J$, equality of the initial monomial ideals implies $I=J$.

**Lean declarations**

- [`BGG.Enveloping.LeadingNoetherian.degree_cancel`](../BGG/Enveloping/LeadingNoetherian.lean#L42)
- [`BGG.Enveloping.LeadingNoetherian.initialIdeal_strictMono`](../BGG/Enveloping/LeadingNoetherian.lean#L118)
- [`BGG.Enveloping.LeadingNoetherian.isNoetherianRing_of_leading_shifts`](../BGG/Enveloping/LeadingNoetherian.lean#L126)

Statement dependencies · [Leading terms of products](appendix-a.md#stmt-leading_product)

<a id="proof-initial_ideal"></a>

**Proof**

Take $x\in J$ outside $I$ with least leading exponent. Some element of $I$ has leading exponent dividing that of $x$ in the monomial order of divisibility. Multiply it on the left by the missing monomial and scale the result so the two leading coefficients agree. Subtraction gives a smaller counterexample, a contradiction.

<a id="stmt-common_left_multiple"></a>

### Common left multiples

*Corollary*

In a left noetherian domain any two nonzero elements $a,b$ have a common nonzero left multiple.

**Lean declarations**

- [`BGG.Enveloping.exists_nonzero_common_left_multiple`](../BGG/Enveloping/NoetherianIntersection.lean#L40)

Statement dependencies · [No zero divisors in the enveloping algebra](chapter-0.md#stmt-pbw_domain) · [Left noetherianity](chapter-0.md#stmt-pbw_noetherian)

<a id="proof-common_left_multiple"></a>

**Proof**

If $Ra$ and $Rb$ were disjoint, the sum of $Ra, Rab, Rab^2,\ldots$ would be direct. Indeed, isolate the first term of a finite relation and then cancel the common right factor $b$ from the others. The finite partial sums would form a strictly ascending chain. A nonzero vector in the intersection is the desired multiple.

[Back to the top](#top)

---

[← Chapter 7](chapter-7.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Appendix B →](appendix-b.md)
