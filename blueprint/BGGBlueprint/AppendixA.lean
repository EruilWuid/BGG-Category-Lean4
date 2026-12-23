import Verso
import VersoManual
import VersoBlueprint
import BGGBlueprint.Chapter0
import BGG.Enveloping.FiltrationMultiplication
import BGG.Enveloping.LeadingNoetherian
import BGG.Enveloping.NoetherianIntersection
import BGG.Enveloping.PBW.Basis
import BGG.Enveloping.PBW.BasisConstruction
import BGG.Enveloping.PBW.Blocks
import BGG.Enveloping.PBW.Confluence
import BGG.Enveloping.PBW.Context
import BGG.Enveloping.PBW.Disjoint
import BGG.Enveloping.PBW.LeadingMultiplication
import BGG.Enveloping.PBW.NormalForm
import BGG.Enveloping.PBW.RedexCompare
import BGG.Enveloping.Triangular

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.numbering "global"
set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.externalCode.strictResolve true
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

#doc (Manual) "Appendix A. Ordered words and the PBW theorem" =>
%%%
tag := "appendix-a"
number := false
htmlSplit := .never
file := "appendix-a"
%%%

The ordered basis theorem in Section 0.5 has two logically different parts. Spanning follows by exchanging adjacent letters. For independence we build an action on formal ordered words and apply it to the empty word. The hard step is proving that a prescribed normalization respects a relation at every position in a word.

Here $`R` is a commutative ring and $`(e_i)_{0\leq i<r}` is a basis of a finite free Lie algebra. No division by factorials enters the proof.

# A.1. Terminating exchanges
%%%
tag := "book-a-1"
number := false
%%%

:::lemma_ "exchange_order" (lean := "BGG.PBW.wordOrder_wf, BGG.PBW.Redex.swap_lt, BGG.PBW.Redex.correction_lt, BGG.PBW.exists_redex") (uses := "pbw_words")
Whenever a word fails to be ordered, there is an adjacent pair $`e_j e_i` with $`j>i`. Replacing that pair by $`e_i e_j+[e_j,e_i]` yields only smaller words in the order by length and then lexicographic order.
:::

:::proof "exchange_order"
Write the bracket as a linear combination of individual letters. Each such summand has lost one letter. The swapped word has the same length and its first changed letter has decreased. There are finitely many words at any bounded length, so recursion on this order terminates.
:::

:::definition "normalization_algorithm" (lean := "BGG.PBW.normalFormStep, BGG.PBW.normalFormEval, BGG.PBW.normalForm_sorted") (uses := "exchange_order")
Normalize a word by choosing a descent and normalizing the smaller summands in its exchange. Leave an ordered word fixed. Extend evaluation from the free module on ordered words by sending a word to the corresponding product in $`U_R(\mathfrak g)`.
:::

# A.2. Two reductions of one word
%%%
tag := "book-a-2"
number := false
%%%

The recursive definition uses one chosen descent. To show that it is compatible with every adjacent relation, compare this choice with an arbitrary second descent. For a triple $`xyz` in decreasing order, both routes produce $`zyx` and lower terms. Their differences must be computed with the brackets in their original positions.

:::lemma_ "critical_pairs" (lean := "BGG.PBW.redex_compare, BGG.PBW.disjoint_diamond, BGG.PBW.overlap_jacobi, BGG.PBW.overlap_diamond") (uses := "normalization_algorithm")
Two exchanges in a word are identical, disjoint or overlapping on a triple. After evaluating the shorter exchanges, the two ordered results agree in all three cases.
:::

:::proof "critical_pairs"
Disjoint replacements commute by bilinearity. In the triple case subtract the two expansions after moving the three original letters into increasing order. The discrepancy is

$$`[x,y]z-z[x,y]+y[x,z]-[x,z]y+[y,z]x-x[y,z].`

Apply the exchange identity in the shorter contexts. This becomes $`[[x,y],z]+[y,[x,z]]+[[y,z],x]`, which vanishes by Jacobi. The same computation works inside a fixed prefix and suffix.
:::

:::lemma_ "pbw_normalization" (lean := "BGG.PBW.normalForm, BGG.PBW.normalForm_sound, BGG.PBW.normalForm_context_relation")
Every word has a linear combination of ordered words as a normal form. The
normalization fixes ordered words and respects the enveloping-algebra relation
$$`\iota(x)\iota(y)-\iota(y)\iota(x)=\iota([x,y])`
inside every left and right word context. Evaluating the normal form gives
the same element of the enveloping algebra as evaluating the original word.
:::

:::proof "pbw_normalization" (uses := "exchange_order, critical_pairs")
Induct on the word order. Compare a reduction at the requested position with the descent used by the recursive definition. The critical pair computation applies because all secondary reductions occur on smaller words. This proves the exchange identity in every context. For a pair in increasing order interchange the roles of the letters and use antisymmetry. Equal letters contribute a zero bracket. Evaluation is preserved since every replacement is a defining equality in the enveloping algebra.
:::

# A.3. Independence and triangular factors
%%%
tag := "book-a-3"
number := false
%%%

:::lemma_ "normal_form_inverse" (lean := "BGG.PBW.normalFormLeft_relation, BGG.PBW.normalFormRepresentation, BGG.PBW.normalFormFromEnveloping_leftInverse") (uses := "pbw_normalization")
Let $`F` be the free module on ordered words. The maps $`L_i` that prepend $`e_i` and normalize define a Lie representation on $`F`. For the induced action of $`U_R(\mathfrak g)`, the map $`u\mapsto u\cdot\varnothing` is a left inverse to evaluation.
:::

:::proof "normal_form_inverse"
Normalization of an inner subword can be performed before normalization of the whole word. This follows by induction using contextual exchange. Hence on every basis vector $`L_i L_j-L_j L_i` agrees with the action of $`[e_i,e_j]`. Bilinearity extends the identity to the Lie algebra. An ordered product applied to the empty word prepends its letters from right to left, and all intermediate words are ordered.
:::

:::proof "pbw_basis" (uses := "normal_form_inverse")
Evaluation is surjective since tensor words span the enveloping algebra and their normal forms have the same evaluation. The left inverse proves injectivity. Transporting the single-word basis along evaluation now gives the claimed PBW basis.
:::

:::proof "pbw_lie_injection" (uses := "pbw_basis")
The vectors $`\iota(e_i)` are the length-one members of the PBW basis.
They are linearly independent. Expanding an element of $`\mathfrak g` in
the chosen basis therefore shows that its image can vanish only when
the original element is zero.
:::

:::corollary "pbw_blocks" (lean := "BGG.PBW.blockPBWEquiv_tmul, BGG.PBW.blockPBWEquiv_right_mul, BGG.Enveloping.negativeBorelPBWEquiv_right_mul") (uses := "pbw_basis")
If an ordered basis consists of two consecutive subalgebra bases, the product map identifies the tensor product of the two enveloping algebras with the whole enveloping algebra. This identification respects right multiplication by the second algebra.
:::

:::proof "pbw_blocks"
Cut each ordered word at the first letter of the second block, allowing either segment to be empty. This matching of basis vectors gives the linear isomorphism. The compatibility with right multiplication follows on pure tensors by associativity and hence holds everywhere. It explains why one can tensor the triangular factorization over the Borel algebra.
:::

# A.4. Leading terms and left ideals
%%%
tag := "book-a-4"
number := false
%%%

Return to a field $`k`. Identify an ordered word with its exponent vector and hence with a commutative monomial as a vector space coordinate. This coordinate map remembers lower terms created by a swap.

:::lemma_ "leading_product" (lean := "BGG.PBW.polynomialCoordinates_mul_degree, BGG.PBW.polynomialCoordinates_mul_leadingCoeff, BGG.PBW.polynomialCoordinates_mul_top_coefficient") (uses := "pbw_basis")
For the degree-compatible monomial order used in the proof, the leading exponent of a product of two nonzero elements is the sum of their leading exponents. The leading coefficient is the product of their leading coefficients.
:::

:::proof "leading_product" (uses := "pbw_normalization")
Swaps preserve the exponents and bracket terms have smaller total degree. Thus the product of two ordered words has the expected top monomial with coefficient one. Compatibility of the monomial order with addition forces every other pair to have a strictly smaller exponent than the pair of leading monomials. Its contribution cannot cancel the top coefficient.
:::

:::proof "pbw_domain" (uses := "leading_product")
The product of two nonzero leading coefficients over a field is nonzero. The empty monomial shows that the unit is nonzero.
:::

:::lemma_ "initial_ideal" (lean := "BGG.Enveloping.LeadingNoetherian.degree_cancel, BGG.Enveloping.LeadingNoetherian.initialIdeal_strictMono, BGG.Enveloping.LeadingNoetherian.isNoetherianRing_of_leading_shifts") (uses := "leading_product")
Suppose monomial lifts shift leading exponents additively and preserve the leading coefficient. For left ideals $`I\subseteq J`, equality of the initial monomial ideals implies $`I=J`.
:::

:::proof "initial_ideal"
Take $`x\in J` outside $`I` with least leading exponent. Some element of $`I` has leading exponent dividing that of $`x` in the monomial order of divisibility. Multiply it on the left by the missing monomial and scale the result so the two leading coefficients agree. Subtraction gives a smaller counterexample, a contradiction.
:::

:::corollary "common_left_multiple" (lean := "BGG.Enveloping.exists_nonzero_common_left_multiple") (uses := "pbw_domain, pbw_noetherian")
In a left noetherian domain any two nonzero elements $`a,b` have a common nonzero left multiple.
:::

:::proof "common_left_multiple"
If $`Ra` and $`Rb` were disjoint, the sum of $`Ra, Rab, Rab^2,\ldots` would be direct. Indeed, isolate the first term of a finite relation and then cancel the common right factor $`b` from the others. The finite partial sums would form a strictly ascending chain. A nonzero vector in the intersection is the desired multiple.
:::
