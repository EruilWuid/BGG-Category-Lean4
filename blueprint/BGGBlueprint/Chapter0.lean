import Verso
import VersoManual
import VersoBlueprint
import BGG.Center.DotOrbit
import BGG.Enveloping.Action
import BGG.Enveloping.Domain
import BGG.Enveloping.Noetherian
import BGG.Enveloping.PBW.Basis
import BGG.Enveloping.PBW.NormalForm
import BGG.Enveloping.Restriction
import BGG.Enveloping.Submodules
import BGG.Enveloping.Triangular
import BGG.Examples.Sl2.FiniteQuotient
import BGG.Examples.Sl2.FiniteRepresentation
import BGG.Examples.Sl2.Model
import BGG.Lie.FiniteRepresentationCartan
import BGG.Lie.FiniteRepresentationSplitting
import BGG.Lie.FullRootBasis
import BGG.Lie.RootTriangular
import BGG.Verma.Dominant
import BGG.Weight.IntegralCharacterLattice
import BGG.Weight.LongestWeylRho
import BGG.Weight.Order
import BGG.Weight.RootPairingLength
import BGG.Weight.RootPairingWords
import BGG.Weight.WeylBruhat
import BGG.Weight.WeylBruhatThinness
import BGG.Weight.WeylInversions
import BGG.Weight.WeylLength

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.numbering "global"
set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.externalCode.strictResolve true
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

#doc (Manual) "Chapter 0. Review of Semisimple Lie Algebras" =>
%%%
tag := "book-chapter-0"
number := false
htmlSplit := .never
file := "chapter-0"
%%%

A Verma module starts with a single vector. To make that sentence precise we need a choice of positive roots, a way to order products in an enveloping algebra and a convention for comparing weights. This chapter fixes all three. Later chapters use the shifted action of the Weyl group, so it is worth keeping track of which statements here use the ordinary action.

Throughout the main text $`k` is an algebraically closed field of characteristic zero and $`\mathfrak g` is a finite-dimensional semisimple Lie algebra. We choose a Cartan subalgebra $`\mathfrak h` and a base $`\Delta` of the corresponding root system $`\Phi`. Some of the algebraic results apply over smaller fields or over a commutative ring. Their statements specify the extra generality.

# 0.1. Cartan Decomposition
%%%
tag := "book-0-1"
number := false
%%%

Fixing $`\mathfrak h` turns the adjoint representation into a simultaneous eigenvalue problem. For $`\alpha\in\mathfrak h^*` put

$$`\mathfrak g_\alpha=\{x\in\mathfrak g:[h,x]=\alpha(h)x\text{ for every }h\in\mathfrak h\}.`

The zero space in this grading is $`\mathfrak h` itself. The nonzero weights that occur are the roots. Choosing positive roots separates operators that raise weights from operators that lower them.

:::definition "triangular_parts" (lean := "BGG.Lie.RootTriangular.nNeg, BGG.Lie.RootTriangular.nPos, BGG.Lie.RootTriangular.bPos")
Write $`\mathfrak n^+=\sum_{\alpha>0}\mathfrak g_\alpha` and $`\mathfrak n^-=\sum_{\alpha>0}\mathfrak g_{-\alpha}`. Our Borel subalgebra is $`\mathfrak b=\mathfrak h+\mathfrak n^+`. In the formal development these are Lie subalgebras, so we can take their enveloping algebras and restrict representations along the inclusions.
:::

:::theorem "triangular_decomposition" (lean := "BGG.Lie.RootTriangular.triangularEquiv, BGG.Lie.RootTriangular.fullRootBasis, BGG.Lie.RootTriangular.nPos_eq_rootSpace_sum, BGG.Lie.RootTriangular.nNeg_eq_rootSpace_sum") (uses := "triangular_parts")
Addition gives a vector space isomorphism

$$`\mathfrak n^-\oplus\mathfrak h\oplus\mathfrak n^+\simeq\mathfrak g.`

A basis of $`\mathfrak h` together with one nonzero vector in each root space gives a basis of $`\mathfrak g`.
:::

:::proof "triangular_decomposition"
The Cartan action on $`\mathfrak g` splits into its distinct weight spaces. Each nonzero root space is a line. Choose one generator on each line and partition these vectors according to the sign of the root. The resulting three spans are independent and exhaust the algebra. The identity $`[\mathfrak g_\alpha,\mathfrak g_\beta]\subseteq\mathfrak g_{\alpha+\beta}` makes both signed spans closed under brackets.
:::

# 0.2. Root Systems
%%%
tag := "book-0-2"
number := false
%%%

The reflection associated with a root acts on weights by $`s_\alpha(\xi)=\xi-\xi(h_\alpha)\alpha`. The coroot $`h_\alpha` is normalized by $`\alpha(h_\alpha)=2`. In particular, changing the sign of a root preserves its reflection.

:::lemma_ "root_triples" (lean := "BGG.Lie.RootTriangular.fullRootVector_mem, BGG.Lie.RootTriangular.fullRootOpposite_mem, BGG.Lie.RootTriangular.fullRootOpposite_lie")
For each root choose opposite vectors $`e_\alpha\in\mathfrak g_\alpha` and $`f_\alpha\in\mathfrak g_{-\alpha}` with $`[e_\alpha,f_\alpha]=h_\alpha`. Together with $`h_\alpha` they satisfy the three standard relations of $`\mathfrak{sl}_2`.
:::

:::proof "root_triples"
Use the triple attached to the root and its coroot by the split semisimple root decomposition. Its opposite bracket is $`[f_\alpha,e_\alpha]=-h_\alpha`. The two brackets with $`h_\alpha` follow by evaluating $`\alpha` and $`-\alpha` at $`h_\alpha`.
:::

:::lemma_ "simple_positivity" (lean := "BGG.RootWords.simple_isPos_iff")
A simple reflection $`s_i` sends a positive root to a positive root except when that root is $`\alpha_i`.
:::

:::proof "simple_positivity"
Only the coefficient of $`\alpha_i` can change under $`s_i`. If some other coefficient is positive the reflected root must remain positive, since a root cannot have coefficients of both signs. A reduced root system has just one positive root on the line of $`\alpha_i`.
:::

# 0.3. Weyl Groups
%%%
tag := "book-0-3"
number := false
%%%

An expression in simple reflections gives a path between chambers. A shortest expression crosses each separating wall once. We use both the resulting numerical length and explicit lists of simple generators.

:::definition "weyl_length" (lean := "BGG.Weight.weylWord, BGG.Weight.weylLength, BGG.Weight.WeylReduced, BGG.RootWords.word_surjective")
The Weyl group $`W` is generated by the simple reflections. The length $`\ell(w)` is the least number of letters in an expression for $`w`. An expression attaining this number is reduced.
:::

:::theorem "integral_length_inversions" (lean := "BGG.RootWords.length_eq_card_inverse_inversions, BGG.RootWords.length_eq_card_inversions")
For a finite reduced crystallographic root system with chosen simple roots, define
$`\ell(w)` as the least number of simple reflections in an expression for
$`w`. Then
$$`\ell(w)=|\{\alpha>0:w\alpha<0\}|=|\{\alpha>0:w^{-1}\alpha<0\}|.`
:::

The inversion count is proved in {ref "appendix-d"}[Appendix D]. For example, the simple transpositions of three coordinates generate the group of type $`A_2`. Its longest element reverses the order of the coordinates, turning three positive roots negative.

:::theorem "weyl_descent" (lean := "BGG.Weight.weylLength_right_descent_iff, BGG.Weight.weylLength_mul_simple, BGG.Weight.weylWord_strong_exchange") (uses := "weyl_length")
Right multiplication by $`s_i` changes the length by one. It decreases the length exactly when $`w\alpha_i<0`. More generally, if $`t` is a reflection and $`\ell(tw)<\ell(w)`, one can delete one letter from a reduced expression of $`w` to obtain an expression for $`tw`.
:::

:::proof "weyl_descent" (uses := "simple_positivity, integral_length_inversions")
In counting inversions for $`ws_i`, the reflection $`s_i` permutes the positive roots other than $`\alpha_i`. The remaining contribution changes by exactly one. For the deletion statement, follow the root of $`t` through the reduced word until its sign changes. At that step the root is simple. Conjugating its reflection back through the preceding letters cancels precisely the corresponding letter.
:::

# 0.4. Chevalley–Bruhat Ordering of $`W`
%%%
tag := "book-0-4"
number := false
%%%

:::definition "bruhat_order" (lean := "BGG.Weight.WeylBruhatStep, BGG.Weight.WeylBruhatLE, BGG.Weight.weylBruhatLE_antisymm") (uses := "weyl_length")
Bruhat order is generated by the moves $`x\mapsto tx` with $`t` a reflection and $`\ell(tx)>\ell(x)`. We put $`1` at the bottom. A right reflection gives the same relation because conjugation takes reflections to reflections.
:::

:::theorem "bruhat_subword" (lean := "BGG.Weight.weylBruhatLE_iff_reduced_subword, BGG.Weight.weylBruhatLE_simpleMax_mono") (uses := "bruhat_order")
Fix any reduced word for $`y`. Then $`x\leq y` exactly when some subword, taken in the original order, is a reduced word for $`x`.
:::

:::proof "bruhat_subword" (uses := "weyl_descent")
For the forward implication work backwards down a chain, using strong exchange to delete a letter and deleting redundant letters if necessary. In the other direction read the chosen word one letter at a time. When the last letter is retained, use monotonicity of the operation taking an element to the longer of it and its product with that simple reflection. When it is skipped, extend the upper bound by one step.
:::

:::corollary "bruhat_thin" (lean := "BGG.Weight.rank_two_thin") (uses := "bruhat_order")
If $`x<z` and $`\ell(z)=\ell(x)+2`, exactly two elements lie strictly between them. The four edges of such an interval will form a square in the BGG complex.
:::

:::proof "bruhat_thin" (uses := "bruhat_subword")
Choose a descent of the top element. The lifting property compares the two middle ranks before and after that descent. When it is also a descent of the bottom element, transport the middle elements to a shorter interval. In the remaining case the descent of the top and the ascent of the bottom give the two distinct possibilities. Section 6.7 uses this two-element description to control signs.
:::

# 0.5. Universal Enveloping Algebras
%%%
tag := "book-0-5"
number := false
%%%

Set $`U=U(\mathfrak g)`. The defining relation $`xy-yx=[x,y]` is a rule for moving generators past one another. A basis theorem must also show that all possible reorderings give the same answer. The argument in {ref "appendix-a"}[Appendix A] resolves the only overlapping reductions by the Jacobi identity.

For the next three assertions take a Lie algebra with a finite ordered basis $`e_0,\ldots,e_{r-1}` over a commutative ring $`R`. Write $`\iota` for its canonical map to the enveloping algebra.

:::definition "pbw_words" (lean := "BGG.PBW.OrderedWord")
An *ordered word* is a finite sequence $`i_1\leq\cdots\leq i_m` in
$`\{0,\ldots,r-1\}`. Its ordered monomial is
$$`e_{i_1}\cdots e_{i_m}:=\iota(e_{i_1})\cdots\iota(e_{i_m})\in U_R(\mathfrak g).`
The empty word represents $`1`. Linear combinations of ordered words always
have finite support.
:::

:::theorem "pbw_basis" (lean := "BGG.PBW.orderedMonomialBasis, BGG.PBW.orderedMonomials_linearIndependent") (uses := "pbw_words")
The ordered monomials form an $`R`-basis of $`U_R(\mathfrak g)`. Equivalently,
evaluation induces an $`R`-linear isomorphism
$$`R^{(\mathrm{Ord}_r)}\;\xrightarrow{\ \sim\ }\;U_R(\mathfrak g),`
where $`\mathrm{Ord}_r` is the set of ordered words and the superscript denotes
finitely supported functions.
:::

:::corollary "pbw_lie_injection" (lean := "BGG.PBW.iota_injective_of_basis")
The canonical map $`\iota:\mathfrak g\to U_R(\mathfrak g)` is injective.
:::

:::theorem "pbw_domain" (lean := "BGG.enveloping_isDomain")
If $`R=k` is a field, then the enveloping algebra of every finite-dimensional
$`k`-Lie algebra has no zero divisors and is nonzero.
:::

:::theorem "pbw_noetherian" (lean := "BGG.enveloping_isNoetherianRing") (uses := "pbw_basis")
Over a field, the enveloping algebra of a finite-dimensional Lie algebra is left noetherian.
:::

:::proof "pbw_noetherian" (uses := "initial_ideal")
Assign to a left ideal the commutative monomial ideal generated by its leading PBW exponents. A strict inclusion gives a strict inclusion of these initial ideals by leading-term cancellation. An infinite strictly increasing chain would therefore contradict noetherianity of a polynomial ring in finitely many variables.
:::

:::lemma_ "verma_triangular_factorization" (lean := "BGG.Enveloping.negativeBorelPBWEquiv")
Multiplication induces a $`k`-linear isomorphism
$$`U(\mathfrak n^-)\otimes_k U(\mathfrak b)\;\xrightarrow{\ \sim\ }\;U(\mathfrak g),\qquad u\otimes b\longmapsto ub.`
:::

:::proof "verma_triangular_factorization" (uses := "pbw_basis")
Order a basis of $`\mathfrak g` by putting a basis of $`\mathfrak n^-`
before a basis of $`\mathfrak b`. Every ordered PBW word then has a unique
negative part followed by a Borel part. Thus multiplication sends the
tensor-product PBW basis bijectively to the PBW basis of $`U(\mathfrak g)`.
The assertion is a linear factorization. The two factors need not commute.
:::

# 0.6. Integral Weights
%%%
tag := "book-0-6"
number := false
%%%

:::definition "weight_order" (lean := "BGG.WeightLE, BGG.positiveCombination, BGG.weightLE_antisymm, BGG.rootWeightOrder")
For weights $`\mu,\lambda` write $`\mu\leq\lambda` when $`\lambda-\mu=\sum_i n_i\alpha_i` with $`n_i\in\mathbb N`. This is a partial order on the whole weight space. Comparability implies membership in one coset of the root lattice $`Q`.
:::

:::definition "finite_dominant_integral" (lean := "BGG.DominantIntegral")
A weight $`\lambda` is dominant integral if, for each simple coroot $`h_i`,
there exists $`n_i\in\mathbb N` with $`\lambda(h_i)=n_i` in $`k`.
:::

:::lemma_ "weyl_vector" (lean := "BGG.Center.rho_coroot, BGG.Weight.longest_smul_rho")
The Weyl vector $`\rho=\tfrac12\sum_{\alpha>0}\alpha` has $`\rho(h_i)=1` at every simple coroot. The longest element $`w_0` sends it to $`-\rho`.
:::

:::proof "weyl_vector" (uses := "simple_positivity, integral_length_inversions")
On summing the positive roots, $`s_i` replaces just $`\alpha_i` by $`-\alpha_i`. Thus $`s_i\rho=\rho-\alpha_i`, which determines its coroot value. The inversion set of the longest element is the entire positive system, so every root in the sum changes sign.
:::

:::definition "integral_lattice" (lean := "BGG.FiniteCharacter.integralLattice, BGG.FiniteCharacter.lattice_weyl")
The integral weights form the lattice $`P` of weights taking integral values on the coroots. It suffices to test the simple coroots. This lattice is $`W`-stable and contains $`Q`. For $`\mathfrak{sl}_2`, the coordinate $`\lambda(h)` identifies $`P` with $`\mathbb Z` and $`Q` with $`2\mathbb Z`.
:::

# 0.7. Representations
%%%
tag := "book-0-7"
number := false
%%%

:::theorem "lie_and_uea" (lean := "BGG.envelopingModule, BGG.restrictEnveloping, BGG.envelopingModule_ι_smul, BGG.envelopingLieSubmoduleEquiv")
A representation of $`\mathfrak g` extends to a left $`U`-module. The action of $`\iota(x)` on a vector is the given Lie action of $`x`. Restriction recovers the Lie action, and the two notions of submodule agree.
:::

:::proof "lie_and_uea"
The map from $`\mathfrak g` to endomorphisms preserves the bracket, so it extends through the universal property of $`U`. A subspace stable under all Lie generators is stable under every product of generators and every linear combination of those products. The converse follows by restriction.
:::

A weight vector of weight $`\mu` satisfies $`hv=\mu(h)v` for every $`h\in\mathfrak h`. Moving $`h` past $`x\in\mathfrak g_\alpha` gives $`h(xv)=(\mu+\alpha)(h)xv`. This calculation controls all the support arguments in Chapter 1.

# 0.8. Finite Dimensional Modules
%%%
tag := "book-0-8"
number := false
%%%

:::theorem "finite_complete_reducibility" (lean := "BGG.FiniteRepresentation.isSemisimpleModule_of_finite, BGG.FiniteRepresentation.enveloping_isSemisimpleModule") (uses := "lie_and_uea")
Every finite-dimensional $`\mathfrak g`-module is a direct sum of simple modules.
:::

:::lemma_ "finite_cartan_splitting" (lean := "BGG.FiniteRepresentation.isSemisimple_cartan, BGG.FiniteRepresentation.weightSemisimple, BGG.FiniteCharacter.weight_integral") (uses := "integral_lattice")
On a finite-dimensional representation the Cartan acts semisimply. Every occurring weight is integral.
:::

:::proof "finite_cartan_splitting" (uses := "root_triples, coroot_operator")
Restrict to the triples attached to the simple roots. In each finite string the coroot acts diagonally with integral eigenvalues. The coroot operators commute and span the Cartan action. Simultaneous decomposition into their eigenspaces gives the weight decomposition for $`\mathfrak h`.
:::

The proof of complete reducibility is supplied in {ref "appendix-b"}[Appendix B]. It uses the Casimir calculation in rank one, the existence of highest vectors and a splitting argument with central characters. The finite-dimensional classification in Section 1.6 does not require the complete character formula.

# 0.9. Simple Modules for $`\mathfrak{sl}_2(\mathbb C)`
%%%
tag := "book-0-9"
number := false
%%%

Write $`e,f,h` for generators with $`[h,e]=2e`, $`[h,f]=-2f` and $`[e,f]=h`. If $`v` is killed by $`e` and $`hv=\lambda v`, the useful basis for computation is $`v_i=f^i v`.

:::lemma_ "sl2_string" (lean := "BGG.Sl2.Verma.lower_v, BGG.Sl2.Verma.cartan_v, BGG.Sl2.Verma.raise_v_succ, BGG.Sl2.Verma.raise_v_zero")
In the rank-one model over $`\mathbb C`,

$$`fv_i=v_{i+1},\qquad hv_i=(\lambda-2i)v_i,\qquad ev_{i+1}=(i+1)(\lambda-i)v_i,\qquad ev_0=0.`
:::

:::proof "sl2_string" (uses := "root_triples")
Move $`h` and $`e` past successive copies of $`f`. Each passage of $`h` lowers the eigenvalue by two. Moving $`e` through $`i+1` copies sums the arithmetic progression $`\lambda,\lambda-2,\ldots,\lambda-2i`. This gives the displayed coefficient. Dividing $`v_i` by $`i!` gives the alternate normalization with a factor $`i+1` in the lowering operator.
:::

:::theorem "sl2_finite" (lean := "BGG.Sl2.Verma.finite_irreducible, BGG.Sl2.Verma.finiteSpace_finrank, BGG.Sl2.Verma.finite_simple") (uses := "sl2_string")
For $`m\in\mathbb N` the first $`m+1` vectors give a simple quotient of highest weight $`m` and dimension $`m+1`. Its weights are $`m,m-2,\ldots,-m` with multiplicity one.
:::

:::proof "sl2_finite"
The coefficient in $`ev_{m+1}` vanishes. The span of the tail beginning there is stable, so we can truncate. In the quotient any nonzero submodule contains a nonzero vector in the kernel of the nilpotent operator $`e`. All the surviving raising coefficients are nonzero, so this kernel is the top line. Applying $`f` then recovers the whole quotient.
:::

For example, the adjoint action on $`e,h,f` has weights $`2,0,-2`. In this convention the adjoint module is $`L(2)`, of dimension three. Section 1.5 keeps the whole infinite string and determines its submodules.
