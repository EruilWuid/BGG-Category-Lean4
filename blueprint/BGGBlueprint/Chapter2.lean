import Verso
import VersoManual
import VersoBlueprint
import BGG.Verma.BGGCharacterEuler
import BGG.Verma.CharacterTranslation
import BGG.Verma.DominantMaximal
import BGG.Verma.DominantPresentation
import BGG.Verma.FiniteWeightDiagram
import BGG.Verma.FiniteWeylCharacter
import BGG.Verma.FundamentalTensor
import BGG.Verma.KostantStabilization
import BGG.Verma.PartitionDenominator
import BGG.Verma.PositiveRootSeries
import BGG.Verma.SignedVermaClasses
import BGG.Verma.WeightDiagramHull
import BGG.Verma.WeylCharacterIdentity
import BGG.Verma.WeylDenominatorAlternation
import BGG.Verma.WeylDenominatorForms
import BGG.Verma.WeylDimensionFormula
import BGG.Weight.DominantDotBruhat
import BGG.Weight.FiniteCharacterDifference
import BGG.Weight.FundamentalWeightSum

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.numbering "global"
set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.externalCode.strictResolve true
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

#doc (Manual) "Chapter 2. Characters of Finite Dimensional Modules" =>
%%%
tag := "book-chapter-2"
number := false
htmlSplit := .never
file := "chapter-2"
%%%

A character of a finite-dimensional simple is hard to compute one multiplicity at a time. Verma modules change the calculation. All their characters are translates of one series, and multiplying by a finite alternating element removes that series. For dominant integral $`\lambda` the remaining numerator has exactly one term per Weyl element.

We use $`p(\nu)` for the number of partitions of $`\nu` into *negative* roots, in the convention of Section 1.16. Thus the usual positive-root partition count at $`\beta` is $`p(-\beta)`.

# 2.1. Summary of Prerequisites
%%%
tag := "book-2-1"
number := false
%%%

Fix $`\lambda\in P^+`. The module $`L(\lambda)` exists by the Verma construction, is finite dimensional by Section 1.6 and has a $`W`-invariant character by Section 1.14. Since $`\lambda+\rho` is strictly dominant, the dot-orbit indexing of its central character has no repetitions.

:::lemma_ "regular_dominant_labels" (lean := "BGG.Weight.dominant_weylDot_injective, BGG.Weight.dominantIntegral_iff_fundamentalWord") (uses := "finite_dominant_integral, dot_action")
Every dominant integral weight is a finite sum of fundamental weights. For such a weight the map $`w\mapsto w\cdot\lambda` is injective.
:::

:::proof "regular_dominant_labels" (uses := "weyl_vector")
Let $`\varpi_i` be the basis dual to the simple coroots. Take $`\lambda(h_i)` copies of $`\varpi_i`. The sum agrees with $`\lambda` on a basis. For injectivity, the stabilizer of the strictly dominant vector $`\lambda+\rho` is trivial. Indeed, a nonidentity Weyl element reverses the sign of a positive root, and the corresponding coroot pairing cannot remain positive.
:::

All character sums in this chapter are equations of integral coefficient functions or elements of a group ring. No analytic convergence and no ordering of $`k` is needed.

# 2.2. Formal Characters Revisited
%%%
tag := "book-2-2"
number := false
%%%

The unitriangular system of Section 1.16 permits an expansion

$$`\operatorname{ch}L(\lambda)=\sum_{w\in W}b_w\operatorname{ch}M(w\cdot\lambda),\qquad b_1=1.`

The rank-one sequence in Section 1.5 gives $`b_s=-1`. To understand the higher-rank signs, separate the common infinite series from the dependence on the label.

:::lemma_ "verma_translation" (lean := "BGG.Verma.formalCharacter_translation, BGG.Verma.partitionCharacter, BGG.Verma.partitionCharacter_boundedSupport") (uses := "verma_series")
The coefficient of $`e^\mu` in a finite combination $`\sum_w b_w\operatorname{ch}M(w\cdot\lambda)` is $`\sum_w b_w p(\mu-w\cdot\lambda)`.
:::

:::proof "verma_translation" (uses := "verma_character_coefficients")
Extract the coefficient in each summand. A vector at $`\mu` has negative word weight $`\mu-w\cdot\lambda`, and ordered root words with that weight count its multiplicity. Finite addition is pointwise.
:::

The Weyl action on a finite sum is harmless. It need not preserve the support convention for infinite series. For this reason one first removes the common infinite factor and only then uses the full Weyl symmetry.

# 2.3. The Functions $`p` and $`q`
%%%
tag := "book-2-3"
number := false
%%%

:::definition "positive_series" (lean := "BGG.Verma.PositiveRootSeries.ray, BGG.Verma.PositiveRootSeries.factor, BGG.Verma.WeylDenominatorForms.q") (uses := "bounded_characters, weyl_vector")
For $`\alpha>0` put $`f_\alpha=\sum_{m\geq0}e^{-m\alpha}`. Define

$$`D=\prod_{\alpha>0}(1-e^{-\alpha}),\qquad q=e^\rho D .`

Here $`D` and $`q` have finite support. The series $`f_\alpha` belongs to the larger ring $`\mathcal X`.
:::

:::lemma_ "partition_product" (lean := "BGG.Verma.PositiveRootSeries.partition_eq_product, BGG.Verma.PositiveRootSeries.factor_cancel, BGG.Verma.PartitionDenominator.partition_mul_denominator") (uses := "positive_series, verma_series")
We have $`p=\prod_{\alpha>0} f_\alpha`, $`(1-e^{-\alpha})f_\alpha=1` and hence $`Dp=1`.
:::

:::proof "partition_product" (uses := "convolution_ring")
A choice of one exponent from each ray gives a tuple of multiplicities of negative roots. Grouping by their sum gives exactly the ordered PBW count. On each ray the shifted series cancels all terms except its initial coefficient. Since there are finitely many roots, all the factors cancel in pairs.
:::

:::lemma_ "denominator_forms" (lean := "BGG.Verma.WeylDenominatorForms.q_eq_half_product, BGG.Verma.WeylDenominatorForms.q_eq_positive_product, BGG.Verma.WeylDenominatorForms.q_coeff_rho") (uses := "positive_series")
The following products give the same finite character, with coefficient one at $`\rho`.

$$`q=e^{-\rho}\prod_{\alpha>0}(e^\alpha-1)
 =\prod_{\alpha>0}\left(e^{\alpha/2}-e^{-\alpha/2}\right).`

For the second product one may work in the group ring of the whole weight space.
:::

:::proof "denominator_forms" (uses := "weyl_vector")
Factor $`e^\alpha` from each positive difference or $`e^{\alpha/2}` from each half difference. The resulting total exponents are $`2\rho` and $`\rho`. In $`e^\rho D`, every choice of a nonconstant term lowers the weight, so only the empty choice contributes at $`\rho`.
:::

:::theorem "denominator_sign" (lean := "BGG.Verma.WeylDenominatorForms.transport_q, BGG.Verma.WeylDenominatorForms.length_sign_mul, BGG.Verma.WeylDenominatorForms.q_eq_alternant") (uses := "positive_series")
For every $`w\in W`, $`wq=(-1)^{\ell(w)}q`. Equivalently, the finite denominator is the alternant of $`\rho`,

$$`q=\sum_{w\in W}(-1)^{\ell(w)}e^{w\rho}.`
:::

:::proof "denominator_sign" (uses := "denominator_forms, simple_positivity, bgg_euler, trivial_simple")
A simple reflection permutes all half-difference factors except its own, which changes sign. Iteration proves the transformation law. To identify the whole alternant, use the alternating Verma expansion from the resolution at highest weight zero. This simple is the one-dimensional trivial representation. Cancelling the partition series in that expansion gives the displayed identity. The sign law alone would not determine the normalization.
:::

:::lemma_ "cancel_verma" (lean := "BGG.Verma.WeylDenominatorForms.q_mul_partition, BGG.Verma.WeylDenominatorForms.q_mul_verma") (uses := "partition_product, verma_series")
For arbitrary $`\mu`, $`qp=e^\rho` and $`q\operatorname{ch}M(\mu)=e^{\mu+\rho}`.
:::

:::proof "cancel_verma"
Replace the Verma character by $`pe^\mu` and use the inverse relation $`Dp=1`.
:::

# 2.4. Formulas of Weyl and Kostant
%%%
tag := "book-2-4"
number := false
%%%

:::theorem "weyl_character" (lean := "BGG.Verma.WeylDenominatorForms.character_mul_q, BGG.Verma.WeylCharacterIdentity.character_mul_root_product, BGG.Verma.FiniteWeylCharacter.exists_character_mul_denominator") (uses := "finite_character, positive_series")
For every dominant integral $`\lambda`,

$$`q\operatorname{ch}L(\lambda)=\sum_{w\in W}(-1)^{\ell(w)}e^{w(\lambda+\rho)}.`

This product identity states Weyl's character formula without division in a completion.
:::

:::proof "weyl_character" (uses := "cancel_verma, bgg_euler")
The BGG resolution of Chapter 6 has one copy of $`M(w\cdot\lambda)` in degree $`\ell(w)`. Its Euler identity holds on each finite-dimensional weight space. Multiply by $`q` and cancel the Verma series. The exponent in the surviving term is $`w\cdot\lambda+\rho=w(\lambda+\rho)`.
:::

There is also a short way to predict the signs before seeing the resolution. After multiplying the expansion of Section 2.2 by $`q`, ordinary Weyl invariance of the simple character and anti-invariance of $`q` force $`b_{sw}=-b_w` for every simple $`s`. Regularity distinguishes all the exponents and the coefficient at the highest one is one. The formal proof uses the Euler identity, so the graph contains an edge from Chapter 6.

:::corollary "signed_verma_classes" (lean := "BGG.Verma.SignedVermaClasses.character_expansion, BGG.Verma.SignedVermaClasses.class_expansion, BGG.Verma.SignedVermaClasses.coefficient, BGG.Verma.SignedVermaClasses.outside") (uses := "weyl_character, character_group")
In the Grothendieck group,

$$`[L(\lambda)]=\sum_{w\in W}(-1)^{\ell(w)}[M(w\cdot\lambda)].`

The Verma coordinates on the orbit are the displayed signs and the coordinates off the orbit vanish.
:::

:::proof "signed_verma_classes" (uses := "regular_dominant_labels, two_character_bases")
The Euler identity gives the coefficientwise equality in the character lattice. Apply the inverse character equivalence. Evaluating a Verma coordinate leaves one summand on the regular dot orbit and none outside it.
:::

:::corollary "kostant_formula" (lean := "BGG.Verma.KostantStabilization.kostant_sum, BGG.BGGCharacterEuler.kostant_weight") (uses := "signed_verma_classes, verma_translation")
For every weight $`\mu` the multiplicity is

$$`\dim L(\lambda)_\mu=\sum_{w\in W}(-1)^{\ell(w)}p(\mu-w\cdot\lambda).`
:::

:::proof "kostant_formula"
Apply the additive character map and use the translated partition formula at the chosen weight. The formal summands are integers, and the result equals the natural dimension viewed in $`\mathbb Z`.
:::

:::corollary "stable_multiplicity" (lean := "BGG.Verma.KostantStabilization.multiplicity_eq_partition, BGG.Verma.KostantStabilization.eventually_multiplicity_eq_partition") (uses := "kostant_formula")
For $`\nu=\sum_i c_i\alpha_i` with $`c_i\in\mathbb N`, the equality $`\dim L(n\rho)_{n\rho-\nu}=p(-\nu)` holds as soon as every $`c_i\le n`.
:::

:::proof "stable_multiplicity"
For $`w\ne1`, the deficit $`n\rho-w\cdot(n\rho)=(n+1)(\rho-w\rho)` has a simple-root coefficient at least $`n+1`. Thus $`n\rho-\nu` cannot occur in that Verma module. Only the identity term remains. In type $`A_2`, a deficit $`\alpha_1+\alpha_2` gives two partitions, one copy of each simple root or a single copy of $`\alpha_1+\alpha_2`, so the stabilized multiplicity is two.
:::

# 2.5. Dimension Formula
%%%
tag := "book-2-5"
number := false
%%%

At the augmentation $`e^\mu\mapsto1`, both the numerator and the denominator of Weyl's quotient vanish in positive rank. We need a linear functional that sees the first term surviving these cancellations.

:::lemma_ "critical_moment" (lean := "BGG.Verma.WeylDimensionFormula.moment_alternant, BGG.Verma.WeylDimensionFormula.moment_denominator_ne_zero, BGG.FiniteCharacter.moment_difference_mul_basis") (uses := "denominator_sign")
Put $`N=|\Phi^+|` and define $`T(e^\mu)=\prod_{\alpha>0}(\mu+\rho)(h_\alpha)`. For the shifted alternant $`A_\lambda=\sum_w(-1)^{\ell(w)}e^{w\cdot\lambda}` one has

$$`T(A_\lambda)=|W|\prod_{\alpha>0}(\lambda+\rho)(h_\alpha).`

Moreover $`T(D)\ne0` and $`T(e^\mu D)=T(D)`.
:::

:::proof "critical_moment" (uses := "integral_length_inversions")
A Weyl element permutes coroots up to sign. Each inversion contributes a minus sign, so every signed summand gives the same product. The zero-weight alternant is $`D` and all positive coroot values of $`\rho` are nonzero. Finally each factor $`1-e^{-\alpha}` takes a finite difference of a polynomial on weights. After $`N` differences a polynomial of degree $`N` is constant, making the result independent of the translation by $`\mu`.
:::

:::theorem "weyl_dimension" (lean := "BGG.Verma.WeylDimensionFormula.finrank_mul_shiftedProduct, BGG.Verma.WeylDimensionFormula.weyl_dimension_formula") (uses := "finite_dominant_integral, weyl_character")
The dimension of the simple of dominant integral highest weight $`\lambda` is

$$`\dim L(\lambda)=\prod_{\alpha>0}\frac{(\lambda+\rho)(h_\alpha)}{\rho(h_\alpha)}.`
:::

:::proof "weyl_dimension" (uses := "critical_moment")
Multiply the character formula by $`e^{-\rho}` to obtain $`D\operatorname{ch}L(\lambda)=A_\lambda`. Apply $`T`. A weight basis makes the left side $`\dim L(\lambda)` copies of $`T(D)`. On the right each Weyl summand contributes the same product. Cancel the nonzero factor $`|W|` and divide by the denominator.
:::

:::corollary "rho_dimension" (lean := "BGG.Verma.WeylDimensionFormula.finrank_smul_rho, BGG.Verma.WeylDimensionFormula.exists_simple_dimension_power") (uses := "weyl_dimension")
For every $`n\geq0`, $`\dim L(n\rho)=(n+1)^N`. In particular every positive $`N`th power occurs as a simple dimension.
:::

:::proof "rho_dimension"
Each factor of the quotient equals $`n+1`. Given $`k>0`, take $`n=k-1`. The argument includes the empty root system, where the empty product equals one.
:::

# 2.6. Maximal Submodule of $`M(\lambda)`, $`\lambda\in\Lambda^+`
%%%
tag := "book-2-6"
number := false
%%%

:::lemma_ "power_commutator" (lean := "BGG.Verma.DominantPresentation.pow_commutator")
In any associative algebra the repeated commutator satisfies

$$`[x^m,y]=\sum_{j=1}^m\binom mj(\operatorname{ad}x)^j(y)x^{m-j}.`
:::

:::proof "power_commutator"
First expand $`x^my` with the $`j=0` term included. Multiplying on the left by $`x` splits every summand into a higher commutator and a right multiplication by $`x`. Pascal's recurrence combines the two adjacent coefficients. Subtract the term $`yx^m`.
:::

:::theorem "finite_presentation" (lean := "BGG.Verma.DominantMaximal.maximalSubmodule_eq_reflectionSum, BGG.Verma.DominantMaximal.maximalSubmodule_eq_lowering_spans, BGG.Verma.DominantPresentation.projection_ker, BGG.Verma.DominantPresentation.quotientEquiv") (uses := "finite_dominant_integral, singular_power")
For dominant integral $`\lambda` and $`m_i=\lambda(h_i)`,

$$`N(\lambda)=\sum_{i} M(s_i\cdot\lambda)
          =\sum_i U f_i^{m_i+1}v_\lambda.`

The annihilator of the top generator of $`L(\lambda)` is the left ideal generated by the highest-weight relations and the powers $`f_i^{m_i+1}`.
:::

:::proof "finite_presentation" (uses := "finite_lowering_relation, finite_weyl_test, power_commutator, bgg_exact")
The simple quotient kills all these powers. Conversely, in the quotient by their span each lowering operator acts nilpotently on the generator. The power commutator propagates local nilpotence to all translates. The cyclic finiteness criterion makes this quotient simple. In the formal development the same equality of submodules is obtained from the image of the first BGG differential. Pulling that equality back through $`U\to M(\lambda)` gives the stated left ideal.
:::

# 2.7. Related Topics
%%%
tag := "book-2-7"
number := false
%%%

Characters can answer two different questions. One asks whether a weight occurs at all, the other how often it occurs. Kostant's formula answers the second. For the first there is a geometric test.

:::theorem "weight_diagram" (lean := "BGG.Verma.WeightDiagram.dominant_occurs, BGG.Verma.WeightDiagram.occurs_iff_dominant_orbit, BGG.Verma.WeightDiagram.occurs_iff_mem_hull") (uses := "finite_simple_criterion, weight_order")
A weight $`\mu` occurs in $`L(\lambda)` exactly when some Weyl translate of $`\mu` is dominant integral and at most $`\lambda`. Equivalently,

$$`\mu\leq\lambda,\qquad \mu\in\operatorname{conv}_{\mathbb Q}(W\lambda).`

The convex combinations in Lean have rational coefficients. The order condition retains the required root-lattice congruence.
:::

:::proof "weight_diagram" (uses := "finite_strings, finite_weyl_test")
Move a weight to the dominant chamber. To reach a dominant target $`\eta\leq\lambda`, start at $`\lambda` and lower a simple root still present in the deficit and having positive pairing with the current weight. Such a choice exists by pairing the remaining nonzero deficit with the current weight. The rank-one string permits the step. It also keeps intermediate points in the convex hull, since the reflected endpoint lies there. In the reverse direction, all orbit vertices are bounded above by $`\lambda` in rational root coordinates. These inequalities pass to convex combinations. With the root-lattice condition the dominant translate has integral deficit, so the descent applies.
:::

:::theorem "fundamental_generation" (lean := "BGG.Verma.FundamentalTensor.word_highest, BGG.Verma.FundamentalTensor.dominant_summand, BGG.Verma.FundamentalTensor.finite_simple_summand") (uses := "finite_simple_criterion, regular_dominant_labels")
Every finite-dimensional simple is a direct summand of a tensor product of fundamental modules. For $`L(\lambda)` one can take $`\lambda(h_i)` copies of $`L(\varpi_i)`.
:::

:::proof "fundamental_generation" (uses := "finite_complete_reducibility, cyclic_head")
The tensor product of the chosen highest vectors is nonzero and has highest weight $`\lambda`. It generates a cyclic highest-weight submodule, which is finite dimensional and hence simple by complete reducibility and uniqueness of its head. Split the inclusion. For $`\lambda=0` the empty tensor product is the trivial representation.
:::

The chapter's survey also points toward branching rules, the PRV problem, Demazure characters and canonical bases. These are directions for further reading. The two results above concern weight support and generation by tensor products, and make no classification claim about the full tensor product decomposition.
