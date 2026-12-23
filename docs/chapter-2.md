<a id="top"></a>

# Chapter 2. Characters of Finite Dimensional Modules

[← Chapter 1](chapter-1.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Chapter 3 →](chapter-3.md)

**How does a character encode a finite module?**

A character of a finite-dimensional simple is hard to compute one multiplicity at a time. Verma modules change the calculation. All their characters are translates of one series, and multiplying by a finite alternating element removes that series. For dominant integral $\lambda$ the remaining numerator has exactly one term per Weyl element.

We use $p(\nu)$ for the number of partitions of $\nu$ into *negative* roots, in the convention of Section 1.16. Thus the usual positive-root partition count at $\beta$ is $p(-\beta)$.

## In this chapter

- [2.1. Summary of Prerequisites](#book-2-1)
- [2.2. Formal Characters Revisited](#book-2-2)
- [2.3. The Functions $p$ and $q$](#book-2-3)
- [2.4. Formulas of Weyl and Kostant](#book-2-4)
- [2.5. Dimension Formula](#book-2-5)
- [2.6. Maximal Submodule of $M(\lambda)$, $\lambda\in\Lambda^+$](#book-2-6)
- [2.7. Related Topics](#book-2-7)

**Suggested reading order**

[Forms of the denominator identity](chapter-2.md#stmt-denominator_forms) · [The Weyl character formula](chapter-2.md#stmt-weyl_character) · [Kostant’s multiplicity formula](chapter-2.md#stmt-kostant_formula) · [The Weyl dimension formula](chapter-2.md#stmt-weyl_dimension) · [Generators and relations for a finite simple](chapter-2.md#stmt-finite_presentation) · [The weight diagram and its convex hull](chapter-2.md#stmt-weight_diagram)

**Reading the Lean files**

The negative partition convention matters when reading a coefficient. Look for the relative weight in ordered-word coordinates before converting it to a positive deficit. The dimension theorem has a denominator-free companion in the ground field. The character argument uses the resolution from Chapter 6, an intentional cross-chapter dependency.

[Verso source](../blueprint/BGGBlueprint/Chapter2.lean)

<a id="book-2-1"></a>

## 2.1. Summary of Prerequisites

Humphreys, p. 37 · [Verso source](../blueprint/BGGBlueprint/Chapter2.lean#L46)

Fix $\lambda\in P^+$. The module $L(\lambda)$ exists by the Verma construction, is finite dimensional by Section 1.6 and has a $W$-invariant character by Section 1.14. Since $\lambda+\rho$ is strictly dominant, the dot-orbit indexing of its central character has no repetitions.

<a id="stmt-regular_dominant_labels"></a>

### Fundamental weights and regular labels

*Lemma*

Every dominant integral weight is a finite sum of fundamental weights. For such a weight the map $w\mapsto w\cdot\lambda$ is injective.

**Lean declarations**

- [`BGG.Weight.dominant_weylDot_injective`](../BGG/Weight/DominantDotBruhat.lean#L92)
- [`BGG.Weight.dominantIntegral_iff_fundamentalWord`](../BGG/Weight/FundamentalWeightSum.lean#L63)

Statement dependencies · [Dominant integral weights](chapter-0.md#stmt-finite_dominant_integral) · [The shifted Weyl action](chapter-1.md#stmt-dot_action)

<a id="proof-regular_dominant_labels"></a>

**Proof**

Let $\varpi_i$ be the basis dual to the simple coroots. Take $\lambda(h_i)$ copies of $\varpi_i$. The sum agrees with $\lambda$ on a basis. For injectivity, the stabilizer of the strictly dominant vector $\lambda+\rho$ is trivial. Indeed, a nonidentity Weyl element reverses the sign of a positive root, and the corresponding coroot pairing cannot remain positive.

Proof dependencies · [The Weyl vector](chapter-0.md#stmt-weyl_vector)

All character sums in this chapter are equations of integral coefficient functions or elements of a group ring. No analytic convergence and no ordering of $k$ is needed.

[Back to the top](#top)

<a id="book-2-2"></a>

## 2.2. Formal Characters Revisited

Humphreys, p. 38 · [Verso source](../blueprint/BGGBlueprint/Chapter2.lean#L64)

The unitriangular system of Section 1.16 permits an expansion

$$
\operatorname{ch}L(\lambda)=\sum_{w\in W}b_w\operatorname{ch}M(w\cdot\lambda),\qquad b_1=1.
$$

The rank-one sequence in Section 1.5 gives $b_s=-1$. To understand the higher-rank signs, separate the common infinite series from the dependence on the label.

<a id="stmt-verma_translation"></a>

### Translating a partition function

*Lemma*

The coefficient of $e^\mu$ in a finite combination $\sum_w b_w\operatorname{ch}M(w\cdot\lambda)$ is $\sum_w b_w p(\mu-w\cdot\lambda)$.

**Lean declarations**

- [`BGG.Verma.formalCharacter_translation`](../BGG/Verma/CharacterTranslation.lean#L17)
- [`BGG.Verma.partitionCharacter`](../BGG/Verma/CharacterTranslation.lean#L15)
- [`BGG.Verma.partitionCharacter_boundedSupport`](../BGG/Verma/CharacterTranslation.lean#L37)

Statement dependencies · [The Verma series](chapter-1.md#stmt-verma_series)

<a id="proof-verma_translation"></a>

**Proof**

Extract the coefficient in each summand. A vector at $\mu$ has negative word weight $\mu-w\cdot\lambda$, and ordered root words with that weight count its multiplicity. Finite addition is pointwise.

Proof dependencies · [Weight coefficients of a Verma module](chapter-1.md#stmt-verma_character_coefficients)

The Weyl action on a finite sum is harmless. It need not preserve the support convention for infinite series. For this reason one first removes the common infinite factor and only then uses the full Weyl symmetry.

[Back to the top](#top)

<a id="book-2-3"></a>

## 2.3. The Functions $p$ and $q$

Humphreys, p. 38 · [Verso source](../blueprint/BGGBlueprint/Chapter2.lean#L86)

<a id="stmt-positive_series"></a>

### Root series and the Weyl denominator

*Definition*

For $\alpha>0$ put $f_\alpha=\sum_{m\geq0}e^{-m\alpha}$. Define

$$
D=\prod_{\alpha>0}(1-e^{-\alpha}),\qquad q=e^\rho D .
$$

Here $D$ and $q$ have finite support. The series $f_\alpha$ belongs to the larger ring $\mathcal X$.

**Lean declarations**

- [`BGG.Verma.PositiveRootSeries.ray`](../BGG/Verma/PositiveRootSeries.lean#L22)
- [`BGG.Verma.PositiveRootSeries.factor`](../BGG/Verma/PositiveRootSeries.lean#L37)
- [`BGG.Verma.WeylDenominatorForms.q`](../BGG/Verma/WeylDenominatorForms.lean#L38)

Statement dependencies · [Formal sums bounded above](chapter-1.md#stmt-bounded_characters) · [The Weyl vector](chapter-0.md#stmt-weyl_vector)

<a id="stmt-partition_product"></a>

### The partition product

*Lemma*

We have $p=\prod_{\alpha>0} f_\alpha$, $(1-e^{-\alpha})f_\alpha=1$ and hence $Dp=1$.

**Lean declarations**

- [`BGG.Verma.PositiveRootSeries.partition_eq_product`](../BGG/Verma/PositiveRootSeries.lean#L71)
- [`BGG.Verma.PositiveRootSeries.factor_cancel`](../BGG/Verma/PositiveRootSeries.lean#L60)
- [`BGG.Verma.PartitionDenominator.partition_mul_denominator`](../BGG/Verma/PartitionDenominator.lean#L119)

Statement dependencies · [Root series and the Weyl denominator](chapter-2.md#stmt-positive_series) · [The Verma series](chapter-1.md#stmt-verma_series)

<a id="proof-partition_product"></a>

**Proof**

A choice of one exponent from each ray gives a tuple of multiplicities of negative roots. Grouping by their sum gives exactly the ordered PBW count. On each ray the shifted series cancels all terms except its initial coefficient. Since there are finitely many roots, all the factors cancel in pairs.

Proof dependencies · [Multiplication by convolution](chapter-1.md#stmt-convolution_ring)

<a id="stmt-denominator_forms"></a>

### Forms of the denominator identity

*Lemma*

The following products give the same finite character, with coefficient one at $\rho$.

$$
q=e^{-\rho}\prod_{\alpha>0}(e^\alpha-1)
 =\prod_{\alpha>0}\left(e^{\alpha/2}-e^{-\alpha/2}\right).
$$

For the second product one may work in the group ring of the whole weight space.

**Lean declarations**

- [`BGG.Verma.WeylDenominatorForms.q_eq_half_product`](../BGG/Verma/WeylDenominatorForms.lean#L47)
- [`BGG.Verma.WeylDenominatorForms.q_eq_positive_product`](../BGG/Verma/WeylDenominatorForms.lean#L63)
- [`BGG.Verma.WeylDenominatorForms.q_coeff_rho`](../BGG/Verma/WeylDenominatorAlternation.lean#L90)

Statement dependencies · [Root series and the Weyl denominator](chapter-2.md#stmt-positive_series)

<a id="proof-denominator_forms"></a>

**Proof**

Factor $e^\alpha$ from each positive difference or $e^{\alpha/2}$ from each half difference. The resulting total exponents are $2\rho$ and $\rho$. In $e^\rho D$, every choice of a nonconstant term lowers the weight, so only the empty choice contributes at $\rho$.

Proof dependencies · [The Weyl vector](chapter-0.md#stmt-weyl_vector)

<a id="stmt-denominator_sign"></a>

### The sign of a Weyl translate

*Theorem*

For every $w\in W$, $wq=(-1)^{\ell(w)}q$. Equivalently, the finite denominator is the alternant of $\rho$,

$$
q=\sum_{w\in W}(-1)^{\ell(w)}e^{w\rho}.
$$

**Lean declarations**

- [`BGG.Verma.WeylDenominatorForms.transport_q`](../BGG/Verma/WeylDenominatorAlternation.lean#L85)
- [`BGG.Verma.WeylDenominatorForms.length_sign_mul`](../BGG/Verma/WeylDenominatorAlternation.lean#L38)
- [`BGG.Verma.WeylDenominatorForms.q_eq_alternant`](../BGG/Verma/WeylDenominatorAlternation.lean#L81)

Statement dependencies · [Root series and the Weyl denominator](chapter-2.md#stmt-positive_series)

<a id="proof-denominator_sign"></a>

**Proof**

A simple reflection permutes all half-difference factors except its own, which changes sign. Iteration proves the transformation law. To identify the whole alternant, use the alternating Verma expansion from the resolution at highest weight zero. This simple is the one-dimensional trivial representation. Cancelling the partition series in that expansion gives the displayed identity. The sign law alone would not determine the normalization.

Proof dependencies · [Forms of the denominator identity](chapter-2.md#stmt-denominator_forms) · [Simple reflections and positivity](chapter-0.md#stmt-simple_positivity) · [Euler characteristic of the resolution](chapter-6.md#stmt-bgg_euler) · [The simple of highest weight zero](chapter-1.md#stmt-trivial_simple)

<a id="stmt-cancel_verma"></a>

### Cancelling the Verma series

*Lemma*

For arbitrary $\mu$, $qp=e^\rho$ and $q\operatorname{ch}M(\mu)=e^{\mu+\rho}$.

**Lean declarations**

- [`BGG.Verma.WeylDenominatorForms.q_mul_partition`](../BGG/Verma/WeylDenominatorForms.lean#L82)
- [`BGG.Verma.WeylDenominatorForms.q_mul_verma`](../BGG/Verma/WeylDenominatorForms.lean#L88)

Statement dependencies · [The partition product](chapter-2.md#stmt-partition_product) · [The Verma series](chapter-1.md#stmt-verma_series)

<a id="proof-cancel_verma"></a>

**Proof**

Replace the Verma character by $pe^\mu$ and use the inverse relation $Dp=1$.

[Back to the top](#top)

<a id="book-2-4"></a>

## 2.4. Formulas of Weyl and Kostant

Humphreys, p. 40 · [Verso source](../blueprint/BGGBlueprint/Chapter2.lean#L139)

<a id="stmt-weyl_character"></a>

### The Weyl character formula

*Theorem*

For every dominant integral $\lambda$,

$$
q\operatorname{ch}L(\lambda)=\sum_{w\in W}(-1)^{\ell(w)}e^{w(\lambda+\rho)}.
$$

This product identity states Weyl's character formula without division in a completion.

**Lean declarations**

- [`BGG.Verma.WeylDenominatorForms.character_mul_q`](../BGG/Verma/WeylDenominatorAlternation.lean#L107)
- [`BGG.Verma.WeylCharacterIdentity.character_mul_root_product`](../BGG/Verma/WeylCharacterIdentity.lean#L115)
- [`BGG.Verma.FiniteWeylCharacter.exists_character_mul_denominator`](../BGG/Verma/FiniteWeylCharacter.lean#L105)

Statement dependencies · [Characters of finite modules](chapter-1.md#stmt-finite_character) · [Root series and the Weyl denominator](chapter-2.md#stmt-positive_series)

<a id="proof-weyl_character"></a>

**Proof**

The BGG resolution of Chapter 6 has one copy of $M(w\cdot\lambda)$ in degree $\ell(w)$. Its Euler identity holds on each finite-dimensional weight space. Multiply by $q$ and cancel the Verma series. The exponent in the surviving term is $w\cdot\lambda+\rho=w(\lambda+\rho)$.

Proof dependencies · [Cancelling the Verma series](chapter-2.md#stmt-cancel_verma) · [Euler characteristic of the resolution](chapter-6.md#stmt-bgg_euler)

There is also a short way to predict the signs before seeing the resolution. After multiplying the expansion of Section 2.2 by $q$, ordinary Weyl invariance of the simple character and anti-invariance of $q$ force $b_{sw}=-b_w$ for every simple $s$. Regularity distinguishes all the exponents and the coefficient at the highest one is one. The formal proof uses the Euler identity, so the graph contains an edge from Chapter 6.

<a id="stmt-signed_verma_classes"></a>

### Signed Verma classes

*Corollary*

In the Grothendieck group,

$$
[L(\lambda)]=\sum_{w\in W}(-1)^{\ell(w)}[M(w\cdot\lambda)].
$$

The Verma coordinates on the orbit are the displayed signs and the coordinates off the orbit vanish.

**Lean declarations**

- [`BGG.Verma.SignedVermaClasses.character_expansion`](../BGG/Verma/SignedVermaClasses.lean#L27)
- [`BGG.Verma.SignedVermaClasses.class_expansion`](../BGG/Verma/SignedVermaClasses.lean#L38)
- [`BGG.Verma.SignedVermaClasses.coefficient`](../BGG/Verma/SignedVermaClasses.lean#L45)
- [`BGG.Verma.SignedVermaClasses.outside`](../BGG/Verma/SignedVermaClasses.lean#L55)

Statement dependencies · [The Weyl character formula](chapter-2.md#stmt-weyl_character) · [The character lattice](chapter-1.md#stmt-character_group)

<a id="proof-signed_verma_classes"></a>

**Proof**

The Euler identity gives the coefficientwise equality in the character lattice. Apply the inverse character equivalence. Evaluating a Verma coordinate leaves one summand on the regular dot orbit and none outside it.

Proof dependencies · [Fundamental weights and regular labels](chapter-2.md#stmt-regular_dominant_labels) · [Simple and standard character bases](chapter-1.md#stmt-two_character_bases)

<a id="stmt-kostant_formula"></a>

### Kostant’s multiplicity formula

*Corollary*

For every weight $\mu$ the multiplicity is

$$
\dim L(\lambda)_\mu=\sum_{w\in W}(-1)^{\ell(w)}p(\mu-w\cdot\lambda).
$$

**Lean declarations**

- [`BGG.Verma.KostantStabilization.kostant_sum`](../BGG/Verma/KostantStabilization.lean#L35)
- [`BGG.BGGCharacterEuler.kostant_weight`](../BGG/Verma/BGGCharacterEuler.lean#L99)

Statement dependencies · [Signed Verma classes](chapter-2.md#stmt-signed_verma_classes) · [Translating a partition function](chapter-2.md#stmt-verma_translation)

<a id="proof-kostant_formula"></a>

**Proof**

Apply the additive character map and use the translated partition formula at the chosen weight. The formal summands are integers, and the result equals the natural dimension viewed in $\mathbb Z$.

<a id="stmt-stable_multiplicity"></a>

### Stabilization deep in the chamber

*Corollary*

For $\nu=\sum_i c_i\alpha_i$ with $c_i\in\mathbb N$, the equality $\dim L(n\rho)_{n\rho-\nu}=p(-\nu)$ holds as soon as every $c_i\le n$.

**Lean declarations**

- [`BGG.Verma.KostantStabilization.multiplicity_eq_partition`](../BGG/Verma/KostantStabilization.lean#L82)
- [`BGG.Verma.KostantStabilization.eventually_multiplicity_eq_partition`](../BGG/Verma/KostantStabilization.lean#L98)

Statement dependencies · [Kostant’s multiplicity formula](chapter-2.md#stmt-kostant_formula)

<a id="proof-stable_multiplicity"></a>

**Proof**

For $w\ne1$, the deficit $n\rho-w\cdot(n\rho)=(n+1)(\rho-w\rho)$ has a simple-root coefficient at least $n+1$. Thus $n\rho-\nu$ cannot occur in that Verma module. Only the identity term remains. In type $A_2$, a deficit $\alpha_1+\alpha_2$ gives two partitions, one copy of each simple root or a single copy of $\alpha_1+\alpha_2$, so the stabilized multiplicity is two.

[Back to the top](#top)

<a id="book-2-5"></a>

## 2.5. Dimension Formula

Humphreys, p. 41 · [Verso source](../blueprint/BGGBlueprint/Chapter2.lean#L189)

At the augmentation $e^\mu\mapsto1$, both the numerator and the denominator of Weyl's quotient vanish in positive rank. We need a linear functional that sees the first term surviving these cancellations.

<a id="stmt-critical_moment"></a>

### A moment of the Weyl alternant

*Lemma*

Put $N=|\Phi^+|$ and define $T(e^\mu)=\prod_{\alpha>0}(\mu+\rho)(h_\alpha)$. For the shifted alternant $A_\lambda=\sum_w(-1)^{\ell(w)}e^{w\cdot\lambda}$ one has

$$
T(A_\lambda)=|W|\prod_{\alpha>0}(\lambda+\rho)(h_\alpha).
$$

Moreover $T(D)\ne0$ and $T(e^\mu D)=T(D)$.

**Lean declarations**

- [`BGG.Verma.WeylDimensionFormula.moment_alternant`](../BGG/Verma/WeylDimensionFormula.lean#L41)
- [`BGG.Verma.WeylDimensionFormula.moment_denominator_ne_zero`](../BGG/Verma/WeylDimensionFormula.lean#L54)
- [`BGG.FiniteCharacter.moment_difference_mul_basis`](../BGG/Weight/FiniteCharacterDifference.lean#L72)

Statement dependencies · [The sign of a Weyl translate](chapter-2.md#stmt-denominator_sign)

<a id="proof-critical_moment"></a>

**Proof**

A Weyl element permutes coroots up to sign. Each inversion contributes a minus sign, so every signed summand gives the same product. The zero-weight alternant is $D$ and all positive coroot values of $\rho$ are nonzero. Finally each factor $1-e^{-\alpha}$ takes a finite difference of a polynomial on weights. After $N$ differences a polynomial of degree $N$ is constant, making the result independent of the translation by $\mu$.

Proof dependencies · [The inversion formula for length](chapter-0.md#stmt-integral_length_inversions)

<a id="stmt-weyl_dimension"></a>

### The Weyl dimension formula

*Theorem*

The dimension of the simple of dominant integral highest weight $\lambda$ is

$$
\dim L(\lambda)=\prod_{\alpha>0}\frac{(\lambda+\rho)(h_\alpha)}{\rho(h_\alpha)}.
$$

**Lean declarations**

- [`BGG.Verma.WeylDimensionFormula.finrank_mul_shiftedProduct`](../BGG/Verma/WeylDimensionFormula.lean#L60)
- [`BGG.Verma.WeylDimensionFormula.weyl_dimension_formula`](../BGG/Verma/WeylDimensionFormula.lean#L72)

Statement dependencies · [Dominant integral weights](chapter-0.md#stmt-finite_dominant_integral) · [The Weyl character formula](chapter-2.md#stmt-weyl_character)

<a id="proof-weyl_dimension"></a>

**Proof**

Multiply the character formula by $e^{-\rho}$ to obtain $D\operatorname{ch}L(\lambda)=A_\lambda$. Apply $T$. A weight basis makes the left side $\dim L(\lambda)$ copies of $T(D)$. On the right each Weyl summand contributes the same product. Cancel the nonzero factor $|W|$ and divide by the denominator.

Proof dependencies · [A moment of the Weyl alternant](chapter-2.md#stmt-critical_moment)

<a id="stmt-rho_dimension"></a>

### Multiples of the Weyl vector

*Corollary*

For every $n\geq0$, $\dim L(n\rho)=(n+1)^N$. In particular every positive $N$th power occurs as a simple dimension.

**Lean declarations**

- [`BGG.Verma.WeylDimensionFormula.finrank_smul_rho`](../BGG/Verma/WeylDimensionFormula.lean#L80)
- [`BGG.Verma.WeylDimensionFormula.exists_simple_dimension_power`](../BGG/Verma/WeylDimensionFormula.lean#L96)

Statement dependencies · [The Weyl dimension formula](chapter-2.md#stmt-weyl_dimension)

<a id="proof-rho_dimension"></a>

**Proof**

Each factor of the quotient equals $n+1$. Given $k>0$, take $n=k-1$. The argument includes the empty root system, where the empty product equals one.

[Back to the top](#top)

<a id="book-2-6"></a>

## 2.6. Maximal Submodule of $M(\lambda)$, $\lambda\in\Lambda^+$

Humphreys, p. 43 · [Verso source](../blueprint/BGGBlueprint/Chapter2.lean#L227)

<a id="stmt-power_commutator"></a>

### The lowering-power commutator

*Lemma*

In any associative algebra the repeated commutator satisfies

$$
[x^m,y]=\sum_{j=1}^m\binom mj(\operatorname{ad}x)^j(y)x^{m-j}.
$$

**Lean declarations**

- [`BGG.Verma.DominantPresentation.pow_commutator`](../BGG/Verma/DominantPresentation.lean#L12)

<a id="proof-power_commutator"></a>

**Proof**

First expand $x^my$ with the $j=0$ term included. Multiplying on the left by $x$ splits every summand into a higher commutator and a right multiplication by $x$. Pascal's recurrence combines the two adjacent coefficients. Subtract the term $yx^m$.

<a id="stmt-finite_presentation"></a>

### Generators and relations for a finite simple

*Theorem*

For dominant integral $\lambda$ and $m_i=\lambda(h_i)$,

$$
N(\lambda)=\sum_{i} M(s_i\cdot\lambda)
          =\sum_i U f_i^{m_i+1}v_\lambda.
$$

The annihilator of the top generator of $L(\lambda)$ is the left ideal generated by the highest-weight relations and the powers $f_i^{m_i+1}$.

**Lean declarations**

- [`BGG.Verma.DominantMaximal.maximalSubmodule_eq_reflectionSum`](../BGG/Verma/DominantMaximal.lean#L134)
- [`BGG.Verma.DominantMaximal.maximalSubmodule_eq_lowering_spans`](../BGG/Verma/DominantMaximal.lean#L179)
- [`BGG.Verma.DominantPresentation.projection_ker`](../BGG/Verma/DominantPresentation.lean#L66)
- [`BGG.Verma.DominantPresentation.quotientEquiv`](../BGG/Verma/DominantPresentation.lean#L74)

Statement dependencies · [Dominant integral weights](chapter-0.md#stmt-finite_dominant_integral) · [A singular power of the highest vector](chapter-1.md#stmt-singular_power)

<a id="proof-finite_presentation"></a>

**Proof**

The simple quotient kills all these powers. Conversely, in the quotient by their span each lowering operator acts nilpotently on the generator. The power commutator propagates local nilpotence to all translates. The cyclic finiteness criterion makes this quotient simple. In the formal development the same equality of submodules is obtained from the image of the first BGG differential. Pulling that equality back through $U\to M(\lambda)$ gives the stated left ideal.

Proof dependencies · [The lowering relation in a simple quotient](chapter-1.md#stmt-finite_lowering_relation) · [Weyl symmetry and cyclic integrability](chapter-1.md#stmt-finite_weyl_test) · [The lowering-power commutator](chapter-2.md#stmt-power_commutator) · [The BGG resolution](chapter-6.md#stmt-bgg_exact)

[Back to the top](#top)

<a id="book-2-7"></a>

## 2.7. Related Topics

Humphreys, p. 45 · [Verso source](../blueprint/BGGBlueprint/Chapter2.lean#L256)

Characters can answer two different questions. One asks whether a weight occurs at all, the other how often it occurs. Kostant's formula answers the second. For the first there is a geometric test.

<a id="stmt-weight_diagram"></a>

### The weight diagram and its convex hull

*Theorem*

A weight $\mu$ occurs in $L(\lambda)$ exactly when some Weyl translate of $\mu$ is dominant integral and at most $\lambda$. Equivalently,

$$
\mu\leq\lambda,\qquad \mu\in\operatorname{conv}_{\mathbb Q}(W\lambda).
$$

The convex combinations in Lean have rational coefficients. The order condition retains the required root-lattice congruence.

**Lean declarations**

- [`BGG.Verma.WeightDiagram.dominant_occurs`](../BGG/Verma/FiniteWeightDiagram.lean#L80)
- [`BGG.Verma.WeightDiagram.occurs_iff_dominant_orbit`](../BGG/Verma/FiniteWeightDiagram.lean#L92)
- [`BGG.Verma.WeightDiagram.occurs_iff_mem_hull`](../BGG/Verma/WeightDiagramHull.lean#L136)

Statement dependencies · [The finite-dimensional simple modules](chapter-1.md#stmt-finite_simple_criterion) · [Root order on weights](chapter-0.md#stmt-weight_order)

<a id="proof-weight_diagram"></a>

**Proof**

Move a weight to the dominant chamber. To reach a dominant target $\eta\leq\lambda$, start at $\lambda$ and lower a simple root still present in the deficit and having positive pairing with the current weight. Such a choice exists by pairing the remaining nonzero deficit with the current weight. The rank-one string permits the step. It also keeps intermediate points in the convex hull, since the reflected endpoint lies there. In the reverse direction, all orbit vertices are bounded above by $\lambda$ in rational root coordinates. These inequalities pass to convex combinations. With the root-lattice condition the dominant translate has integral deficit, so the descent applies.

Proof dependencies · [Root strings and extremal weights](chapter-1.md#stmt-finite_strings) · [Weyl symmetry and cyclic integrability](chapter-1.md#stmt-finite_weyl_test)

<a id="stmt-fundamental_generation"></a>

### Tensor products of fundamental representations

*Theorem*

Every finite-dimensional simple is a direct summand of a tensor product of fundamental modules. For $L(\lambda)$ one can take $\lambda(h_i)$ copies of $L(\varpi_i)$.

**Lean declarations**

- [`BGG.Verma.FundamentalTensor.word_highest`](../BGG/Verma/FundamentalTensor.lean#L55)
- [`BGG.Verma.FundamentalTensor.dominant_summand`](../BGG/Verma/FundamentalTensor.lean#L95)
- [`BGG.Verma.FundamentalTensor.finite_simple_summand`](../BGG/Verma/FundamentalTensor.lean#L103)

Statement dependencies · [The finite-dimensional simple modules](chapter-1.md#stmt-finite_simple_criterion) · [Fundamental weights and regular labels](chapter-2.md#stmt-regular_dominant_labels)

<a id="proof-fundamental_generation"></a>

**Proof**

The tensor product of the chosen highest vectors is nonzero and has highest weight $\lambda$. It generates a cyclic highest-weight submodule, which is finite dimensional and hence simple by complete reducibility and uniqueness of its head. Split the inclusion. For $\lambda=0$ the empty tensor product is the trivial representation.

Proof dependencies · [Weyl’s complete reducibility theorem](chapter-0.md#stmt-finite_complete_reducibility) · [The simple head of a cyclic module](chapter-1.md#stmt-cyclic_head)

The chapter's survey also points toward branching rules, the PRV problem, Demazure characters and canonical bases. These are directions for further reading. The two results above concern weight support and generation by tensor products, and make no classification claim about the full tensor product decomposition.

[Back to the top](#top)

---

[← Chapter 1](chapter-1.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Chapter 3 →](chapter-3.md)
