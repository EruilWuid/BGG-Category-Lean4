<a id="top"></a>

# Chapter 6. Extensions and Resolutions

[← Chapter 5](chapter-5.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Chapter 7 →](chapter-7.md)

**Why do the signs in a character formula come from an exact complex?**

The identity for $[L(\lambda)]$ in Chapter 2 contains alternating signs, suggesting an exact sequence. This chapter constructs the sequence, studies its maps and then uses it to compute cohomology. The Verma modules in a BGG resolution are usually not projective in $\mathcal O$. Their freeness after restriction to $U^-$ is what makes Bott's calculation possible.

Write $m=|\Phi^+|=\ell(w_0)$ and $W_j=\{w\in W:\ell(w)=j\}$. In Sections 6.1 through 6.8 the finite-dimensional simple has highest weight $\lambda\in P^+$ unless a different hypothesis is stated.

## In this chapter

- [6.1. BGG Resolution of a Finite Dimensional Module](#book-6-1)
- [6.2. Weak BGG Resolution](#book-6-2)
- [6.3. Exactness of the Sequence](#book-6-3)
- [6.4. Weights of the Exterior Powers](#book-6-4)
- [6.5. Extensions of Verma Modules](#book-6-5)
- [6.6. Application: Bott’s Theorem](#book-6-6)
- [6.7. Squares](#book-6-7)
- [6.8. Maps in a BGG Resolution](#book-6-8)
- [6.9. Homological Dimension](#book-6-9)
- [6.10. Higher Ext Groups](#book-6-10)
- [6.11. Vanishing Criteria for $\operatorname{Ext}^n$](#book-6-11)
- [6.12. Computation of $\operatorname{Ext}^n_{\mathcal O}(M(\mu),M(\lambda)^\vee)$](#book-6-12)
- [6.13. Ext Criterion for Standard Filtrations](#book-6-13)
- [6.14. Characters in Terms of $\operatorname{Ext}^\bullet_{\mathcal O}$](#book-6-14)
- [6.15. Comparison of $\operatorname{Ext}^\bullet_{\mathcal O}$ and Lie Algebra Cohomology](#book-6-15)

**Suggested reading order**

[The weak BGG resolution](chapter-6.md#stmt-weak_bgg) · [The BGG resolution](chapter-6.md#stmt-bgg_exact) · [Bott’s theorem](chapter-6.md#stmt-bott_theorem) · [Uniqueness up to vertex scalars](chapter-6.md#stmt-bgg_uniqueness) · [Dimensions of a regular integral block](chapter-6.md#stmt-pd_regular) · [The Ext criterion for a standard filtration](chapter-6.md#stmt-flag_ext_test) · [Positive nilradical cohomology](chapter-6.md#stmt-verma_positive_cohomology)

**Reading the Lean files**

The files separate the complex from the choice of splittings. ResolutionMaps works with actual components of differentials, while the abelian-category declarations use native Ext and projective dimension. Vanishing is often expressed by Subsingleton. The two sides of the comparison with nilradical cohomology carry genuine weight-space data.

[Verso source](../blueprint/BGGBlueprint/Chapter6.lean)

<a id="book-6-1"></a>

## 6.1. BGG Resolution of a Finite Dimensional Module

Humphreys, p. 108 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L107)

<a id="stmt-bgg_resolution"></a>

### Terms of a BGG resolution

*Definition*

A BGG resolution is an exact augmented sequence

$$
0\longrightarrow C_m\longrightarrow C_{m-1}\longrightarrow\cdots
\longrightarrow C_0\longrightarrow L(\lambda)\longrightarrow0,\qquad
C_j=\bigoplus_{w\in W_j}M(w\cdot\lambda).
$$

The end terms are single Verma modules and the augmentation is the simple-head quotient.

**Lean declarations**

- [`BGG.Verma.WeakBGGCanonicalBiproduct.Layer`](../BGG/Verma/WeakBGGCanonicalBiproduct.lean#L15)
- [`BGG.Verma.WeakBGGCanonicalBiproduct.term`](../BGG/Verma/WeakBGGCanonicalBiproduct.lean#L25)
- [`BGG.Verma.ResolutionMaps.Differentials`](../BGG/Verma/ResolutionEntries.lean#L30)
- [`BGG.Verma.ResolutionMaps.Resolves`](../BGG/Verma/SignedResolution.lean#L36)

Statement dependencies · [Length and reduced expressions](chapter-0.md#stmt-weyl_length) · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="stmt-bgg_row_nonzero"></a>

### Every summand has a nonzero outgoing map

*Lemma*

In any such resolution the differential out of a positive degree is nonzero on every Verma summand.

**Lean declarations**

- [`BGG.Verma.ResolutionMaps.exists_nonzero_part`](../BGG/Verma/ResolutionSquare.lean#L98)

Statement dependencies · [Terms of a BGG resolution](chapter-6.md#stmt-bgg_resolution)

<a id="proof-bgg_row_nonzero"></a>

**Proof**

If an entire summand were killed, exactness would force the preceding differential to surject onto that summand after projection. Every component into it comes from a distinct highest weight. Each image is proper and is contained in the unique maximal submodule. Even their sum cannot contain the top vector. At the left endpoint use injectivity directly.

Proof dependencies · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient) · [Uniqueness up to a scalar](chapter-4.md#stmt-hom_dimension)

Displaying the summands in advance makes it easy to guess the first map from the singular powers in Section 2.6. Constructing a whole exact sequence is subtler. The next step postpones the choice of splittings.

[Back to the top](#top)

<a id="book-6-2"></a>

## 6.2. Weak BGG Resolution

Humphreys, p. 109 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L133)

<a id="stmt-weak_terms"></a>

### Induced exterior terms

*Definition*

Put $E_j=\bigwedge^j(\mathfrak g/\mathfrak b)$ with the Borel action induced by the adjoint representation and set $D_j=U\otimes_{U(\mathfrak b)}E_j$. Its Verma flag has labels the weights of $E_j$, counted with multiplicity.

**Lean declarations**

- [`BGG.Verma.WeakBGGTerms.Fiber`](../BGG/Verma/WeakBGGTerms.lean#L16)
- [`BGG.Verma.WeakBGGTerms.Term`](../BGG/Verma/WeakBGGTerms.lean#L28)
- [`BGG.Verma.WeakBGGTerms.exists_flag`](../BGG/Verma/WeakBGGTerms.lean#L62)
- [`BGG.Verma.WeakBGGTermCategoryO.term_mem`](../BGG/Verma/WeakBGGTermCategoryO.lean#L20)

Statement dependencies · [Induction from a finite Borel module](chapter-1.md#stmt-finite_borel_induction)

<a id="stmt-weak_endpoints"></a>

### The two endpoint modules

*Lemma*

One has $D_0\simeq M(0)$ and $D_m\simeq M(-2\rho)$. The terms above $m$ vanish.

**Lean declarations**

- [`BGG.Verma.WeakBGGExteriorZero.termZeroEquiv`](../BGG/Verma/WeakBGGExteriorZero.lean#L24)
- [`BGG.Verma.WeakBGGTopTerm.topEquiv`](../BGG/Verma/WeakBGGTopTerm.lean#L47)
- [`BGG.Verma.WeakBGGTopTerm.length_eq_finrank`](../BGG/Verma/WeakBGGTopTerm.lean#L16)
- [`BGG.Verma.WeakBGGTerms.term_subsingleton_above`](../BGG/Verma/WeakBGGTermBounds.lean#L18)

Statement dependencies · [Induced exterior terms](chapter-6.md#stmt-weak_terms)

<a id="proof-weak_endpoints"></a>

**Proof**

The exterior degree zero line is trivial. On the top exterior line the Cartan character is the sum of all negative roots, namely $-2\rho$, and the positive root spaces act by zero. Exterior powers above the dimension vanish. Induce the two lines.

Proof dependencies · [Triangular decomposition](chapter-0.md#stmt-triangular_decomposition) · [Induction from the Borel](chapter-1.md#stmt-verma_induced)

<a id="stmt-weak_bgg"></a>

### The weak BGG resolution

*Theorem*

There is a finite exact augmented sequence ending in $L(\lambda)$ in which the $j$th term $D_j^\lambda$ has exactly one standard factor $M(w\cdot\lambda)$ for each $w\in W_j$ and no other factors.

**Lean declarations**

- [`BGG.Verma.WeakBGGPrincipalResolution.exists_principalFlag`](../BGG/Verma/WeakBGGPrincipalResolution.lean#L59)
- [`BGG.Verma.WeakBGGRegularResolution.exact_succ`](../BGG/Verma/WeakBGGRegularResolution.lean#L44)
- [`BGG.Verma.WeakBGGRegularResolution.exact_zero`](../BGG/Verma/WeakBGGRegularResolution.lean#L56)
- [`BGG.Verma.WeakBGGRegularResolution.augmentation_surjective`](../BGG/Verma/WeakBGGRegularResolution.lean#L75)
- [`BGG.Verma.WeakBGGRegularSplitting.exists_regularFlag`](../BGG/Verma/WeakBGGRegularSplitting.lean#L29)

Statement dependencies · [Induced exterior terms](chapter-6.md#stmt-weak_terms)

<a id="proof-weak_bgg"></a>

**Proof**

Start with the exact relative sequence of Section 6.3. Tensor by $L(\lambda)$ and take the generalized summand with character $\chi_\lambda$. Both operations preserve exactness, and the endpoint becomes $L(\lambda)$. Tensor identity identifies the unprojected term with induction of $E_j\otimes L(\lambda)$. Filter this finite Borel module by weight lines. The extremal-weight calculation of Section 6.4 identifies the lines retained by projection with the stated labels, each once. At $\lambda=0$ this is projection onto the principal block.

Proof dependencies · [Exactness after induction and projection](chapter-6.md#stmt-relative_bgg_exact) · [Extremal weights of exterior tensor terms](chapter-6.md#stmt-exterior_extremal) · [Tensoring with a finite module](chapter-1.md#stmt-finite_tensor_o) · [The central decomposition](chapter-1.md#stmt-central_decomposition)

<a id="stmt-bgg_euler"></a>

### Euler characteristic of the resolution

*Corollary*

For each weight $\nu$ the dimension of $L(\lambda)_\nu$ is the alternating sum of the dimensions of the $\nu$-weight spaces of the $D_j^\lambda$. Thus

$$
\operatorname{ch}L(\lambda)
   =\sum_{w\in W}(-1)^{\ell(w)}\operatorname{ch} M(w\cdot\lambda).
$$

**Lean declarations**

- [`BGG.BGGCharacterEuler.weight_euler`](../BGG/Verma/BGGCharacterEuler.lean#L60)
- [`BGG.BGGCharacterEuler.term_character`](../BGG/Verma/BGGCharacterEuler.lean#L49)
- [`BGG.BGGCharacterEuler.kostant_weight`](../BGG/Verma/BGGCharacterEuler.lean#L99)

Statement dependencies · [The weak BGG resolution](chapter-6.md#stmt-weak_bgg)

<a id="proof-bgg_euler"></a>

**Proof**

Break the exact sequence at each image and add the resulting weight dimensions with alternating signs. Adjacent copies of the same image cancel. Each flag contributes the sum of the corresponding Verma characters. This argument works before the flags split.

Proof dependencies · [The formal character in O](chapter-1.md#stmt-category_character)

[Back to the top](#top)

<a id="book-6-3"></a>

## 6.3. Exactness of the Sequence

Humphreys, p. 110 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L170)

Use bars for classes modulo $\mathfrak b$. In a wedge of $r$ representatives let $\xi_{\widehat{i}}$ denote the wedge with the $i$th class omitted, and likewise for two omissions.

<a id="stmt-relative_boundary"></a>

### The relative boundary

*Definition*

The relative Chevalley–Eilenberg boundary is given on $u\otimes\bar z_1\wedge\cdots\wedge\bar z_r$ by

$$
\begin{aligned}
&\sum_i(-1)^{i+1}u z_i\otimes\xi_{\widehat i}\\
&\quad+\sum_{i<j}(-1)^{i+j}u\otimes
 \overline{[z_i,z_j]}\wedge\xi_{\widehat i\widehat j}.
\end{aligned}
$$

The bracket terms and the balancing relations cancel the change under replacing a representative by one differing by an element of $\mathfrak b$.

**Lean declarations**

- [`BGG.Verma.WeakBGGRelativeBoundary.differential`](../BGG/Verma/WeakBGGRelativeBoundary.lean#L83)
- [`BGG.Verma.WeakBGGRelativeBoundary.intertwines`](../BGG/Verma/WeakBGGRelativeBoundary.lean#L91)
- [`BGG.Verma.WeakBGGRelativeBoundary.squared`](../BGG/Verma/WeakBGGRelativeBoundary.lean#L99)

Statement dependencies · [Induced exterior terms](chapter-6.md#stmt-weak_terms)

<a id="stmt-free_ce_exact"></a>

### Exactness of the free complex

*Lemma*

For a finite-dimensional Lie algebra the free Chevalley–Eilenberg resolution of the trivial module is exact in positive degrees. Its differential squares to zero.

**Lean declarations**

- [`BGG.CEAugmentation.freeBoundaryU_squared`](../BGG/Lie/CEFreeChain.lean#L30)
- [`BGG.CEFreeExactness.freeBoundaryU_exact`](../BGG/Lie/CEFreeExactness.lean#L101)
- [`BGG.CEPBWSymbol.symbol_freeBoundaryU`](../BGG/Lie/CEPBWBoundarySymbol.lean#L34)
- [`BGG.PolynomialKoszulFiber.exact_admissible`](../BGG/Lie/PolynomialKoszulActiveContraction.lean#L91)

Statement dependencies · [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis)

<a id="proof-free_ce_exact"></a>

**Proof**

In the square, two multiplication terms combine to a commutator and cancel the matching bracket term. Disjoint bracket insertions cancel in pairs. The remaining triples vanish by Jacobi. Filter by enveloping degree plus exterior degree. Multiplication contributes the leading part and bracket terms lower the filtration. The induced differential on symbols is the polynomial Koszul boundary.

In a nonzero multidegree choose an active index. Inserting that index into the wedge and removing one copy of its variable from the polynomial gives a contracting homotopy, with the sign determined by its position. Lift a primitive of the leading symbol of a cycle and subtract its boundary. The remainder has smaller degree. Finite induction gives an actual primitive.

<a id="stmt-relative_bgg_exact"></a>

### Exactness after induction and projection

*Theorem*

The augmented complex of the $D_j$ resolves the trivial module.

**Lean declarations**

- [`BGG.Verma.WeakBGGRelativeChain.exact_at_succ`](../BGG/Verma/WeakBGGRelativeExactness.lean#L16)
- [`BGG.Verma.WeakBGGRelativeChain.exact_at_zero`](../BGG/Verma/WeakBGGRelativeChain.lean#L64)
- [`BGG.Verma.WeakBGGAugmentation.augmentation_surjective`](../BGG/Verma/WeakBGGAugmentation.lean#L36)
- [`BGG.Verma.WeakBGGRelativePBW.exact_iff_negative`](../BGG/Verma/WeakBGGRelativePBW.lean#L57)
- [`BGG.Verma.WeakBGGTermPBW.termEquiv`](../BGG/Verma/WeakBGGTermPBW.lean#L25)

Statement dependencies · [The relative boundary](chapter-6.md#stmt-relative_boundary)

<a id="proof-relative_bgg_exact"></a>

**Proof**

Project the free boundary onto the induced terms. The projection commutes with the differentials and is surjective, so their square is zero. In negative PBW coordinates and with representatives from $\mathfrak n^-$ the terms become $U^-\otimes\bigwedge^j\mathfrak n^-$. The boundary is precisely the free one for $\mathfrak n^-$. This gives positive exactness. At degree zero its image is the augmentation ideal, and the augmentation takes the empty word to one.

Proof dependencies · [Exactness of the free complex](chapter-6.md#stmt-free_ce_exact) · [The negative and Borel factors](chapter-0.md#stmt-verma_triangular_factorization)

[Back to the top](#top)

<a id="book-6-4"></a>

## 6.4. Weights of the Exterior Powers

Humphreys, p. 111 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L208)

<a id="stmt-inversion_subset"></a>

### Subsets summing to an inversion weight

*Theorem*

Let $I(w)=\{\alpha>0:w^{-1}\alpha<0\}$. Among all subsets of the positive roots the only one with sum $\rho-w\rho$ is $I(w)$. Its cardinality is $\ell(w)$.

**Lean declarations**

- [`BGG.Weight.rootSubsetSum_inverse_inversions_rho`](../BGG/Weight/ExteriorRootWeights.lean#L42)
- [`BGG.Weight.positive_subset_sum_rho_unique`](../BGG/Weight/ExteriorRootWeights.lean#L51)
- [`BGG.Weight.positive_subset_sum_rho_card`](../BGG/Weight/ExteriorRootWeights.lean#L58)

Statement dependencies · [The inversion formula for length](chapter-0.md#stmt-integral_length_inversions) · [The Weyl vector](chapter-0.md#stmt-weyl_vector)

<a id="proof-inversion_subset"></a>

**Proof**

The formula for the sum follows from separating the positive and negative terms of $w\rho$. If another subset gives the same sum, cancel the common roots and apply $w^{-1}$. On one side the remaining roots are negative and on the other they are positive. Applying a strictly positive height function shows both sides must be empty.

<a id="stmt-exterior_extremal"></a>

### Extremal weights of exterior tensor terms

*Corollary*

The weight $w\cdot0$ occurs in $E_j$ exactly once for $j=\ell(w)$ and never otherwise. More generally the weight $w\cdot\lambda$ has this same multiplicity in $E_j\otimes L(\lambda)$.

**Lean declarations**

- [`BGG.WeakBGGExtremalTensorWeight.extremal_decomposition`](../BGG/Verma/WeakBGGExtremalTensorWeight.lean#L49)
- [`BGG.WeakBGGTensorMultiplicity.finrank_dot_tensor_weightSpace`](../BGG/Verma/WeakBGGTensorMultiplicity.lean#L49)

Statement dependencies · [Induced exterior terms](chapter-6.md#stmt-weak_terms) · [Subsets summing to an inversion weight](chapter-6.md#stmt-inversion_subset)

<a id="proof-exterior_extremal"></a>

**Proof**

A wedge of negative root vectors is indexed by a subset $A$ of the positive roots. Its weight is minus the sum of $A$. For the tensor assertion let the other weight be $\xi$. Then $\xi-w\lambda$ is the sum over $A$ minus the sum over $I(w)$. After applying $w^{-1}$ the surplus and the negated missing roots are all positive, so $w^{-1}\xi\geq\lambda$. Weyl symmetry and the highest-weight bound force equality. Thus $A=I(w)$ and the tensor weight is the extremal line at $w\lambda$.

Proof dependencies · [Weyl symmetry and cyclic integrability](chapter-1.md#stmt-finite_weyl_test) · [Root strings and extremal weights](chapter-1.md#stmt-finite_strings)

<a id="stmt-a2_exterior"></a>

### The exterior weight table in type A2

*Corollary*

In type $A_2$ put $\gamma=\alpha+\beta$. In degree one the three weights are $-\alpha,-\beta,-\gamma$. In degree two they are $-\gamma,-2\alpha-\beta,-\alpha-2\beta$. The repeated weight $-\gamma$ lies outside the dot orbit of zero. Degrees zero and three have weights $0$ and $-2\gamma$.

**Lean declarations**

- [`BGG.Examples.Sl3.exterior_weight_table`](../BGG/Examples/Sl3/ExteriorWeightTable.lean#L40)
- [`BGG.Examples.Sl3.special_weight_table`](../BGG/Examples/Sl3/ExteriorWeylTable.lean#L55)
- [`BGG.Examples.Sl3.negative_gamma_not_dot_zero`](../BGG/Examples/Sl3/ExteriorWeylTable.lean#L79)

Statement dependencies · [Subsets summing to an inversion weight](chapter-6.md#stmt-inversion_subset)

<a id="proof-a2_exterior"></a>

**Proof**

List the subsets of $\{\alpha,\beta,\gamma\}$ by size. The weight $-\gamma=-\rho$ is fixed by the dot action, whereas zero is regular. The other six subset weights are the six special labels predicted by the inversion calculation.

[Back to the top](#top)

<a id="book-6-5"></a>

## 6.5. Extensions of Verma Modules

Humphreys, p. 113 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L238)

<a id="stmt-verma_ext_one"></a>

### First extensions between standards

*Theorem*

If $\operatorname{Ext}^1(M(\mu),M(\nu))\ne0$, then $\mu\uparrow\nu$ and $\mu\ne\nu$. With $\mu=y\cdot\lambda$, $\nu=x\cdot\lambda$ for dominant integral $\lambda$, this implies $x<y$ in Bruhat order.

**Lean declarations**

- [`BGG.VermaExtensionLinkage.strongLinkage_and_ne_of_verma_ext_one_ne_zero`](../BGG/CategoryO/VermaExtensionLinkage.lean#L127)
- [`BGG.VermaExtensionBruhat.strict_bruhat_of_verma_ext_one_ne_zero`](../BGG/CategoryO/VermaExtensionBruhat.lean#L23)

Statement dependencies · [Strong linkage](chapter-5.md#stmt-linkage_chain) · [The abelian category structure](chapter-1.md#stmt-category_abelian)

<a id="proof-verma_ext_one"></a>

**Proof**

Lift $P(\mu)\twoheadrightarrow M(\mu)$ through a nonsplit extension. The kernel of the cover-to-Verma map must have nonzero image in $M(\nu)$, since otherwise the lift would descend to a section. Choose the first standard layer of this kernel on which the induced map is nonzero. Its label $\eta$ satisfies $\mu\uparrow\eta$ by reciprocity and the BGG theorem, with a strict increase by the kernel flag. The nonzero map $M(\eta)\to M(\nu)$ gives $\eta\uparrow\nu$. Concatenation proves the result.

Proof dependencies · [The kernel of a cover onto a standard](chapter-3.md#stmt-cover_flag_shape) · [BGG reciprocity](chapter-3.md#stmt-proj_reciprocity) · [The BGG theorem](chapter-5.md#stmt-bgg_criterion) · [Bruhat order from a dominant label](chapter-5.md#stmt-dominant_bruhat)

<a id="stmt-bgg_exact"></a>

### The BGG resolution

*Theorem*

For each dominant integral $\lambda$ there is an exact BGG resolution with the actual direct sums $C_j$ of Section 6.1.

**Lean declarations**

- [`BGG.Verma.WeakBGGRegularSplitting.exists_orderedSum`](../BGG/Verma/WeakBGGRegularSplitting.lean#L56)
- [`BGG.Verma.WeakBGGCanonicalBiproduct.splitIso`](../BGG/Verma/WeakBGGCanonicalBiproduct.lean#L27)
- [`BGG.Verma.ResolutionMaps.canonical_resolves`](../BGG/Verma/SignedResolution.lean#L40)

Statement dependencies · [Terms of a BGG resolution](chapter-6.md#stmt-bgg_resolution) · [The weak BGG resolution](chapter-6.md#stmt-weak_bgg)

<a id="proof-bgg_exact"></a>

**Proof**

Two distinct labels of a fixed length cannot be strictly comparable in Bruhat order. First extensions between all standard factors at one degree vanish, including self-extensions. Induct on the flag and split one quotient at a time. Transport differentials and augmentation across these isomorphisms. Their kernels and images still agree.

Proof dependencies · [First extensions between standards](chapter-6.md#stmt-verma_ext_one)

<a id="stmt-singular_obstruction"></a>

### The singular obstruction in type A3

*Theorem*

For $\mathfrak{sl}_4$ at $\lambda=-\varpi_1-\varpi_3=\varpi_2-\rho$, the maximal submodule is larger than the sum of all proper Verma submodules. No map from a direct sum of Vermas to $M(\lambda)$ can give exactness at the canonical projection to $L(\lambda)$.

**Lean declarations**

- [`BGG.Examples.Sl4.Singular.primitive_genuine`](../BGG/Examples/Sl4/ExtraPrimitive.lean#L108)
- [`BGG.Examples.Sl4.Singular.radical_not_generated`](../BGG/Examples/Sl4/SingularRadical.lean#L84)
- [`BGG.Examples.Sl4.Singular.no_first_differential`](../BGG/Examples/Sl4/SingularRadical.lean#L98)

Statement dependencies · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient)

<a id="proof-singular_obstruction"></a>

**Proof**

Every downward reflection chain starting at this weight and ending strictly below it factors, at the level of embeddings, through the image generated by $f_2v_\lambda$. The vector $(f_1 f_2 f_3-f_3 f_2 f_1)v_\lambda$ is outside that image by negative PBW coordinates, but its class modulo the image is maximal of lower weight. Hence it lies in the radical. A direct sum mapping into the radical can contribute only the proper Verma images and cannot contain this vector.

Proof dependencies · [The BGG theorem](chapter-5.md#stmt-bgg_criterion) · [Uniqueness up to a scalar](chapter-4.md#stmt-hom_dimension)

<a id="stmt-gabber_joseph"></a>

### The Gabber–Joseph resolution

*Theorem*

Let $a$ be regular antidominant, possibly nonintegral. Choose a subset $I$ of the simple roots of its integral subsystem. Let $W_I$ be the parabolic subgroup with longest element $w_I$ and let $t=\ell(w_I)$. There is an exact sequence

$$
0\longrightarrow C_0\longrightarrow\cdots\longrightarrow C_t
 \longrightarrow L(w_I\cdot a)\longrightarrow0,\qquad
C_j=\bigoplus_{\substack{x\in W_I\\\ell(x)=j}}M(x\cdot a).
$$

The radical of the longest standard is generated by its proper Verma submodules.

[Proof in §F.5](appendix-f.md#proof-gabber_joseph)

**Lean declarations**

- [`BGG.GabberJoseph.resolution`](../BGG/Verma/GabberJoseph.lean#L113)
- [`BGG.GabberJoseph.parabolic_radical`](../BGG/Verma/ParabolicRadical.lean#L125)

Statement dependencies · [A root system on the integral span](chapter-3.md#stmt-integral_root_system) · [Linkage forced by an embedding](chapter-4.md#stmt-linkage_embedding)

The proof in [Appendix F](appendix-f.md#top) uses a signed Bruhat differential and translation to the individual walls. In this convention the arrows increase length since the initial label is antidominant. The empty set of generators gives the simple antidominant Verma itself.

[Back to the top](#top)

<a id="book-6-6"></a>

## 6.6. Application: Bott’s Theorem

Humphreys, p. 115 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L280)

A free resolution can be useful even when its differential is difficult to write. Here all entries disappear after applying the trivial character of the negative nilradical.

<a id="stmt-bott_free"></a>

### Freeness on restriction to the negative part

*Lemma*

On restriction to $U^-=U(\mathfrak n^-)$, the weak resolution in degree $j$ is free on an index set $W_j$. This already gives the rank before splitting the flag in $\mathcal O$.

**Lean declarations**

- [`BGG.Verma.WeakBGGNegativeFree.regular_basis`](../BGG/Verma/WeakBGGNegativeFree.lean#L66)
- [`BGG.Verma.WeakBGGNegativeFree.principal_basis`](../BGG/Verma/WeakBGGNegativeFree.lean#L73)
- [`BGG.Verma.WeakBGGNegativeFree.regular_free`](../BGG/Verma/WeakBGGNegativeFree.lean#L79)
- [`BGG.Verma.BottNegativeResolution.term_projective`](../BGG/Verma/BottNegativeResolution.lean#L63)

Statement dependencies · [The weak BGG resolution](chapter-6.md#stmt-weak_bgg) · [A free module over the negative part](chapter-1.md#stmt-verma_negative_realization)

<a id="proof-bott_free"></a>

**Proof**

Each standard quotient is free of rank one over $U^-$. Lift its generator. The map from the free module on this lift splits the quotient as a $U^-$-module map. Adjoin the lift to the basis of the preceding submodule and iterate. Relabel the basis by the Weyl elements of length $j$.

<a id="stmt-bott_coordinates"></a>

### Cohomology with ordinary dual coefficients

*Lemma*

For the ordinary dual $L(\lambda)^*$, the group $H^j(\mathfrak n^-,L(\lambda)^*)$ has one coordinate for each $w\in W_j$. On this coordinate $h\in\mathfrak h$ acts by $-(w\cdot\lambda)(h)$.

**Lean declarations**

- [`BGG.Verma.BottNegativeHom.homDifferential_zero`](../BGG/Verma/BottNegativeHom.lean#L59)
- [`BGG.Verma.BottNegativeExt.homExtEquiv`](../BGG/Verma/BottNegativeExt.lean#L96)
- [`BGG.Verma.BottNegativeCohomology.finrank_eq_card_layer`](../BGG/Verma/BottNegativeCohomology.lean#L37)
- [`BGG.Verma.BottNegativeCohomologyCartan.coordinate_operator`](../BGG/Verma/BottNegativeCohomologyCartan.lean#L107)

Statement dependencies · [The BGG resolution](chapter-6.md#stmt-bgg_exact) · [Freeness on restriction to the negative part](chapter-6.md#stmt-bott_free)

<a id="proof-bott_coordinates"></a>

**Proof**

Compute $\operatorname{Ext}^j_{U^-}(L(\lambda),k)$ by applying $\operatorname{Hom}_{U^-}(-,k)$ to the restricted BGG resolution. A functional is determined by its values at the highest vectors. The image of each highest vector under the differential has zero constant term in every target summand, since its weight differs from the target highest weight. The induced differential vanishes. The free Chevalley–Eilenberg resolution and tensor–Hom adjunction identify this computation with the indicated cohomology. On functionals the Cartan action is negative precomposition. Comparing the actions on representatives gives the claimed sign on cohomology.

Proof dependencies · [Its universal property](chapter-1.md#stmt-verma_universal_property) · [Exactness of the free complex](chapter-6.md#stmt-free_ce_exact)

<a id="stmt-bott_theorem"></a>

### Bott’s theorem

*Theorem*

For $\lambda\in P^+$ and $j\geq0$ the two nilradicals give

$$
H^j(\mathfrak n^+,L(\lambda))\simeq
   \bigoplus_{w\in W_j} k_{w\cdot\lambda},
\qquad \dim H^j(\mathfrak n^-,L(\lambda))=|W_j|.
$$

The first is an isomorphism of $\mathfrak h$-modules. Each displayed weight has multiplicity one.

**Lean declarations**

- [`BGG.Verma.BottPositiveCohomology.finrank_eq_card_layer`](../BGG/Verma/BottPositiveCohomology.lean#L170)
- [`BGG.Verma.BottPositiveCohomologyCartan.eigenbasis_lie`](../BGG/Verma/BottPositiveCohomologyCartan.lean#L153)
- [`BGG.Verma.BottPositiveCohomologyCartan.finrank_weightSpace`](../BGG/Verma/BottPositiveCohomologyCartan.lean#L181)
- [`BGG.Verma.BottNegativeSimple.bott`](../BGG/Verma/BottNegativeSimple.lean#L117)

Statement dependencies · [The finite-dimensional simple modules](chapter-1.md#stmt-finite_simple_criterion)

<a id="proof-bott_theorem"></a>

**Proof**

The negative of the Cartan-fixing transposition exchanges the two nilradicals and negates the Cartan. Pull back cochains and use the contravariant form on the finite simple to identify the resulting coefficients with $L(\lambda)$. This reverses the coordinate signs. Regularity of $\lambda+\rho$ makes the labels distinct. For the second formula apply the dual-coefficient calculation to the dominant weight $-w_0\lambda$. Its ordinary dual has highest weight $-w_0(-w_0\lambda)=\lambda$. Transport along this coefficient isomorphism gives the dimension with the original simple as coefficients.

Proof dependencies · [Cohomology with ordinary dual coefficients](chapter-6.md#stmt-bott_coordinates) · [Simple modules are self-dual](chapter-3.md#stmt-duality_simple)

In rank one the two nonzero positive cohomology groups lie in degrees zero and one, of weights $\lambda$ and $s\cdot\lambda$. The shift by $\rho$ in degree one comes from the dual of the root space in the cochain group.

[Back to the top](#top)

<a id="book-6-7"></a>

## 6.7. Squares

Humphreys, p. 116 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L320)

Write $x\lessdot y$ for a Bruhat cover. Use arrows from the longer element to the shorter one when indexing the resolution by the dominant weight.

<a id="stmt-square_transport"></a>

### Transport of opposite edges

*Lemma*

Suppose $s=s_i$, $\beta>0$ is different from $\alpha_i$, $v=s_\beta su$, and $\ell(u)=\ell(v)$. Then $s\beta>0$, $sv=s_{s\beta}u$, and $su$ is shorter than $u$ exactly when $sv$ is longer than $v$.

**Lean declarations**

- [`BGG.Weight.square_transport`](../BGG/Weight/WeylBruhatSquareTransport.lean#L14)

Statement dependencies · [Thinness of two-step intervals](chapter-0.md#stmt-bruhat_thin) · [Descent and strong exchange](chapter-0.md#stmt-weyl_descent)

<a id="proof-square_transport"></a>

**Proof**

Use conjugacy of root reflections. The roots testing the orientations of the two reflected edges agree since $(sv)^{-1}s\beta=v^{-1}\beta$. The lengths along the two simple edges change by one. The equality of the middle lengths now gives the assertion.

Proof dependencies · [Simple reflections and positivity](chapter-0.md#stmt-simple_positivity)

<a id="stmt-normalized_arrows"></a>

### Normalization of the Verma embeddings

*Lemma*

Choose embeddings of all the summands into $M(\lambda)$. For every comparable pair the unique map commuting with these embeddings is nonzero. Its composite with a second such map is the normalized map for the two endpoints. Every component of a differential is a scalar times the corresponding normalized map when it exists.

**Lean declarations**

- [`BGG.Verma.NormalizedMaps.existsUnique_factor`](../BGG/Verma/NormalizedVermaMaps.lean#L15)
- [`BGG.Verma.NormalizedMaps.normalized_comp`](../BGG/Verma/NormalizedVermaMaps.lean#L48)
- [`BGG.Verma.NormalizedMaps.unique_scalar`](../BGG/Verma/NormalizedVermaMaps.lean#L55)

Statement dependencies · [Uniqueness up to a scalar](chapter-4.md#stmt-hom_dimension) · [Bruhat order from a dominant label](chapter-5.md#stmt-dominant_bruhat)

<a id="proof-normalized_arrows"></a>

**Proof**

Compose a nonzero map with the embedding of its target. The result is a nonzero multiple of the source embedding. Divide by the multiple, then use injectivity of the target embedding for uniqueness and compatibility with composition.

Proof dependencies · [Nonzero Verma maps are injective](chapter-4.md#stmt-verma_nonzero_maps_injective)

<a id="stmt-square_signs"></a>

### Anticommutation around a square

*Theorem*

For $x\lessdot y,z\lessdot u$ with $y\ne z$, let $a_{xy}$ be the scalar of the arrow from $y$ to $x$. In any resolution,

$$
a_{xy}a_{yu}+a_{xz}a_{zu}=0.
$$

If the four coefficients are nonzero and come from real numbers, one path has two equal signs and the other has opposite signs.

**Lean declarations**

- [`BGG.Verma.ResolutionMaps.square_relation`](../BGG/Verma/ResolutionEdges.lean#L61)
- [`BGG.Verma.ResolutionMaps.edges_anticommute`](../BGG/Verma/ResolutionCovers.lean#L55)
- [`BGG.Verma.WeakBGGSquareSigns.signs_of_two_paths`](../BGG/Verma/WeakBGGSquareSigns.lean#L17)
- [`BGG.Verma.WeakBGGSquareSigns.real_edge_signs`](../BGG/Verma/WeakBGGSquareSigns.lean#L54)

Statement dependencies · [Normalization of the Verma embeddings](chapter-6.md#stmt-normalized_arrows) · [Terms of a BGG resolution](chapter-6.md#stmt-bgg_resolution)

<a id="proof-square_signs"></a>

**Proof**

Take the component from $u$ to $x$ of two successive differentials. Thinness leaves precisely the displayed paths. Both normalized composites are the same nonzero map, so their scalar coefficients sum to zero. Opposite nonzero real products have opposite signs.

Proof dependencies · [Thinness of two-step intervals](chapter-0.md#stmt-bruhat_thin)

[Back to the top](#top)

<a id="book-6-8"></a>

## 6.8. Maps in a BGG Resolution

Humphreys, p. 118 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L356)

<a id="stmt-cover_support"></a>

### Support on every cover

*Theorem*

The component from $M(y\cdot\lambda)$ to $M(x\cdot\lambda)$ in adjacent degrees is nonzero if and only if $x\lessdot y$.

**Lean declarations**

- [`BGG.Verma.ResolutionMaps.nonzero_part_iff`](../BGG/Verma/ResolutionCovers.lean#L41)
- [`BGG.Verma.ResolutionMaps.edge_ne_of_cover`](../BGG/Verma/ResolutionCovers.lean#L32)
- [`BGG.Weight.nonzero_all_covers`](../BGG/Weight/WeylBruhatGlobalPropagation.lean#L16)

Statement dependencies · [Terms of a BGG resolution](chapter-6.md#stmt-bgg_resolution)

<a id="proof-cover_support"></a>

**Proof**

Nonzero maps require comparability. In the converse direction each positive-degree summand has at least one outgoing nonzero arrow. Induct from the augmentation end. Once arrows of lower degree are known to be nonzero, a square with two possible outgoing arrows forces one to be nonzero if the other is. The Bruhat lifting argument with simple descents propagates this conclusion to every cover. In the code the auxiliary edge functions use the order reversed by the longest element, so the vertex fixed by the augmentation is indexed there by $w_0$.

Proof dependencies · [Every summand has a nonzero outgoing map](chapter-6.md#stmt-bgg_row_nonzero) · [Anticommutation around a square](chapter-6.md#stmt-square_signs) · [Transport of opposite edges](chapter-6.md#stmt-square_transport) · [Bruhat order from a dominant label](chapter-5.md#stmt-dominant_bruhat)

<a id="stmt-bgg_uniqueness"></a>

### Uniqueness up to vertex scalars

*Theorem*

On the prescribed terms, a differential gives a resolution exactly when every cover coefficient is nonzero and the square relations hold. Any such assignment on covers gives a unique differential. Two resolutions are related by a diagonal change of basis, unique after fixing degree zero.

**Lean declarations**

- [`BGG.Verma.ResolutionMaps.unique_vertex_factors`](../BGG/Verma/ResolutionCovers.lean#L74)
- [`BGG.Verma.ResolutionMaps.resolution_comparison`](../BGG/Verma/ResolutionComparison.lean#L56)
- [`BGG.Verma.ResolutionMaps.resolves_iff_cover_conditions`](../BGG/Verma/SignedResolution.lean#L60)
- [`BGG.Verma.ResolutionMaps.existsUnique_prescribed_resolution`](../BGG/Verma/SignedResolution.lean#L48)

Statement dependencies · [Normalization of the Verma embeddings](chapter-6.md#stmt-normalized_arrows) · [Anticommutation around a square](chapter-6.md#stmt-square_signs)

<a id="proof-bgg_uniqueness"></a>

**Proof**

Divide the two systems of coefficients edge by edge. The products of these ratios agree on both paths of each square. Starting from scalar one at the augmentation, propagate vertex factors by these ratios. The lifting property and the square identities give the same answer for all choices of a last edge. This constructs the conjugating diagonal maps, and propagation also proves uniqueness. Conversely compare any proposed system with the known exact one. Conjugation preserves kernels and images, and the degree-zero normalization preserves the augmentation.

Proof dependencies · [The BGG resolution](chapter-6.md#stmt-bgg_exact) · [Support on every cover](chapter-6.md#stmt-cover_support)

<a id="stmt-signed_bgg"></a>

### A differential with signs

*Corollary*

One may take every nonzero scalar to be $1$ or $-1$. If all the scalars are in the image of a fixed embedding of $\mathbb R$, their ordinary signs work.

**Lean declarations**

- [`BGG.Verma.ResolutionMaps.signed_bgg_resolution`](../BGG/Verma/SignedResolution.lean#L69)
- [`BGG.Verma.ResolutionMaps.real_normalized_resolution`](../BGG/Verma/RealResolutionSigns.lean#L47)
- [`BGG.Weight.WeylBruhatGauge.exists_sign_rescaling`](../BGG/Weight/WeylBruhatSigns.lean#L41)

Statement dependencies · [Uniqueness up to vertex scalars](chapter-6.md#stmt-bgg_uniqueness)

<a id="proof-signed_bgg"></a>

**Proof**

For real coefficients replace $a$ by $a/|a|$ on each edge. The square equations persist since opposite products have the same absolute value. Over the algebraically closed ground field, compare the coefficients with their cubes. Cubing preserves anticommutation, so the squares of the original coefficients are ratios of vertex factors. Choose square roots of these factors and normalize at degree zero. Rescaling by them gives coefficients whose squares are one.

[Back to the top](#top)

<a id="book-6-9"></a>

## 6.9. Homological Dimension

Humphreys, p. 120 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L386)

The following estimates use the convention $\operatorname{pd}0=-\infty$. Keeping the shift on the left avoids a subtraction from the dimension of a projective object.

<a id="stmt-pd_bounds"></a>

### Bounds on projective dimensions

*Lemma*

For a short exact sequence $0\to A\to B\to C\to0$, write $p_X=\operatorname{pd}X$. Then

$$
p_A+1\leq\max(p_B+1,p_C),\qquad
p_B\leq\max(p_A,p_C),\qquad
p_C\leq\max(p_A+1,p_B).
$$

In a regular integral block these imply $p_{M(w\cdot\lambda)}\leq\ell(w)$ and $p_{L(w\cdot\lambda)}\leq 2m-\ell(w)$, with $\lambda\in P^+$.

**Lean declarations**

- [`BGG.BlockDimensions.inequalities`](../BGG/CategoryO/BlockDimensions.lean#L15)
- [`BGG.RegularProjectiveDimension.verma_projectiveDimension_le`](../BGG/CategoryO/RegularProjectiveDimension.lean#L33)
- [`BGG.RegularProjectiveDimension.simple_projectiveDimension_le`](../BGG/CategoryO/RegularProjectiveDimension.lean#L132)

Statement dependencies · [Enough projectives and injectives](chapter-3.md#stmt-enough_both)

<a id="proof-pd_bounds"></a>

**Proof**

Read the three inequalities from the long exact Ext sequence in the source. For the standard use induction on length. The kernel of the projective-cover map has a flag by standards with strictly shorter Weyl labels. For the simple use descending induction on length. The radical of the corresponding Verma has composition factors with strictly longer labels. Both strict inequalities use strong linkage, which controls the lengths even when an ordinary comparison of weights would be insufficient.

Proof dependencies · [The kernel of a cover onto a standard](chapter-3.md#stmt-cover_flag_shape) · [BGG reciprocity](chapter-3.md#stmt-proj_reciprocity) · [Bruhat order from a dominant label](chapter-5.md#stmt-dominant_bruhat)

<a id="stmt-dominant_ext_degree"></a>

### Ext into the dominant simple

*Lemma*

With $\lambda\in P^+$ one has

$$
\dim\operatorname{Ext}^j_{\mathcal O}(M(w\cdot\lambda),L(\lambda))
  =\begin{cases}1&j=\ell(w),\\0&j\ne\ell(w).\end{cases}
$$

**Lean declarations**

- [`BGG.DominantExt.rank`](../BGG/CategoryO/DominantExtConcentration.lean#L81)
- [`BGG.DominantExt.off_length`](../BGG/CategoryO/DominantExtConcentration.lean#L92)
- [`BGG.BGGVermaDimension.exists_ext_ne_zero`](../BGG/CategoryO/BGGVermaDimension.lean#L25)

Statement dependencies · [The BGG resolution](chapter-6.md#stmt-bgg_exact)

<a id="proof-dominant_ext_degree"></a>

**Proof**

Dualize the BGG resolution to obtain a coresolution of $L(\lambda)$. Each term is acyclic for Hom from the indicated Verma by Section 6.12. The resulting Hom complex is zero except for the single matching costandard summand in degree $\ell(w)$, where it is one dimensional. In Lean this computation uses successive long exact sequences for the kernels of the coresolution.

Proof dependencies · [Higher standard–costandard orthogonality](chapter-6.md#stmt-higher_orthogonality) · [Hom and first Ext against a costandard](chapter-3.md#stmt-degree_one_orthogonality) · [Simple modules are self-dual](chapter-3.md#stmt-duality_simple)

<a id="stmt-pd_regular"></a>

### Dimensions of a regular integral block

*Theorem*

For $\lambda\in P^+$ the equalities in the regular integral block are

$$
\begin{aligned}
\operatorname{pd} M(w\cdot\lambda)&=\ell(w),\\
\operatorname{pd} L(w\cdot\lambda)&=2m-\ell(w),\\
\operatorname{gl.dim}\mathcal O_{\chi_\lambda}&=2m.
\end{aligned}
$$

The first two values agree with the ambient projective dimensions in $\mathcal O$. In particular these formulas apply to the principal block.

**Lean declarations**

- [`BGG.BGGVermaDimension.projectiveDimension_eq`](../BGG/CategoryO/BGGVermaDimension.lean#L59)
- [`BGG.RegularSimpleProjectiveDimension.top_ext_nonzero`](../BGG/CategoryO/RegularSimpleProjectiveDimension.lean#L36)
- [`BGG.RegularSimpleProjectiveDimension.simple_projectiveDimension_eq`](../BGG/CategoryO/RegularSimpleProjectiveDimension.lean#L125)
- [`BGG.BlockDimensions.orbit_dimensions`](../BGG/CategoryO/BlockDimensions.lean#L33)
- [`BGG.BlockDimensions.principal_dimensions`](../BGG/CategoryO/BlockDimensions.lean#L42)
- [`BGG.IntegralBlockGlobalDimension.globalDimension_eq`](../BGG/CategoryO/IntegralBlockGlobalDimension.lean#L76)

Statement dependencies · [Fundamental weights and regular labels](chapter-2.md#stmt-regular_dominant_labels)

<a id="proof-pd_regular"></a>

**Proof**

The preceding nonvanishing gives the missing lower bound for standards. To detect the top Ext of a simple use the target $L(\lambda)$ and descend from $w_0$, where the simple is standard. Choose an ascent $v=ws$ of $w$. The simple at $v$ embeds in its wall crossing. This middle object has no Ext into $L(\lambda)$ by adjunction since translation to that wall kills the dominant simple. The connecting homomorphism therefore gives nonzero Ext from the quotient one degree higher. Section 7.14 shows that the only possible contributing label is $w$. Every other label has strictly greater length and hence too small a projective dimension. This gives the lower bound for simples. Exact projection and inclusion compare dimensions in the block and the full category. A composition series bounds the dimension of any object by the largest simple dimension, attained at $w=1$.

Proof dependencies · [Bounds on projective dimensions](chapter-6.md#stmt-pd_bounds) · [Ext into the dominant simple](chapter-6.md#stmt-dominant_ext_degree) · [The general simplicity criterion](chapter-4.md#stmt-simple_verma) · [Support in dominant indexing](chapter-7.md#stmt-wall_support) · [Orthogonality of distinct blocks](chapter-4.md#stmt-block_orthogonality)

<a id="stmt-dominant_self_ext"></a>

### All self-Ext dimensions of a dominant simple

*Corollary*

For $S=L(\lambda)$ with $\lambda\in P^+$, the odd self-Ext groups vanish and $\dim\operatorname{Ext}^{2r}(S,S)=|W_r|$. In particular the top group in degree $2m$ has dimension one.

**Lean declarations**

- [`BGG.BGGGlobalDimension.cycle_ext_even`](../BGG/CategoryO/BGGSelfExtShift.lean#L59)
- [`BGG.BGGGlobalDimension.cycle_ext_odd`](../BGG/CategoryO/BGGSelfExtShift.lean#L70)
- [`BGG.BGGGlobalDimension.self_ext_all_degrees`](../BGG/CategoryO/DominantSimpleSelfExt.lean#L58)
- [`BGG.BGGGlobalDimension.top_self_ext_rank`](../BGG/CategoryO/DominantSimpleSelfExt.lean#L54)

Statement dependencies · [Terms of a BGG resolution](chapter-6.md#stmt-bgg_resolution)

<a id="proof-dominant_self_ext"></a>

**Proof**

Put $Z_0=S$ and split the augmented resolution into short exact rows $0\to Z_{j+1}\to C_j\to Z_j\to0$. The Ext of $C_j$ into $S$ is concentrated in degree $j$, with dimension $|W_j|$. Starting at the terminal zero object, the rows give vanishing below degree $j$ for $Z_j$ and identify its degree $j$ group with that of $C_j$. Above the diagonal, each shift from $Z_j$ to $Z_{j+1}$ reduces the excess degree by two. Excess one gives zero. Excess $2r$ gives the diagonal term at $j+r$.

Proof dependencies · [The BGG resolution](chapter-6.md#stmt-bgg_exact) · [Ext into the dominant simple](chapter-6.md#stmt-dominant_ext_degree)

This calculates the graded vector-space dimensions. The comparison of the Yoneda product with the cup product on a flag variety belongs to the geometric literature and is outside this calculation.

[Back to the top](#top)

<a id="book-6-10"></a>

## 6.10. Higher Ext Groups

Humphreys, p. 122 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L445)

Ext groups below are the native abelian-category Ext groups. The zero group is often expressed in Lean by the assertion that its underlying type is a subsingleton. This formulation distinguishes actual vanishing from a zero value of a dimension function on a possibly infinite-dimensional space.

<a id="stmt-finite_ext"></a>

### Finite-dimensional Ext groups

*Theorem*

For $X,Y\in\mathcal O$ every $\operatorname{Ext}^n(X,Y)$ is finite dimensional.

**Lean declarations**

- [`BGG.ExtFinite.categoryO_ext_finite`](../BGG/CategoryO/ExtFinite.lean#L56)
- [`BGG.ExtFinite.finite_of_hom_finite`](../BGG/CategoryO/ExtFinite.lean#L18)

Statement dependencies · [The abelian category structure](chapter-1.md#stmt-category_abelian)

<a id="proof-finite_ext"></a>

**Proof**

Choose an epimorphism from a projective onto $X$. The first Ext is a quotient of Hom out of its kernel. All higher degrees shift to lower degrees for that kernel, which is again an object of $\mathcal O$. Induction reduces the problem to finite-dimensional Hom.

Proof dependencies · [Finite-dimensional morphism spaces](chapter-1.md#stmt-hom_finiteness) · [Enough projectives and injectives](chapter-3.md#stmt-enough_both)

<a id="stmt-verma_pd_finite"></a>

### Finite projective dimension of a Verma module

*Lemma*

Put $F_\mu=\{\nu\geq\mu:\chi_\nu=\chi_\mu\}$. Without any regularity or integrality assumption, $\operatorname{Ext}^n(M(\mu),Y)=0$ for $n>|F_\mu|$.

**Lean declarations**

- [`BGG.VermaFiniteProjectiveDimension.upperFiber`](../BGG/CategoryO/VermaFiniteProjectiveDimension.lean#L17)
- [`BGG.VermaFiniteProjectiveDimension.upperFiber_finite`](../BGG/CategoryO/VermaFiniteProjectiveDimension.lean#L21)
- [`BGG.VermaFiniteProjectiveDimension.ext_above_card`](../BGG/CategoryO/VermaFiniteProjectiveDimension.lean#L39)
- [`BGG.VermaFiniteProjectiveDimension.verma_hasProjectiveDimensionLE`](../BGG/CategoryO/VermaFiniteProjectiveDimension.lean#L50)

Statement dependencies · [The character attached to a weight](chapter-1.md#stmt-center_character) · [Root order on weights](chapter-0.md#stmt-weight_order)

<a id="proof-verma_pd_finite"></a>

**Proof**

The central fiber is finite. Passing from $M(\mu)$ to a standard factor in the kernel of its projective cover increases the label strictly while preserving the central character. Its upper fiber omits at least $\mu$. The long exact sequences for the cover and for the flag therefore reduce both the degree and the available bound. This uniform bound in $Y$ will allow us to stop an Euler sum at a common degree.

Proof dependencies · [Central characters and dot orbits](chapter-1.md#stmt-center_character_orbits) · [The kernel of a cover onto a standard](chapter-3.md#stmt-cover_flag_shape) · [BGG reciprocity](chapter-3.md#stmt-proj_reciprocity)

[Back to the top](#top)

<a id="book-6-11"></a>

## 6.11. Vanishing Criteria for $\operatorname{Ext}^n$

Humphreys, p. 123 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L469)

<a id="stmt-higher_support"></a>

### A length bound for higher Ext

*Theorem*

Fix $x,w\in W$, $\lambda\in P^+$, and $Y=M(x\cdot\lambda)$ or $L(x\cdot\lambda)$. Then

$$
\operatorname{Ext}^n(M(w\cdot\lambda),Y)\ne0
 \quad\Longrightarrow\quad
 x\leq w\ \text{in Bruhat order},\qquad
 \ell(x)+n\leq\ell(w).
$$

For positive degrees the comparison is strict.

**Lean declarations**

- [`BGG.VermaHigherExtBounds.verma_ext_support`](../BGG/CategoryO/VermaHigherExtBounds.lean#L106)
- [`BGG.VermaSimpleHigherExtBounds.simple_ext_support`](../BGG/CategoryO/VermaSimpleHigherExtBounds.lean#L23)

Statement dependencies · [Fundamental weights and regular labels](chapter-2.md#stmt-regular_dominant_labels) · [Bruhat order](chapter-0.md#stmt-bruhat_order)

<a id="proof-higher_support"></a>

**Proof**

In degree zero a nonzero map into a standard gives an embedding, while a nonzero map onto a simple determines the source head. In positive degree, pass to the kernel of the cover of $M(w\cdot\lambda)$. Nonvanishing requires a nonzero group one degree lower on some standard factor of this kernel. Its label $v$ satisfies $v<w$ by reciprocity and the BGG theorem. Induction gives $x\leq v$ and $\ell(x)+n-1\leq\ell(v)$. The last step of strict comparison supplies the extra unit of length.

Proof dependencies · [Bruhat order from a dominant label](chapter-5.md#stmt-dominant_bruhat) · [The kernel of a cover onto a standard](chapter-3.md#stmt-cover_flag_shape) · [BGG reciprocity](chapter-3.md#stmt-proj_reciprocity) · [Uniqueness up to a scalar](chapter-4.md#stmt-hom_dimension)

[Back to the top](#top)

<a id="book-6-12"></a>

## 6.12. Computation of $\operatorname{Ext}^n_{\mathcal O}(M(\mu),M(\lambda)^\vee)$

Humphreys, p. 124 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L490)

<a id="stmt-higher_orthogonality"></a>

### Higher standard–costandard orthogonality

*Theorem*

If $X$ and $Y$ have standard filtrations, then $\operatorname{Ext}^n(X,DY)=0$ for every $n>0$. In particular this applies to any standard and any costandard, with no restriction on their labels.

**Lean declarations**

- [`BGG.StandardFiltration.verma_ext_succ_dualVerma_subsingleton`](../BGG/CategoryO/StandardFiltrationHigherExt.lean#L88)
- [`BGG.StandardFiltration.ext_succ_dualVerma_subsingleton`](../BGG/CategoryO/StandardFiltrationHigherExt.lean#L52)
- [`BGG.StandardFiltration.ext_succ_dual_standardFiltration_subsingleton`](../BGG/CategoryO/StandardFiltrationDualExt.lean#L62)

Statement dependencies · [Standard filtrations](chapter-3.md#stmt-proj_verma_flag) · [Restricted transpose duality](chapter-3.md#stmt-duality_restricted)

<a id="proof-higher_orthogonality"></a>

**Proof**

First fix a costandard target. Degree one for a standard source is Section 3.3, and the long exact sequence extends it to all standard-filtered sources. In higher degree shift a standard source to the kernel of its projective cover. That kernel has a standard filtration, so induction in the degree applies. Extend through the source flag at each step. Finally dualize a flag of $Y$ and use the exact sequences in the target variable.

Proof dependencies · [Hom and first Ext against a costandard](chapter-3.md#stmt-degree_one_orthogonality) · [The kernel of a cover onto a standard](chapter-3.md#stmt-cover_flag_shape) · [Exactness and central summands](chapter-3.md#stmt-dual_exact_components)

For example the dual of the BGG resolution consists entirely of targets acyclic for Hom from a fixed standard. This is the vanishing needed in the computation in Section 6.9.

[Back to the top](#top)

<a id="book-6-13"></a>

## 6.13. Ext Criterion for Standard Filtrations

Humphreys, p. 125 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L506)

<a id="stmt-standard_quotient"></a>

### A standard quotient from first Ext

*Lemma*

If $X\ne0$ and $\operatorname{Ext}^1(X,DM(\nu))=0$ for all $\nu$, then $X$ has a Verma quotient.

**Lean declarations**

- [`BGG.StandardFiltrationCriterion.exists_verma_quotient_of_ext_one_vanish`](../BGG/CategoryO/StandardFiltrationCriterionExt.lean#L318)
- [`BGG.StandardFiltrationCriterion.hom_lift_of_target_ext_one`](../BGG/CategoryO/StandardFiltrationCriterionExt.lean#L305)

Statement dependencies · [The socle of a dual Verma module](chapter-3.md#stmt-dual_verma_socle)

<a id="proof-standard_quotient"></a>

**Proof**

Choose a minimal label $\mu$ of a simple quotient of $X$. For $\nu<\mu$ the quotient of $DM(\nu)$ by its simple socle has composition factors with labels below $\mu$. There can be no nonzero map from $X$ to this quotient, since its image would have a simple quotient of forbidden label. The long exact sequence gives $\operatorname{Ext}^1(X,L(\nu))=0$. Apply this to a composition series of the radical of $M(\mu)$. The quotient map $X\to L(\mu)$ lifts through $M(\mu)$, and the lift is onto since its image is not contained in the unique maximal submodule.

Proof dependencies · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length) · [Simple modules are self-dual](chapter-3.md#stmt-duality_simple) · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient)

<a id="stmt-flag_ext_test"></a>

### The Ext criterion for a standard filtration

*Theorem*

For $X\in\mathcal O$ the following conditions are equivalent. The object $X$ has a standard filtration. All $\operatorname{Ext}^n(X,DM(\nu))$ vanish for $n>0$ and all $\nu$. The same vanishing holds for $n=1$ and all $\nu$.

**Lean declarations**

- [`BGG.StandardFiltrationCriterion.standardFiltration_criterion`](../BGG/CategoryO/StandardFiltrationCriterion.lean#L136)
- [`BGG.StandardFiltrationCriterion.kernel_ext_one_subsingleton`](../BGG/CategoryO/StandardFiltrationCriterion.lean#L25)

Statement dependencies · [Standard filtrations](chapter-3.md#stmt-proj_verma_flag)

<a id="proof-flag_ext_test"></a>

**Proof**

Only the last implication back to a filtration needs work. Take a Verma quotient as above. The first Ext of its kernel against each costandard lies between the vanishing first Ext for $X$ and the vanishing second Ext for the quotient. The kernel has smaller composition length. Apply induction and append the quotient to its filtration. The zero object starts the induction with an empty flag.

Proof dependencies · [A standard quotient from first Ext](chapter-6.md#stmt-standard_quotient) · [Higher standard–costandard orthogonality](chapter-6.md#stmt-higher_orthogonality)

[Back to the top](#top)

<a id="book-6-14"></a>

## 6.14. Characters in Terms of $\operatorname{Ext}^\bullet_{\mathcal O}$

Humphreys, p. 126 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L528)

A module with a standard filtration has nonnegative Verma coordinates. For a general object, higher Ext measures the corrections to the degree-zero Hom formula.

<a id="stmt-euler_additive"></a>

### An additive Euler coefficient

*Lemma*

For fixed $\mu$ the integer

$$
e_\mu(N)=\sum_{n\geq0}(-1)^n
          \dim\operatorname{Ext}^n(M(\mu),N)
$$

is additive in short exact sequences of $N$. It is the coefficient of $\operatorname{ch} M(\mu)$ in $\operatorname{ch} N$.

**Lean declarations**

- [`BGG.ExtEuler.rank_defect`](../BGG/CategoryO/ExtEuler.lean#L25)
- [`BGG.ExtEuler.prefix_additive`](../BGG/CategoryO/ExtEuler.lean#L76)
- [`BGG.VermaEulerCharacter.verma_coordinate_eq_euler`](../BGG/CategoryO/VermaEulerCharacter.lean#L106)

Statement dependencies · [Finite-dimensional Ext groups](chapter-6.md#stmt-finite_ext) · [Finite projective dimension of a Verma module](chapter-6.md#stmt-verma_pd_finite)

<a id="proof-euler_additive"></a>

**Proof**

Truncate above $|F_\mu|$. At each degree the defect of dimension additivity is the sum of the ranks of the adjacent connecting maps. Their alternating sum cancels, including the last term since its target vanishes. Evaluate the resulting additive functional on costandards. All positive degrees vanish, and degree zero is the Kronecker delta. Costandards and standards have the same character, so these values determine the coordinate functional.

Proof dependencies · [Hom and first Ext against a costandard](chapter-3.md#stmt-degree_one_orthogonality) · [Higher standard–costandard orthogonality](chapter-6.md#stmt-higher_orthogonality) · [Simple and standard character bases](chapter-1.md#stmt-two_character_bases) · [Preservation of characters](chapter-3.md#stmt-duality_character)

<a id="stmt-delorme_character"></a>

### Delorme’s character expansion

*Theorem*

For every $N\in\mathcal O$ the equality

$$
\operatorname{ch} N=\sum_{\mu} e_\mu(N)\operatorname{ch} M(\mu)
$$

is a finite expansion.

**Lean declarations**

- [`BGG.VermaEulerExpansion.eulerCoefficient_eq_repr`](../BGG/CategoryO/VermaEulerExpansion.lean#L25)
- [`BGG.VermaEulerExpansion.finite_euler_support`](../BGG/CategoryO/VermaEulerExpansion.lean#L33)
- [`BGG.VermaEulerExpansion.character_eq_euler_expansion`](../BGG/CategoryO/VermaEulerExpansion.lean#L42)

Statement dependencies · [An additive Euler coefficient](chapter-6.md#stmt-euler_additive)

<a id="proof-delorme_character"></a>

**Proof**

The coordinates in the Verma basis have finite support by the definition of a basis of the character group. Substitute the preceding formula for the coordinates in the reconstruction identity. In the case $N=L(\lambda)$ for $\lambda\in P^+$, the isolated Ext degrees in Section 6.9 explain the alternating signs.

Proof dependencies · [Simple and standard character bases](chapter-1.md#stmt-two_character_bases)

[Back to the top](#top)

<a id="book-6-15"></a>

## 6.15. Comparison of $\operatorname{Ext}^\bullet_{\mathcal O}$ and Lie Algebra Cohomology

Humphreys, p. 127 · [Verso source](../blueprint/BGGBlueprint/Chapter6.lean#L561)

The inclusion of $\mathcal O$ into all modules would allow extensions whose Cartan action is not semisimple. Retaining the weight condition is essential for the following comparison.

<a id="stmt-category_o_relative_ext"></a>

### Relative Ext and Lie algebra cohomology

*Theorem*

For objects $M,N$ of $\mathcal O$ and each $n\geq0$, inclusion into
the category of Cartan-weight modules induces the relative Ext isomorphism.
The relative group is computed by relative Lie algebra cohomology:

$$
\operatorname{Ext}^n_{\mathcal O}(M,N)
   \simeq \operatorname{Ext}^n_{(\mathfrak g,\mathfrak h)}(M,N)
   \simeq H^n(\mathfrak g,\mathfrak h;\operatorname{Hom}_k(M,N)).
$$

**Lean declarations**

- [`BGG.CategoryO.RelativeAmbientExt.extEquiv`](../BGG/CategoryO/RelativeAmbientExt.lean#L179)
- [`BGG.CategoryO.RelativeAmbientCohomology.nativeExtEquiv`](../BGG/CategoryO/RelativeAmbientCohomology.lean#L66)

Statement dependencies · [The category O](chapter-1.md#stmt-category_o) · [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis)

<a id="proof-category_o_relative_ext"></a>

**Proof**

The ambient weight category contains free projective modules representing
the individual Cartan weight-space functors. The direct sum indexed by the
exterior weight basis of $\bigwedge^n(\mathfrak g/\mathfrak h)$ represents
relative cochains. The represented differential gives a projective chain
with an augmentation to the trivial representation. Cartan-last PBW
coordinates identify its leading boundary with the polynomial Koszul
boundary on $\mathfrak g/\mathfrak h$. Lifting a Koszul primitive and
subtracting its boundary lowers the degree of a relative cycle. Degree
induction gives exactness in positive degrees, and the augmentation is
exact in degree zero.

The tensor and weight-part Hom functors are an exact adjoint pair in the
ambient category. The relative cochains take the same values with the full
internal Hom as coefficients, because the source exterior power has its
ordinary Cartan weight decomposition. This reduces Ext between arbitrary
objects to the resolution of the trivial representation. For the first
isomorphism, use relative Borel induction on the Verma terms in projective
filtrations and dimension shifting for the inclusion of $\mathcal O$.

<a id="stmt-verma_positive_cohomology"></a>

### Positive nilradical cohomology

*Theorem*

For a highest weight $\mu$, a target $N\in\mathcal O$, and every
$n\geq0$, there is an isomorphism natural in $N$

$$
\operatorname{Ext}^n_{\mathcal O}(M(\mu),N)
   \simeq H^n(\mathfrak n^+,N)_\mu.
$$

**Lean declarations**

- [`BGG.VermaExtPositiveCohomology.extEquiv`](../BGG/CategoryO/VermaExtPositiveCohomology.lean#L185)
- [`BGG.VermaExtPositiveCohomology.extEquiv_natural`](../BGG/CategoryO/VermaExtPositiveNaturality.lean#L115)

Statement dependencies · [The Verma module](chapter-1.md#stmt-verma_module) · [Relative Ext and Lie algebra cohomology](chapter-6.md#stmt-category_o_relative_ext)

<a id="proof-verma_positive_cohomology"></a>

**Proof**

The comparison with relative Borel Ext uses the induced highest-weight
line. The Hom complex of its relative Borel projective resolution has the
ordinary positive-nilradical cochains of weight $\mu$. The comparison
commutes with the coboundaries. Exactness of taking a Cartan weight on a
weight module identifies the resulting quotient with the indicated weight
space of ordinary cohomology. Postcomposition commutes with these maps on
closed representatives and with the native Ext comparison, giving
naturality in the target.

<a id="stmt-ext_bott"></a>

### Bott’s calculation as an Ext group

*Corollary*

For $\lambda\in P^+$ the weight $w\cdot\lambda$ part of $H^n(\mathfrak n^+,L(\lambda))$ computes the Ext from $M(w\cdot\lambda)$ to $L(\lambda)$. Both spaces have dimension one at $n=\ell(w)$ and zero elsewhere.

**Lean declarations**

- [`BGG.VermaExtDominantCohomology.equiv`](../BGG/CategoryO/VermaExtDominantCohomology.lean#L68)
- [`BGG.VermaExtDominantCohomology.finrank_weight`](../BGG/CategoryO/VermaExtDominantCohomology.lean#L42)

Statement dependencies · [Positive nilradical cohomology](chapter-6.md#stmt-verma_positive_cohomology) · [Bott’s theorem](chapter-6.md#stmt-bott_theorem)

<a id="proof-ext_bott"></a>

**Proof**

The comparison applies to the actual simple quotient. Its distinguished weight coordinate occurs exactly once in the indicated degree by the eigenbasis of Section 6.6. The resolution computation gives the same dimension independently.

Proof dependencies · [Ext into the dominant simple](chapter-6.md#stmt-dominant_ext_degree)

<a id="stmt-chain_distance"></a>

### Distance by strict linkage chains

*Definition*

Write $d(\mu,\nu)$ for the greatest number of strict strong-linkage steps from $\mu$ to $\nu$, taking zero if no chain exists. Every label stays in one finite central fiber and a strict step cannot revisit a label.

**Lean declarations**

- [`BGG.StrongLinkageDistance.hasChain`](../BGG/CategoryO/StrongLinkageDistance.lean#L29)
- [`BGG.StrongLinkageDistance.distance`](../BGG/CategoryO/StrongLinkageDistance.lean#L54)
- [`BGG.StrongLinkageDistance.distance_attained`](../BGG/CategoryO/StrongLinkageDistance.lean#L63)

Statement dependencies · [Strong linkage](chapter-5.md#stmt-linkage_chain)

<a id="stmt-arbitrary_distance_bound"></a>

### Vanishing beyond the chain distance

*Theorem*

For $Y=M(\nu)$ or $L(\nu)$ and $n>d(\mu,\nu)$, both $\operatorname{Ext}^n(M(\mu),Y)$ and $H^n(\mathfrak n^+,Y)_\mu$ vanish. When $\mu=y\cdot\lambda$, $\nu=x\cdot\lambda$, $\lambda\in P^+$ and $x\leq y$, the distance is $\ell(y)-\ell(x)$.

**Lean declarations**

- [`BGG.StrongLinkageDistance.vanish_above_distance`](../BGG/CategoryO/ArbitraryVermaExtBounds.lean#L72)
- [`BGG.StrongLinkageDistance.cohomology_above_distance`](../BGG/CategoryO/ArbitraryPositiveVanishing.lean#L41)
- [`BGG.StrongLinkageDistance.regular_distance_eq`](../BGG/CategoryO/RegularLinkageDistance.lean#L66)

Statement dependencies · [Distance by strict linkage chains](chapter-6.md#stmt-chain_distance)

<a id="proof-arbitrary_distance_bound"></a>

**Proof**

Each dimension shift with a nonzero group forces a standard in the kernel flag whose label is strictly higher in strong linkage. Degree zero supplies the final comparison to the target. Concatenating produces at least $n$ strict steps, a contradiction. Transfer the result to cohomology. For the regular formula, strict Bruhat steps give the upper bound, and a saturated chain attains it.

Proof dependencies · [Positive nilradical cohomology](chapter-6.md#stmt-verma_positive_cohomology) · [BGG reciprocity](chapter-3.md#stmt-proj_reciprocity) · [The BGG theorem](chapter-5.md#stmt-bgg_criterion) · [Bruhat order from a dominant label](chapter-5.md#stmt-dominant_bruhat) · [The reduced subword criterion](chapter-0.md#stmt-bruhat_subword)

This formulation specifies the distance by chains of weights. The bound does not require identifying this definition with every filtration-based convention for distance in the literature.

[Back to the top](#top)

---

[← Chapter 5](chapter-5.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Chapter 7 →](chapter-7.md)
