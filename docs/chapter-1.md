<a id="top"></a>

# Chapter 1. Category O: Basics

[← Chapter 0](chapter-0.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Chapter 2 →](chapter-2.md)

**What does one highest vector determine?**

A finite-dimensional representation has only finitely many weights. A Verma module can have infinitely many, yet its highest vector controls the entire representation. Category $\mathcal O$ allows this second kind of module while retaining finite weight spaces, finite length and a useful notion of character.

The first construction below produces a filtration by cyclic highest-weight modules. These factors need not be simple or free over the negative enveloping algebra. Keeping that distinction in mind helps explain the role of the stronger Verma flags in Chapter 3.

## In this chapter

- [1.1. Axioms and Consequences](#book-1-1)
- [1.2. Highest Weight Modules](#book-1-2)
- [1.3. Verma Modules and Simple Modules](#book-1-3)
- [1.4. Maximal Vectors in Verma Modules](#book-1-4)
- [1.5. Example: $\mathfrak{sl}_2(\mathbb C)$](#book-1-5)
- [1.6. Finite Dimensional Modules](#book-1-6)
- [1.7. Action of the Center](#book-1-7)
- [1.8. Central Characters and Linked Weights](#book-1-8)
- [1.9. Harish-Chandra Homomorphism](#book-1-9)
- [1.10. Harish-Chandra’s Theorem](#book-1-10)
- [1.11. Category O is Artinian](#book-1-11)
- [1.12. Subcategories $\mathcal O_\chi$](#book-1-12)
- [1.13. Blocks](#book-1-13)
- [1.14. Formal Characters of Finite Dimensional Modules](#book-1-14)
- [1.15. Formal Characters of Modules in O](#book-1-15)
- [1.16. Formal Characters of Verma Modules](#book-1-16)

**Suggested reading order**

[The category O](chapter-1.md#stmt-category_o) · [The Verma module](chapter-1.md#stmt-verma_module) · [Its universal property](chapter-1.md#stmt-verma_universal_property) · [A PBW basis in each weight](chapter-1.md#stmt-verma_weight_basis) · [The Harish-Chandra isomorphism](chapter-1.md#stmt-center_hc_isomorphism) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length) · [Simple and standard character bases](chapter-1.md#stmt-two_character_bases)

**Reading the Lean files**

The library distinguishes a predicate on an existing enveloping module from the full subcategory of objects satisfying that predicate. BGG.Verma.Space is the concrete quotient. Its generator and the unique lift give the simplest entry into the code. Later declarations use categorical objects and a Grothendieck group to turn exact sequences into character identities.

[Verso source](../blueprint/BGGBlueprint/Chapter1.lean)

<a id="book-1-1"></a>

## 1.1. Axioms and Consequences

Humphreys, p. 13 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L122)

Set $U=U(\mathfrak g)$ and $U^\pm=U(\mathfrak n^\pm)$. Unless a different algebra is specified, all module maps commute with the $U$-action.

<a id="stmt-ordinary_weight_spaces"></a>

### Weight spaces and weight modules

*Definition*

For a $\mathfrak g$-module $V$ and $\mu\in\mathfrak h^*$, its ordinary
weight space is

$$
V_\mu=\{v\in V:hv=\mu(h)v\text{ for every }h\in\mathfrak h\}.
$$

The module is *a weight module* if

$$
V=\bigoplus_{\mu\in\mathfrak h^*}V_\mu.
$$

Every vector in this direct sum has finitely many nonzero components.
Finite-dimensional weight spaces are not part of this definition.

**Lean declarations**

- [`BGG.WeightSemisimple`](../BGG/CategoryO/Predicates.lean#L17)

<a id="stmt-weight_submodules"></a>

### Submodules and quotients of weight modules

*Lemma*

Every $\mathfrak h$-stable subspace of a weight module is a weight module.
In particular, every $\mathfrak g$-submodule is the sum of its ordinary
weight spaces.

**Lean declarations**

- [`BGG.WeightSemisimple.submodule`](../BGG/CategoryO/WeightSubmodule.lean#L40)

Statement dependencies · [Weight spaces and weight modules](chapter-1.md#stmt-ordinary_weight_spaces)

<a id="proof-weight_submodules"></a>

**Proof**

Write a vector of the stable subspace as a finite sum of distinct weight
components. In the quotient by the stable subspace, their images are still
weight vectors of the same distinct weights, and their sum is zero.
Distinct ordinary weight spaces are linearly independent. Each image is
therefore zero, so every component already belongs to the subspace.
Spanning and independence now give the required direct-sum decomposition.

<a id="stmt-category_o"></a>

### The category O

*Definition*

The full subcategory $\mathcal O$ consists of the $U$-modules $M$ satisfying three conditions.

1. Finitely many vectors generate $M$ over $U$.
2. The Cartan action makes $M$ a weight module.
3. For each $v\in M$ the space $U^+v$ is finite dimensional over $k$.

The third condition is local. The dimension bound may depend on $v$, and $\mathfrak n^+$ need not annihilate the whole module.

**Lean declarations**

- [`BGG.IsInCategoryO`](../BGG/CategoryO/Basic.lean#L23)
- [`BGG.CategoryO`](../BGG/CategoryO/Category.lean#L33)
- [`BGG.categoryOInclusion`](../BGG/CategoryO/Category.lean#L36)

Statement dependencies · [Weight spaces and weight modules](chapter-1.md#stmt-ordinary_weight_spaces) · [Lie modules and enveloping actions](chapter-0.md#stmt-lie_and_uea)

<a id="stmt-category_abelian"></a>

### The abelian category structure

*Theorem*

The category $\mathcal O$ is abelian. Its objects are noetherian and it is closed under submodules, quotients and finite direct sums. Kernels and cokernels can be computed in $U$-modules.

**Lean declarations**

- [`BGG.categoryOAbelian_of_finiteDimensional`](../BGG/CategoryO/Abelian.lean#L124)
- [`BGG.IsInCategoryO.submodule`](../BGG/CategoryO/Subobjects.lean#L44)
- [`BGG.IsInCategoryO.quotient`](../BGG/CategoryO/Basic.lean#L60)
- [`BGG.IsInCategoryO.prod`](../BGG/CategoryO/Closure.lean#L120)

Statement dependencies · [The category O](chapter-1.md#stmt-category_o)

<a id="proof-category_abelian"></a>

**Proof**

Every finitely generated $U$-module is noetherian, so submodules remain finitely generated. Restricting the action preserves local finiteness. Weight decompositions pass to submodules by the preceding lemma and to quotients by taking images. Finite sums preserve the three conditions term by term. The ambient kernel and cokernel therefore have the full subcategory's universal properties.

Proof dependencies · [Left noetherianity](chapter-0.md#stmt-pbw_noetherian) · [Submodules and quotients of weight modules](chapter-1.md#stmt-weight_submodules)

<a id="stmt-finite_tensor_o"></a>

### Tensoring with a finite module

*Theorem*

For $E$ finite dimensional, the diagonal action gives an exact functor $M\mapsto E\otimes_k M$ on $\mathcal O$.

**Lean declarations**

- [`BGG.IsInCategoryO.tensor_finite_weight`](../BGG/CategoryO/TensorFinite.lean#L18)
- [`BGG.TranslationFunctors.tensorFunctor`](../BGG/CategoryO/TranslationFunctors.lean#L61)
- [`BGG.tensorEnvelopingMap_exact_left`](../BGG/Enveloping/TensorExact.lean#L20)

Statement dependencies · [The category O](chapter-1.md#stmt-category_o) · [Cartan semisimplicity and integral weights](chapter-0.md#stmt-finite_cartan_splitting)

<a id="proof-finite_tensor_o"></a>

**Proof**

The tensor products of a basis of $E$ and generators of $M$ generate the whole module. To move one Lie operator onto the second factor use $e\otimes xm=x(e\otimes m)-xe\otimes m$. Weights add on simple tensors. Every vector belongs to $E\otimes V$ for some finite-dimensional $\mathfrak n^+$-stable subspace $V$ of $M$. Tensoring over the field preserves exactness.

<a id="stmt-negative_generation"></a>

### Finite generation over the negative part

*Theorem*

Every object of $\mathcal O$ is finitely generated as a module over $U^-$.

**Lean declarations**

- [`BGG.IsInCategoryO.negative_finite`](../BGG/CategoryO/NegativeFinite.lean#L66)

Statement dependencies · [The category O](chapter-1.md#stmt-category_o) · [The negative and Borel factors](chapter-0.md#stmt-verma_triangular_factorization)

<a id="proof-negative_generation"></a>

**Proof**

Replace a finite generating set by all its Cartan components. The positive cyclic subspace of each resulting weight vector is finite dimensional and stable under the Cartan, since commuting a Cartan element through a positive word preserves its span of translates. Their sum is a finite-dimensional Borel-stable generating space. The triangular factorization now moves the remaining operators into $U^-$.

<a id="stmt-center_o_weight_spaces"></a>

### Finite weight multiplicities

*Theorem*

Every weight space of an object of $\mathcal O$ is finite-dimensional.

**Lean declarations**

- [`BGG.IsInCategoryO.weightSpace_finite`](../BGG/CategoryO/FiniteWeights.lean#L85)

Statement dependencies · [The category O](chapter-1.md#stmt-category_o)

<a id="proof-center_o_weight_spaces"></a>

**Proof**

Start with the zero submodule. If a constructed submodule is proper, its nonzero
quotient remains in $\mathcal O$ and has a nonzero highest-weight vector.
The cyclic submodule generated by this vector is a quotient of a Verma module,
so its weight spaces are finite-dimensional. Its inverse image enlarges the
constructed submodule and still has finite-dimensional weight spaces, by
exactness of weight spaces for weight-semisimple modules. The original module
is finitely generated over the noetherian enveloping algebra. The strictly
ascending construction therefore terminates at the whole module.

Proof dependencies · [Weight spaces are finite](chapter-1.md#stmt-verma_finite_weight_spaces)

<a id="stmt-central_local_finiteness"></a>

### Local finiteness of central action

*Corollary*

Each vector has a finite-dimensional orbit span under the center $Z=Z(U)$. In fact, the image of $Z$ in the endomorphism algebra of $M$ is finite dimensional.

**Lean declarations**

- [`BGG.Center.centralOrbit_finite`](../BGG/Center/Blocks.lean#L93)
- [`BGG.Center.centralAction_range_finite`](../BGG/Center/Blocks.lean#L121)

Statement dependencies · [The category O](chapter-1.md#stmt-category_o)

<a id="proof-central_local_finiteness"></a>

**Proof**

A central element preserves each weight space. The finitely many weight components of a given vector lie in a finite sum of finite-dimensional spaces. To obtain the stronger conclusion, evaluate a central operator on a finite set of generators. The resulting tuple determines the operator.

Proof dependencies · [Finite weight multiplicities](chapter-1.md#stmt-center_o_weight_spaces)

<a id="stmt-coset_decomposition"></a>

### Splitting into root-lattice cosets

*Theorem*

Write $M_{[a]}=\bigoplus_{\mu\in a+Q}M_\mu$. Then $M$ is the direct sum of finitely many nonzero modules $M_{[a]}$. For an indecomposable object exactly one coset occurs.

**Lean declarations**

- [`BGG.rootCosetSubmodule_finite_decomposition`](../BGG/Center/RootCosetBlocks.lean#L82)
- [`BGG.CategoryO.indecomposable_weight_coset`](../BGG/CategoryO/IndecomposableWeightSupport.lean#L28)

Statement dependencies · [The category O](chapter-1.md#stmt-category_o) · [Root order on weights](chapter-0.md#stmt-weight_order)

<a id="proof-coset_decomposition"></a>

**Proof**

Root operators move a weight by a root and the Cartan preserves it. A coset sum is therefore a submodule. The weight decomposition gives directness, and a finite set of generating weight vectors meets only finitely many cosets. If two or more occur, splitting off one gives a nontrivial direct decomposition.

Proof dependencies · [Triangular decomposition](chapter-0.md#stmt-triangular_decomposition)

[Back to the top](#top)

<a id="book-1-2"></a>

## 1.2. Highest Weight Modules

Humphreys, p. 15 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L220)

<a id="stmt-maximal_vector"></a>

### Maximal vectors

*Definition*

A maximal vector of weight $\lambda$ is a nonzero vector $v$ satisfying $hv=\lambda(h)v$ and $\mathfrak n^+v=0$. A highest-weight module is generated by such a vector. The Lean predicate records the equations, with nonvanishing supplied separately. This convention also describes the zero homomorphism in Section 1.3.

**Lean declarations**

- [`BGG.HighestWeightQuotient.IsHighestWeight`](../BGG/Verma/HighestWeight.lean#L59)
- [`BGG.HighestWeightStep`](../BGG/CategoryO/HighestWeightFiltration.lean#L17)

Statement dependencies · [Positive and negative root spaces](chapter-0.md#stmt-triangular_parts)

<a id="stmt-highest_filtration"></a>

### A filtration by highest-weight modules

*Theorem*

Every nonzero object of $\mathcal O$ has a maximal vector. Each object admits a finite filtration whose nonzero factors are cyclic highest-weight modules.

**Lean declarations**

- [`BGG.IsInCategoryO.exists_highestWeightVector`](../BGG/CategoryO/HighestWeight.lean#L209)
- [`BGG.IsInCategoryO.exists_highestWeightFiltration`](../BGG/CategoryO/HighestWeightFiltration.lean#L43)

Statement dependencies · [Maximal vectors](chapter-1.md#stmt-maximal_vector) · [The category O](chapter-1.md#stmt-category_o)

<a id="proof-highest_filtration"></a>

**Proof**

Begin with a nonzero weight vector $v$. The finite-dimensional space $U^+v$ is Cartan-stable. At a maximal weight of this space every positive root operator must vanish. Adjoin the cyclic module of the chosen vector. As long as the quotient is nonzero, repeat the construction there and take inverse images. Noetherianity terminates the strictly ascending chain.

Proof dependencies · [The abelian category structure](chapter-1.md#stmt-category_abelian)

<a id="stmt-cyclic_top"></a>

### The top line and weight bound

*Theorem*

If $X=Uv$ has highest weight $\lambda$, then $X$ is spanned by the ordered negative monomials applied to $v$. Its weights are at most $\lambda$, its weight spaces are finite dimensional and $X_\lambda=kv$. It belongs to $\mathcal O$ and every nonzero quotient still has highest weight $\lambda$.

**Lean declarations**

- [`BGG.Verma.HighestQuotient.presentation`](../BGG/Verma/HighestQuotient.lean#L29)
- [`BGG.Verma.HighestQuotient.spanning`](../BGG/Verma/HighestQuotient.lean#L113)
- [`BGG.Verma.HighestQuotient.top_rank`](../BGG/Verma/HighestQuotient.lean#L67)
- [`BGG.Verma.weight_le_highest_of_surjective`](../BGG/CategoryO/Simple.lean#L52)
- [`BGG.Verma.HighestQuotient.further_quotient`](../BGG/Verma/HighestQuotient.lean#L123)

Statement dependencies · [Maximal vectors](chapter-1.md#stmt-maximal_vector)

<a id="proof-cyclic_top"></a>

**Proof**

Section 1.3 supplies a surjection $M(\lambda)\to X$ taking the canonical generator to $v$. Transport the monomial spanning set along it. A surjective map of weight modules is surjective at every weight, as one sees by decomposing a preimage. Thus the top weight space has dimension at most one. A nonzero quotient cannot kill the generator, which proves equality and the assertion about further quotients.

Proof dependencies · [Its universal property](chapter-1.md#stmt-verma_universal_property) · [A PBW basis in each weight](chapter-1.md#stmt-verma_weight_basis) · [Weight spaces are finite](chapter-1.md#stmt-verma_finite_weight_spaces) · [The Verma module belongs to O](chapter-1.md#stmt-verma_in_category_o) · [The abelian category structure](chapter-1.md#stmt-category_abelian)

<a id="stmt-cyclic_head"></a>

### The simple head of a cyclic module

*Theorem*

A highest-weight module $X$ of weight $\lambda$ has a unique maximal proper submodule, with simple quotient $L(\lambda)$. It is indecomposable and each endomorphism is scalar. A maximal vector of weight different from $\lambda$ generates a proper submodule.

**Lean declarations**

- [`BGG.Verma.HighestQuotient.lower_proper`](../BGG/Verma/HighestQuotient.lean#L98)
- [`BGG.Verma.HighestQuotient.unique_maximal`](../BGG/Verma/HighestQuotient.lean#L161)
- [`BGG.Verma.HighestQuotient.head_equiv`](../BGG/Verma/HighestQuotient.lean#L165)
- [`BGG.Verma.quotient_indecomposable`](../BGG/Verma/Indecomposable.lean#L26)
- [`BGG.Verma.HighestQuotient.end_scalar`](../BGG/Verma/HighestQuotient.lean#L76)

Statement dependencies · [The top line and weight bound](chapter-1.md#stmt-cyclic_top)

<a id="proof-cyclic_head"></a>

**Proof**

The inverse image of every proper submodule of $X$ is contained in the maximal submodule of $M(\lambda)$. Its image in $X$ is still proper, since the kernel is contained in it. The quotient is unchanged by the third isomorphism theorem. A decomposition into two proper summands would contradict this maximality. An endomorphism acts by a scalar on the top line, so it acts by the same scalar everywhere. Two generating highest weights would bound one another and hence coincide.

Proof dependencies · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient)

[Back to the top](#top)

<a id="book-1-3"></a>

## 1.3. Verma Modules and Simple Modules

Humphreys, p. 17 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L254)

The line $k_\lambda$ is a Borel module on which $\mathfrak n^+$ acts by zero and $h$ acts as $\lambda(h)$. The universal construction has two useful presentations. In the first one it suffices to check a list of relations.

<a id="stmt-verma_module"></a>

### The Verma module

*Definition*

For $\lambda\in\mathfrak h^*$, let $I_\lambda$ be the left ideal of
$U(\mathfrak g)$ generated by the elements of $\mathfrak n^+$ and by
$h-\lambda(h)1$, for $h\in\mathfrak h$. The *Verma module* of highest
weight $\lambda$ is

$$
M(\lambda)=U(\mathfrak g)/I_\lambda.
$$

Write $v_\lambda$ for the image of $1$. This vector generates the module
and satisfies

$$
\mathfrak n^+v_\lambda=0,\qquad h v_\lambda=\lambda(h)v_\lambda\quad(h\in\mathfrak h).
$$

**Lean declarations**

- [`BGG.Verma.Space`](../BGG/Verma/PBW.lean#L19)
- [`BGG.Verma.generator`](../BGG/Verma/PBW.lean#L20)

<a id="stmt-verma_universal_property"></a>

### Its universal property

*Lemma*

Let $V$ be a $\mathfrak g$-module and let $v\in V$ satisfy
$\mathfrak n^+v=0$ and $hv=\lambda(h)v$ for all $h\in\mathfrak h$.
There is a unique $U(\mathfrak g)$-linear map $M(\lambda)\to V$ sending
$v_\lambda$ to $v$.

**Lean declarations**

- [`BGG.HighestWeightQuotient.existsUnique_lift`](../BGG/Verma/HighestWeight.lean#L86)

Statement dependencies · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-verma_universal_property"></a>

**Proof**

The map $U(\mathfrak g)\to V$, $u\mapsto uv$, is linear over
$U(\mathfrak g)$. Its kernel contains every generator of $I_\lambda$,
hence contains the entire left ideal. It descends to the quotient.
Every element of the quotient is generated by $v_\lambda$, so the image
of this vector determines the map uniquely. The assertion also allows
$v=0$.

<a id="stmt-verma_induced"></a>

### Induction from the Borel

*Theorem*

There is an isomorphism $U\otimes_{U(\mathfrak b)}k_\lambda\simeq M(\lambda)$ matching the two cyclic vectors. For $X\in\mathcal O$ this gives a natural identification

$$
\operatorname{Hom}_{\mathfrak g}(M(\lambda),X)
\simeq\operatorname{Hom}_{\mathfrak b}(k_\lambda,X)
\simeq\{x\in X_\lambda:\mathfrak n^+x=0\}.
$$

**Lean declarations**

- [`BGG.Verma.inducedBorelEquiv`](../BGG/Verma/InductionCharacter.lean#L120)
- [`BGG.Verma.inducedBorelEquiv_generator`](../BGG/Verma/InductionCharacter.lean#L126)
- [`BGG.RelativeBorel.frobenius`](../BGG/CategoryO/VermaFrobenius.lean#L23)
- [`BGG.RelativeBorel.frobenius_natural`](../BGG/CategoryO/VermaFrobenius.lean#L44)

Statement dependencies · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-verma_induced"></a>

**Proof**

Send $u\otimes1$ to $uv_\lambda$. The Borel relations give precisely the balancing relation for the tensor product. In the other direction the vector $1\otimes1$ satisfies the highest-weight equations. Both composites fix a generator. Evaluating a map on that generator commutes with postcomposition, which proves naturality.

Proof dependencies · [Its universal property](chapter-1.md#stmt-verma_universal_property)

<a id="stmt-verma_negative_realization"></a>

### A free module over the negative part

*Theorem*

The map

$$
U(\mathfrak n^-)\longrightarrow M(\lambda),\qquad u\longmapsto uv_\lambda,
$$

is a $k$-linear isomorphism.

**Lean declarations**

- [`BGG.Verma.pbwEquiv`](../BGG/Verma/PBW.lean#L81)

Statement dependencies · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-verma_negative_realization"></a>

**Proof**

Extend $\lambda$ to the character of $\mathfrak b$ which vanishes on
$\mathfrak n^+$, and then to an algebra homomorphism
$\chi_\lambda:U(\mathfrak b)\to k$. The defining left ideal of the
Verma module is precisely the ideal imposing the relations
$b v_\lambda=\chi_\lambda(b)v_\lambda$.

Under the PBW factorization, imposing these relations evaluates the second
tensor factor by $\chi_\lambda$. The first factor remains
$U(\mathfrak n^-)$. The resulting mutually inverse linear maps identify
$u$ with $uv_\lambda$, as asserted.

Proof dependencies · [The negative and Borel factors](chapter-0.md#stmt-verma_triangular_factorization) · [Its universal property](chapter-1.md#stmt-verma_universal_property)

<a id="stmt-verma_generator_nonzero"></a>

### The highest vector survives

*Corollary*

For every highest weight $\lambda$, the vector $v_\lambda$ is nonzero. In particular, $M(\lambda)\ne0$.

**Lean declarations**

- [`BGG.Verma.generator_ne_zero`](../BGG/Verma/PBW.lean#L93)

Statement dependencies · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-verma_generator_nonzero"></a>

**Proof**

The inverse of the displayed isomorphism sends $v_\lambda$ to $1\in U(\mathfrak n^-)$.
This unit is nonzero, so $v_\lambda$ cannot vanish.

Proof dependencies · [A free module over the negative part](chapter-1.md#stmt-verma_negative_realization) · [No zero divisors in the enveloping algebra](chapter-0.md#stmt-pbw_domain)

<a id="stmt-verma_weight_basis"></a>

### A PBW basis in each weight

*Theorem*

Choose an ordered root-vector basis $y_1,\ldots,y_N$ of
$\mathfrak n^-$, with respective negative-root weights
$\beta_1,\ldots,\beta_N$. The vectors

$$
y_{i_1}\cdots y_{i_m}v_\lambda\qquad(i_1\leq\cdots\leq i_m)
$$

form a basis of $M(\lambda)$. Such a vector has weight
$\lambda+\beta_{i_1}+\cdots+\beta_{i_m}$.

**Lean declarations**

- [`BGG.Verma.monomialBasis`](../BGG/Verma/PBW.lean#L102)
- [`BGG.Verma.monomialBasis_weight`](../BGG/Verma/Weights.lean#L27)

Statement dependencies · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-verma_weight_basis"></a>

**Proof**

Transport the PBW basis of $U(\mathfrak n^-)$ through the negative
realization. For the weight assertion, commute $h\in\mathfrak h$ past
the root vectors. Each commutator contributes $\beta_{i_j}(h)$, while
the final action on $v_\lambda$ contributes $\lambda(h)$.

Proof dependencies · [A free module over the negative part](chapter-1.md#stmt-verma_negative_realization) · [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis)

<a id="stmt-verma_finite_weight_spaces"></a>

### Weight spaces are finite

*Proposition*

Every weight space of $M(\lambda)$ is finite dimensional. Its highest
weight space is exactly $k v_\lambda$ and has dimension one.

**Lean declarations**

- [`BGG.Verma.weightSpace_finite`](../BGG/Verma/Weights.lean#L50)
- [`BGG.Verma.highestWeightSpace_eq_span`](../BGG/Verma/Weights.lean#L69)
- [`BGG.Verma.highestWeightSpace_finrank`](../BGG/Verma/Weights.lean#L81)

Statement dependencies · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-verma_finite_weight_spaces"></a>

**Proof**

A weight difference occurring in a PBW monomial is a sum of negative roots.
If $\lambda-\mu$ is not a nonnegative integral combination of simple
roots, no monomial has weight $\mu$. Otherwise let $d$ be the sum of
its simple-root coefficients. Every negative-root factor contributes at
least one to this sum, so a monomial of weight $\mu$ has length at most
$d$. There are finitely many words of bounded length in a finite alphabet.

When $\mu=\lambda$, the bound is zero. The only monomial is the empty
one, whose vector is the nonzero vector $v_\lambda$.

Proof dependencies · [A PBW basis in each weight](chapter-1.md#stmt-verma_weight_basis) · [The highest vector survives](chapter-1.md#stmt-verma_generator_nonzero)

<a id="stmt-verma_in_category_o"></a>

### The Verma module belongs to O

*Theorem*

For every $\lambda\in\mathfrak h^*$, the Verma module
$M(\lambda)$ belongs to $\mathcal O$.

**Lean declarations**

- [`BGG.Verma.isInCategoryO`](../BGG/Verma/InCategoryO.lean#L14)

Statement dependencies · [The Verma module](chapter-1.md#stmt-verma_module) · [The category O](chapter-1.md#stmt-category_o)

<a id="proof-verma_in_category_o"></a>

**Proof**

The highest weight vector generates $M(\lambda)$, proving finite
generation. The negative PBW basis consists of ordinary weight vectors,
which proves the weight-module condition.

For local finiteness, first take a PBW weight vector whose distance below
$\lambda$, measured by simple-root height, is $d$. Every positive-root
operator raises the weight by a root of positive height. A product of
more than $d$ such operators must therefore act by zero because its resulting
weight would lie outside $\lambda-Q_+$, since its height deficit is negative.
PBW for the finite-dimensional algebra $\mathfrak n^+$ now shows that
the positive cyclic subspace is spanned by finitely many products of
length at most $d$. For a general vector, use its finite weight
decomposition and take the sum of the corresponding finite-dimensional
cyclic subspaces. This proves all three conditions.

Proof dependencies · [A PBW basis in each weight](chapter-1.md#stmt-verma_weight_basis) · [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis)

<a id="stmt-verma_unique_simple_quotient"></a>

### The unique simple quotient

*Theorem*

The module $M(\lambda)$ has a unique maximal proper submodule
$N(\lambda)$. Its quotient

$$
L(\lambda)=M(\lambda)/N(\lambda)
$$

is nonzero and simple.

**Lean declarations**

- [`BGG.Verma.existsUnique_maximal`](../BGG/Verma/Irreducible.lean#L31)
- [`BGG.Verma.SimpleQuotient`](../BGG/Verma/Irreducible.lean#L39)
- [`BGG.Verma.simpleQuotient_isSimple`](../BGG/Verma/Irreducible.lean#L42)

Statement dependencies · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-verma_unique_simple_quotient"></a>

**Proof**

A proper submodule cannot contain a nonzero vector of the highest weight
space since that line is spanned by the cyclic generator. Every submodule is
a sum of its weight spaces by the weight-submodule lemma in Section 1.1, so every proper submodule has zero highest
weight component. The sum of all proper submodules therefore still has
zero highest weight component and is proper. It contains every proper
submodule, which proves both maximality and uniqueness. A quotient by
this submodule is nonzero and has no nonzero proper submodule.

Proof dependencies · [A PBW basis in each weight](chapter-1.md#stmt-verma_weight_basis) · [Weight spaces are finite](chapter-1.md#stmt-verma_finite_weight_spaces) · [Submodules and quotients of weight modules](chapter-1.md#stmt-weight_submodules)

<a id="stmt-simple_classification"></a>

### Classification of simple objects

*Theorem*

Each simple object is isomorphic to exactly one $L(\lambda)$. Moreover,

$$
\dim_k \operatorname{Hom}_{\mathcal O}(L(\mu),L(\lambda))=\delta_{\mu,\lambda}.
$$

**Lean declarations**

- [`BGG.IsInCategoryO.existsUnique_simpleQuotient_equiv`](../BGG/CategoryO/Simple.lean#L113)
- [`BGG.Verma.simpleQuotient_equiv_iff`](../BGG/CategoryO/Simple.lean#L95)
- [`BGG.Verma.finrank_simple_hom`](../BGG/Verma/SimpleSchur.lean#L92)

Statement dependencies · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient) · [The category O](chapter-1.md#stmt-category_o)

<a id="proof-simple_classification"></a>

**Proof**

A maximal vector generates any simple module containing it. The universal map therefore has simple image and its kernel must be the unique maximal submodule. An isomorphism would send the highest weights to occurring weights in both directions. Antisymmetry gives equality of the labels. Nonzero maps between simples are isomorphisms and the endomorphisms are scalar.

Proof dependencies · [A filtration by highest-weight modules](chapter-1.md#stmt-highest_filtration) · [The simple head of a cyclic module](chapter-1.md#stmt-cyclic_head)

<a id="stmt-finite_borel_induction"></a>

### Induction from a finite Borel module

*Theorem*

If $E$ is a finite-dimensional $\mathfrak b$-module with semisimple Cartan action, then $\operatorname{Ind} E=U\otimes_{U(\mathfrak b)} E$ belongs to $\mathcal O$. It is free over $U^-$ of rank $\dim_k E$. Induction preserves exact sequences.

**Lean declarations**

- [`BGG.RelativeBorelInduction.induced_in_categoryO`](../BGG/CategoryO/FiniteBorelInduction.lean#L128)
- [`BGG.RelativeBorelInduction.induced_negative_basis`](../BGG/CategoryO/FiniteBorelInduction.lean#L120)
- [`BGG.RelativeBorelInduction.induce_exact`](../BGG/CategoryO/RelativeBorelInductionAdjunction.lean#L122)

Statement dependencies · [Positive and negative root spaces](chapter-0.md#stmt-triangular_parts) · [The category O](chapter-1.md#stmt-category_o)

<a id="proof-finite_borel_induction"></a>

**Proof**

PBW identifies the underlying space with $U^-\otimes_k E$, with the negative algebra acting on the first factor. Tensoring over $k$ preserves exactness, and tensors of weight vectors give the Cartan decomposition. In the quotient presentation the images of $1\otimes E$ generate. Each image of $F_d U\otimes E$ is finite dimensional. For $x\in\mathfrak n^+$ the identity

$$
x(u\otimes v)=[x,u]\otimes v+u\otimes xv
$$

preserves this image because $\operatorname{ad}x$ preserves word degree. The images exhaust the module, proving local finiteness.

Proof dependencies · [Bases for the triangular factors](appendix-a.md#stmt-pbw_blocks)

[Back to the top](#top)

<a id="book-1-4"></a>

## 1.4. Maximal Vectors in Verma Modules

Humphreys, p. 18 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L423)

Fix a simple root $\alpha_i$. We write $e_i,f_i,h_i$ for its triple and denote their images in $U$ by the same symbols. The powers used here are ordinary powers.

<a id="stmt-simple_powers"></a>

### Commutators with powers of a lowering operator

*Lemma*

For $r\geq1$ and $j\ne i$ the identities in $U$ are

$$
\begin{aligned}
[e_j,f_i^r]&=0,\\
[h,f_i^r]&=-r\alpha_i(h)f_i^r,\\
[e_i,f_i^r]&=r f_i^{r-1}(h_i-r+1).
\end{aligned}
$$

**Lean declarations**

- [`BGG.Enveloping.SimplePowers.distinct_raise`](../BGG/Enveloping/SimplePowerCommutators.lean#L29)
- [`BGG.Enveloping.SimplePowers.cartan`](../BGG/Enveloping/SimplePowerCommutators.lean#L37)
- [`BGG.Enveloping.SimplePowers.matching_raise`](../BGG/Enveloping/SimplePowerCommutators.lean#L50)

Statement dependencies · [Root triples and coroots](chapter-0.md#stmt-root_triples)

<a id="proof-simple_powers"></a>

**Proof**

Use $[x,ab]=[x,a]b+a[x,b]$. For $j\ne i$, the difference of distinct simple roots is not a root, so each commutator with $e_j$ vanishes. For $h$ the $r$ contributions agree. For $e_i$ move each resulting $h_i$ to the right using $h_i f_i=f_i(h_i-2)$ and sum the resulting arithmetic progression.

<a id="stmt-singular_power"></a>

### A singular power of the highest vector

*Theorem*

If $\lambda(h_i)=m\in\mathbb N$, the vector $f_i^{m+1}v_\lambda$ is nonzero and maximal. Its weight is $\lambda-(m+1)\alpha_i=s_i(\lambda+\rho)-\rho$.

**Lean declarations**

- [`BGG.Center.lowerVector_ne_zero`](../BGG/Center/SimpleReflection.lean#L42)
- [`BGG.Center.lowerVector_isHighestWeight`](../BGG/Center/SimpleReflection.lean#L123)
- [`BGG.Center.reflectionVermaHom_generator`](../BGG/Center/SimpleReflection.lean#L140)

Statement dependencies · [Commutators with powers of a lowering operator](chapter-1.md#stmt-simple_powers) · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-singular_power"></a>

**Proof**

PBW makes this pure power nonzero. The factor $h_i-m$ kills the top vector, and all other simple raising operators commute with the power. The simple raising operators generate $\mathfrak n^+$. Commuting the Cartan through the power gives the stated weight.

Proof dependencies · [A free module over the negative part](chapter-1.md#stmt-verma_negative_realization) · [The Weyl vector](chapter-0.md#stmt-weyl_vector)

<a id="stmt-finite_lowering_relation"></a>

### The lowering relation in a simple quotient

*Theorem*

If $\lambda(h_i)=n\in\mathbb N$, then the highest vector of $L(\lambda)$
satisfies $f_i^{n+1}v_\lambda=0$.

**Lean declarations**

- [`BGG.Verma.simpleGenerator_lowering_relation`](../BGG/Verma/DominantFinite.lean#L15)

Statement dependencies · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient)

<a id="proof-finite_lowering_relation"></a>

**Proof**

For the simple raising operator with index $i$, the rank-one commutator formula gives zero. For $j\ne i$, the relation $[e_j,f_i]=0$ gives zero as well. The simple positive root vectors generate $\mathfrak n^+$, so these identities make $f_i^{n+1}v_\lambda$ a highest-weight
vector of weight $\nu=\lambda-(n+1)\alpha_i$. If it were nonzero, simplicity
would make the resulting map $M(\nu)\to L(\lambda)$ surjective. Every weight
of this quotient would then lie below $\nu$, including $\lambda$. But
$\nu<\lambda$ in the positive-root order, contradicting antisymmetry.

In the next two statements $s_i\cdot\mu=s_i(\mu+\rho)-\rho$. The existence of the map is already visible in the singular vector. Section 4.2 explains why it is injective.

<a id="stmt-linkage_simple_positive"></a>

### Embedding below a simple wall

*Theorem*

If $\langle\mu,\alpha_i^\vee\rangle=n\in\mathbb N$, then $M(s_i\mathbin{\cdot}\mu)\hookrightarrow M(\mu)$.

**Lean declarations**

- [`BGG.Verma.embeds_simpleDot_of_nat`](../BGG/Verma/IntegralReflection.lean#L42)

Statement dependencies · [Linkage forced by an embedding](chapter-4.md#stmt-linkage_embedding)

<a id="proof-linkage_simple_positive"></a>

**Proof**

The rank-one singular vector is $f_i^{n+1}v_\mu$. It has weight $\mu-(n+1)\alpha_i=s_i\mathbin{\cdot}\mu$ and defines the reflection homomorphism. Its nonvanishing and injectivity give the required embedding.

Proof dependencies · [Nonzero Verma maps are injective](chapter-4.md#stmt-verma_nonzero_maps_injective)

<a id="stmt-linkage_simple_negative"></a>

### Embedding on the opposite side

*Theorem*

If $\langle\mu,\alpha_i^\vee\rangle=z\in\mathbb Z$ and $z\leq-1$, then $M(\mu)\hookrightarrow M(s_i\mathbin{\cdot}\mu)$.

**Lean declarations**

- [`BGG.Verma.embeds_simpleDot_of_nonpositive`](../BGG/Verma/IntegralReflection.lean#L53)

Statement dependencies · [Embedding below a simple wall](chapter-1.md#stmt-linkage_simple_positive)

<a id="proof-linkage_simple_negative"></a>

**Proof**

For $z=-1$ the reflection fixes the weight. Otherwise its reflected coroot value is $-z-2\geq0$. Apply the positive case to the reflected weight, and use involutivity of the dot reflection.

Proof dependencies · [Embedding below a simple wall](chapter-1.md#stmt-linkage_simple_positive)

[Back to the top](#top)

<a id="book-1-5"></a>

## 1.5. Example: $\mathfrak{sl}_2(\mathbb C)$

Humphreys, p. 20 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L484)

Use the unscaled vectors $v_i=f^iv_\lambda$ of Section 0.9. The eigenvalues $\lambda-2i$ are distinct. Hence every nonzero submodule contains a weight vector and one can choose its smallest index.

<a id="stmt-sl2_verma_sequence"></a>

### The rank-one Verma sequence

*Theorem*

Over $\mathbb C$, $M(\lambda)$ is simple exactly when $\lambda\notin\mathbb N$. For $m\in\mathbb N$ there is an exact sequence

$$
0\longrightarrow M(-m-2)\longrightarrow M(m)\longrightarrow L(m)\longrightarrow0.
$$

The first term is simple and its image is the only nonzero proper submodule.

**Lean declarations**

- [`BGG.Sl2.vermaComparison`](../BGG/Examples/Sl2/RootVerma.lean#L69)
- [`BGG.Sl2.Verma.delta_isSimple_iff`](../BGG/Examples/Sl2/Simplicity.lean#L117)
- [`BGG.Sl2.Verma.verma_short_exact`](../BGG/Examples/Sl2/Stage2.lean#L34)
- [`BGG.Sl2.Verma.integral_submodule_trichotomy`](../BGG/Examples/Sl2/IntegralLattice.lean#L44)

Statement dependencies · [The rank-one string formulas](chapter-0.md#stmt-sl2_string) · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-sl2_verma_sequence"></a>

**Proof**

A minimal-index vector in a nonzero submodule is killed by $e$. Besides $v_0$ this can happen only for $i=m+1$ when $\lambda=m$. In this case the whole tail is generated by $v_{m+1}$ and is a Verma module of highest weight $-m-2$. Its quotient is the finite simple from Section 0.9. The same coefficient test proves simplicity of the tail.

Proof dependencies · [The finite simple quotient in rank one](chapter-0.md#stmt-sl2_finite) · [Submodules and quotients of weight modules](chapter-1.md#stmt-weight_submodules)

<a id="stmt-sl2_infinite_tensor"></a>

### A tensor product outside O

*Theorem*

For every $\lambda,\mu\in\mathbb C$ the tensor product $M(\lambda)\otimes M(\mu)$ with diagonal action fails finite generation. Thus the finite-dimensional assumption on the tensor factor in Section 1.1 matters.

**Lean declarations**

- [`BGG.Sl2.Verma.TensorFiltration.detector_lower`](../BGG/Examples/Sl2/TensorNotInO.lean#L36)
- [`BGG.Sl2.Verma.TensorFiltration.stage_lt_succ`](../BGG/Examples/Sl2/TensorNotInO.lean#L58)
- [`BGG.Sl2.Verma.TensorFiltration.tensor_not_in_categoryO`](../BGG/Examples/Sl2/TensorNotInO.lean#L75)

Statement dependencies · [The rank-one string formulas](chapter-0.md#stmt-sl2_string) · [The category O](chapter-1.md#stmt-category_o)

<a id="proof-sl2_infinite_tensor"></a>

**Proof**

Let $F_n$ be generated by $v_i\otimes v_0$ for $0\le i\le n$. Commuting the raising and Cartan operators to the right shows that downward translates already span it. On total index $d$ take the functional that sends $v_i\otimes v_j$ to $(-1)^j$ for $i+j=d$ and to zero otherwise. The two summands in a diagonal lowering have opposite signs. At $d=n+1$ the functional therefore kills $F_n$ and is one on $v_{n+1}\otimes v_0$. This strictly ascending chain is impossible in a finitely generated $U$-module.

Proof dependencies · [Left noetherianity](chapter-0.md#stmt-pbw_noetherian)

[Back to the top](#top)

<a id="book-1-6"></a>

## 1.6. Finite Dimensional Modules

Humphreys, p. 20 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L512)

There are three useful tests for a simple highest-weight module to be finite dimensional. One uses its highest weight, the second tests nilpotence of lowering operators, and the third uses symmetry of weight multiplicities.

<a id="stmt-finite_highest_necessary"></a>

### Necessity of dominant integrality

*Theorem*

A nonzero highest-weight vector in a finite-dimensional $\mathfrak g$-module
has dominant integral weight.

**Lean declarations**

- [`BGG.dominantIntegral_of_finite_highestWeight`](../BGG/Verma/Dominant.lean#L19)

Statement dependencies · [Dominant integral weights](chapter-0.md#stmt-finite_dominant_integral)

<a id="proof-finite_highest_necessary"></a>

**Proof**

Restrict the representation to each simple-root $\mathfrak{sl}_2$ triple.
The given vector is killed by its raising operator and is an eigenvector for
its coroot. The finite-dimensional $\mathfrak{sl}_2$ highest-weight argument
shows that this eigenvalue is a natural number. Doing this for every simple
root gives precisely dominant integrality.

<a id="stmt-finite_integrability"></a>

### Local nilpotence on a simple quotient

*Theorem*

If $\lambda$ is dominant integral, every simple raising and lowering operator
acts locally nilpotently on $L(\lambda)$.

**Lean declarations**

- [`BGG.Verma.simpleQuotient_lowering_locallyNilpotent`](../BGG/Verma/DominantFinite.lean#L89)
- [`BGG.Verma.simpleQuotient_raising_locallyNilpotent`](../BGG/Verma/DominantFinite.lean#L113)

Statement dependencies · [Dominant integral weights](chapter-0.md#stmt-finite_dominant_integral) · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient)

<a id="proof-finite_integrability"></a>

**Proof**

The raising operators kill the highest vector, and the lowering relation makes
each lowering operator nilpotent on that vector. Each root vector has nilpotent
adjoint action on $\mathfrak g$. The commutator expansion for its powers acting
on $uv_\lambda$ consequently transfers local nilpotence from the highest
vector to every vector generated from it. The highest vector generates
$L(\lambda)$, which proves the claim.

Proof dependencies · [The lowering relation in a simple quotient](chapter-1.md#stmt-finite_lowering_relation)

<a id="stmt-finite_simple_criterion"></a>

### The finite-dimensional simple modules

*Theorem*

The simple highest-weight module $L(\lambda)$ is finite-dimensional if and
only if $\lambda$ is dominant integral.

**Lean declarations**

- [`BGG.Verma.simpleQuotient_weyl_weight`](../BGG/Verma/IntegrableWeights.lean#L78)
- [`BGG.Verma.simpleQuotient_weightSupport_finite`](../BGG/Verma/IntegrableWeights.lean#L108)
- [`BGG.Verma.simpleQuotient_finite_iff_dominantIntegral`](../BGG/Verma/IntegrableWeights.lean#L137)

Statement dependencies · [Dominant integral weights](chapter-0.md#stmt-finite_dominant_integral) · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient)

<a id="proof-finite_simple_criterion"></a>

**Proof**

Necessity follows by applying the highest-weight criterion in this section to its
nonzero highest vector. For sufficiency, local nilpotence and the rank-one
weight-string argument show that the weight support is stable under simple
reflections, hence under the Weyl group. Every weight $\nu$ thus satisfies
$w\nu\leq\lambda$ for every Weyl element $w$. The set of weights satisfying
all these positive-root bounds is finite. Each weight space is finite-dimensional,
since the module is a quotient of a Verma module. The weight decomposition is
therefore a finite direct sum of finite-dimensional spaces.

Proof dependencies · [Necessity of dominant integrality](chapter-1.md#stmt-finite_highest_necessary) · [Local nilpotence on a simple quotient](chapter-1.md#stmt-finite_integrability) · [Weight spaces are finite](chapter-1.md#stmt-verma_finite_weight_spaces)

<a id="stmt-finite_weyl_test"></a>

### Weyl symmetry and cyclic integrability

*Theorem*

The simple $L(\lambda)$ is finite dimensional exactly when its multiplicities satisfy $\dim L(\lambda)_\mu=\dim L(\lambda)_{w\mu}$ for every $\mu,w$. More generally, suppose $X=Uv$ is a nonzero highest-weight module and for each $i$ some power of $f_i$ kills $v$. Then $\lambda$ is dominant integral and $X\simeq L(\lambda)$ is finite dimensional.

**Lean declarations**

- [`BGG.Verma.simple_finite_iff_weyl`](../BGG/Verma/CharacterSymmetryCriterion.lean#L49)
- [`BGG.Verma.integrable_highestWeight_equiv`](../BGG/Verma/IntegrableHighestQuotient.lean#L47)

Statement dependencies · [Dominant integral weights](chapter-0.md#stmt-finite_dominant_integral) · [The top line and weight bound](chapter-1.md#stmt-cyclic_top)

<a id="proof-finite_weyl_test"></a>

**Proof**

A finite-dimensional module splits into finite strings for each simple triple. Reflection reverses each string, preserving multiplicities. Conversely, symmetry confines the support to the finite intersection of the Weyl translates of the downward cone based at $\lambda$. For the cyclic assertion the first vanishing power forces the simple coroot value by the raising formula. Local nilpotence extends from the generator by commuting powers through products. Reflection stability then gives the same finite support argument. Complete reducibility and the one-dimensional top force the cyclic module to be simple.

Proof dependencies · [Weyl’s complete reducibility theorem](chapter-0.md#stmt-finite_complete_reducibility) · [The finite-dimensional simple modules](chapter-1.md#stmt-finite_simple_criterion) · [The lowering relation in a simple quotient](chapter-1.md#stmt-finite_lowering_relation)

<a id="stmt-finite_strings"></a>

### Root strings and extremal weights

*Corollary*

If $\lambda$ is dominant integral, a root string through an extremal weight $w\lambda$ cannot extend to both sides. Any two weights differing by an integral multiple of a root contain all intervening points of that string in the support. The ordinary contragredient dual satisfies $L(\lambda)^*\simeq L(-w_0\lambda)$.

**Lean declarations**

- [`BGG.Verma.extremal_root_alternative`](../BGG/Verma/CharacterSymmetryCriterion.lean#L81)
- [`BGG.FiniteRootStrings.intermediate_integer`](../BGG/Weight/FiniteRootStrings.lean#L95)
- [`BGG.Verma.FiniteSimpleOrdinaryDual.dual_equiv_simple`](../BGG/Verma/FiniteSimpleOrdinaryDual.lean#L120)

Statement dependencies · [The finite-dimensional simple modules](chapter-1.md#stmt-finite_simple_criterion)

<a id="proof-finite_strings"></a>

**Proof**

Move an extremal weight to $\lambda$ and use the downward support bound on the positive root of the two possible signs. For intermediate weights, restrict to the corresponding rank-one algebra and decompose the string into symmetric intervals sharing a midpoint. Finally duality negates the weights and preserves simplicity, so the negative of the lowest weight is the highest weight of the dual.

Proof dependencies · [Weyl symmetry and cyclic integrability](chapter-1.md#stmt-finite_weyl_test)

The ordinary dual here uses $(x\varphi)(v)=-\varphi(xv)$. Section 3.2 will use a different duality, built with an anti-involution fixing the Cartan, which preserves weights.

<a id="stmt-trivial_simple"></a>

### The simple of highest weight zero

*Corollary*

The simple quotient $L(0)$ is the one-dimensional trivial representation.

**Lean declarations**

- [`BGG.Verma.WeakBGGExteriorZero.trivialEquivSimple`](../BGG/Verma/WeakBGGExteriorZero.lean#L59)

Statement dependencies · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient)

<a id="proof-trivial_simple"></a>

**Proof**

The trivial line has highest vector $1$ of weight zero. The universal map from $M(0)$ to the line is onto. Its target is simple, so this gives precisely the simple head of $M(0)$.

Proof dependencies · [Its universal property](chapter-1.md#stmt-verma_universal_property)

[Back to the top](#top)

<a id="book-1-7"></a>

## 1.7. Action of the Center

Humphreys, p. 22 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L589)

Write $Z=Z(U)$. A central element induces an endomorphism of every highest-weight module, so its scalar there can be read on one vector. To calculate the scalar, keep just the Cartan part of a triangular PBW expansion. We use $\operatorname{pr}$ for this linear operation on $U$ and $\operatorname{HC}$ for its restriction to $Z$.

<a id="stmt-center_projection"></a>

### The Cartan projection

*Definition*

The Cartan projection $\operatorname{pr}:U\to U(\mathfrak h)$ is the linear map
which, under the negative-Borel PBW factorization, augments the negative factor
and projects the Borel factor onto $U(\mathfrak h)$.

**Lean declarations**

- [`BGG.Center.harishChandraProjection`](../BGG/Center/HarishChandra.lean#L57)

<a id="stmt-center_projection_formula"></a>

### Reading off the Cartan term

*Lemma*

For $x\in U(\mathfrak n^-)$, $h\in U(\mathfrak h)$, and
$y\in U(\mathfrak n^+)$, one has

$$
\operatorname{pr}(xhy)=\varepsilon(x)\varepsilon(y)h.
$$

Here the factors are mapped into $U$ and $\varepsilon$ is augmentation.

**Lean declarations**

- [`BGG.Center.harishChandraProjection_triangular`](../BGG/Center/HarishChandra.lean#L154)

Statement dependencies · [The Cartan projection](chapter-1.md#stmt-center_projection)

<a id="proof-center_projection_formula"></a>

**Proof**

Ordered PBW words separate into negative, Cartan, and positive factors.
The Borel quotient kills every positive Lie generator and fixes every Cartan
generator. Augmentation kills every nonconstant negative word. Applying these
maps to each ordered word gives the formula, and linearity gives it for all factors.

Proof dependencies · [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis)

<a id="stmt-center_multiplicativity"></a>

### Multiplicativity on the center

*Theorem*

For $z\in Z$ and $a\in U$,

$$
\operatorname{pr}(za)=\operatorname{pr}(z)\operatorname{pr}(a).
$$

Consequently restriction defines an algebra homomorphism
$\operatorname{HC}:Z\to U(\mathfrak h)$.

**Lean declarations**

- [`BGG.Center.harishChandraProjection_mul_of_central`](../BGG/Center/HarishChandra.lean#L71)

Statement dependencies · [The Cartan projection](chapter-1.md#stmt-center_projection)

<a id="proof-center_multiplicativity"></a>

**Proof**

The kernel of the projection is spanned by PBW terms with a nonconstant root
factor. To see why left multiplication by a central element preserves this kernel,
commute the central element past a negative factor or leave a positive
factor on the right. Cartan multiplication respects projection. Decomposing $a$ into its
Cartan part and its kernel part therefore gives the asserted identity.
The projection fixes the unit, so its restriction is an algebra homomorphism.

Proof dependencies · [Reading off the Cartan term](chapter-1.md#stmt-center_projection_formula)

<a id="stmt-centralizer_hc"></a>

### Projection from the Cartan centralizer

*Theorem*

On $U_0=\{u\in U:[h,u]=0\ \forall h\in\mathfrak h\}$ the projection is a surjective algebra homomorphism extending $\operatorname{HC}$. Its kernel is

$$
U_0\cap U\mathfrak n^+=U_0\cap\mathfrak n^- U.
$$

Consequently $U_0$ is the direct sum of $U(\mathfrak h)$ and this two-sided ideal as a vector space.

**Lean declarations**

- [`BGG.Center.CartanCentralizer.projection`](../BGG/Center/CentralizerProjection.lean#L103)
- [`BGG.Center.CartanCentralizer.projection_center`](../BGG/Center/CentralizerProjection.lean#L113)
- [`BGG.Center.CartanCentralizer.intersections_equal`](../BGG/Center/CentralizerKernel.lean#L96)
- [`BGG.Center.CartanCentralizer.cartan_decomposition`](../BGG/Center/CentralizerKernel.lean#L101)

Statement dependencies · [The Cartan projection](chapter-1.md#stmt-center_projection)

<a id="proof-centralizer_hc"></a>

**Proof**

The zero-weight part of an ordered monomial either has no root letters or has roots of both signs. The positive and negative one-sided ideals therefore have the same intersection with $U_0$. This common intersection is stable under multiplication from either side in $U_0$. The Cartan part maps identically to itself and supplies the complementary subalgebra.

Proof dependencies · [Reading off the Cartan term](chapter-1.md#stmt-center_projection_formula) · [Triangular decomposition](chapter-0.md#stmt-triangular_decomposition)

<a id="stmt-center_character"></a>

### The character attached to a weight

*Definition*

For $\lambda\in\mathfrak h^*$, evaluation extends $h\mapsto\lambda(h)$
to an algebra homomorphism $\operatorname{ev}_\lambda:U(\mathfrak h)\to k$.
Define $\chi_\lambda=\operatorname{ev}_\lambda\circ\operatorname{HC}:Z\to k$.
This convention uses the unshifted Cartan projection.

**Lean declarations**

- [`BGG.Center.cartanEvaluation`](../BGG/Center/HarishChandra.lean#L188)
- [`BGG.Center.centralCharacter`](../BGG/Center/HarishChandra.lean#L199)

Statement dependencies · [Multiplicativity on the center](chapter-1.md#stmt-center_multiplicativity)

<a id="stmt-center_verma_action"></a>

### Central action on a Verma module

*Theorem*

Every $z\in Z$ acts on $M(\lambda)$ by the scalar $\chi_\lambda(z)$.

**Lean declarations**

- [`BGG.Center.central_smul_generator`](../BGG/Center/VermaCharacter.lean#L27)
- [`BGG.Center.central_smul`](../BGG/Center/VermaCharacter.lean#L41)

Statement dependencies · [The character attached to a weight](chapter-1.md#stmt-center_character) · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-center_verma_action"></a>

**Proof**

Centrality implies that $zv_\lambda$ has weight $\lambda$. This weight space
is the line spanned by $v_\lambda$. Its coefficient is obtained by Cartan
projection followed by evaluation at $\lambda$, hence equals
$\chi_\lambda(z)$. Every vector is of the form $uv_\lambda$. Commuting $z$
past $u$ proves the assertion on the entire module.

Proof dependencies · [A PBW basis in each weight](chapter-1.md#stmt-verma_weight_basis) · [Reading off the Cartan term](chapter-1.md#stmt-center_projection_formula)

<a id="stmt-center_quotient_action"></a>

### Descent to highest-weight quotients

*Corollary*

Every quotient of $M(\lambda)$ has central character $\chi_\lambda$.
In particular this holds for its simple quotient $L(\lambda)$.

**Lean declarations**

- [`BGG.Center.central_smul_of_surjective`](../BGG/Center/VermaCharacter.lean#L49)

Statement dependencies · [The character attached to a weight](chapter-1.md#stmt-center_character) · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-center_quotient_action"></a>

**Proof**

Lift a vector through the quotient map and apply the scalar-action identity
in the Verma module. Equivariance carries the identity to the quotient.

Proof dependencies · [Central action on a Verma module](chapter-1.md#stmt-center_verma_action) · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient)

<a id="stmt-simple_central_character"></a>

### Central action on a simple object

*Corollary*

Every simple object of $\mathcal O$ has a unique algebra homomorphism $\chi:Z\to k$ through which $Z$ acts.

**Lean declarations**

- [`BGG.Center.existsUnique_centralCharacter`](../BGG/Center/SimpleCharacter.lean#L37)

Statement dependencies · [Classification of simple objects](chapter-1.md#stmt-simple_classification) · [Descent to highest-weight quotients](chapter-1.md#stmt-center_quotient_action)

<a id="proof-simple_central_character"></a>

**Proof**

Transport the scalar action from $L(\lambda)$ along an isomorphism. Evaluating two proposed scalar actions at any nonzero vector shows their equality.

[Back to the top](#top)

<a id="book-1-8"></a>

## 1.8. Central Characters and Linked Weights

Humphreys, p. 24 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L682)

<a id="stmt-dot_action"></a>

### The shifted Weyl action

*Definition*

Define $w\cdot\lambda=w(\lambda+\rho)-\rho$. Two weights are linked if they lie in one dot orbit. In particular $s_i\cdot\lambda=\lambda-(\lambda(h_i)+1)\alpha_i$. The weight $-\rho$ is fixed by all of $W$.

**Lean declarations**

- [`BGG.Center.dotAction`](../BGG/Center/DotOrbit.lean#L83)
- [`BGG.Center.dotAction_one`](../BGG/Center/DotOrbit.lean#L86)
- [`BGG.Center.dotAction_mul`](../BGG/Center/DotOrbit.lean#L89)
- [`BGG.Center.dotAction_simpleReflection`](../BGG/Center/DotOrbit.lean#L93)
- [`BGG.Verma.dotAction_neg_rho`](../BGG/Verma/OrbitSimplicity.lean#L55)

Statement dependencies · [The Weyl vector](chapter-0.md#stmt-weyl_vector)

<a id="stmt-affine_dot"></a>

### The affine translation identity

*Lemma*

The dot action is affine, with linear part the ordinary action. Thus

$$
w\cdot(\lambda+\mu)=w\cdot\lambda+w\mu,\qquad
w\cdot\lambda-w\cdot\mu=w(\lambda-\mu).
$$

**Lean declarations**

- [`BGG.Center.dotAction_add_weight`](../BGG/Center/ChangePositiveSystem.lean#L30)
- [`BGG.Center.dotAction_sub_dotAction`](../BGG/Center/ChangePositiveSystem.lean#L36)

Statement dependencies · [The shifted Weyl action](chapter-1.md#stmt-dot_action)

<a id="proof-affine_dot"></a>

**Proof**

Expand both terms using $\rho$ and distribute the ordinary action over addition. The translation by $w\rho-\rho$ appears once in the first identity and cancels in the second.

In the first identity it is essential to transform $\mu$ as well. In rank one $s\cdot(\lambda+\mu)=-\lambda-\mu-2$.

<a id="stmt-integral_central_invariance"></a>

### Integral simple-reflection invariance

*Lemma*

When $\lambda$ is integral, all the modules $M(w\cdot\lambda)$ have the same central character.

**Lean declarations**

- [`BGG.Center.centralCharacter_simple_integral`](../BGG/Center/SimpleReflection.lean#L148)
- [`BGG.CategoryO.centralVermaChain_of_integral`](../BGG/CategoryO/CentralVermaChain.lean#L146)

Statement dependencies · [The character attached to a weight](chapter-1.md#stmt-center_character) · [The shifted Weyl action](chapter-1.md#stmt-dot_action)

<a id="proof-integral_central_invariance"></a>

**Proof**

For each simple reflection there is a nonzero map in at least one direction between the two Verma modules. On its image the two scalar actions agree. Iterate along a word in the simple reflections, observing that the dot action preserves integrality.

Proof dependencies · [Embedding below a simple wall](chapter-1.md#stmt-linkage_simple_positive) · [Embedding on the opposite side](chapter-1.md#stmt-linkage_simple_negative) · [Central action on a Verma module](chapter-1.md#stmt-center_verma_action)

[Back to the top](#top)

<a id="book-1-9"></a>

## 1.9. Harish-Chandra Homomorphism

Humphreys, p. 25 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L713)

<a id="stmt-dot_invariance"></a>

### The central character is dot invariant

*Theorem*

For every $\lambda\in\mathfrak h^*$ and every $w\in W$ one has $\chi_{w\cdot\lambda}=\chi_\lambda$.

**Lean declarations**

- [`BGG.Center.centralPolynomial_simpleDotSubstitution`](../BGG/Center/DotInvariant.lean#L103)
- [`BGG.Center.centralCharacter_weyl_dotAction`](../BGG/Center/DotOrbit.lean#L130)

Statement dependencies · [The shifted Weyl action](chapter-1.md#stmt-dot_action) · [The character attached to a weight](chapter-1.md#stmt-center_character)

<a id="proof-dot_invariance"></a>

**Proof**

For fixed $z$ and a simple reflection the difference between the two evaluations is a polynomial in the simple coroot coordinates. It vanishes on the grid of nonnegative integers. Successively regarding it as a polynomial in one coordinate shows that every coefficient vanishes, since $k$ has characteristic zero. The simple reflections generate $W$.

Proof dependencies · [Integral simple-reflection invariance](chapter-1.md#stmt-integral_central_invariance)

<a id="stmt-twisted_hc"></a>

### The shifted Harish-Chandra map

*Definition*

Put $\psi(z)(\xi)=\operatorname{HC}(z)(\xi-\rho)$ using polynomial coordinates on $U(\mathfrak h)$. Thus $\chi_\lambda(z)=\psi(z)(\lambda+\rho)$.

**Lean declarations**

- [`BGG.Center.twistedHarishChandraHom`](../BGG/Center/TwistedHarishChandra.lean#L45)
- [`BGG.Center.twisted_eval`](../BGG/Center/TwistedHarishChandra.lean#L49)
- [`BGG.Center.centralCharacter_twisted_eval`](../BGG/Center/TwistedHarishChandra.lean#L56)

Statement dependencies · [Multiplicativity on the center](chapter-1.md#stmt-center_multiplicativity) · [The Weyl vector](chapter-0.md#stmt-weyl_vector)

<a id="stmt-positive_independence"></a>

### Independence of the positive system

*Theorem*

Each $\psi(z)$ is invariant under the ordinary Weyl action. The algebra homomorphism $\psi$ is unchanged when the positive system changes. With bases $\Delta,\Gamma$ one has

$$
\chi^\Delta_\lambda=\chi^\Gamma_{\lambda+\rho_\Delta-\rho_\Gamma}.
$$

**Lean declarations**

- [`BGG.Center.twisted_mem`](../BGG/Center/TwistedHarishChandra.lean#L62)
- [`BGG.Center.twistedHarishChandraHom_change_base`](../BGG/Center/TwistedHarishChandra.lean#L108)
- [`BGG.Center.centralCharacter_change_base_all`](../BGG/Center/TwistedHarishChandra.lean#L119)

Statement dependencies · [The shifted Harish-Chandra map](chapter-1.md#stmt-twisted_hc)

<a id="proof-positive_independence"></a>

**Proof**

The first assertion is the evaluation formula after conjugating the dot action by the shift. For the second, compare the highest weights of one finite-dimensional simple under two bases related by a Weyl element. Its central action is intrinsic. Ordinary Weyl invariance therefore identifies the two twisted polynomials on the shifted dominant integral grid. Polynomial interpolation gives equality everywhere. Evaluating at $\lambda+\rho_\Delta$ gives the last identity.

Proof dependencies · [The central character is dot invariant](chapter-1.md#stmt-dot_invariance) · [The finite-dimensional simple modules](chapter-1.md#stmt-finite_simple_criterion)

<a id="stmt-casimir_rank_one"></a>

### The rank-one Casimir calculation

*Corollary*

For $\mathfrak{sl}_2$, the element $c=h^2+2h+4fe$ has Cartan projection $h^2+2h$ and twisted image $h^2-1$. The scalar is $\lambda(\lambda+2)$, so equality of Casimir eigenvalues is equivalent to equality of central characters.

**Lean declarations**

- [`BGG.Sl2.casimir_unshifted_image`](../BGG/Examples/Sl2/HarishChandra.lean#L28)
- [`BGG.Sl2.casimir_twisted_polynomial`](../BGG/Examples/Sl2/HarishChandra.lean#L47)
- [`BGG.Sl2.character_eq_iff_casimir`](../BGG/Examples/Sl2/HarishChandra.lean#L68)

Statement dependencies · [The shifted Harish-Chandra map](chapter-1.md#stmt-twisted_hc)

<a id="proof-casimir_rank_one"></a>

**Proof**

The term $fe$ disappears under projection and the shift sends $h$ to $h-1$. Equal eigenvalues amount to $(\lambda-\mu)(\lambda+\mu+2)=0$, precisely the two ways for $\mu$ to lie in the dot orbit of $\lambda$.

Proof dependencies · [The central character is dot invariant](chapter-1.md#stmt-dot_invariance)

[Back to the top](#top)

<a id="book-1-10"></a>

## 1.10. Harish-Chandra’s Theorem

Humphreys, p. 26 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L749)

The two equivalent formulations use different actions on the polynomial ring. With the unshifted projection the image consists of dot invariants. After translation it consists of ordinary invariants.

<a id="stmt-center_hc_injective"></a>

### Injectivity of the Harish-Chandra map

*Theorem*

The Harish-Chandra homomorphism is injective.

**Lean declarations**

- [`BGG.Center.harishChandraHom_injective`](../BGG/Center/Injective.lean#L43)

Statement dependencies · [Multiplicativity on the center](chapter-1.md#stmt-center_multiplicativity)

<a id="proof-center_hc_injective"></a>

**Proof**

Suppose a nonzero central element has zero projection. Choose its highest
nonzero PBW symbol. Centrality makes this symbol invariant under the adjoint
Lie algebra action. Its restriction to the Cartan is the corresponding highest
symbol of the projection, hence zero. Injectivity of Cartan restriction on
adjoint invariant symbols forces the symbol to vanish, a contradiction.
In degree zero the projection is the identity on scalars. Applying this argument
to the difference of two central elements proves injectivity.

Proof dependencies · [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis) · [Restriction of invariant symbols](appendix-b.md#stmt-center_invariant_restriction)

<a id="stmt-center_hc_isomorphism"></a>

### The Harish-Chandra isomorphism

*Theorem*

Put $\rho=\frac12\sum_{\alpha>0}\alpha$ and
$w\mathbin{\cdot}\lambda=w(\lambda+\rho)-\rho$.
Identifying $U(\mathfrak h)$ with polynomial functions on $\mathfrak h^*$,
the Harish-Chandra map is an algebra isomorphism

$$
Z\simeq k[\mathfrak h^*]^{W,\mathrm{dot}}.
$$

**Lean declarations**

- [`BGG.Center.harishChandraInvariantHom_surjective`](../BGG/Center/Surjective.lean#L45)
- [`BGG.Center.harishChandraEquiv`](../BGG/Center/Surjective.lean#L55)

Statement dependencies · [Multiplicativity on the center](chapter-1.md#stmt-center_multiplicativity)

<a id="proof-center_hc_isomorphism"></a>

**Proof**

Simple-reflection identities for central characters show that the image is
invariant under the dot action. For surjectivity, use the degree filtration.
The highest homogeneous component of a dot invariant is an ordinary Weyl
invariant. Finite-dimensional dominant-integral highest-weight representations
supply weight trace polynomials. The trace-generation argument spans the
homogeneous ordinary invariants by these polynomials. Central trace lifts
realize them as highest components of Harish-Chandra images. Subtract such a
lift from the prescribed dot invariant. Its degree decreases, so induction
produces a preimage of the full polynomial. Injectivity completes the proof.

Proof dependencies · [Injectivity of the Harish-Chandra map](chapter-1.md#stmt-center_hc_injective) · [The finite-dimensional simple modules](chapter-1.md#stmt-finite_simple_criterion) · [Every invariant top component lifts](appendix-b.md#stmt-center_trace_generation)

<a id="stmt-twisted_isomorphism"></a>

### Ordinary Weyl invariants

*Theorem*

The twisted map $\psi$ induces an algebra isomorphism $Z\simeq S(\mathfrak h)^W$.

**Lean declarations**

- [`BGG.Center.twistedHarishChandraEquiv`](../BGG/Center/TwistedHarishChandra.lean#L95)
- [`BGG.Center.twisted_surjective`](../BGG/Center/TwistedHarishChandra.lean#L71)

Statement dependencies · [The shifted Harish-Chandra map](chapter-1.md#stmt-twisted_hc) · [Independence of the positive system](chapter-1.md#stmt-positive_independence)

<a id="proof-twisted_isomorphism"></a>

**Proof**

Translation by $\rho$ on polynomial arguments is invertible. It takes the ordinary invariant condition to the dot invariant condition. Apply the unshifted isomorphism and translate back.

Proof dependencies · [The Harish-Chandra isomorphism](chapter-1.md#stmt-center_hc_isomorphism)

<a id="stmt-center_character_orbits"></a>

### Central characters and dot orbits

*Theorem*

For weights $\lambda,\mu$,

$$
\chi_\lambda=\chi_\mu\quad\Longleftrightarrow\quad
\lambda=w\mathbin{\cdot}\mu\text{ for some }w\in W.
$$

**Lean declarations**

- [`BGG.Center.centralCharacter_eq_iff_weylDotOrbit`](../BGG/CategoryO/FiniteLengthTheorem.lean#L13)

Statement dependencies · [The character attached to a weight](chapter-1.md#stmt-center_character) · [The Harish-Chandra isomorphism](chapter-1.md#stmt-center_hc_isomorphism)

<a id="proof-center_character_orbits"></a>

**Proof**

Dot-invariant polynomials have equal values on each dot orbit, giving one
implication. Conversely, equal central characters and surjectivity imply equal
values for all dot-invariant polynomials. To separate two disjoint finite orbits, interpolate a polynomial taking
values zero and one on them and average it over the group. Characteristic
zero ensures that the averaging denominator is invertible. The two orbits must therefore coincide.

Proof dependencies · [The Harish-Chandra isomorphism](chapter-1.md#stmt-center_hc_isomorphism)

<a id="stmt-all_central_characters"></a>

### Every central character occurs

*Theorem*

Every algebra character $\chi:Z\to k$ is $\chi_\lambda$ for some weight. For each $\chi$ the set of all such weights is exactly one nonempty dot orbit.

**Lean declarations**

- [`BGG.Center.centralCharacter_surjective`](../BGG/Center/CentralCharacterSpectrum.lean#L58)
- [`BGG.Center.centralCharacter_fiber_orbit`](../BGG/Center/CentralCharacterSpectrum.lean#L76)

Statement dependencies · [The character attached to a weight](chapter-1.md#stmt-center_character) · [Ordinary Weyl invariants](chapter-1.md#stmt-twisted_isomorphism)

<a id="proof-all_central_characters"></a>

**Proof**

Transport the character to the ordinary invariant ring. Its kernel is maximal since every ground-field scalar is in the image. The polynomial ring is finite over the invariant ring. Hence there is a maximal ideal above the kernel. The weak Nullstellensatz identifies it with evaluation at some $\xi$. For every invariant $p$, the difference $p-\chi(p)$ lies in the extended ideal, so $p(\xi)=\chi(p)$. Take $\lambda=\xi-\rho$ and use the orbit criterion.

Proof dependencies · [Central characters and dot orbits](chapter-1.md#stmt-center_character_orbits) · [A homogeneous basis over the invariants](appendix-b.md#stmt-invariant_free_basis)

<a id="stmt-center_polynomial_generators"></a>

### Degrees of central generators

*Corollary*

If $r=\dim\mathfrak h$, then $Z$ is a polynomial algebra on $r$ generators. Their twisted images can be chosen homogeneous of degrees $d_i$ with $\prod_i d_i=|W|$. In positive rank $\min_i d_i=2$.

**Lean declarations**

- [`BGG.Center.WeylReflectionPolynomial.Chevalley.centerPolynomial`](../BGG/Center/ChevalleyDegrees.lean#L39)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.center_degrees`](../BGG/Center/ChevalleyDegrees.lean#L47)
- [`BGG.Center.WeylReflectionPolynomial.Chevalley.invariant_generators`](../BGG/Center/ChevalleyDegrees.lean#L56)

Statement dependencies · [Ordinary Weyl invariants](chapter-1.md#stmt-twisted_isomorphism)

<a id="proof-center_polynomial_generators"></a>

**Proof**

Use the homogeneous generators of the invariant algebra constructed in [Appendix B](appendix-b.md#top). Pull them back through $\psi$. Algebraic independence and generation transfer along the isomorphism, and the degrees are measured in the twisted polynomial image.

Proof dependencies · [The degrees of basic invariants](appendix-b.md#stmt-invariant_generator_degrees)

<a id="stmt-center_transpose"></a>

### Transposition fixes the center

*Corollary*

The transpose anti-involution of Section 3.14 fixes the center pointwise.

**Lean declarations**

- [`BGG.Center.harishChandraProjection_rootTranspose`](../BGG/Center/TransposeProjection.lean#L77)
- [`BGG.CoefficientEnveloping.rootTranspose_center_fixed`](../BGG/Jantzen/CentralSelfAdjoint.lean#L30)

Statement dependencies · [Injectivity of the Harish-Chandra map](chapter-1.md#stmt-center_hc_injective)

<a id="proof-center_transpose"></a>

**Proof**

It preserves the center, fixes Cartan generators and exchanges the two root factors while reversing their order. The Cartan projection is therefore unchanged. Injectivity on the center proves equality.

Proof dependencies · [Reading off the Cartan term](chapter-1.md#stmt-center_projection_formula)

[Back to the top](#top)

<a id="book-1-11"></a>

## 1.11. Category O is Artinian

Humphreys, p. 28 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L837)

Finite generation supplied an ascending chain condition. To obtain the descending chain condition we use a finite set of weights that detects every nonzero subquotient.

<a id="stmt-center_finite_subquotient_characters"></a>

### A finite set of central characters

*Theorem*

For $M\in\mathcal O$ there is a finite list of weights
$\lambda_1,\ldots,\lambda_r$ such that every scalar central character of
every nonzero subquotient of $M$ is one of the $\chi_{\lambda_i}$.
No finite-length assumption is needed.

**Lean declarations**

- [`BGG.Center.exists_centralCharacter_annihilator`](../BGG/Center/Blocks.lean#L154)
- [`BGG.Center.exists_finite_subquotient_characters`](../BGG/Center/CharacterFiniteness.lean#L108)

Statement dependencies · [The category O](chapter-1.md#stmt-category_o) · [The character attached to a weight](chapter-1.md#stmt-center_character)

<a id="proof-center_finite_subquotient_characters"></a>

**Proof**

Grow submodules of $M$ by highest-weight cyclic layers, using a highest-weight
vector in each nonzero quotient. Noetherianity terminates this ascending process.
Each layer is a Verma quotient, so for every $z\in Z$ it is annihilated by
$z-\chi_{\lambda_i}(z)$. Multiplying these commuting factors yields a single
list with $\prod_i(z-\chi_{\lambda_i}(z))M=0$ for every $z$. This identity
passes to every subquotient. On a nonzero subquotient with scalar character
$\chi$ it gives $\prod_i(\chi(z)-\chi_{\lambda_i}(z))=0$.
Thus the vector space $Z$ is the union of the kernels of these finitely many
linear differences. Over an infinite field it cannot be a finite union of
proper linear subspaces. One difference therefore vanishes identically,
proving $\chi=\chi_{\lambda_i}$ for a single index independent of $z$.

Proof dependencies · [Descent to highest-weight quotients](chapter-1.md#stmt-center_quotient_action)

<a id="stmt-center_category_o_finite_length"></a>

### Finite length in O

*Theorem*

Every object of category $\mathcal O$ has finite length as a $U$-module.

**Lean declarations**

- [`BGG.IsInCategoryO.isFiniteLength`](../BGG/CategoryO/FiniteLengthTheorem.lean#L27)

Statement dependencies · [The category O](chapter-1.md#stmt-category_o)

<a id="proof-center_category_o_finite_length"></a>

**Proof**

Finite generation and local finiteness in category $\mathcal O$ give finitely
many possible central characters of simple subquotients. Each simple subquotient
has a nonzero highest-weight vector and is therefore a quotient of a Verma
module. The orbit criterion bounds its highest weight to a finite union of
finite Weyl dot orbits. Weight spaces in category $\mathcal O$ are
finite-dimensional. The sum of their dimensions over this finite set bounds
the number of simple factors because each one contributes a nonzero highest
weight space, and weight-space dimensions are additive in exact sequences.
Together with noetherianity of the finitely generated $U$-module, this bound
forces termination of successive simple quotients and hence finite length.

Proof dependencies · [Central characters and dot orbits](chapter-1.md#stmt-center_character_orbits) · [Descent to highest-weight quotients](chapter-1.md#stmt-center_quotient_action) · [Finite weight multiplicities](chapter-1.md#stmt-center_o_weight_spaces) · [A finite set of central characters](chapter-1.md#stmt-center_finite_subquotient_characters)

<a id="stmt-hom_finiteness"></a>

### Finite-dimensional morphism spaces

*Corollary*

For $M,N\in\mathcal O$, the space $\operatorname{Hom}_{\mathfrak g}(M,N)$ is finite dimensional.

**Lean declarations**

- [`BGG.IsInCategoryO.hom_finite`](../BGG/CategoryO/HomFinite.lean#L81)
- [`BGG.categoryO_hom_finite`](../BGG/CategoryO/HomFiniteCategory.lean#L28)

Statement dependencies · [The category O](chapter-1.md#stmt-category_o) · [Finite weight multiplicities](chapter-1.md#stmt-center_o_weight_spaces)

<a id="proof-hom_finiteness"></a>

**Proof**

Take a finite set of generating weight vectors of $M$. Evaluation embeds the Hom space into the finite product of the corresponding weight spaces of $N$. The vectors can be chosen homogeneous because each generator has a finite weight decomposition.

<a id="stmt-composition_numbers"></a>

### Jordan–Hölder multiplicities

*Definition*

Write $[M:L(\mu)]$ for the number of copies of $L(\mu)$ in a composition series. The number is independent of the series. In Lean this is the coordinate of the character in the simple basis, identified with the count in any finite expansion by simple characters. It is additive in short exact sequences.

**Lean declarations**

- [`BGG.characterMultiplicity`](../BGG/CategoryO/Multiplicity.lean#L17)
- [`BGG.characterMultiplicity_eq_count`](../BGG/Verma/CompositionSupport.lean#L20)
- [`BGG.characterMultiplicity_submodule_add_quotient`](../BGG/CategoryO/Multiplicity.lean#L52)

Statement dependencies · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length) · [Classification of simple objects](chapter-1.md#stmt-simple_classification)

<a id="stmt-verma_top_multiplicity"></a>

### The highest label occurs once

*Corollary*

One has $[M(\lambda):L(\lambda)]=1$ and $M(-\rho)=L(-\rho)$ up to isomorphism.

**Lean declarations**

- [`BGG.Verma.characterMultiplicity_highest`](../BGG/Verma/SubmoduleMultiplicity.lean#L61)
- [`BGG.Verma.neg_rho_isSimple`](../BGG/Verma/OrbitSimplicity.lean#L60)

Statement dependencies · [Jordan–Hölder multiplicities](chapter-1.md#stmt-composition_numbers) · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-verma_top_multiplicity"></a>

**Proof**

The head contributes one copy of the top weight space and thereby exhausts it. Any other factor has lower highest weight in the same dot orbit. For $-\rho$ there is no other point of that orbit.

Proof dependencies · [Weight spaces are finite](chapter-1.md#stmt-verma_finite_weight_spaces) · [Central characters and dot orbits](chapter-1.md#stmt-center_character_orbits)

<a id="stmt-krull_schmidt"></a>

### Krull–Schmidt decomposition

*Theorem*

Every object of $\mathcal O$ is a finite direct sum of indecomposable objects. Two such decompositions have a bijection of their index sets and isomorphic corresponding summands. The zero object corresponds to the empty family.

[Proof in §E.4](appendix-e.md#proof-krull_schmidt)

**Lean declarations**

- [`BGG.KrullSchmidt.in_categoryO`](../BGG/CategoryO/KrullSchmidt.lean#L26)
- [`BGG.KrullSchmidt.unique_in_categoryO`](../BGG/CategoryO/KrullSchmidt.lean#L40)

Statement dependencies · [The category O](chapter-1.md#stmt-category_o)

See [Appendix E](appendix-e.md#top) for the exchange and cancellation argument. A direct sum of finitely many modules is implemented by the product of their underlying modules.

<a id="stmt-grothendieck_group"></a>

### The Grothendieck group

*Definition*

The group $K_0(\mathcal O)$ is generated by isomorphism classes with relation $[B]=[A]+[C]$ for every short exact sequence $0\to A\to B\to C\to0$. An additive assignment invariant under isomorphism and respecting these relations extends uniquely to the group.

**Lean declarations**

- [`BGG.GrothendieckGroup`](../BGG/CategoryO/Grothendieck.lean#L73)
- [`BGG.GrothendieckGroup.classOf_add_of_exact`](../BGG/CategoryO/Grothendieck.lean#L88)
- [`BGG.GrothendieckGroup.existsUnique_lift`](../BGG/CategoryO/Grothendieck.lean#L263)

Statement dependencies · [The abelian category structure](chapter-1.md#stmt-category_abelian)

<a id="stmt-radical_and_socle"></a>

### Head, radical and socle

*Theorem*

The radical of a finite-length module is the least submodule with semisimple quotient. Its socle is the largest semisimple submodule.

**Lean declarations**

- [`BGG.LoewyRadicalSeries.head_semisimple`](../BGG/CategoryO/LoewyRadicalSeries.lean#L30)
- [`BGG.LoewyRadicalSeries.radicalWithin_le_of_semisimple_quotient`](../BGG/CategoryO/LoewyNaturality.lean#L29)
- [`BGG.LoewySocleSeries.socle_semisimple`](../BGG/CategoryO/LoewySocleSeries.lean#L20)
- [`BGG.LoewySocleSeries.semisimple_le_socle`](../BGG/CategoryO/LoewySeriesComparison.lean#L13)

Statement dependencies · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length)

<a id="proof-radical_and_socle"></a>

**Proof**

Choose finitely many maximal submodules whose intersection is the radical, using the descending chain condition. The head embeds into the product of the corresponding simple quotients. Conversely, pulling back the simple projections of any semisimple quotient shows that its kernel contains the radical. The sum of the simple submodules is semisimple and contains every semisimple submodule.

One should distinguish the sum of all simple submodules from a chosen internal direct sum decomposition of that sum. For example, the diagonal in $L\oplus L$ is a third simple submodule, and the sum of these three copies is not direct.

[Back to the top](#top)

<a id="book-1-12"></a>

## 1.12. Subcategories $\mathcal O_\chi$

Humphreys, p. 30 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L923)

<a id="stmt-central_subcategory"></a>

### A generalized central character

*Definition*

For $\chi:Z\to k$ define $M^\chi$ by requiring that for every $z\in Z$ some power of $z-\chi(z)$ kills the vector in question. Write $\mathcal O_\chi$ for the full subcategory of $M$ with $M^\chi=M$. A generalized scalar action allows nonzero nilpotent parts.

**Lean declarations**

- [`BGG.Center.centralCharacterSpace`](../BGG/Center/Blocks.lean#L380)
- [`BGG.Center.mem_centralCharacterSpace`](../BGG/Center/Blocks.lean#L421)
- [`BGG.CategoryO.CentralCategory`](../BGG/CategoryO/CentralCategory.lean#L65)

Statement dependencies · [The category O](chapter-1.md#stmt-category_o) · [The character attached to a weight](chapter-1.md#stmt-center_character)

<a id="stmt-central_decomposition"></a>

### The central decomposition

*Theorem*

There is a functorial decomposition $M=\bigoplus_\chi M^\chi$ with finite support. Each summand lies in its corresponding abelian subcategory. An indecomposable module belongs to exactly one such subcategory.

**Lean declarations**

- [`BGG.Center.centralCharacterSpace_finite_decomposition`](../BGG/Center/Blocks.lean#L411)
- [`BGG.Center.centralCharacterSpace_isInCategoryO`](../BGG/Center/Blocks.lean#L430)
- [`BGG.CategoryO.indecomposable_central_character`](../BGG/CategoryO/IndecomposableWeightSupport.lean#L60)
- [`BGG.CategoryO.centralCategoryAbelian`](../BGG/CategoryO/CentralCategory.lean#L77)

Statement dependencies · [A generalized central character](chapter-1.md#stmt-central_subcategory)

<a id="proof-central_decomposition"></a>

**Proof**

The image of the center is a commuting finite-dimensional algebra. Split each central orbit span into simultaneous generalized eigenspaces over $k$. Their eigenvalues on joint eigenlines define algebra homomorphisms. A difference of central elements separating two characters makes the corresponding generalized spaces disjoint, and the simultaneous decomposition is respected by every morphism. Only finitely many summands are needed for a finite set of module generators. Each character that occurs has a highest-weight label by Section 1.10.

Proof dependencies · [Local finiteness of central action](chapter-1.md#stmt-central_local_finiteness) · [Every central character occurs](chapter-1.md#stmt-all_central_characters)

<a id="stmt-central_triangular_basis"></a>

### Triangular bases in one central summand

*Theorem*

For each weight $\lambda$ with $\chi_\lambda=\chi$ choose $V(\lambda)\in\mathcal O_\chi$ with top weight $\lambda$ of multiplicity one and all weights at most $\lambda$. Their classes form a $\mathbb Z$-basis of $K_0(\mathcal O_\chi)$. This applies to both the simple and the Verma families.

**Lean declarations**

- [`BGG.CentralGrothendieck.basis`](../BGG/CategoryO/CentralGrothendieckBasis.lean#L115)
- [`BGG.CentralGrothendieck.simpleBasis`](../BGG/CategoryO/CentralStandardBases.lean#L28)
- [`BGG.CentralGrothendieck.vermaBasis`](../BGG/CategoryO/CentralStandardBases.lean#L42)

Statement dependencies · [The central decomposition](chapter-1.md#stmt-central_decomposition) · [The Grothendieck group](chapter-1.md#stmt-grothendieck_group)

<a id="proof-central_triangular_basis"></a>

**Proof**

The label set is finite. The simple classes span by successively taking composition factors. Reading the coefficient at any maximal weight in a relation proves independence. In any linear extension of the order the weight coordinates of the proposed classes have a triangular matrix with diagonal one. Integral triangular elimination now gives the claim.

Proof dependencies · [Central characters and dot orbits](chapter-1.md#stmt-center_character_orbits) · [Jordan–Hölder multiplicities](chapter-1.md#stmt-composition_numbers)

[Back to the top](#top)

<a id="book-1-13"></a>

## 1.13. Blocks

Humphreys, p. 30 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L949)

<a id="stmt-extension_linkage"></a>

### Blocks from chains of extensions

*Definition*

Connect two simple objects if there is a nonsplit extension of one by the other. The equivalence classes generated by these edges are the simple labels of blocks. An object lies in a given block when all its composition factors have labels there.

**Lean declarations**

- [`BGG.ExtOneBlockLinkage.Linked`](../BGG/CategoryO/ExtOneBlockLinkage.lean#L22)
- [`BGG.CategoryO.IndecomposableLinkage`](../BGG/CategoryO/BlockLinkage.lean#L24)

Statement dependencies · [Classification of simple objects](chapter-1.md#stmt-simple_classification)

<a id="stmt-joint_decomposition"></a>

### The simultaneous central and coset decomposition

*Theorem*

An object splits into its finitely many nonzero simultaneous root-coset and generalized central summands. The simple factors of any indecomposable module belong to one extension-linkage class.

**Lean declarations**

- [`BGG.Center.rootCentralComponent_finite_decomposition`](../BGG/Center/RootCosetCompatibility.lean#L78)
- [`BGG.ExtOneBlockLinkage.linked_of_indecomposable`](../BGG/CategoryO/ExtOneBlockLinkage.lean#L44)

Statement dependencies · [Blocks from chains of extensions](chapter-1.md#stmt-extension_linkage)

<a id="proof-joint_decomposition"></a>

**Proof**

Central operators preserve each root-coset submodule, so the two decompositions can be applied successively. To see the assertion about extensions, partition the factors into a class and its complement. Degree-one Ext across the partition vanishes first for simples and then by induction along their composition series. The two parts consequently split. An indecomposable cannot have two nonzero parts.

Proof dependencies · [Splitting into root-lattice cosets](chapter-1.md#stmt-coset_decomposition) · [The central decomposition](chapter-1.md#stmt-central_decomposition) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length)

<a id="stmt-integral_block"></a>

### Integral central summands

*Theorem*

If $\lambda$ is integral, $\mathcal O_{\chi_\lambda}$ is one block. The case $\lambda=0$ gives the principal block.

**Lean declarations**

- [`BGG.CategoryO.linkage_weyl_dotAction`](../BGG/CategoryO/BlockLinkage.lean#L114)
- [`BGG.CategoryO.centralVermaChain_of_integral`](../BGG/CategoryO/CentralVermaChain.lean#L146)
- [`BGG.CategoryO.integral_centralBlock_naturalProjection_trivial`](../BGG/CategoryO/CentralBlock.lean#L174)

Statement dependencies · [Blocks from chains of extensions](chapter-1.md#stmt-extension_linkage) · [A generalized central character](chapter-1.md#stmt-central_subcategory)

<a id="proof-integral_block"></a>

**Proof**

Simple-reflection steps connect all the weights of the dot orbit by nonzero Verma embeddings. Each Verma is indecomposable. Its own head and the head of any embedded Verma occur as factors, so the extension relation connects these labels. All simple labels of the central subcategory occur in this orbit.

Proof dependencies · [The simultaneous central and coset decomposition](chapter-1.md#stmt-joint_decomposition) · [Embedding below a simple wall](chapter-1.md#stmt-linkage_simple_positive) · [Embedding on the opposite side](chapter-1.md#stmt-linkage_simple_negative) · [Central characters and dot orbits](chapter-1.md#stmt-center_character_orbits) · [The simple head of a cyclic module](chapter-1.md#stmt-cyclic_head)

In rank one a nonintegral $\lambda$ and $-\lambda-2$ have the same central character but their difference is outside $2\mathbb Z$. The two simples therefore lie in different blocks. Section 4.9 proves that the two simultaneous labels are sufficient in general.

[Back to the top](#top)

<a id="book-1-14"></a>

## 1.14. Formal Characters of Finite Dimensional Modules

Humphreys, p. 32 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L977)

<a id="stmt-finite_character"></a>

### Characters of finite modules

*Definition*

For a finite-dimensional representation $E$ write

$$
\operatorname{ch}E=\sum_{\lambda\in P}\dim_k E_\lambda\, e^\lambda\in\mathbb Z[P],\qquad e^\lambda e^\mu=e^{\lambda+\mu}.
$$

The symbol $e^\lambda$ denotes a basis element of the group ring. Its exponent records the weight.

**Lean declarations**

- [`BGG.FiniteCharacter.exp`](../BGG/Weight/FiniteCharacter.lean#L14)
- [`BGG.FiniteCharacter.latticeCharacter`](../BGG/Weight/IntegralModuleCharacter.lean#L65)
- [`BGG.FiniteCharacter.latticeCharacter_coeff`](../BGG/Weight/IntegralModuleCharacter.lean#L72)

Statement dependencies · [Root and weight lattices](chapter-0.md#stmt-integral_lattice) · [Cartan semisimplicity and integral weights](chapter-0.md#stmt-finite_cartan_splitting)

<a id="stmt-finite_character_laws"></a>

### Character identities

*Theorem*

Tensor products multiply characters. Finite-dimensional characters are invariant under the ordinary Weyl action, and passing to the ordinary dual replaces $e^\lambda$ by $e^{-\lambda}$.

**Lean declarations**

- [`BGG.FiniteCharacter.latticeCharacter_tensor`](../BGG/Weight/IntegralModuleCharacter.lean#L76)
- [`BGG.FiniteCharacter.latticeCharacter_invariant`](../BGG/Weight/IntegralModuleCharacter.lean#L97)
- [`BGG.FiniteCharacter.character_dual_coeff`](../BGG/Weight/FiniteModuleCharacter.lean#L50)

Statement dependencies · [Characters of finite modules](chapter-1.md#stmt-finite_character)

<a id="proof-finite_character_laws"></a>

**Proof**

Use weight bases of the factors. A tensor of basis vectors has weight the sum of the two weights. Dual basis vectors have the opposite weights. On restriction to a simple triple the finite strings have symmetric multiplicities, which gives invariance under the generating reflections.

Proof dependencies · [The rank-one string formulas](chapter-0.md#stmt-sl2_string) · [Weyl’s complete reducibility theorem](chapter-0.md#stmt-finite_complete_reducibility)

[Back to the top](#top)

<a id="book-1-15"></a>

## 1.15. Formal Characters of Modules in O

Humphreys, p. 33 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L999)

<a id="stmt-bounded_characters"></a>

### Formal sums bounded above

*Definition*

Let $\mathcal X$ consist of integer-valued functions on $\mathfrak h^*$ supported in finite unions of cones $\lambda-Q_+$, where $Q_+=\sum_i\mathbb N\alpha_i$. The coefficient of $e^\xi$ in $a*b$ is $\sum_\mu a(\mu)b(\xi-\mu)$.

**Lean declarations**

- [`BGG.BoundedSupport`](../BGG/Weight/FormalRing.lean#L12)
- [`BGG.FormalCharacter`](../BGG/Weight/FormalRing.lean#L88)
- [`BGG.convolution`](../BGG/Weight/FormalRing.lean#L91)
- [`BGG.FormalCharacter.exponential`](../BGG/Weight/FormalRing.lean#L289)

Statement dependencies · [Root order on weights](chapter-0.md#stmt-weight_order)

<a id="stmt-convolution_ring"></a>

### Multiplication by convolution

*Lemma*

The convolution coefficients are finite sums and convolution makes $\mathcal X$ a commutative ring with unit $e^0$.

**Lean declarations**

- [`BGG.BoundedSupport.convolution_finite`](../BGG/Weight/FormalRing.lean#L67)
- [`BGG.BoundedSupport.triple_finite`](../BGG/Weight/FormalRing.lean#L171)
- [`BGG.convolution_assoc`](../BGG/Weight/FormalRing.lean#L219)
- [`BGG.FormalCharacter.commRing`](../BGG/Weight/FormalRing.lean#L275)

Statement dependencies · [Formal sums bounded above](chapter-1.md#stmt-bounded_characters)

<a id="proof-convolution_ring"></a>

**Proof**

Fix a pair of upper bounds $\lambda,\nu$ and an output $\xi$. Then $\lambda+\nu-\xi$ must split into two sums of simple roots with nonnegative integral coefficients. Simplicity of the root basis gives a finite list of choices in each coordinate. The same argument for three cones justifies changing the order of summation in the associative law. The delta function at zero acts as the identity.

<a id="stmt-category_character"></a>

### The formal character in O

*Theorem*

The character of every object of $\mathcal O$ lies in $\mathcal X$. It is additive on short exact sequences. For $E$ finite dimensional and $M\in\mathcal O$ one has $\operatorname{ch}(E\otimes M)=\operatorname{ch}E*\operatorname{ch}M$.

**Lean declarations**

- [`BGG.IsInCategoryO.formalCharacter_boundedSupport`](../BGG/CategoryO/CharacterExpansion.lean#L103)
- [`BGG.IsInCategoryO.formalCharacter_add_of_exact`](../BGG/CategoryO/Character.lean#L55)
- [`BGG.weightCharacter_tensor_convolution`](../BGG/Weight/TensorCharacter.lean#L96)

Statement dependencies · [Formal sums bounded above](chapter-1.md#stmt-bounded_characters) · [The category O](chapter-1.md#stmt-category_o)

<a id="proof-category_character"></a>

**Proof**

Use the finitely many highest-weight bounds of a cyclic filtration. Maps in an exact sequence preserve weights, and decomposing a preimage gives exactness in each weight space. For the tensor formula choose a weight basis of the finite factor and take the direct sum of the corresponding translates of weight spaces of $M$.

Proof dependencies · [A filtration by highest-weight modules](chapter-1.md#stmt-highest_filtration) · [The top line and weight bound](chapter-1.md#stmt-cyclic_top) · [Finite weight multiplicities](chapter-1.md#stmt-center_o_weight_spaces) · [Multiplication by convolution](chapter-1.md#stmt-convolution_ring)

<a id="stmt-character_group"></a>

### The character lattice

*Theorem*

The character map identifies $K_0(\mathcal O)$ with the subgroup $\mathcal X_0$ generated by the characters of objects of $\mathcal O$. The classes $[L(\lambda)]$ form an integral basis, with coordinates $[M:L(\lambda)]$ on the class of $M$.

**Lean declarations**

- [`BGG.GrothendieckGroup.characterEquiv`](../BGG/CategoryO/Grothendieck.lean#L219)
- [`BGG.GrothendieckGroup.characterEquiv_classOf`](../BGG/CategoryO/Grothendieck.lean#L224)
- [`BGG.GrothendieckGroup.simpleBasis`](../BGG/CategoryO/Grothendieck.lean#L228)

Statement dependencies · [The Grothendieck group](chapter-1.md#stmt-grothendieck_group) · [The formal character in O](chapter-1.md#stmt-category_character)

<a id="proof-character_group"></a>

**Proof**

A composition series expresses each class as a finite sum of simple classes. In any relation among the simple characters choose a maximal label in its finite support. Only its own character contributes to its top weight with coefficient one, forcing the corresponding coefficient to be zero. Thus the map sending each simple character back to its class is a well-defined inverse.

Proof dependencies · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length) · [Classification of simple objects](chapter-1.md#stmt-simple_classification)

[Back to the top](#top)

<a id="book-1-16"></a>

## 1.16. Formal Characters of Verma Modules

Humphreys, p. 34 · [Verso source](../blueprint/BGGBlueprint/Chapter1.lean#L1033)

<a id="stmt-verma_character_coefficients"></a>

### Weight coefficients of a Verma module

*Theorem*

Let $p_-(\nu)$ be the number of ordered negative-root PBW words of total
weight $\nu$. Then

$$
\dim_k M(\lambda)_\mu=p_-(\mu-\lambda).
$$

The number $p_-(\nu)$ is finite. This convention records negative-root
weights. In the usual positive-root convention it is $p(-\nu)$.

**Lean declarations**

- [`BGG.Verma.negativePartition`](../BGG/Verma/Character.lean#L15)
- [`BGG.Verma.negativePartition_finite`](../BGG/Verma/Character.lean#L18)
- [`BGG.Verma.character_formula`](../BGG/Verma/Character.lean#L25)

Statement dependencies · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-verma_character_coefficients"></a>

**Proof**

The weight space has a basis consisting precisely of the members of the
PBW basis whose total weight is $\mu$. Their negative-root part must
have weight $\mu-\lambda$. Counting this finite basis gives the formula.

Proof dependencies · [A PBW basis in each weight](chapter-1.md#stmt-verma_weight_basis) · [Weight spaces are finite](chapter-1.md#stmt-verma_finite_weight_spaces)

<a id="stmt-verma_series"></a>

### The Verma series

*Theorem*

Put $p=\operatorname{ch}M(0)$. For all $\lambda$,

$$
\operatorname{ch}M(\lambda)=p*e^\lambda.
$$

**Lean declarations**

- [`BGG.Verma.formalCharacter_eq_partition_convolution`](../BGG/Verma/CharacterTranslation.lean#L44)
- [`BGG.Verma.formalCharacter_zero`](../BGG/Verma/CharacterTranslation.lean#L33)
- [`BGG.Verma.characterElement_eq_partition_mul`](../BGG/Verma/CharacterTranslation.lean#L60)

Statement dependencies · [Formal sums bounded above](chapter-1.md#stmt-bounded_characters) · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-verma_series"></a>

**Proof**

Multiplication by $e^\lambda$ translates the coefficient function by $\lambda$. The PBW count depends only on the difference of the two weights, which is exactly this translation.

Proof dependencies · [Weight coefficients of a Verma module](chapter-1.md#stmt-verma_character_coefficients) · [Multiplication by convolution](chapter-1.md#stmt-convolution_ring)

<a id="stmt-two_character_bases"></a>

### Simple and standard character bases

*Theorem*

The classes of all Verma modules also form a $\mathbb Z$-basis of $K_0(\mathcal O)$, and their characters form a basis of $\mathcal X_0$. The expansion of $\operatorname{ch}M(\lambda)$ into simple characters and its inverse are unitriangular within the dot orbit of $\lambda$.

**Lean declarations**

- [`BGG.Verma.exists_lower_simple_character_expansion`](../BGG/CategoryO/VermaCharacterBasis.lean#L28)
- [`BGG.Verma.formalCharacter_linearIndependent`](../BGG/Verma/CharacterIndependence.lean#L47)
- [`BGG.vermaCharacterBasis`](../BGG/CategoryO/VermaCharacterBasis.lean#L113)
- [`BGG.GrothendieckGroup.vermaBasis`](../BGG/CategoryO/Grothendieck.lean#L232)

Statement dependencies · [The character lattice](chapter-1.md#stmt-character_group) · [The Verma series](chapter-1.md#stmt-verma_series)

<a id="proof-two_character_bases"></a>

**Proof**

The leading simple factor occurs once. Every other factor has a strictly lower highest weight and the same central character. Inverting the finite triangular matrix for each central character gives the inverse with integral entries and the same support restriction. Distinct simple characters are independent, so combining these blocks gives an integral basis of the full group.

Proof dependencies · [Central characters and dot orbits](chapter-1.md#stmt-center_character_orbits) · [The highest label occurs once](chapter-1.md#stmt-verma_top_multiplicity) · [Triangular bases in one central summand](chapter-1.md#stmt-central_triangular_basis)

For $m\in\mathbb N$ in type $A_1$ the inverse is particularly short.

$$
\operatorname{ch}L(m)=\operatorname{ch}M(m)-\operatorname{ch}M(-m-2).
$$

For a singular weight elsewhere in the theory several Weyl elements may give the same label. The triangular basis indexes distinct weights, so equal labels must be combined before reading off coefficients.

[Back to the top](#top)

---

[← Chapter 0](chapter-0.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Chapter 2 →](chapter-2.md)
