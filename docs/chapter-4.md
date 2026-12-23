<a id="top"></a>

# Chapter 4. Highest Weight Modules I

[← Chapter 3](chapter-3.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Chapter 5 →](chapter-5.md)

**When can one Verma module sit inside another?**

A Verma module is cyclic at the top and has only one simple submodule at the bottom. Between these extremes its lattice of submodules can be large. This chapter separates three questions. When is a map between Verma modules injective? When does a map exist? Can we choose its singular vector uniformly as the highest weight varies?

In this chapter $\leq$ on weights is the ordinary root order. A positive root need not be simple. We use $s_\alpha\cdot\lambda=\lambda-\langle\lambda+\rho,\alpha^\vee\rangle\alpha$.

## In this chapter

- [4.1. Simple Submodules of Verma Modules](#book-4-1)
- [4.2. Homomorphisms Between Verma Modules](#book-4-2)
- [4.3. Special Case: Dominant Integral Weights](#book-4-3)
- [4.4. Simplicity Criterion: Integral Case](#book-4-4)
- [4.5. Existence of Embeddings: Preliminaries](#book-4-5)
- [4.6. Existence of Embeddings: Integral Case](#book-4-6)
- [4.7. Existence of Embeddings: General Case](#book-4-7)
- [4.8. Simplicity Criterion: General Case](#book-4-8)
- [4.9. Blocks of O Revisited](#book-4-9)
- [4.10. Example: Antidominant Projectives](#book-4-10)
- [4.11. Application to $\mathfrak{sl}_3(\mathbb C)$](#book-4-11)
- [4.12. Shapovalov Elements](#book-4-12)
- [4.13. Proof of Shapovalov’s Theorem](#book-4-13)
- [4.14. A Look Back at Verma’s Thesis](#book-4-14)

**Suggested reading order**

[The simple socle of a Verma module](chapter-4.md#stmt-verma_socle) · [Nonzero Verma maps are injective](chapter-4.md#stmt-verma_nonzero_maps_injective) · [Uniqueness up to a scalar](chapter-4.md#stmt-hom_dimension) · [Embedding along an integral root](chapter-4.md#stmt-root_embedding) · [Identifying the actual blocks](chapter-4.md#stmt-actual_blocks) · [A uniform Shapovalov element](chapter-4.md#stmt-uniform_element) · [Infinitely many submodules in type D4](chapter-4.md#stmt-d4_counterexample)

**Reading the Lean files**

Several interfaces are useful here. A concrete map can be tested for injectivity, existence of a nonzero map is expressed by the embedding predicate, and a uniform Shapovalov element records a whole root wall. The two forms of the construction are reused separately in the determinant argument.

[Verso source](../blueprint/BGGBlueprint/Chapter4.lean)

<a id="book-4-1"></a>

## 4.1. Simple Submodules of Verma Modules

Humphreys, p. 74 · [Verso source](../blueprint/BGGBlueprint/Chapter4.lean#L73)

<a id="stmt-essential_principal"></a>

### Essential principal ideals

*Lemma*

Let $R$ be left noetherian and suppose right multiplication by $x$ is injective. The left ideal $Rx$ meets every nonzero left ideal. In particular any two nonzero left ideals of a left noetherian domain meet nontrivially.

**Lean declarations**

- [`BGG.Enveloping.principal_essential`](../BGG/Enveloping/EssentialPrincipalIdeal.lean#L9)
- [`BGG.Enveloping.left_submodule_inf_ne_bot`](../BGG/Enveloping/NoetherianIntersection.lean#L11)

<a id="proof-essential_principal"></a>

**Proof**

If $J\cap Rx=0$, the map $(a,b)\mapsto a+bx$ embeds $J\oplus R$ into $R$. Iterating the embedding gives independent copies of $J$ in the regular module. If $J$ were nonzero the increasing sequence of finite partial sums would contradict noetherianity. For the last assertion choose any nonzero $x$ in the other ideal.

<a id="stmt-verma_socle"></a>

### The simple socle of a Verma module

*Theorem*

The socle of $M(\lambda)$ is simple. It is contained in every nonzero submodule.

**Lean declarations**

- [`BGG.Verma.submodule_inf_ne_bot`](../BGG/Verma/Socle.lean#L43)
- [`BGG.Verma.exists_least_simple_submodule`](../BGG/Verma/Socle.lean#L56)

Statement dependencies · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-verma_socle"></a>

**Proof**

Choose a simple submodule by the descending chain condition. Under the negative PBW coordinates it and every other nonzero submodule are nonzero left ideals of $U^-$. Their intersection is nonzero and so contains the entire simple submodule.

Proof dependencies · [A free module over the negative part](chapter-1.md#stmt-verma_negative_realization) · [No zero divisors in the enveloping algebra](chapter-0.md#stmt-pbw_domain) · [Left noetherianity](chapter-0.md#stmt-pbw_noetherian) · [Essential principal ideals](chapter-4.md#stmt-essential_principal) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length)

<a id="stmt-nondegenerate_submodule"></a>

### A nondegenerate submodule is the socle

*Corollary*

If a nonzero submodule $X\subseteq M(\lambda)$ admits a nondegenerate contravariant form, then $X$ is this simple socle.

**Lean declarations**

- [`BGG.Verma.submodule_simple_of_nondegenerate`](../BGG/Verma/SocleIdentification.lean#L82)
- [`BGG.Verma.injective_of_surjective_from_verma_submodule`](../BGG/Verma/SocleIdentification.lean#L42)

Statement dependencies · [Contravariant forms](chapter-3.md#stmt-contravariant_form) · [The simple socle of a Verma module](chapter-4.md#stmt-verma_socle)

<a id="proof-nondegenerate_submodule"></a>

**Proof**

The form pairs $X$ with the simple socle, yielding a nonzero map to its restricted dual. Thus $X$ surjects onto a simple Verma module by Section 4.2. Such a map is injective. Indeed, if a nonzero kernel vector and a vector with nonzero image are written in negative PBW coordinates, a common nonzero left multiple of those coordinates would give a nonzero negative operator killing a nonzero vector in a free rank-one module over a domain. This is impossible.

Proof dependencies · [The socle is a simple Verma module](chapter-4.md#stmt-simple_socle_verma) · [Common left multiples](appendix-a.md#stmt-common_left_multiple) · [Simple modules are self-dual](chapter-3.md#stmt-duality_simple)

[Back to the top](#top)

<a id="book-4-2"></a>

## 4.2. Homomorphisms Between Verma Modules

Humphreys, p. 75 · [Verso source](../blueprint/BGGBlueprint/Chapter4.lean#L103)

<a id="stmt-linkage_embedding"></a>

### Linkage forced by an embedding

*Definition*

Write $M(\mu)\hookrightarrow M(\lambda)$ when there exists an injective $U(\mathfrak g)$-linear map between these actual Verma modules.

**Lean declarations**

- [`BGG.Verma.Embeds`](../BGG/Verma/IntegralReflection.lean#L16)

<a id="stmt-verma_nonzero_maps_injective"></a>

### Nonzero Verma maps are injective

*Theorem*

Every nonzero $U(\mathfrak g)$-linear map
$M(\nu)\to M(\lambda)$ is injective.

**Lean declarations**

- [`BGG.Verma.hom_injective`](../BGG/Verma/Hom.lean#L39)

Statement dependencies · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-verma_nonzero_maps_injective"></a>

**Proof**

Such a map is determined by the image of $v_\nu$. Nonvanishing means
that this image is nonzero. In negative PBW coordinates, write it as
$u v_\lambda$ with $u\ne0$ in $U(\mathfrak n^-)$.
The map sends $a v_\nu$ to $a u v_\lambda$. Since
$U(\mathfrak n^-)$ has no zero divisors, $au=0$ implies $a=0$.
The negative realizations of source and target now give injectivity.

Proof dependencies · [A free module over the negative part](chapter-1.md#stmt-verma_negative_realization) · [No zero divisors in the enveloping algebra](chapter-0.md#stmt-pbw_domain)

<a id="stmt-hom_dimension"></a>

### Uniqueness up to a scalar

*Theorem*

The dimension of $\operatorname{Hom}(M(\mu),M(\lambda))$ is at most one. Two nonzero maps have the same image.

**Lean declarations**

- [`BGG.Verma.hom_eq_scalar_of_ne_zero`](../BGG/Verma/HomDimension.lean#L19)
- [`BGG.Verma.finrank_hom_le_one`](../BGG/Verma/HomDimension.lean#L67)
- [`BGG.Verma.range_eq_of_verma_homs`](../BGG/Verma/VermaSubmoduleFiniteness.lean#L32)

Statement dependencies · [Linkage forced by an embedding](chapter-4.md#stmt-linkage_embedding)

<a id="proof-hom_dimension"></a>

**Proof**

Both maps carry the simple socle of the source isomorphically to the simple socle of the target. Their restrictions are proportional since a simple highest-weight module has scalar endomorphisms. Subtract the corresponding multiple. The difference has a nonzero kernel, so it must vanish.

Proof dependencies · [The simple socle of a Verma module](chapter-4.md#stmt-verma_socle) · [Nonzero Verma maps are injective](chapter-4.md#stmt-verma_nonzero_maps_injective) · [Classification of simple objects](chapter-1.md#stmt-simple_classification)

<a id="stmt-simple_socle_verma"></a>

### The socle is a simple Verma module

*Corollary*

The simple submodule of $M(\lambda)$ is itself a Verma module.

**Lean declarations**

- [`BGG.Verma.simple_submodule_is_verma`](../BGG/Verma/SocleIdentification.lean#L27)

Statement dependencies · [The simple socle of a Verma module](chapter-4.md#stmt-verma_socle)

<a id="proof-simple_socle_verma"></a>

**Proof**

A maximal vector in the simple submodule gives a surjection from a Verma module. Compose with inclusion in $M(\lambda)$. This nonzero map is injective, so the surjection is an isomorphism.

Proof dependencies · [Classification of simple objects](chapter-1.md#stmt-simple_classification) · [Nonzero Verma maps are injective](chapter-4.md#stmt-verma_nonzero_maps_injective)

[Back to the top](#top)

<a id="book-4-3"></a>

## 4.3. Special Case: Dominant Integral Weights

Humphreys, p. 76 · [Verso source](../blueprint/BGGBlueprint/Chapter4.lean#L143)

<a id="stmt-reduced_embeddings"></a>

### Embeddings along a reduced word

*Theorem*

Suppose $\lambda+\rho\in P^+$. Along a reduced expression $w=s_{i_m}\cdots s_{i_1}$, the weights $\lambda_j=s_{i_j}\cdots s_{i_1}\cdot\lambda$ give a chain

$$
M(w\cdot\lambda)\hookrightarrow M(\lambda_{m-1})\hookrightarrow\cdots\hookrightarrow M(\lambda).
$$

Each inclusion is proper when $\lambda$ itself is dominant integral.

**Lean declarations**

- [`BGG.Verma.ShiftedDominantEmbeddings.reduced_step_coroot`](../BGG/Verma/ShiftedDominantEmbeddings.lean#L65)
- [`BGG.Verma.ShiftedDominantEmbeddings.reduced_step_embeds`](../BGG/Verma/ShiftedDominantEmbeddings.lean#L77)
- [`BGG.Verma.ShiftedDominantEmbeddings.reduced_word_embeds`](../BGG/Verma/ShiftedDominantEmbeddings.lean#L91)
- [`BGG.Verma.ShiftedDominantEmbeddings.reduced_step_proper`](../BGG/Verma/ShiftedDominantEmbeddings.lean#L109)

Statement dependencies · [The shifted Weyl action](chapter-1.md#stmt-dot_action) · [Length and reduced expressions](chapter-0.md#stmt-weyl_length)

<a id="proof-reduced_embeddings"></a>

**Proof**

At each step the inverse prefix sends the next simple root to a positive root. The shifted coroot value is the pairing of $\lambda+\rho$ with the corresponding positive coroot. If it is zero, the label is unchanged. For a positive value the singular power gives the embedding. All these pairings are positive when $\lambda$ is dominant integral, and distinct top weights rule out a surjective embedding.

Proof dependencies · [Descent and strong exchange](chapter-0.md#stmt-weyl_descent) · [A singular power of the highest vector](chapter-1.md#stmt-singular_power) · [Nonzero Verma maps are injective](chapter-4.md#stmt-verma_nonzero_maps_injective)

<a id="stmt-longest_socle"></a>

### The longest element and the socle

*Corollary*

For $\lambda+\rho\in P^+$ the simple socle of $M(\lambda)$ is $M(w_0\cdot\lambda)$.

**Lean declarations**

- [`BGG.Verma.ShiftedDominantEmbeddings.longest_socle`](../BGG/Verma/ShiftedDominantEmbeddings.lean#L148)
- [`BGG.Verma.ShiftedDominantEmbeddings.longest_antidominant`](../BGG/Verma/ShiftedDominantEmbeddings.lean#L123)

Statement dependencies · [Embeddings along a reduced word](chapter-4.md#stmt-reduced_embeddings)

<a id="proof-longest_socle"></a>

**Proof**

The longest element takes every positive root to a negative root, so the resulting label is antidominant. Its Verma is simple. The preceding theorem embeds it and the socle is unique.

Proof dependencies · [Extremal labels in each joint fiber](chapter-3.md#stmt-orbit_extrema) · [Integral dot orbits](chapter-3.md#stmt-integral_orbit) · [The simple socle of a Verma module](chapter-4.md#stmt-verma_socle)

In type $A_2$ put $s=s_\alpha$, $t=s_\beta$ and $\gamma=\alpha+\beta$. Starting at $s\cdot\lambda$ the desired next reflection can be $s_\gamma$, giving $st\cdot\lambda$ since $s_\gamma s=st$. For a regular label no simple reflection performs this move in one step. Section 4.6 returns to this example.

[Back to the top](#top)

<a id="book-4-4"></a>

## 4.4. Simplicity Criterion: Integral Case

Humphreys, p. 77 · [Verso source](../blueprint/BGGBlueprint/Chapter4.lean#L171)

<a id="stmt-integral_simplicity"></a>

### Simplicity in the integral case

*Theorem*

At an integral highest weight $\lambda$, $M(\lambda)$ is simple exactly when every simple coroot has nonpositive shifted value.

**Lean declarations**

- [`BGG.Verma.simple_of_dot_minimal`](../BGG/Verma/OrbitSimplicity.lean#L18)
- [`BGG.Weight.antidominant_iff_simple_nonpos`](../BGG/Weight/IntegralSimpleSigns.lean#L85)
- [`BGG.Verma.not_simple_of_positive_wall`](../BGG/Verma/SimplicityCriterion.lean#L37)

Statement dependencies · [Antidominance](chapter-3.md#stmt-antidominance)

<a id="proof-integral_simplicity"></a>

**Proof**

If a shifted simple coroot value is positive, the corresponding singular power generates a proper nonzero submodule. If all values are nonpositive the label is least in its orbit and no lower composition factor is possible.

Proof dependencies · [Extremal labels in each joint fiber](chapter-3.md#stmt-orbit_extrema) · [A singular power of the highest vector](chapter-1.md#stmt-singular_power) · [Integral dot orbits](chapter-3.md#stmt-integral_orbit)

<a id="stmt-integral_projective_socle"></a>

### The socle of an integral projective

*Corollary*

For integral antidominant $a$, every simple summand of the socle of $P(w\cdot a)$ is isomorphic to $L(a)$. The socle is a finite nonzero direct sum of these copies.

**Lean declarations**

- [`BGG.ProjectiveAntidominantSocle.integral_socle_direct_sum`](../BGG/CategoryO/ProjectiveSocleSum.lean#L72)

Statement dependencies · [Simplicity in the integral case](chapter-4.md#stmt-integral_simplicity) · [Covers of simple objects](chapter-3.md#stmt-proj_simple_cover)

<a id="proof-integral_projective_socle"></a>

**Proof**

A simple submodule meets a first nonzero stage of a Verma flag, and hence embeds in its quotient by the preceding stage. This identifies the simple as a simple Verma in the same integral central character. Only the antidominant label can occur. Finite length gives existence and finiteness of the sum.

Proof dependencies · [Standard filtrations of projectives](chapter-3.md#stmt-proj_all_flags) · [The socle is a simple Verma module](chapter-4.md#stmt-simple_socle_verma) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length)

[Back to the top](#top)

<a id="book-4-5"></a>

## 4.5. Existence of Embeddings: Preliminaries

Humphreys, p. 78 · [Verso source](../blueprint/BGGBlueprint/Chapter4.lean#L193)

<a id="stmt-nilpotent_ore"></a>

### Nilpotent commutators and common multiples

*Lemma*

For a nilpotent Lie algebra $\mathfrak a$, $x\in\mathfrak a$, $u\in U(\mathfrak a)$ and $n\geq0$, there exist $t\geq n$ and $v\in U(\mathfrak a)$ with $x^tu=vx^n$.

**Lean declarations**

- [`BGG.Enveloping.nilpotent_ore`](../BGG/Enveloping/NilpotentOre.lean#L153)
- [`BGG.Enveloping.pow_mul_right_divisible_of_inner_ad`](../BGG/Enveloping/NilpotentOre.lean#L91)

<a id="proof-nilpotent_ore"></a>

**Proof**

The adjoint action of $x$ kills each Lie generator after finitely many iterations. The product rule for derivations extends this local nilpotence to $u$. If $(\operatorname{ad}x)^q u=0$, expand $x^tu$ with $t\geq n+q$. Every surviving summand has at least $n$ copies of $x$ on the right.

Proof dependencies · [The lowering-power commutator](chapter-2.md#stmt-power_commutator)

<a id="stmt-reflection_transfer"></a>

### Transport across a simple reflection

*Theorem*

Let $s=s_i$ and suppose $n=(\lambda+\rho)(h_i)\in\mathbb Z$. Given embeddings $M(s\cdot\mu)\hookrightarrow M(\mu)\hookrightarrow M(\lambda)$, one has

$$
\begin{aligned}
n\leq0&\ \Longrightarrow\ M(\lambda)\hookrightarrow M(s\cdot\lambda),\\
n>0&\ \Longrightarrow\ M(s\cdot\mu)\hookrightarrow M(s\cdot\lambda)\hookrightarrow M(\lambda).
\end{aligned}
$$

**Lean declarations**

- [`BGG.Verma.reflection_dichotomy`](../BGG/Verma/ReflectionDichotomy.lean#L36)
- [`BGG.Verma.exists_reflection_transfer`](../BGG/Verma/ReflectionTransfer.lean#L119)
- [`BGG.Verma.embeds_simpleDot_transfer`](../BGG/Verma/IntegralReflection.lean#L178)

Statement dependencies · [Linkage forced by an embedding](chapter-4.md#stmt-linkage_embedding) · [The shifted Weyl action](chapter-1.md#stmt-dot_action)

<a id="proof-reflection_transfer"></a>

**Proof**

The first embedding condition forces $m=(\mu+\rho)(h_i)$ to be a nonnegative integer by the root order. The nonpositive target case follows immediately by reversing the reflection. In the positive case write the image of the second generator as $uv_\lambda$. A large power of $f_i$ moves this vector into $U^- f_i^n v_\lambda$. Apply $e_i$ repeatedly to descend to the $m$th power. The intervening raising coefficients do not vanish because the first possible stop is precisely $m$. The resulting singular vector therefore belongs to the reflected target, as required. The case $m=0$ gives the same conclusion for the original vector.

Proof dependencies · [Embedding below a simple wall](chapter-1.md#stmt-linkage_simple_positive) · [Embedding on the opposite side](chapter-1.md#stmt-linkage_simple_negative) · [Nilpotent commutators and common multiples](chapter-4.md#stmt-nilpotent_ore) · [Primitivity of a root](chapter-4.md#stmt-root_primitivity)

[Back to the top](#top)

<a id="book-4-6"></a>

## 4.6. Existence of Embeddings: Integral Case

Humphreys, p. 79 · [Verso source](../blueprint/BGGBlueprint/Chapter4.lean#L220)

<a id="stmt-integral_root_embedding"></a>

### Embeddings for integral labels

*Theorem*

Suppose $\lambda$ is integral and $\alpha$ is a positive root. If $s_\alpha\cdot\lambda\leq\lambda$, then $M(s_\alpha\cdot\lambda)\hookrightarrow M(\lambda)$.

**Lean declarations**

- [`BGG.Verma.embeds_integral_root_pair`](../BGG/Verma/IntegralRootEmbedding.lean#L129)
- [`BGG.Verma.embeds_positive_root_of_weightLE`](../BGG/Verma/IntegralRootEmbedding.lean#L285)

Statement dependencies · [Linkage forced by an embedding](chapter-4.md#stmt-linkage_embedding) · [Root order on weights](chapter-0.md#stmt-weight_order)

<a id="proof-integral_root_embedding"></a>

**Proof**

Induct upwards on the source $\mu=s_\alpha\cdot\lambda$ in its finite dot orbit. Equality gives the identity. If the source is already maximal, the assumed order forces equality. Otherwise choose a simple reflection $s_i$ increasing $\mu$. If $\alpha=\alpha_i$ the singular power suffices. In the remaining case $s_i\alpha$ is positive and the transformed difference is the same nonnegative multiple of that root. Apply the induction hypothesis to the higher source. If the transformed target lies below $\lambda$, compose the inclusions. If it lies above, use reflection transfer to return to the original pair.

Proof dependencies · [Transport across a simple reflection](chapter-4.md#stmt-reflection_transfer) · [Simple reflections and positivity](chapter-0.md#stmt-simple_positivity) · [Embeddings along a reduced word](chapter-4.md#stmt-reduced_embeddings)

<a id="stmt-nonsimple_a2"></a>

### A nonsimple reflection in type A2

*Corollary*

In the example of Section 4.3 both $M(s\cdot\lambda)$ and $M(t\cdot\lambda)$ contain the Verma labelled by $st\cdot\lambda$. For dominant integral $\lambda$, the inclusion through the first label is not a single simple-reflection step.

**Lean declarations**

- [`BGG.Examples.Sl3.nonsimple_embedding_through_alpha`](../BGG/Examples/Sl3/NonSimpleRootExample.lean#L55)
- [`BGG.Examples.Sl3.embedding_chain_through_beta`](../BGG/Examples/Sl3/NonSimpleRootExample.lean#L67)
- [`BGG.Examples.Sl3.no_simple_step_through_alpha`](../BGG/Examples/Sl3/NonSimpleRootExample.lean#L76)

Statement dependencies · [Embeddings for integral labels](chapter-4.md#stmt-integral_root_embedding)

<a id="proof-nonsimple_a2"></a>

**Proof**

The shifted $\gamma$-pairing at $s\cdot\lambda$ is the shifted $\beta$-pairing at $\lambda$ and is positive. Use the root embedding theorem with $\gamma$. The route through $t$ consists of simple steps. Regularity makes the labels distinct, and $s_\gamma$ is neither simple reflection.

[Back to the top](#top)

<a id="book-4-7"></a>

## 4.7. Existence of Embeddings: General Case

Humphreys, p. 81 · [Verso source](../blueprint/BGGBlueprint/Chapter4.lean#L242)

<a id="stmt-root_primitivity"></a>

### Primitivity of a root

*Lemma*

If $c\alpha\in Q$ for a root $\alpha$ and $c\in k$, then $c$ is integral. For $\alpha>0$ the condition $s_\alpha\cdot\lambda\leq\lambda$ therefore forces $(\lambda+\rho)(h_\alpha)\in\mathbb N$, even when $\lambda$ has nonintegral coordinates.

**Lean declarations**

- [`BGG.Verma.lattice_coordinate`](../BGG/Verma/RootOrderEmbedding.lean#L25)
- [`BGG.Verma.primitive_root`](../BGG/Verma/RootOrderEmbedding.lean#L52)
- [`BGG.Verma.wall_of_reflection_le`](../BGG/Verma/RootOrderEmbedding.lean#L76)

Statement dependencies · [Root and weight lattices](chapter-0.md#stmt-integral_lattice) · [Root order on weights](chapter-0.md#stmt-weight_order)

<a id="proof-root_primitivity"></a>

**Proof**

For a simple root read its own coordinate in the simple-root basis. All root-lattice coordinates are integers. Transport the assertion through reflections, which preserve the lattice and carry every root to a simple root after a suitable sequence. In the order comparison the difference is a scalar multiple of a positive root. A negative scalar would give the reverse inequality as well and hence equality, which forces the scalar to vanish.

<a id="stmt-raising_matrix"></a>

### A polynomial matrix for raising operators

*Lemma*

Fix a deficit $\nu$. In PBW coordinates the simultaneous action of the simple raising operators on $M(\lambda)_{\lambda-\nu}$ is represented by a finite matrix with polynomial entries in $\lambda$. An embedding of $M(\lambda-\nu)$ exists exactly when its specialized kernel is nonzero.

**Lean declarations**

- [`BGG.Verma.raisingMatrix`](../BGG/Verma/RaisingMatrix.lean#L88)
- [`BGG.Verma.raisingMatrix_kernel_iff`](../BGG/Verma/RaisingMatrix.lean#L118)
- [`BGG.Verma.raisingMatrix_kernel_of_embeds`](../BGG/Verma/RootEmbeddingDensity.lean#L36)
- [`BGG.Verma.embeds_of_raisingMatrix_kernel`](../BGG/Verma/RootEmbeddingDensity.lean#L68)

Statement dependencies · [A PBW basis in each weight](chapter-1.md#stmt-verma_weight_basis)

<a id="proof-raising_matrix"></a>

**Proof**

Move each raising generator through a negative word and keep the surviving Cartan factors as polynomial variables. Their evaluation gives the action on the chosen weight space. Finitely many words occur at each fixed deficit and there are finitely many simple roots. A nonzero kernel vector is a maximal vector. Conversely a Verma embedding sends the highest vector into this kernel.

Proof dependencies · [Its universal property](chapter-1.md#stmt-verma_universal_property) · [Nonzero Verma maps are injective](chapter-4.md#stmt-verma_nonzero_maps_injective)

<a id="stmt-root_embedding"></a>

### Embedding along an integral root

*Theorem*

For any positive root $\alpha$ and any weight $\lambda$,

$$
M(s_\alpha\cdot\lambda)\hookrightarrow M(\lambda)
\quad\Longleftrightarrow\quad s_\alpha\cdot\lambda\leq\lambda .
$$

**Lean declarations**

- [`BGG.Verma.polynomial_matrix_kernel_on_root_wall`](../BGG/Verma/RootWallDensity.lean#L141)
- [`BGG.Verma.embeds_positive_root`](../BGG/Verma/RootEmbeddingDensity.lean#L91)
- [`BGG.Verma.reflected_embedding_iff`](../BGG/Verma/ReflectionDichotomy.lean#L32)

Statement dependencies · [Linkage forced by an embedding](chapter-4.md#stmt-linkage_embedding)

<a id="proof-root_embedding"></a>

**Proof**

An embedding implies the weight inequality. Conversely set $r=(\lambda+\rho)(h_\alpha)\in\mathbb N$. For $r=0$ take the identity. For fixed $r>0$ the existence of a kernel on the wall is expressed by vanishing of maximal minors of the raising matrix at deficit $r\alpha$. The integral points on the wall are Zariski dense. Indeed, move the root to a simple root, fix its coordinate, and vary the other integral coordinates independently. The integral case makes all these minors vanish, so they vanish on the entire wall. This proves existence with no global integrality assumption.

Proof dependencies · [Embeddings for integral labels](chapter-4.md#stmt-integral_root_embedding) · [Primitivity of a root](chapter-4.md#stmt-root_primitivity) · [A polynomial matrix for raising operators](chapter-4.md#stmt-raising_matrix)

<a id="stmt-integral_dominant_embeddings"></a>

### Embedding into a shifted dominant standard

*Theorem*

If $\lambda$ is shifted dominant and $w\in W_{[\lambda]}$, then

$$
M(w\mathbin{\cdot}\lambda)\hookrightarrow M(\lambda).
$$

**Lean declarations**

- [`BGG.Verma.embeds_dominant_rootCosetStabilizer_orbit`](../BGG/Verma/DominantRootCoset.lean#L16)
- [`BGG.Verma.embeds_dominant_rootCoset_orbit`](../BGG/Verma/DominantRootCoset.lean#L26)

Statement dependencies · [Shifted dominance](chapter-3.md#stmt-integral_shifted_dominance) · [The root-coset stabilizer](chapter-3.md#stmt-integral_coset_stabilizer) · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-integral_dominant_embeddings"></a>

**Proof**

Use the stabilizer equality and the shift lemma to regard $w$ as an element
of the integral reflection group for $\lambda+\rho$. Shifted dominance
makes all its positive integral-root coroot values nonnegative integers.
The dominant integral-subsystem argument expresses the orbit descent as
a chain of positive integral reflection steps. Each step gives a Verma
embedding, and their composite gives the asserted map. The stabilizer equality and shift lemma of Section 3.4 identify the unshifted coset
stabilizer with the shifted integral reflection group used in this argument.

Proof dependencies · [Integral reflections generate the stabilizer](chapter-3.md#stmt-integral_stabilizer_theorem) · [Adding the Weyl vector preserves the subgroup](chapter-3.md#stmt-integral_rho_shift) · [A chain gives an embedding](chapter-5.md#stmt-linkage_embeds)

[Back to the top](#top)

<a id="book-4-8"></a>

## 4.8. Simplicity Criterion: General Case

Humphreys, p. 82 · [Verso source](../blueprint/BGGBlueprint/Chapter4.lean#L290)

<a id="stmt-simple_verma"></a>

### The general simplicity criterion

*Theorem*

For any highest weight $\lambda$, the Verma module $M(\lambda)$ is simple exactly when $\lambda$ is antidominant. In a nonempty simultaneous central and root-coset fiber exactly one label gives a simple Verma.

**Lean declarations**

- [`BGG.Verma.simple_iff_no_positive_wall`](../BGG/Verma/SimplicityCriterion.lean#L56)
- [`BGG.Verma.existsUnique_simple_in_joint_fiber`](../BGG/Verma/RootCosetSocle.lean#L138)

Statement dependencies · [Antidominance](chapter-3.md#stmt-antidominance)

<a id="proof-simple_verma"></a>

**Proof**

A strictly positive integral shifted pairing gives a proper Verma embedding. In the absence of such a pairing the label is the least one in its integral orbit. Every composition factor is in that orbit and below the label. The top occurs once, leaving a simple module.

Proof dependencies · [Embedding along an integral root](chapter-4.md#stmt-root_embedding) · [Extremal labels in each joint fiber](chapter-3.md#stmt-orbit_extrema) · [Central characters and dot orbits](chapter-1.md#stmt-center_character_orbits) · [Splitting into root-lattice cosets](chapter-1.md#stmt-coset_decomposition)

<a id="stmt-projective_socle"></a>

### A projective has isotypic socle

*Corollary*

For antidominant $a$ and $\mu\in W_{[a]}\cdot a$, the socle of $P(\mu)$ is a nonempty finite direct sum of copies of $L(a)$. Thus $P(\mu)\simeq DP(\mu)$ implies $\mu=a$.

**Lean declarations**

- [`BGG.ProjectiveAntidominantSocle.socle_direct_sum`](../BGG/CategoryO/ProjectiveSocleSum.lean#L47)
- [`BGG.ProjectiveSelfDualConverse.antidominant_of_self_dual`](../BGG/CategoryO/ProjectiveSelfDualConverse.lean#L26)

Statement dependencies · [The general simplicity criterion](chapter-4.md#stmt-simple_verma)

<a id="proof-projective_socle"></a>

**Proof**

Every flag label lies in the same central character and root coset as $\mu$. A simple submodule embeds into some Verma factor, whose unique simple submodule must be the one labelled by $a$. Dualizing the head of a self-dual projective produces a socle copy of $L(\mu)$, so $\mu=a$. Section 7.16 gives the converse.

Proof dependencies · [Standard filtrations of projectives](chapter-3.md#stmt-proj_all_flags) · [The kernel of a cover onto a standard](chapter-3.md#stmt-cover_flag_shape) · [The socle is a simple Verma module](chapter-4.md#stmt-simple_socle_verma) · [Injective hulls by duality](chapter-3.md#stmt-injective_hulls)

<a id="stmt-stroppel_socle"></a>

### Stroppel’s socle multiplicity formula

*Theorem*

Suppose in addition that $a$ is integral. Let $d$ be the shifted dominant label in the orbit. Then

$$
\operatorname{Soc} P(\mu)\simeq L(a)^{\oplus r},\qquad
r=(P(\mu):M(d))=[M(d):L(\mu)] .
$$

[Proof in §E.5](appendix-e.md#proof-stroppel_socle)

**Lean declarations**

- [`BGG.SocleCount.multiplicity`](../BGG/CategoryO/StroppelSocle.lean#L76)
- [`BGG.SocleCount.stroppel`](../BGG/CategoryO/StroppelSocle.lean#L95)

Statement dependencies · [A projective has isotypic socle](chapter-4.md#stmt-projective_socle) · [BGG reciprocity](chapter-3.md#stmt-proj_reciprocity)

This refinement is cited in the discussion of Section 4.8. The argument in [Appendix E](appendix-e.md#top) computes the number of copies by extending maps from the simple socle of a dominant Verma.

[Back to the top](#top)

<a id="book-4-9"></a>

## 4.9. Blocks of O Revisited

Humphreys, p. 83 · [Verso source](../blueprint/BGGBlueprint/Chapter4.lean#L321)

<a id="stmt-actual_blocks"></a>

### Identifying the actual blocks

*Theorem*

Two simple labels $\lambda,\mu$ are in the same block if and only if

$$
\chi_\lambda=\chi_\mu\quad\text{and}\quad\lambda-\mu\in Q.
$$

Equivalently, $\lambda\in W_{[\mu]}\cdot\mu$. The blocks are parametrized by antidominant weights.

**Lean declarations**

- [`BGG.ExtOneBlockLinkage.linked_iff_central_and_coset`](../BGG/CategoryO/ExtOneBlockLinkage.lean#L72)
- [`BGG.ExtOneBlockLinkage.existsUnique_antidominant`](../BGG/CategoryO/ExtOneBlockLinkage.lean#L93)
- [`BGG.Verma.central_and_coset_eq_iff_stabilizer_dot`](../BGG/Verma/RootCosetSocle.lean#L35)

Statement dependencies · [Blocks from chains of extensions](chapter-1.md#stmt-extension_linkage)

<a id="proof-actual_blocks"></a>

**Proof**

Different simultaneous summands split extensions, which proves necessity. For sufficiency, both Verma modules have the same simple socle. Each Verma is indecomposable and connects its head to that socle. This connects the two heads through a common label. The orbit description follows from the affine identity for the dot action, and each orbit has one least label.

Proof dependencies · [The simultaneous central and coset decomposition](chapter-1.md#stmt-joint_decomposition) · [The socle is a simple Verma module](chapter-4.md#stmt-simple_socle_verma) · [The general simplicity criterion](chapter-4.md#stmt-simple_verma) · [Extremal labels in each joint fiber](chapter-3.md#stmt-orbit_extrema)

<a id="stmt-block_orthogonality"></a>

### Orthogonality of distinct blocks

*Corollary*

Distinct block summands are orthogonal for any contravariant form. The restriction of a nondegenerate form to each block summand is nondegenerate.

**Lean declarations**

- [`BGG.ContravariantForm.block_orthogonal`](../BGG/CategoryO/BlockOrthogonality.lean#L46)
- [`BGG.ContravariantForm.coset_orthogonal`](../BGG/CategoryO/BlockOrthogonality.lean#L30)
- [`BGG.ContravariantForm.block_restriction_nondegenerate`](../BGG/CategoryO/BlockOrthogonality.lean#L52)

Statement dependencies · [Identifying the actual blocks](chapter-4.md#stmt-actual_blocks) · [Contravariant forms](chapter-3.md#stmt-contravariant_form)

<a id="proof-block_orthogonality"></a>

**Proof**

Different central characters are already orthogonal. For equal central characters in distinct blocks no two vectors in the respective weight decompositions have the same weight. Orthogonality therefore holds term by term. A vector in the radical of a restriction is consequently orthogonal to the entire object.

Proof dependencies · [Weight and central orthogonality](chapter-3.md#stmt-contravariant_orthogonality)

[Back to the top](#top)

<a id="book-4-10"></a>

## 4.10. Example: Antidominant Projectives

Humphreys, p. 84 · [Verso source](../blueprint/BGGBlueprint/Chapter4.lean#L347)

Assume $d+\rho\in P^+$ and put $a=w_0\cdot d$. The shifted dominant label $d$ and the antidominant label $a$ can have nontrivial stabilizer. In counting the standard factors we count distinct weights, even when several Weyl elements give the same one.

<a id="stmt-integral_big_projective"></a>

### The large integral projective

*Theorem*

The projective cover $P(a)$ is self-dual and is an injective hull of $L(a)$. Each distinct $M(w\cdot d)$ occurs exactly once in a standard flag of $P(a)$, and there are no other factors. In particular $[M(w\cdot d):L(a)]=1$.

**Lean declarations**

- [`BGG.Verma.antidominantIntegral_projective_flag`](../BGG/Verma/AntidominantIntegralFlag.lean#L77)
- [`BGG.Verma.antidominantIntegral_multiplicity_eq_one`](../BGG/Verma/AntidominantIntegralFlag.lean#L53)
- [`BGG.AntidominantProjectiveDuality.self_dual_of_integral_antidominant`](../BGG/CategoryO/AntidominantProjectiveDuality.lean#L105)

Statement dependencies · [Simplicity in the integral case](chapter-4.md#stmt-integral_simplicity) · [Covers of simple objects](chapter-3.md#stmt-proj_simple_cover)

<a id="proof-integral_big_projective"></a>

**Proof**

Start at $M(-\rho)$, which is simple, projective and self-dual. Tensor with $L(d+\rho)$ and keep the generalized central summand of $d$. The surviving factors are precisely the translates of the extremal weights of the finite module, each of multiplicity one. The lowest extremal weight supplies a quotient $M(a)=L(a)$. Projectivity splits off its cover. Every Verma factor in the block already contains $L(a)$ in its socle, so reciprocity forces the cover to use all those factors. The tensor summand equals the cover. Being a summand of an injective it is injective, and its simple socle identifies it with $Q(a)$.

Proof dependencies · [Tensoring preserves projectivity](chapter-3.md#stmt-projective_finite_tensor) · [The tensor product flag](chapter-3.md#stmt-proj_tensor_flag) · [BGG reciprocity](chapter-3.md#stmt-proj_reciprocity) · [The general simplicity criterion](chapter-4.md#stmt-simple_verma) · [Injective hulls by duality](chapter-3.md#stmt-injective_hulls)

<a id="stmt-big_end_dimension"></a>

### Dimension of its endomorphism algebra

*Corollary*

The endomorphism algebra of $P(a)$ has dimension $|W\cdot a|$. At a regular integral weight the dimension is $|W|$.

**Lean declarations**

- [`BGG.AntidominantEndomorphism.finrank_end_eq_card_orbit`](../BGG/CategoryO/AntidominantEndomorphism.lean#L64)
- [`BGG.AntidominantEndomorphism.finrank_end_regular`](../BGG/CategoryO/AntidominantEndomorphism.lean#L98)

Statement dependencies · [The large integral projective](chapter-4.md#stmt-integral_big_projective)

<a id="proof-big_end_dimension"></a>

**Proof**

Count $L(a)$ in the flag. Each of the distinct factors contributes exactly one. Apply the projective Hom formula to $P(a)$ itself.

Proof dependencies · [Measuring composition multiplicities by Hom](chapter-3.md#stmt-proj_hom_multiplicity)

[Back to the top](#top)

<a id="book-4-11"></a>

## 4.11. Application to $\mathfrak{sl}_3(\mathbb C)$

Humphreys, p. 85 · [Verso source](../blueprint/BGGBlueprint/Chapter4.lean#L371)

Take $\mathfrak g=\mathfrak{sl}_3(\mathbb C)$ with simple reflections $s,t$ and antidominant integral label $a$. The longest Weyl element has length three.

<a id="stmt-a2_short_labels"></a>

### Characters next to the bottom in type A2

*Theorem*

For a regular $a$ the two neighbors of the bottom label satisfy

$$
\operatorname{ch} L(s\cdot a)=\operatorname{ch}M(s\cdot a)-\operatorname{ch}M(a)
$$

and the analogous formula for $t$.

**Lean declarations**

- [`BGG.Examples.Sl3.simple_character_table`](../BGG/Examples/Sl3/PrincipalCharacters.lean#L51)
- [`BGG.Examples.Sl3.verma_simple_character_expansion`](../BGG/Examples/Sl3/PrincipalCharacters.lean#L20)

Statement dependencies · [The large integral projective](chapter-4.md#stmt-integral_big_projective)

<a id="proof-a2_short_labels"></a>

**Proof**

The only linked label strictly below a simple neighbor is $a$. The head occurs once and so does the socle label by the preceding theorem. Their contributions exhaust the possible factors. Section 5.4 gives the rest of the table.

Proof dependencies · [Integral central summands](chapter-1.md#stmt-integral_block) · [The general simplicity criterion](chapter-4.md#stmt-simple_verma)

<a id="stmt-a2_singular"></a>

### Singular blocks in type A2

*Theorem*

On one simple wall the orbit has three elements. Number them $a_0<a_1<a_2$ in increasing order. When $s$ fixes $a$, these are $a,t\cdot a,st\cdot a$. Interchange $s,t$ for the other wall. The matrix of $[M(a_i):L(a_j)]$ is

$$
\begin{pmatrix}1&0&0\\1&1&0\\1&1&1\end{pmatrix}.
$$

**Lean declarations**

- [`BGG.Examples.Sl3.singularMultiplicity_table`](../BGG/Examples/Sl3/SingularCharacters.lean#L115)
- [`BGG.Examples.Sl3.betaWallMultiplicity_table`](../BGG/Examples/Sl3/SingularBetaCharacters.lean#L88)
- [`BGG.Examples.Sl3.singularMultiplicity_eq_zero_off_orbit`](../BGG/Examples/Sl3/SingularCharacters.lean#L69)
- [`BGG.Examples.Sl3.betaWallMultiplicity_off_orbit`](../BGG/Examples/Sl3/SingularBetaCharacters.lean#L111)

Statement dependencies · [The large integral projective](chapter-4.md#stmt-integral_big_projective)

<a id="proof-a2_singular"></a>

**Proof**

The reflection chain embeds each lower Verma in the next. The lowest simple occurs once in each row, and every top occurs once. To read the remaining middle multiplicity in the top row, take its weight space. The deficit from the top to the middle is a positive multiple of a simple root, so its PBW multiplicity is one. The embedded middle Verma accounts for it entirely. Off the orbit the central character excludes all other factors.

Proof dependencies · [Embedding along an integral root](chapter-4.md#stmt-root_embedding)

[Back to the top](#top)

<a id="book-4-12"></a>

## 4.12. Shapovalov Elements

Humphreys, p. 86 · [Verso source](../blueprint/BGGBlueprint/Chapter4.lean#L401)

For a fixed positive root $\gamma$ and $r\in\mathbb Z_{>0}$ let $H_{\gamma,r}$ be the affine wall $(\lambda+\rho)(h_\gamma)=r$. Existence of a singular vector at each point is weaker than a common formula valid on the wall. The simplest nonsimple root shows how the Cartan coefficients enter.

<a id="stmt-a2_uniform_vector"></a>

### An explicit rank-two singular vector

*Theorem*

In type $A_2$ take $\gamma=\alpha+\beta$ and coordinates $a=\lambda(h_\alpha)$, $b=\lambda(h_\beta)$. On $H_{\gamma,1}$, given by $a+b=-1$, a singular vector is

$$
(f_\alpha f_\beta-f_\gamma h_\beta)v_\lambda.
$$

Its two scalar coefficients in the negative PBW model cannot be chosen as a fixed nonzero pair on the entire wall.

**Lean declarations**

- [`BGG.Examples.Sl3.raising_first_left`](../BGG/Examples/Sl3/RankTwoProducts.lean#L71)
- [`BGG.Examples.Sl3.raising_first_right`](../BGG/Examples/Sl3/RankTwoProducts.lean#L78)
- [`BGG.Examples.Sl3.gamma_wall_unique`](../BGG/Examples/Sl3/RankTwoWall.lean#L59)
- [`BGG.Examples.Sl3.no_fixed_coefficients`](../BGG/Examples/Sl3/RankTwoWall.lean#L82)
- [`BGG.Examples.Sl3.uniformGamma_embedding`](../BGG/Examples/Sl3/UniformGammaElement.lean#L88)

Statement dependencies · [A polynomial matrix for raising operators](chapter-4.md#stmt-raising_matrix)

<a id="proof-a2_uniform_vector"></a>

**Proof**

In the root-vector convention of the matrix model, raising $(u f_\alpha f_\beta+v f_\gamma)v_\lambda$ gives the equations $u(a+1)-v=0$ and $bu+v=0$. On the wall these have solutions $(u,-bu)$. The ordered pair $(1,0)$ works at $(-1,0)$ and $(1,1)$ at $(0,-1)$, but the two kernel lines are different. Writing $h_\beta$ to the right of $f_\gamma$ evaluates the needed coefficient before lowering.

Proof dependencies · [Commutators with powers of a lowering operator](chapter-1.md#stmt-simple_powers)

<a id="stmt-uniform_element"></a>

### A uniform Shapovalov element

*Theorem*

Write $\gamma=\sum_i a_i\alpha_i$, $D=r\sum_i a_i$ and $H=h_\gamma+\rho(h_\gamma)-r$. There is $\theta_{\gamma,r}\in U(\mathfrak b^-)_{-r\gamma}$ with

$$
[\mathfrak n^+,\theta_{\gamma,r}]\subseteq U H+U\mathfrak n^+ .
$$

In negative-then-Cartan PBW order its leading negative term is $\prod_i f_i^{r a_i}$ with coefficient one, in any chosen order of the simple factors. The remaining terms have negative degree strictly less than $D$. With this normalization the element is unique modulo $U(\mathfrak b^-)H$.

[Proof in §4.13](chapter-4.md#proof-uniform_element)

**Lean declarations**

- [`BGG.Verma.exists_normalized_shapovalov_element`](../BGG/Verma/ShapovalovElement.lean#L106)
- [`BGG.Verma.exists_normalized_shapovalov_element_prescribed_word`](../BGG/Verma/ShapovalovElementOrder.lean#L89)
- [`BGG.Verma.normalized_shapovalov_unique_mod_rootWall`](../BGG/Verma/ShapovalovElementUniqueness.lean#L113)

Statement dependencies · [The universal pairing](chapter-3.md#stmt-universal_pairing) · [A singular power of the highest vector](chapter-1.md#stmt-singular_power)

The degree bound counts negative factors. Cartan coefficients do not contribute to this degree. Sections 4.13 and 5.9 use this distinction in different ways.

[Back to the top](#top)

<a id="book-4-13"></a>

## 4.13. Proof of Shapovalov’s Theorem

Humphreys, p. 88 · [Verso source](../blueprint/BGGBlueprint/Chapter4.lean#L431)

<a id="stmt-reflection_identity"></a>

### The reflection identity

*Lemma*

If $\gamma$ is nonsimple there is a simple root $\alpha_i$ such that $p=\gamma(h_i)>0$ and $\beta=s_i\gamma$ is positive of smaller height. Suppose $(\lambda+\rho)(h_i)=-q$ with $q$ a positive integer. On the wall for $\gamma$ the reflected construction compares negative representatives by an identity of the form

$$
u_\gamma f_i^q=f_i^{q+rp}u_\beta.
$$

The representative for $\beta$ is evaluated at $s_i\cdot\lambda$.

**Lean declarations**

- [`BGG.Verma.shapovalov_root_descent`](../BGG/Verma/ShapovalovElementRootStep.lean#L16)
- [`BGG.Verma.shapovalov_reflected_parameters`](../BGG/Verma/ShapovalovElementRootStep.lean#L65)
- [`BGG.Verma.exists_shapovalov_reflection_identity`](../BGG/Verma/ShapovalovElementTransfer.lean#L36)

Statement dependencies · [Transport across a simple reflection](chapter-4.md#stmt-reflection_transfer)

<a id="proof-reflection_identity"></a>

**Proof**

The root-height descent follows by pairing $\gamma$ with itself and choosing a simple root with positive pairing. Reflection takes the $\gamma$ wall to the $\beta$ wall. The shifted simple-coroot values on the two reflected weights are $q$ and $q+rp$. Transfer gives a commuting square of embeddings. Evaluating it on the highest generator and expressing the two composites in $U^-$ gives the identity.

Proof dependencies · [A free module over the negative part](chapter-1.md#stmt-verma_negative_realization)

<a id="stmt-polynomial_transfer"></a>

### Polynomial coordinates on the wall

*Lemma*

One can choose the negative PBW coordinates of the singular vector as polynomials in the Cartan parameters on the whole wall. The highest negative symbol is the prescribed product of simple lowering operators.

**Lean declarations**

- [`BGG.Verma.enveloping_family_ad_cutoff`](../BGG/Verma/ShapovalovElementPolynomial.lean#L170)
- [`BGG.Verma.fixedRightDivision`](../BGG/Verma/ShapovalovElementPolynomial.lean#L73)
- [`BGG.Verma.quotientCoefficientPolynomial_eval`](../BGG/Verma/ShapovalovElementPolynomial.lean#L113)
- [`BGG.Verma.normalized_root_family_reflection`](../BGG/Verma/ShapovalovElementExistence.lean#L46)
- [`BGG.Verma.exists_normalized_root_family`](../BGG/Verma/ShapovalovElementExistence.lean#L171)

Statement dependencies · [The reflection identity](chapter-4.md#stmt-reflection_identity) · [A polynomial matrix for raising operators](chapter-4.md#stmt-raising_matrix)

<a id="proof-polynomial_transfer"></a>

**Proof**

For a simple root use $f_i^r$. In the induction step the smaller root has a finite list of negative coefficients. Choose a uniform cutoff for iterated $\operatorname{ad}f_i$ on them. Expand the right side of the reflection identity by the binomial commutator formula for $q$ beyond the cutoff. The binomial coefficients are polynomial in $q$, and the unbounded right power cancels, leaving only a fixed right division. This division is a linear inverse on the image of multiplication by a fixed nonzero power, extended to the full space. The transfer identity guarantees that it is being applied in its image at the required specializations.

Project to the prescribed root weight and compare leading symbols. The extra $rp$ copies of the simple generator raise the negative degree by exactly $rp$. The raising equations and the top normalization hold on the dense family of these slices. Polynomial vanishing extends both to the entire wall.

Proof dependencies · [The lowering-power commutator](chapter-2.md#stmt-power_commutator) · [Leading terms of products](appendix-a.md#stmt-leading_product)

<a id="proof-uniform_element"></a>

### Proof of [A uniform Shapovalov element](chapter-4.md#stmt-uniform_element)

Place the polynomial coefficients on the right as elements of $U(\mathfrak h)$. Subtract the prescribed leading word, retain the lower-degree part, then restore that word with coefficient one. This produces the normalized lift. Permuting the simple factors changes the word by lower-degree terms. At every wall point the positive operators kill the specialized vector. Reducing the commutators modulo $U\mathfrak n^+$, each Cartan coefficient must therefore be divisible by the linear wall equation. This proves the ideal condition.

Two normalized lifts specialize to proportional singular vectors by the Hom bound. Their identical nonzero leading term forces the proportionality scalar to be one. The difference vanishes on the wall, so each right-hand Cartan coefficient has the wall equation as a factor. Factoring it out on the right proves uniqueness modulo the stated left ideal.

Proof dependencies · [Polynomial coordinates on the wall](chapter-4.md#stmt-polynomial_transfer) · [Uniqueness up to a scalar](chapter-4.md#stmt-hom_dimension) · [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis)

[Back to the top](#top)

<a id="book-4-14"></a>

## 4.14. A Look Back at Verma’s Thesis

Humphreys, p. 90 · [Verso source](../blueprint/BGGBlueprint/Chapter4.lean#L465)

Knowing which Verma modules occur as submodules does not determine the entire submodule lattice. The distinction between maximal vectors in a module and maximal vectors that appear only after taking a quotient is essential.

<a id="stmt-finitely_generated_choices"></a>

### Finitely many sums of Verma submodules

*Lemma*

In a fixed Verma module there are finitely many distinct embedded Verma submodules. Consequently only finitely many submodules are sums of embedded Verma submodules.

**Lean declarations**

- [`BGG.Verma.finite_vermaSubmodules`](../BGG/Verma/VermaSubmoduleFiniteness.lean#L49)
- [`BGG.Verma.finite_generatedByVermaSubmodules`](../BGG/Verma/VermaSubmoduleFiniteness.lean#L73)

Statement dependencies · [Uniqueness up to a scalar](chapter-4.md#stmt-hom_dimension)

<a id="proof-finitely_generated_choices"></a>

**Proof**

Every source label lies in one finite dot orbit. The Hom bound makes the image unique for each label. There are finitely many subsets of this finite set, hence finitely many possible sums.

Proof dependencies · [Central characters and dot orbits](chapter-1.md#stmt-center_character_orbits)

<a id="stmt-d4_counterexample"></a>

### Infinitely many submodules in type D4

*Theorem*

In type $D_4$ label the central node by zero and its three neighbors by $1,2,3$. Take $\lambda+\rho$ to be the fundamental weight of the central node. Infinitely many submodules of $M(\lambda)$ are not generated by the Verma submodules they contain.

**Lean declarations**

- [`BGG.Examples.TypeD4.Diagram.highestWeight_add_rho_coroot`](../BGG/Examples/TypeD4/GeneratorActions.lean#L70)
- [`BGG.Examples.TypeD4.Diagram.primitivePlane_injective`](../BGG/Examples/TypeD4/InfiniteSubmodules.lean#L158)
- [`BGG.Examples.TypeD4.Diagram.primitivePlane_isHighest`](../BGG/Examples/TypeD4/InfiniteSubmodules.lean#L173)
- [`BGG.Examples.TypeD4.Diagram.infinite_submodules_not_generated`](../BGG/Examples/TypeD4/InfiniteSubmodules.lean#L192)

Statement dependencies · [Finitely many sums of Verma submodules](chapter-4.md#stmt-finitely_generated_choices)

<a id="proof-d4_counterexample"></a>

**Proof**

Pass to the quotient by the Verma submodule generated by $f_0v_\lambda$. Write $v_{ijk\ell}=f_i f_j f_k f_\ell v_\lambda$. In that quotient the two differences

$$
v_{2301}-v_{1203},\qquad v_{1302}-v_{1203}
$$

are maximal vectors of the same weight. Commuting the simple raisers through the words shows that the terms cancel or end in $f_0$. An ordered negative basis with $f_0$ last supplies two PBW coefficient functionals detecting these two differences independently. Each line in this plane generates a cyclic submodule with that line as its top weight space. Distinct lines give distinct inverse images upstairs. There are infinitely many such lines over $k$, while only finitely many submodules are sums of embedded Vermas.

Proof dependencies · [A PBW basis in each weight](chapter-1.md#stmt-verma_weight_basis) · [The top line and weight bound](chapter-1.md#stmt-cyclic_top)

[Back to the top](#top)

---

[← Chapter 3](chapter-3.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Chapter 5 →](chapter-5.md)
