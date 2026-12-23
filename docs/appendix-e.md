<a id="top"></a>

# Appendix E. Finite length and exchange

[← Appendix D](appendix-d.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Appendix F →](appendix-f.md)

**How do direct factors and socle copies get counted?**

Finite length controls composition factors, but it does not by itself identify a module from its character. To understand decompositions one needs information about the endomorphism rings of the summands. We give the argument for the theorem in Section 1.11 over an arbitrary ring $R$ with identity. Every module is a left module and products used as direct sums are finite.

## In this appendix

- [E.1. Fitting decomposition](#book-e-1)
- [E.2. Exchanging one factor](#book-e-2)
- [E.3. Cancelling a corner](#book-e-3)
- [E.4. Passage to category O](#book-e-4)
- [E.5. Counting the socle of an integral projective](#book-e-5)

**Suggested reading order**

[Local endomorphism rings](appendix-e.md#stmt-fitting_local) · [Matching the remaining summands](appendix-e.md#stmt-matching_families) · [Restriction into an integral projective](appendix-e.md#stmt-socle_restriction)

[Verso source](../blueprint/BGGBlueprint/AppendixE.lean)

<a id="book-e-1"></a>

## E.1. Fitting decomposition

<a id="stmt-artinian_splitting"></a>

### Fitting decomposition

*Theorem*

Every artinian module is a finite direct sum of indecomposable modules. A summand must be nonzero to count as indecomposable.

**Lean declarations**

- [`BGG.KrullSchmidt.Decomposes`](../BGG/CategoryO/KrullSchmidtExistence.lean#L18)
- [`BGG.KrullSchmidt.smaller`](../BGG/CategoryO/KrullSchmidtExistence.lean#L50)
- [`BGG.KrullSchmidt.decomposes`](../BGG/CategoryO/KrullSchmidtExistence.lean#L58)

<a id="proof-artinian_splitting"></a>

**Proof**

Induct on the submodule lattice ordered by strict inclusion. The zero module is the empty sum, and an indecomposable module gives a singleton. Otherwise there are nonzero complementary submodules. Both are proper, so we may decompose each and concatenate their families. The descending chain condition is exactly what makes this induction valid.

<a id="stmt-fitting_local"></a>

### Local endomorphism rings

*Lemma*

For a finite-length indecomposable module $A$ the ring $\operatorname{End}_R(A)$ is local. In particular any finite sum of endomorphisms equal to the identity contains an invertible summand.

**Lean declarations**

- [`BGG.KrullSchmidt.local_end`](../BGG/CategoryO/KrullSchmidtCorner.lean#L21)

<a id="proof-fitting_local"></a>

**Proof**

For an endomorphism $f$ choose $n$ so that both the kernels and the images of its powers have stabilized. Then

$$
A=\ker f^n\oplus\operatorname{im} f^n.
$$

Indeed $f^{2n}y=0$ implies $f^ny=0$, which gives the zero intersection. Write $f^nx=f^{2n}y$ to decompose any $x$ as $(x-f^ny)+f^ny$. Indecomposability implies that $f$ is nilpotent or injective. In the first case $1-f$ is invertible by a finite geometric sum. In the second case the stable image and injectivity give surjectivity. Thus one of $f,1-f$ is always a unit. The nonunits in a local ring are closed under addition.

[Back to the top](#top)

<a id="book-e-2"></a>

## E.2. Exchanging one factor

<a id="stmt-exchange_entry"></a>

### Exchanging an indecomposable summand

*Lemma*

Suppose $e:\bigoplus_i P_i\to\bigoplus_j Q_j$ is an isomorphism, $P_i$ is a fixed finite-length indecomposable summand and every $Q_j$ is indecomposable. At least one matrix entry $e_{ji}:P_i\to Q_j$ is an isomorphism.

**Lean declarations**

- [`BGG.KrullSchmidt.entry`](../BGG/CategoryO/KrullSchmidtExchange.lean#L36)
- [`BGG.KrullSchmidt.diagonal`](../BGG/CategoryO/KrullSchmidtExchange.lean#L39)
- [`BGG.KrullSchmidt.corner_bijective`](../BGG/CategoryO/KrullSchmidtCorner.lean#L55)

Statement dependencies · [Local endomorphism rings](appendix-e.md#stmt-fitting_local)

<a id="proof-exchange_entry"></a>

**Proof**

Let $p_{ij}$ denote the entries of $e^{-1}$. The diagonal entry of $e^{-1}e$ gives $\sum_j p_{ij}e_{ji}=1_{P_i}$. Choose a unit summand. In $Q_j$ the image of $e_{ji}$ is then complementary to $\ker p_{ij}$. To decompose $y\in Q_j$, solve $p_{ij}e_{ji}x=p_{ij}y$ and write $y=e_{ji}x+(y-e_{ji}x)$. The image is nonzero and $Q_j$ is indecomposable. Thus $e_{ji}$ is surjective, and the invertible composite already made it injective.

[Back to the top](#top)

<a id="book-e-3"></a>

## E.3. Cancelling a corner

<a id="stmt-cancel_corner"></a>

### Cancelling the matched corner

*Lemma*

Given an isomorphism $e:A\oplus B\to C\oplus D$ with invertible corner $u:A\to C$, there is an isomorphism $B\simeq D$.

**Lean declarations**

- [`BGG.KrullSchmidt.cancel`](../BGG/CategoryO/KrullSchmidtCorner.lean#L68)

<a id="proof-cancel_corner"></a>

**Proof**

Write the first output of $e(a,b)$ as $u(a)+x(b)$. To make it zero one must take $a=-u^{-1}x(b)$. On this graph the second output depends linearly on $b$ and determines $b$ by injectivity of $e$. Every $d\in D$ occurs, since a preimage of $(0,d)$ necessarily lies on the graph. The second output therefore gives the required isomorphism.

<a id="stmt-matching_families"></a>

### Matching the remaining summands

*Theorem*

Two finite indecomposable decompositions of the same finite-length module have pairwise isomorphic summands after reindexing.

**Lean declarations**

- [`BGG.KrullSchmidt.exchange`](../BGG/CategoryO/KrullSchmidtExchange.lean#L50)
- [`BGG.KrullSchmidt.matched`](../BGG/CategoryO/KrullSchmidtUnique.lean#L15)
- [`BGG.KrullSchmidt.unique`](../BGG/CategoryO/KrullSchmidtUnique.lean#L54)

Statement dependencies · [Exchanging an indecomposable summand](appendix-e.md#stmt-exchange_entry) · [Cancelling the matched corner](appendix-e.md#stmt-cancel_corner)

<a id="proof-matching_families"></a>

**Proof**

Choose a summand on the first side. The exchange lemma picks its partner, and cancelling this corner gives an isomorphism of the two remaining products. Repeat with the smaller index sets. An empty product on one side precludes a nonzero summand on the other. Extending the resulting bijection of complements by the selected pair constructs the matching at each step.

[Back to the top](#top)

<a id="book-e-4"></a>

## E.4. Passage to category O

<a id="proof-krull_schmidt"></a>

### Proof of [Krull–Schmidt decomposition](chapter-1.md#stmt-krull_schmidt)

Apply existence to the underlying $U(\mathfrak g)$-module. Each summand is a submodule and belongs to $\mathcal O$. The product comparison is a linear equivalence, so the matching theorem applies. Each resulting linear equivalence of factors is an isomorphism of $\mathcal O$ because the subcategory is full.

Proof dependencies · [Fitting decomposition](appendix-e.md#stmt-artinian_splitting) · [Matching the remaining summands](appendix-e.md#stmt-matching_families) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length) · [The abelian category structure](chapter-1.md#stmt-category_abelian)

This argument distinguishes the two kinds of uniqueness used in the book. Equality in the Grothendieck group compares composition factors. Krull–Schmidt compares summands of isomorphic modules. A nonsplit extension and the direct sum of its ends agree in the first sense and differ in the second.

[Back to the top](#top)

<a id="book-e-5"></a>

## E.5. Counting the socle of an integral projective

Take the integral orbit of Section 4.8, with lowest label $a$ and highest label $d$. There is an embedding $i:L(a)\hookrightarrow M(d)$. We compute the number of copies of $L(a)$ in the socle by proving that restriction along $i$ is an isomorphism on maps to $P(\mu)$.

<a id="stmt-restrict_injective"></a>

### Injectivity of restriction

*Lemma*

Let $i:X\to M(d)$ be a nonzero morphism. For a standard-filtered object $Y$, precomposition gives an injection $\operatorname{Hom}(M(d),Y)\to\operatorname{Hom}(X,Y)$.

**Lean declarations**

- [`BGG.SocleCount.map_zero_of_kernel`](../BGG/CategoryO/VermaRestriction.lean#L48)
- [`BGG.SocleCount.restrict_injective`](../BGG/CategoryO/VermaRestriction.lean#L77)

Statement dependencies · [A free negative basis](chapter-3.md#stmt-flag_free)

<a id="proof-restrict_injective"></a>

**Proof**

After restriction to $U^-$ the source is the regular left module and the target is free. A map out of the regular module is given in each coordinate by right multiplication by a fixed element. If it kills one nonzero vector, the domain property forces every one of these elements to be zero. Apply this to a nonzero vector in the image of $i$.

Proof dependencies · [A free module over the negative part](chapter-1.md#stmt-verma_negative_realization) · [No zero divisors in the enveloping algebra](chapter-0.md#stmt-pbw_domain)

<a id="stmt-tensor_extension"></a>

### Extension through a finite tensor product

*Lemma*

For any dominant integral $\zeta$, any finite-dimensional module $E$ and any nonzero monomorphism $i:X\to M(d)$, every map from $X$ to $E\otimes M(\zeta)$ extends along $i$.

**Lean declarations**

- [`BGG.SocleCount.extend_in_kernel`](../BGG/CategoryO/VermaExtensionIntoTensor.lean#L49)
- [`BGG.SocleCount.dominant_tensor_extend`](../BGG/CategoryO/DominantTensorExtension.lean#L71)
- [`BGG.exists_dominantVerma_embedding_antidominantProjective`](../BGG/CategoryO/DominantVermaEnvelope.lean#L31)

Statement dependencies · [Injectivity of restriction](appendix-e.md#stmt-restrict_injective)

<a id="proof-tensor_extension"></a>

**Proof**

In the flag of $P(w_0\cdot\zeta)$ the maximal standard $M(\zeta)$ occurs once. Extract it as a submodule with standard-filtered quotient. Tensor the resulting short exact sequence by $E$. The middle term is injective and the final one is standard-filtered, since tensoring preserves flags by refinement of each standard factor.

Compose the proposed map with the inclusion into this injective middle term and extend across $i$. Its composite to the last term is zero on $X$. By injectivity of restriction the composite is zero everywhere. Hence the extension takes values in $E\otimes M(\zeta)$.

Proof dependencies · [The large integral projective](chapter-4.md#stmt-integral_big_projective) · [Extracting a maximal standard](chapter-3.md#stmt-flag_maximum) · [Tensoring preserves projectivity](chapter-3.md#stmt-projective_finite_tensor) · [The tensor product flag](chapter-3.md#stmt-proj_tensor_flag)

<a id="stmt-socle_restriction"></a>

### Restriction into an integral projective

*Theorem*

If $\mu$ is integral, restriction along any nonzero monomorphism $i:X\hookrightarrow M(d)$ induces a linear isomorphism

$$
\operatorname{Hom}(M(d),P(\mu))\simeq\operatorname{Hom}(X,P(\mu)).
$$

**Lean declarations**

- [`BGG.SocleCount.integral_tensor_retract`](../BGG/CategoryO/IntegralTensorRetract.lean#L55)
- [`BGG.SocleCount.integral_restriction`](../BGG/CategoryO/StroppelSocle.lean#L41)

Statement dependencies · [Extension through a finite tensor product](appendix-e.md#stmt-tensor_extension) · [Covers of simple objects](chapter-3.md#stmt-proj_simple_cover)

<a id="proof-socle_restriction"></a>

**Proof**

Choose $n$ sufficiently large that $\zeta=\mu+n\rho$ is dominant integral. The tensor construction in Section 3.8 gives a projective $L(n\rho)^*\otimes M(\zeta)$ surjecting onto $L(\mu)$. Its map to the simple head lifts onto the projective cover by essentiality. Projectivity of the cover then makes it a retract. Include a proposed map into this larger tensor, extend it by the preceding lemma and project back. For uniqueness use the Verma flag of the cover.

Proof dependencies · [Projective presentations by tensoring](chapter-3.md#stmt-proj_enough_flagged) · [Standard filtrations of projectives](chapter-3.md#stmt-proj_all_flags) · [Injectivity of restriction](appendix-e.md#stmt-restrict_injective)

<a id="proof-stroppel_socle"></a>

### Proof of [Stroppel’s socle multiplicity formula](chapter-4.md#stmt-stroppel_socle)

Take $X=L(a)$ and the inclusion into $M(d)$. Every map from $L(a)$ to $P(\mu)$ lands in the socle. The dimension of this Hom space counts its simple copies by Schur's lemma. By restriction it is also $\dim\operatorname{Hom}(M(d),P(\mu))$. Since $M(d)$ is projective, this dimension depends only on the composition multiplicities of the target and is unchanged by replacing it with $DP(\mu)$. Transpose the resulting maps to obtain $\operatorname{Hom}(P(\mu),DM(d))$. Its dimension is exactly the flag multiplicity of $M(d)$, which equals $[M(d):L(\mu)]$ by reciprocity.

Proof dependencies · [Restriction into an integral projective](appendix-e.md#stmt-socle_restriction) · [Counting standards by Hom](chapter-3.md#stmt-flag_hom) · [Dominant standards are projective](chapter-3.md#stmt-dominant_projective) · [A projective has isotypic socle](chapter-4.md#stmt-projective_socle) · [BGG reciprocity](chapter-3.md#stmt-proj_reciprocity)

[Back to the top](#top)

---

[← Appendix D](appendix-d.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Appendix F →](appendix-f.md)
