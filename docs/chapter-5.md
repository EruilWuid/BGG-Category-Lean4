<a id="top"></a>

# Chapter 5. Highest Weight Modules II

[← Chapter 4](chapter-4.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Chapter 6 →](chapter-6.md)

**Which simple factors occur, and where does the radical end?**

Which simples occur in $M(\lambda)$? Chapter 4 constructs embeddings along descending reflection chains. The difficult implication starts with a composition factor and produces such a chain. A deformation of the contravariant form extracts the missing information. Its determinant measures the total size of a filtration, and positivity of composition multiplicities turns this total into an existence statement.

The order of the sections follows the book. For a first reading of the proof, start at the determinant in Sections 5.8 and 5.9, then use the elementary divisor calculation in Section 5.6 to read Section 5.7. The argument for the BGG theorem in Section 5.5 then becomes short.

## In this chapter

- [5.1. BGG Theorem](#book-5-1)
- [5.2. Bruhat Ordering](#book-5-2)
- [5.3. Jantzen Filtration](#book-5-3)
- [5.4. Example: $\mathfrak{sl}_3(\mathbb C)$](#book-5-4)
- [5.5. Application to BGG Theorem](#book-5-5)
- [5.6. Key Lemma](#book-5-6)
- [5.7. Proof of Jantzen’s Theorem](#book-5-7)
- [5.8. Determinant Formula](#book-5-8)
- [5.9. Details of Shapovalov’s Proof](#book-5-9)

**Suggested reading order**

[The BGG theorem](chapter-5.md#stmt-bgg_criterion) · [The Jantzen sum formula](chapter-5.md#stmt-jantzen_sum) · [Last layer and exact length](chapter-5.md#stmt-jantzen_length) · [The Shapovalov determinant formula](chapter-5.md#stmt-shap_formula) · [Divisibility from the kernel on a wall](chapter-5.md#stmt-kernel_wall_power) · [Divisibility from uniform elements](chapter-5.md#stmt-uniform_wall_power) · [The sharp off-diagonal estimate](chapter-5.md#stmt-sharp_degree)

**Reading the Lean files**

The actual filtration consists of submodules obtained from the deformed lattice. Distinguish the sum over its positive terms from the characters of the successive quotients. The determinant has two derivations, one using the rank lost on each wall and the other using uniform singular elements. The type A examples test the limits of several stronger assertions.

[Verso source](../blueprint/BGGBlueprint/Chapter5.lean)

<a id="book-5-1"></a>

## 5.1. BGG Theorem

Humphreys, p. 93 · [Verso source](../blueprint/BGGBlueprint/Chapter5.lean#L78)

<a id="stmt-linkage_chain"></a>

### Strong linkage

*Definition*

A directed step from $\lambda$ down to $\mu$ means $\mu=\lambda-n\alpha$, where $\alpha>0$, $n>0$ is an integer, and $\langle\lambda+\rho,\alpha^\vee\rangle=n$. Strong linkage is the reflexive transitive closure of these steps.

**Lean declarations**

- [`BGG.Verma.StrongLinkage`](../BGG/Verma/StrongLinkage.lean#L22)

<a id="stmt-linkage_embeds"></a>

### A chain gives an embedding

*Theorem*

If $\mu$ is strongly linked below $\lambda$, then $M(\mu)\hookrightarrow M(\lambda)$.

**Lean declarations**

- [`BGG.Verma.strongLinkage_embeds`](../BGG/Verma/GeneralStrongLinkage.lean#L21)
- [`BGG.Verma.strongLinkageStep_embeds`](../BGG/Verma/GeneralStrongLinkage.lean#L15)

Statement dependencies · [Strong linkage](chapter-5.md#stmt-linkage_chain) · [Linkage forced by an embedding](chapter-4.md#stmt-linkage_embedding)

<a id="proof-linkage_embeds"></a>

**Proof**

The empty chain gives the identity. Each downward reflection step supplies an embedding by Section 4.7. Compose them in the reverse direction to the descent of the labels.

Proof dependencies · [Embedding along an integral root](chapter-4.md#stmt-root_embedding)

<a id="stmt-linkage_multiplicity"></a>

### An embedding gives a simple factor

*Corollary*

If $\mu$ is strongly linked below $\lambda$, then $[M(\lambda):L(\mu)]>0$.

**Lean declarations**

- [`BGG.Verma.characterMultiplicity_pos_of_strongLinkage`](../BGG/Verma/GeneralStrongLinkage.lean#L28)

Statement dependencies · [A chain gives an embedding](chapter-5.md#stmt-linkage_embeds)

<a id="proof-linkage_multiplicity"></a>

**Proof**

The embedded copy of $M(\mu)$ has simple quotient $L(\mu)$. Additivity of composition multiplicities for the submodule and its quotient therefore forces positive multiplicity in $M(\lambda)$.

Proof dependencies · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient)

<a id="stmt-bgg_criterion"></a>

### The BGG theorem

*Theorem*

For arbitrary highest weights, write $\mu\uparrow\lambda$ for strong linkage from $\lambda$ down to $\mu$. The BGG theorem states

$$
[M(\lambda):L(\mu)]>0
\quad\Longleftrightarrow\quad \mu\uparrow\lambda
\quad\Longleftrightarrow\quad M(\mu)\hookrightarrow M(\lambda).
$$

[Proof in §5.5](chapter-5.md#proof-bgg_criterion)

**Lean declarations**

- [`BGG.Verma.characterMultiplicity_pos_iff_strongLinkage`](../BGG/Verma/BGGNecessity.lean#L112)
- [`BGG.Verma.embeds_iff_strongLinkage`](../BGG/Verma/BGGNecessity.lean#L118)

Statement dependencies · [Strong linkage](chapter-5.md#stmt-linkage_chain) · [Linkage forced by an embedding](chapter-4.md#stmt-linkage_embedding) · [Jordan–Hölder multiplicities](chapter-1.md#stmt-composition_numbers)

Section 5.5 proves the remaining implication. The statement concerns positivity. The dimension of a nonzero Verma Hom space is always one, but a composition multiplicity can be larger.

<a id="stmt-multiplicity_free_radical"></a>

### Radicals in the multiplicity-free case

*Corollary*

If each composition multiplicity in $M(\lambda)$ is at most one, the sum of its proper Verma submodules equals $N(\lambda)$.

**Lean declarations**

- [`BGG.Verma.properVermaSum_eq_maximal`](../BGG/Verma/MultiplicityFreeMaximal.lean#L38)
- [`BGG.Verma.properVermaSum_le_maximal`](../BGG/Verma/MultiplicityFreeMaximal.lean#L25)

Statement dependencies · [The BGG theorem](chapter-5.md#stmt-bgg_criterion)

<a id="proof-multiplicity_free_radical"></a>

**Proof**

Every proper embedded Verma lies in the radical. For each label of a factor of the radical the criterion supplies an embedded Verma with that simple head. The sum of the images therefore accounts for at least one copy of each required label. Since there is at most one, the quotient of the radical by the sum has zero character and must vanish.

Proof dependencies · [The highest label occurs once](chapter-1.md#stmt-verma_top_multiplicity)

<a id="stmt-multiplicity_converse"></a>

### Failure of the converse in type A3

*Theorem*

In type $A_3$ the radical of $M(0)$ is a sum of embedded Verma submodules although $M(0)$ has a repeated composition factor.

**Lean declarations**

- [`BGG.Examples.Sl4.Singular.converse_fails`](../BGG/Examples/Sl4/MultiplicityConverse.lean#L54)
- [`BGG.TranslationExercises.lift_to_principal`](../BGG/CategoryO/DominantMultiplicityLift.lean#L59)

Statement dependencies · [Radicals in the multiplicity-free case](chapter-5.md#stmt-multiplicity_free_radical)

<a id="proof-multiplicity_converse"></a>

**Proof**

Section 2.6 gives the generation statement at zero. At the singular highest weight $\varpi_2-\rho$, the explicit obstruction in Section 6.5 shows that such generation fails. The preceding implication therefore forces a repeated factor there. Translation from the principal label to this wall sends $M(0)$ to the singular Verma. The surviving-label multiplicity identity of Section 7.7 lifts its repeated count to $M(0)$.

Proof dependencies · [Generators and relations for a finite simple](chapter-2.md#stmt-finite_presentation) · [The singular obstruction in type A3](chapter-6.md#stmt-singular_obstruction) · [Preserving the multiplicity of a survivor](chapter-7.md#stmt-surviving_count)

[Back to the top](#top)

<a id="book-5-2"></a>

## 5.2. Bruhat Ordering

Humphreys, p. 94 · [Verso source](../blueprint/BGGBlueprint/Chapter5.lean#L130)

<a id="stmt-bruhat_bgg"></a>

### Bruhat order from an antidominant label

*Theorem*

Let $a$ be regular, integral and antidominant. For $x,y\in W$,

$$
x\leq y\quad\Longleftrightarrow\quad
x\cdot a\uparrow y\cdot a
\quad\Longleftrightarrow\quad
[M(y\cdot a):L(x\cdot a)]>0 .
$$

**Lean declarations**

- [`BGG.Weight.weylBruhatLE_iff_strongLinkage`](../BGG/Weight/DotBruhat.lean#L253)
- [`BGG.Verma.characterMultiplicity_pos_iff_weylBruhatLE`](../BGG/Verma/BGGNecessity.lean#L124)
- [`BGG.Verma.embeds_iff_weylBruhatLE`](../BGG/Verma/BGGNecessity.lean#L133)

Statement dependencies · [The BGG theorem](chapter-5.md#stmt-bgg_criterion) · [Bruhat order](chapter-0.md#stmt-bruhat_order)

<a id="proof-bruhat_bgg"></a>

**Proof**

For $\alpha>0$ the shifted pairing at $y\cdot a$ is $(a+\rho)(h_{y^{-1}\alpha})$. It is a positive integer exactly when $y^{-1}\alpha<0$. These are exactly the left reflections decreasing length. Iteration compares the two transitive closures. Apply the BGG theorem for the last equivalence.

Proof dependencies · [Descent and strong exchange](chapter-0.md#stmt-weyl_descent)

<a id="stmt-dominant_bruhat"></a>

### Bruhat order from a dominant label

*Corollary*

For an ordinary dominant integral $\lambda$ the labels have reversed order. One has $x\cdot\lambda\uparrow y\cdot\lambda$ exactly when $y\leq x$.

**Lean declarations**

- [`BGG.Weight.dominant_strongLinkage_iff_weylBruhatLE`](../BGG/Weight/DominantDotBruhat.lean#L82)

Statement dependencies · [Bruhat order from an antidominant label](chapter-5.md#stmt-bruhat_bgg)

<a id="proof-dominant_bruhat"></a>

**Proof**

Pass to the antidominant translate by the longest Weyl element. Multiplying both indices on the right by $w_0$ reverses Bruhat order. This reverses the displayed indexing while preserving the underlying relation between weights.

Only the comparison for a single reflecting step uses the ordinary weight inequality. Its transitive closure over such steps is strong linkage. The ordinary order on an orbit can compare additional pairs, as in Section 5.5.

[Back to the top](#top)

<a id="book-5-3"></a>

## 5.3. Jantzen Filtration

Humphreys, p. 95 · [Verso source](../blueprint/BGGBlueprint/Chapter5.lean#L159)

<a id="stmt-jantzen_reduced"></a>

### The reduced Jantzen filtration

*Definition*

For a deformation of $M(\lambda)$ in direction $\rho$, let $J^i$ be the image at $t=0$ of the lattice on which all form values are divisible by $t^i$. Write $\operatorname{gr}_J^i=J^i/J^{i+1}$. These are the reduced submodules and their successive layers.

**Lean declarations**

- [`BGG.Jantzen.Deformation.reducedFiltration`](../BGG/Jantzen/ActualFiltration.lean#L22)
- [`BGG.Jantzen.Deformation.ActualLayer`](../BGG/Jantzen/GlobalLayerForms.lean#L30)

Statement dependencies · [The deformed Verma lattice](chapter-5.md#stmt-jantzen_lattice)

<a id="stmt-jantzen_descending"></a>

### The terms decrease

*Lemma*

If $i\leq j$, then $J^jM(\mu)\subseteq J^iM(\mu)$.

[Proof in §5.7](chapter-5.md#proof-jantzen_descending)

**Lean declarations**

- [`BGG.Jantzen.Deformation.reducedFiltration_antitone`](../BGG/Jantzen/ActualFiltration.lean#L31)

Statement dependencies · [The reduced Jantzen filtration](chapter-5.md#stmt-jantzen_reduced)

<a id="stmt-jantzen_zero"></a>

### The initial term

*Lemma*

$J^0M(\mu)=M(\mu)$.

[Proof in §5.7](chapter-5.md#proof-jantzen_zero)

**Lean declarations**

- [`BGG.Jantzen.Deformation.reducedFiltration_zero`](../BGG/Jantzen/ActualFiltration.lean#L41)

Statement dependencies · [The reduced Jantzen filtration](chapter-5.md#stmt-jantzen_reduced)

<a id="stmt-jantzen_first"></a>

### The first term is the radical

*Theorem*

$J^1M(\mu)$ is the unique maximal proper submodule of $M(\mu)$.

[Proof in §5.7](chapter-5.md#proof-jantzen_first)

**Lean declarations**

- [`BGG.Jantzen.Deformation.reducedFiltration_one`](../BGG/Jantzen/ActualFiltration.lean#L67)

Statement dependencies · [The reduced Jantzen filtration](chapter-5.md#stmt-jantzen_reduced)

<a id="stmt-layer_pairings"></a>

### Forms on the layers

*Theorem*

Every layer admits a symmetric nondegenerate contravariant form. It is induced by dividing the deformed form by $t^i$ on the $i$th lattice before taking residues.

[Proof in §5.7](chapter-5.md#proof-layer_pairings)

**Lean declarations**

- [`BGG.Jantzen.Deformation.exists_actualLayerForm`](../BGG/Jantzen/GlobalLayerForms.lean#L121)
- [`BGG.Jantzen.Deformation.jantzen_filtration`](../BGG/Jantzen/Theorem.lean#L17)

Statement dependencies · [The reduced Jantzen filtration](chapter-5.md#stmt-jantzen_reduced)

<a id="stmt-jantzen_sum"></a>

### The Jantzen sum formula

*Theorem*

Put $R_\lambda=\{\alpha\in\Phi^+:(\lambda+\rho)(h_\alpha)\in\mathbb Z_{>0}\}$. The filtration eventually vanishes, and

$$
\sum_{i>0}\operatorname{ch}J^i
   =\sum_{\alpha\in R_\lambda}\operatorname{ch}M(s_\alpha\cdot\lambda).
$$

The summands on the left are submodules. A simple constituent in layer $j$ contributes $j$ times to this sum.

[Proof in §5.7](chapter-5.md#proof-jantzen_sum)

**Lean declarations**

- [`BGG.Jantzen.Deformation.actual_character_sum`](../BGG/Jantzen/ActualCharacterSum.lean#L83)
- [`BGG.Jantzen.Deformation.actual_weight_sum_positiveWalls`](../BGG/Jantzen/ActualCharacterSum.lean#L33)

Statement dependencies · [The reduced Jantzen filtration](chapter-5.md#stmt-jantzen_reduced)

<a id="stmt-jantzen_no_gap"></a>

### No equal consecutive nonzero terms

*Theorem*

For every highest weight $\mu$ and every $n\geq0$, if $J^nM(\mu)\ne0$, then $J^{n+1}M(\mu)\subsetneq J^nM(\mu)$. Neither regularity nor integrality is assumed.

[Proof in §5.7](chapter-5.md#proof-jantzen_no_gap)

**Lean declarations**

- [`BGG.Jantzen.Deformation.reducedFiltration_succ_lt`](../BGG/Jantzen/NoGap.lean#L20)

Statement dependencies · [The terms decrease](chapter-5.md#stmt-jantzen_descending) · [The first term is the radical](chapter-5.md#stmt-jantzen_first)

<a id="stmt-jantzen_length"></a>

### Last layer and exact length

*Theorem*

For every $\lambda$, put $m=|R_\lambda|$. The nonzero layers have indices $0,\ldots,m$. The last term $J^m$ is the simple socle $L(a)$, with $a$ the antidominant label in the integral dot orbit of $\lambda$.

**Lean declarations**

- [`BGG.Jantzen.Deformation.arbitrary_last_index`](../BGG/Jantzen/ArbitrarySocleMultiplicity.lean#L69)
- [`BGG.Jantzen.Deformation.layer_nonzero_iff_wall_count`](../BGG/Jantzen/ArbitraryLength.lean#L53)
- [`BGG.Jantzen.Deformation.layer_card`](../BGG/Jantzen/ArbitraryLength.lean#L57)
- [`BGG.Jantzen.Deformation.terminal_eq_socle`](../BGG/Jantzen/TerminalSocle.lean#L76)
- [`BGG.Jantzen.Deformation.terminal_label`](../BGG/Jantzen/TerminalSocle.lean#L84)

Statement dependencies · [The Jantzen sum formula](chapter-5.md#stmt-jantzen_sum) · [No equal consecutive nonzero terms](chapter-5.md#stmt-jantzen_no_gap)

<a id="proof-jantzen_length"></a>

**Proof**

The simple socle lies in every nonzero submodule. Its ambient multiplicity is one by Section 7.16, so its multiplicity in each such submodule is exactly one. Apply this coordinate to the sum formula. Every reflected Verma on the right embeds in $M(\lambda)$ and contributes one. Thus the number of positive nonzero terms is $m$. There are no repeated nonzero terms. The final term is itself a layer and has a nondegenerate contravariant form, so Section 4.1 identifies it with the socle.

Proof dependencies · [The simple socle of a Verma module](chapter-4.md#stmt-verma_socle) · [A nondegenerate submodule is the socle](chapter-4.md#stmt-nondegenerate_submodule) · [The general antidominant flag](chapter-7.md#stmt-arbitrary_antidominant_flag) · [Embedding along an integral root](chapter-4.md#stmt-root_embedding) · [Forms on the layers](chapter-5.md#stmt-layer_pairings)

<a id="stmt-integral_wall_length"></a>

### Wall count as subsystem length

*Theorem*

Assume additionally that $k$ is algebraically closed. Let $\lambda$ be
shifted regular antidominant and $w\in W_{[\lambda]}$.
Put $\mu=w\mathbin{\cdot}\lambda$. Then

$$
|\{\alpha>0:\langle\mu+\rho,\alpha^\vee\rangle\in\mathbb Z_{>0}\}|=\ell_\lambda(w),
$$

where $\ell_\lambda$ is shortest-word length in the simple reflections of
the integral root subsystem for $\lambda+\rho$. The minimum is attained by
an actual word in the original ambient reflections.

[Proof in §D.3](appendix-d.md#proof-integral_wall_length)

**Lean declarations**

- [`BGG.Jantzen.Deformation.exists_minimal_integralSimpleWord`](../BGG/Jantzen/IntegralSubsystemLength.lean#L117)
- [`BGG.Jantzen.Deformation.card_positiveWall_eq_rootCosetWeylLength`](../BGG/Jantzen/IntegralSubsystemLength.lean#L197)

Statement dependencies · [Simple tests for antidominance](chapter-3.md#stmt-integral_antidominance) · [The root-coset stabilizer](chapter-3.md#stmt-integral_coset_stabilizer)

<a id="stmt-jantzen_regular"></a>

### The regular case

*Corollary*

For regular antidominant $a$ and $w\in W_{[a]}$, the filtration of $M(w\cdot a)$ has $\ell_a(w)+1$ nonzero layers. In the integral case the length is the ordinary Weyl length.

**Lean declarations**

- [`BGG.Jantzen.Deformation.nat_card_nonzero_actualLayers`](../BGG/Jantzen/LengthLayers.lean#L80)
- [`BGG.Jantzen.Deformation.layer_card_integral_length`](../BGG/Jantzen/ArbitraryLength.lean#L75)

Statement dependencies · [Last layer and exact length](chapter-5.md#stmt-jantzen_length) · [Wall count as subsystem length](chapter-5.md#stmt-integral_wall_length)

<a id="proof-jantzen_regular"></a>

**Proof**

Count the positive integral walls by inversions of the subsystem element as in [Appendix D](appendix-d.md#top), then add the degree-zero layer.

Section 5.7 gives the construction and the proofs of the filtration statements. Nondegeneracy of a layer does not by itself prove semisimplicity. The general questions on uniqueness and compatibility with all Verma embeddings lead into later theory. The following example permits a direct calculation.

[Back to the top](#top)

<a id="book-5-4"></a>

## 5.4. Example: $\mathfrak{sl}_3(\mathbb C)$

Humphreys, p. 97 · [Verso source](../blueprint/BGGBlueprint/Chapter5.lean#L226)

Fix a regular integral antidominant weight $a$ for $\mathfrak{sl}_3(\mathbb C)$. Write $M_x=M(x\cdot a)$ and $L_x=L(x\cdot a)$, with indices in the order $1,s,t,st,ts,w_0$.

<a id="stmt-a2_layers"></a>

### Jantzen layers in type A2

*Theorem*

Each $M_x$ is multiplicity-free. Its $i$th Jantzen layer is the direct sum of the $L_y$ with $y\le x$ and $\ell(x)-\ell(y)=i$. In this case the Jantzen terms coincide with the radical series.

**Lean declarations**

- [`BGG.Examples.Sl3.vermaMultiplicity_table`](../BGG/Examples/Sl3/JantzenLayerTable.lean#L251)
- [`BGG.Examples.Sl3.layerMultiplicity_table`](../BGG/Examples/Sl3/JantzenLayerTable.lean#L332)
- [`BGG.Examples.Sl3.actualLayer_semisimple_table`](../BGG/Examples/Sl3/JantzenSemisimple.lean#L26)
- [`BGG.Examples.Sl3.jantzen_eq_loewy`](../BGG/Examples/Sl3/JantzenLoewy.lean#L84)

Statement dependencies · [The Jantzen sum formula](chapter-5.md#stmt-jantzen_sum) · [Bruhat order from an antidominant label](chapter-5.md#stmt-bruhat_bgg)

<a id="proof-a2_layers"></a>

**Proof**

For $x=st$ the sum of positive terms is the sum of the characters of $M_s$ and $M_t$. Their common socle occurs twice in this sum, so it accounts for both positive terms. Each neighbor occurs once in $J^1$ and hence disappears at $J^2$. The same argument applies to $ts$. Substituting these rows in the longest-element sum gives successively

$$
L_{w_0},\quad L_{st}\oplus L_{ts},\quad L_s\oplus L_t,\quad L_1 .
$$

Each layer has a nondegenerate form and each constituent has multiplicity one, so a simple submodule pairs nontrivially with itself and splits off. Induction gives semisimplicity. The embeddings through adjacent ranks give the reverse inclusions needed to identify the radical series.

Proof dependencies · [Last layer and exact length](chapter-5.md#stmt-jantzen_length) · [The large integral projective](chapter-4.md#stmt-integral_big_projective)

<a id="stmt-a2_principal_weights"></a>

### Principal weight multiplicities

*Theorem*

In the principal block put $a=-2\rho$. At weight $x\cdot a-p\alpha-q\beta$ with $p,q\geq0$, the dimensions in the six simple modules, measured from their respective tops, are

$$
\left(1+\min(p,q),\
\mathbf 1_{p\le q},\
\mathbf 1_{q\le p},\
\mathbf 1_{p\le q+1},\
\mathbf 1_{q\le p+1},\
\mathbf 1_{p=q=0}\right).
$$

All coefficients outside the appropriate downward cones are zero.

**Lean declarations**

- [`BGG.Examples.Sl3.principal_simple_weightCharacter`](../BGG/Examples/Sl3/PrincipalCharacters.lean#L197)
- [`BGG.Examples.Sl3.principal_simple_weightCharacter_eq_zero_off_cone`](../BGG/Examples/Sl3/PrincipalCharacters.lean#L226)
- [`BGG.Examples.Sl3.principal_simple_nonzero_weight_dim`](../BGG/Examples/Sl3/PrincipalCharacters.lean#L243)

Statement dependencies · [Jantzen layers in type A2](chapter-5.md#stmt-a2_layers)

<a id="proof-a2_principal_weights"></a>

**Proof**

The multiplicity of the nonsimple root in a partition is any integer between zero and $\min(p,q)$. Thus the Verma coefficient is $1+\min(p,q)$. Use the six triangular composition rows above and subtract lower rows, translating the origin of each row to its own highest weight. The resulting differences give the five indicator functions. In particular every occurring weight space for $x\ne1$ is a line.

Proof dependencies · [The Verma series](chapter-1.md#stmt-verma_series)

[Back to the top](#top)

<a id="book-5-5"></a>

## 5.5. Application to BGG Theorem

Humphreys, p. 98 · [Verso source](../blueprint/BGGBlueprint/Chapter5.lean#L263)

<a id="proof-bgg_criterion"></a>

### Proof of [The BGG theorem](chapter-5.md#stmt-bgg_criterion)

Induct on the finite set of lower weights in the central-character orbit. The top label gives the empty chain. A lower factor $L(\mu)$ must occur in $J^1$. Applying its multiplicity coordinate to the Jantzen sum gives a positive left side, so at least one reflected Verma on the right contains that factor. Its highest weight is strictly lower. Apply induction there and prepend the reflecting step. This proves necessity. The embeddings and their consequences in Section 5.1 give both converse implications.

Proof dependencies · [The Jantzen sum formula](chapter-5.md#stmt-jantzen_sum) · [The first term is the radical](chapter-5.md#stmt-jantzen_first) · [A chain gives an embedding](chapter-5.md#stmt-linkage_embeds) · [An embedding gives a simple factor](chapter-5.md#stmt-linkage_multiplicity) · [Central characters and dot orbits](chapter-1.md#stmt-center_character_orbits)

<a id="stmt-descending_factor"></a>

### Descent to a reflected standard

*Lemma*

In particular, for $\mu\ne\lambda$ with positive multiplicity one can choose a first positive integral wall across which $L(\mu)$ still occurs in the reflected Verma.

**Lean declarations**

- [`BGG.Verma.exists_wall_of_characterMultiplicity_pos`](../BGG/Verma/BGGNecessity.lean#L56)
- [`BGG.Verma.strongLinkage_of_characterMultiplicity_pos`](../BGG/Verma/BGGNecessity.lean#L80)

Statement dependencies · [The Jantzen sum formula](chapter-5.md#stmt-jantzen_sum)

<a id="proof-descending_factor"></a>

**Proof**

The simple head contributes zero to this coordinate. The contribution from $J^1$ is positive, while every other coordinate in the sum is nonnegative. At least one right-hand term must contribute positively.

Proof dependencies · [The first term is the radical](chapter-5.md#stmt-jantzen_first) · [Jordan–Hölder multiplicities](chapter-1.md#stmt-composition_numbers)

<a id="stmt-a3_order_counterexample"></a>

### Ordinary order does not imply strong linkage

*Theorem*

In $\mathfrak{sl}_4$ let $\lambda=\alpha_1-\rho$ and $\mu=-\alpha_3-\rho$. Then $\mu<\lambda$ and the two are linked, but $M(\mu)$ does not embed in $M(\lambda)$ and $[M(\lambda):L(\mu)]=0$.

**Lean declarations**

- [`BGG.Examples.Sl4.actual_counterexample`](../BGG/Examples/Sl4/Counterexample.lean#L164)
- [`BGG.Examples.Sl4.not_strongLinkage_lower_counter`](../BGG/Examples/Sl4/Counterexample.lean#L137)
- [`BGG.Examples.Sl4.lower_compositionMultiplicity_zero`](../BGG/Examples/Sl4/Counterexample.lean#L153)

Statement dependencies · [The BGG theorem](chapter-5.md#stmt-bgg_criterion) · [Root order on weights](chapter-0.md#stmt-weight_order)

<a id="proof-a3_order_counterexample"></a>

**Proof**

The difference is $\alpha_1+\alpha_3$, and $s_2s_3s_2s_1s_2$ sends $\lambda+\rho$ to $\mu+\rho$. In matrix coordinates use the roots $\varepsilon_i-\varepsilon_j$ with indices $1,\ldots,4$. Starting with $\varepsilon_1-\varepsilon_2$, a positive integral descending reflection keeps the index of the negative entry at most two. This follows by considering the positions interchanged by the reflection. The proposed endpoint $\varepsilon_4-\varepsilon_3$ violates that invariant. The BGG criterion gives both conclusions.

[Back to the top](#top)

<a id="book-5-6"></a>

## 5.6. Key Lemma

Humphreys, p. 98 · [Verso source](../blueprint/BGGBlueprint/Chapter5.lean#L289)

Let $A$ be a principal ideal domain with prime element $\pi$, residue field $\kappa=A/(\pi)$ and normalized valuation $v_\pi$. Let $B$ be a symmetric bilinear form on a finite free $A$-module $F$, with nonzero Gram determinant $D$. Define

$$
F^i=\{x\in F:B(x,F)\subseteq\pi^iA\},\qquad
\bar F^i=(F^i+\pi F)/\pi F.
$$

The image in the fixed residue space is important. Taking $F^i/\pi F^i$ would give the wrong dimensions.

<a id="stmt-pid_sum"></a>

### Valuation as a sum of dimensions

*Theorem*

The reduced spaces vanish for large $i$ and satisfy

$$
v_\pi(D)=\sum_{i>0}\dim_\kappa \bar F^i .
$$

**Lean declarations**

- [`BGG.Jantzen.PID.filtration_sum_det`](../BGG/Jantzen/PIDFiltration.lean#L266)
- [`BGG.Jantzen.filtration_sum_det`](../BGG/Jantzen/SmithFiltration.lean#L274)

<a id="proof-pid_sum"></a>

**Proof**

Use Smith bases for the map $F\to F^*$ induced by $B$. Source and target bases can be different. The diagonal entries $d_j$ have valuations $a_j$. The $j$th input coordinate must be divisible by $\pi^{\max(i-a_j,0)}$. It survives reduction precisely for $i\leq a_j$. Thus it contributes $a_j$ times to the positive-index sum. Their sum is the valuation of the determinant, since a change of basis contributes only a unit.

<a id="stmt-pid_forms"></a>

### Nondegenerate reduced pairings

*Theorem*

Dividing the form by $\pi^i$ on $F^i$ and reducing modulo $\pi$ induces a nondegenerate symmetric pairing on $\bar F^i/\bar F^{i+1}$.

**Lean declarations**

- [`BGG.Jantzen.PID.exists_layerForm`](../BGG/Jantzen/PIDLayerForms.lean#L303)
- [`BGG.Jantzen.PID.residueLatticeForm_radical`](../BGG/Jantzen/PIDLayerForms.lean#L282)
- [`BGG.Jantzen.PID.radical_lift_iff`](../BGG/Jantzen/PIDLayerForms.lean#L139)

Statement dependencies · [Valuation as a sum of dimensions](chapter-5.md#stmt-pid_sum)

<a id="proof-pid_forms"></a>

**Proof**

Changing either representative by an element of $\pi F$ changes the divided value by a multiple of $\pi$, using symmetry and the defining condition on the other argument. The radical of the residue pairing is $\bar F^{i+1}$. In dual Smith coordinates, pairing trivially after division forces the coefficients with $a_j=i$ to vanish modulo $\pi$. The surviving coefficients with $a_j>i$ have lifts in $F^{i+1}$. Quotienting by precisely this radical gives the assertion.

[Back to the top](#top)

<a id="book-5-7"></a>

## 5.7. Proof of Jantzen’s Theorem

Humphreys, p. 100 · [Verso source](../blueprint/BGGBlueprint/Chapter5.lean#L320)

Deform the highest weight along $\lambda+t\rho$. The parameter belongs to the local ring $A=k[t]_{(t)}$, whose residue field is $k$. A basis of negative PBW words identifies the special fiber with the original Verma module.

<a id="stmt-jantzen_lattice"></a>

### The deformed Verma lattice

*Definition*

Let $\widetilde M$ denote the deformed Verma and $B_t$ its normalized contravariant form. Set

$$
\widetilde M^i=\{x:B_t(x,\widetilde M)\subseteq t^iA\}.
$$

Contravariance makes these lattices stable under the enveloping algebra. Their images under specialization are the terms in Section 5.3.

**Lean declarations**

- [`BGG.Jantzen.Deformation.formLattice`](../BGG/Jantzen/ActualFiltration.lean#L15)
- [`BGG.Jantzen.Deformation.form_reduction`](../BGG/Jantzen/DeformationFormReduction.lean#L52)

Statement dependencies · [The Shapovalov form](chapter-3.md#stmt-shap_form)

<a id="proof-jantzen_descending"></a>

### Proof of [The terms decrease](chapter-5.md#stmt-jantzen_descending)

Divisibility by $t^j$ implies divisibility by $t^i$, hence inclusion of the corresponding lattices. Taking their images under the same evaluation map preserves inclusion.

Proof dependencies · [The deformed Verma lattice](chapter-5.md#stmt-jantzen_lattice)

<a id="proof-jantzen_zero"></a>

### Proof of [The initial term](chapter-5.md#stmt-jantzen_zero)

Every form value is divisible by one, so the zeroth lattice is the whole local module. Evaluation is surjective onto the original Verma module.

Proof dependencies · [The deformed Verma lattice](chapter-5.md#stmt-jantzen_lattice)

<a id="proof-jantzen_first"></a>

### Proof of [The first term is the radical](chapter-5.md#stmt-jantzen_first)

A local scalar reduces to zero precisely when it is divisible by $t$. Compatibility of the deformed form with reduction therefore identifies the first image with the radical of the original Shapovalov form. That radical is the maximal Verma submodule. Surjectivity of evaluation proves both inclusions.

Proof dependencies · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient) · [Its radical is the maximal submodule](chapter-3.md#stmt-shap_radical)

<a id="proof-layer_pairings"></a>

### Proof of [Forms on the layers](chapter-5.md#stmt-layer_pairings)

Use the lemma over the local principal ideal domain on every relative weight space. These spaces are finite free with the prescribed word bases and have nonzero determinants over the local ring. Distinct relative weights are orthogonal. Since each vector has finite weight support, reduction and taking the radical may be checked one weight at a time. The divided form still satisfies the transpose identity, so the resulting nondegenerate form on the whole layer is contravariant.

Proof dependencies · [Nondegenerate reduced pairings](chapter-5.md#stmt-pid_forms) · [The deformed Verma lattice](chapter-5.md#stmt-jantzen_lattice)

<a id="stmt-wall_valuation"></a>

### Valuations along the deformation

*Lemma*

On the relative weight space of weight $-\nu$ the valuation of the deformed determinant is

$$
\sum_{\alpha\in R_\lambda}p(-\nu+r_\alpha\alpha),
\qquad r_\alpha=(\lambda+\rho)(h_\alpha).
$$

**Lean declarations**

- [`BGG.Jantzen.Deformation.local_rootWall_addVal`](../BGG/Jantzen/RootValuation.lean#L31)
- [`BGG.Jantzen.Deformation.local_weightMatrix_addVal`](../BGG/Jantzen/RootValuation.lean#L49)

Statement dependencies · [Specialization and simplicity](chapter-5.md#stmt-shap_specialization)

<a id="proof-wall_valuation"></a>

**Proof**

The factor for $(\alpha,r)$ becomes $(\lambda+\rho)(h_\alpha)-r+t\rho(h_\alpha)$. Its valuation is zero if its constant term is nonzero. Otherwise it is one, since $\rho$ is nonzero on each positive coroot. The scalar in the determinant formula is a unit. Add the valuations with their partition exponents.

Proof dependencies · [The Shapovalov determinant formula](chapter-5.md#stmt-shap_formula)

<a id="proof-jantzen_sum"></a>

### Proof of [The Jantzen sum formula](chapter-5.md#stmt-jantzen_sum)

Weight by weight the elementary divisor calculation identifies the character sum with the determinant valuation. For a contributing root the partition number is the dimension of the same absolute weight in $M(s_\alpha\cdot\lambda)$. This gives the identity coefficientwise.

The descending chain stabilizes by finite length. If the stable term were nonzero it would contain a nonzero weight vector. That weight space vanishes at sufficiently high index by the finite-rank calculation, a contradiction. Thus there is one common bound on the indices for the whole module.

Proof dependencies · [Valuation as a sum of dimensions](chapter-5.md#stmt-pid_sum) · [Valuations along the deformation](chapter-5.md#stmt-wall_valuation) · [The Verma series](chapter-1.md#stmt-verma_series) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length)

<a id="stmt-plateau_obstruction"></a>

### Ruling out a repeated term

*Lemma*

If two consecutive positive terms were equal and nonzero, a nonzero vector at a maximal weight $\nu$ of that term would admit a lift killed by all simple raising operators modulo $t^2$. The central action precludes such a lift when $\nu<\lambda$.

**Lean declarations**

- [`BGG.Jantzen.Deformation.exists_plateau_lift`](../BGG/Jantzen/PlateauLift.lean#L100)
- [`BGG.Jantzen.Deformation.central_character_difference_mem_parameter_sq`](../BGG/Jantzen/ParameterSquareCentral.lean#L92)
- [`BGG.Center.quadraticSlope_ne_zero_of_weightLE`](../BGG/Center/QuadraticSlope.lean#L114)

Statement dependencies · [The deformed Verma lattice](chapter-5.md#stmt-jantzen_lattice)

<a id="proof-plateau_obstruction"></a>

**Proof**

Choose a weight lift from the deeper of the equal lattices. Each simple raise specializes to zero, so it is divisible by $t$. Dividing once places the result in the preceding lattice, at a weight above the chosen maximal weight. Its specialization is again zero. Thus every raise is divisible by $t^2$.

Modulo $t^2$ the lift now satisfies the highest-weight equations for $\nu+t\rho$. Any central operator acts both by that character and by the character of $\lambda+t\rho$. Use a central lift of the invariant quadratic form. Its two evaluations have equal constants, but the linear coefficient of their difference is nonzero for the strictly positive root deficit $\lambda-\nu$. A nonzero multiple of $t$ cannot annihilate a lift with nonzero reduction modulo $t^2$.

Proof dependencies · [The Harish-Chandra isomorphism](chapter-1.md#stmt-center_hc_isomorphism) · [Central action on a Verma module](chapter-1.md#stmt-center_verma_action)

<a id="proof-jantzen_no_gap"></a>

### Proof of [No equal consecutive nonzero terms](chapter-5.md#stmt-jantzen_no_gap)

The first inclusion is strict because the first term is a proper maximal submodule. At any positive index a repeated nonzero term is proper and has a maximal weight different from the highest label. Its weight is strictly lower. Apply the obstruction just proved.

Proof dependencies · [The first term is the radical](chapter-5.md#stmt-jantzen_first) · [Ruling out a repeated term](chapter-5.md#stmt-plateau_obstruction)

[Back to the top](#top)

<a id="book-5-8"></a>

## 5.8. Determinant Formula

Humphreys, p. 102 · [Verso source](../blueprint/BGGBlueprint/Chapter5.lean#L383)

Use the positive deficit $\nu\in Q_+$. Several Lean declarations take the *relative weight* $-\nu$ as argument. To avoid a sign error let $P(\delta)=p(-\delta)$ here, so $P$ counts partitions into positive roots.

<a id="stmt-shap_matrix"></a>

### The universal Gram matrix

*Definition*

Let $W_\nu$ be the set of ordered negative PBW words of weight $-\nu$. Define the universal Gram matrix $S_\nu=(\operatorname{pr}(\tau(u)v))_{u,v\in W_\nu}$ and put $D_\nu=\det S_\nu$. Its evaluation at $\lambda$ is the determinant of the weight form on $M(\lambda)_{\lambda-\nu}$.

**Lean declarations**

- [`BGG.Verma.shapovalovMatrix`](../BGG/Verma/ShapovalovMatrix.lean#L57)
- [`BGG.Verma.shapovalovDeterminant`](../BGG/Verma/ShapovalovMatrix.lean#L95)
- [`BGG.Verma.shapovalovDeterminant_specialize`](../BGG/Verma/ShapovalovMatrix.lean#L100)

Statement dependencies · [The universal pairing](chapter-3.md#stmt-universal_pairing) · [A PBW basis in each weight](chapter-1.md#stmt-verma_weight_basis)

<a id="stmt-shap_product"></a>

### The product over roots and integers

*Definition*

For $q_{\alpha,r}(\lambda)=(\lambda+\rho)(h_\alpha)-r$ put

$$
Q_\nu=\prod_{\alpha>0}\prod_{r\geq1}
      q_{\alpha,r}^{P(\nu-r\alpha)},\qquad
d_\nu=\sum_{u\in W_\nu}\ell(u).
$$

Here $\ell(u)$ denotes the number of letters in a word. Only finitely many exponents are nonzero.

**Lean declarations**

- [`BGG.Center.shapovalovFactorProduct`](../BGG/Center/ShapovalovFactorProduct.lean#L63)
- [`BGG.Center.rootWallPolynomial`](../BGG/Center/RootWallPolynomial.lean#L60)
- [`BGG.Verma.partitionDegreeBound`](../BGG/Verma/PartitionDegree.lean#L113)

Statement dependencies · [The universal Gram matrix](chapter-5.md#stmt-shap_matrix)

<a id="stmt-shap_formula"></a>

### The Shapovalov determinant formula

*Theorem*

The Shapovalov determinant satisfies $D_\nu=c_\nu Q_\nu$ for some nonzero scalar $c_\nu$. Changing the ground-field basis multiplies the determinant by the square of a nonzero determinant of change of basis.

[Proof in §5.9](chapter-5.md#proof-shap_formula)

**Lean declarations**

- [`BGG.Center.shapovalovDeterminant_formula`](../BGG/Center/ShapovalovDeterminantFormula.lean#L23)
- [`BGG.Center.shapovalov_formula_via_uniform_elements`](../BGG/Center/ShapovalovUniformFormula.lean#L29)

Statement dependencies · [The product over roots and integers](chapter-5.md#stmt-shap_product) · [The universal Gram matrix](chapter-5.md#stmt-shap_matrix)

<a id="stmt-shap_degree"></a>

### Exact degree of the determinant

*Corollary*

The degree of $D_\nu$ is exactly $d_\nu$.

[Proof in §5.9](chapter-5.md#proof-shap_degree)

**Lean declarations**

- [`BGG.Center.shapovalovDeterminant_totalDegree_eq`](../BGG/Center/ShapovalovDeterminantFormula.lean#L35)

Statement dependencies · [The Shapovalov determinant formula](chapter-5.md#stmt-shap_formula)

<a id="stmt-shap_specialization"></a>

### Specialization and simplicity

*Corollary*

The factorization can be specialized by every algebra map from the Cartan polynomial ring to a commutative $k$-algebra. In particular $M(\lambda)$ is simple if and only if every weight determinant at $\lambda$ is nonzero.

**Lean declarations**

- [`BGG.Center.shapovalovDeterminant_formula_map`](../BGG/Center/ShapovalovDeterminantFormula.lean#L44)
- [`BGG.Verma.simple_iff_shapovalovDeterminants`](../BGG/Verma/ShapovalovMatrix.lean#L179)

Statement dependencies · [The Shapovalov determinant formula](chapter-5.md#stmt-shap_formula)

<a id="proof-shap_specialization"></a>

**Proof**

An algebra map preserves products, powers and determinants. At a field-valued weight the kernel of the specialized weight form is precisely the corresponding part of the radical. All parts vanish exactly when the Verma is simple.

Proof dependencies · [Its radical is the maximal submodule](chapter-3.md#stmt-shap_radical)

<a id="stmt-a2_gram"></a>

### The two-by-two matrix in type A2

*Theorem*

For $A_2$ at $\nu=\alpha+\beta$, with basis $(f_\alpha f_\beta,f_{\alpha+\beta})$ and $a=h_\alpha$, $b=h_\beta$, one gets

$$
S_\nu=\begin{pmatrix}(a+1)b&-b\\-b&a+b\end{pmatrix},
\qquad D_\nu=ab(a+b+1).
$$

**Lean declarations**

- [`BGG.Examples.Sl3.rankTwoUniversalGram_eq`](../BGG/Examples/Sl3/UniversalShapovalovExample.lean#L69)
- [`BGG.Examples.Sl3.rankTwoUniversalGram_det`](../BGG/Examples/Sl3/UniversalShapovalovExample.lean#L98)
- [`BGG.Examples.Sl3.gamma_gram`](../BGG/Examples/Sl3/NegativeGammaBasis.lean#L64)

Statement dependencies · [The universal Gram matrix](chapter-5.md#stmt-shap_matrix)

<a id="proof-a2_gram"></a>

**Proof**

Transfer the first lowering operator across the pairing. Raising $f_\alpha f_\beta v_\lambda$ by $e_\alpha$ gives $(a+1)f_\beta v_\lambda$, and raising the nonsimple root vector gives $-f_\beta v_\lambda$. The last diagonal entry is the coroot value $a+b$. Multiply the diagonal entries and subtract $b^2$. The third factor is the nonsimple wall of Section 4.12.

Proof dependencies · [An explicit rank-two singular vector](chapter-4.md#stmt-a2_uniform_vector) · [Commutators with powers of a lowering operator](chapter-1.md#stmt-simple_powers)

[Back to the top](#top)

<a id="book-5-9"></a>

## 5.9. Details of Shapovalov’s Proof

Humphreys, p. 103 · [Verso source](../blueprint/BGGBlueprint/Chapter5.lean#L432)

The determinant proof has two parts. A degree bound leaves just enough room for the wall factors. The divisibility proof has two independent implementations, one using the rank of the specialized matrix and one using the uniform element.

<a id="stmt-gram_degree_bound"></a>

### Degree of a Gram entry

*Lemma*

Modulo $U\mathfrak n^+$, a positive root operator applied to a negative word is a sum of negative words with Cartan coefficients of degree at most one. For the Gram entry $c(u,v)$,

$$
\deg c(u,v)\leq\min(\ell(u),\ell(v)),\qquad \deg D_\nu\leq d_\nu.
$$

**Lean declarations**

- [`BGG.Center.iota_mul_negative_mem_left`](../BGG/Center/LeftCartanCoefficient.lean#L107)
- [`BGG.Center.shapovalov_coefficient_totalDegree`](../BGG/Center/ShapovalovDegree.lean#L165)
- [`BGG.Center.shapovalovDeterminant_totalDegree`](../BGG/Center/ShapovalovDeterminantDegree.lean#L53)

Statement dependencies · [The universal Gram matrix](chapter-5.md#stmt-shap_matrix)

<a id="proof-gram_degree_bound"></a>

**Proof**

Move the raising operator past the first negative letter. Its commutator is zero, a Cartan element, a negative root vector or a positive root vector. Only the last case needs a further commutation of a positive operator through a shorter word. Reordering Cartan coefficients translates their linear variables without increasing degree. Repeating for the letters of $u$ gives one bound, and symmetry gives the other. In each determinant product take the row bounds and sum them.

Proof dependencies · [Commutators with powers of a lowering operator](chapter-1.md#stmt-simple_powers) · [Reading off the Cartan term](chapter-1.md#stmt-center_projection_formula)

<a id="stmt-partition_degree"></a>

### Counting the degree by partitions

*Lemma*

The root product has degree $d_\nu=\sum_{\alpha>0}\sum_{r>0}P(\nu-r\alpha)$.

**Lean declarations**

- [`BGG.Verma.partitionDegreeBound_eq_sum_partitions`](../BGG/Verma/PartitionDegree.lean#L171)
- [`BGG.Center.shapovalovFactorProduct_totalDegree`](../BGG/Center/ShapovalovFactorProduct.lean#L75)

Statement dependencies · [The product over roots and integers](chapter-5.md#stmt-shap_product)

<a id="proof-partition_degree"></a>

**Proof**

A partition containing $m$ copies of $\alpha$ contributes once to each threshold $1,\ldots,m$. Removing $r$ copies bijects partitions meeting the $r$th threshold with those of $\nu-r\alpha$. Sum over thresholds and roots. Each wall polynomial has degree one.

<a id="stmt-kernel_wall_power"></a>

### Divisibility from the kernel on a wall

*Lemma*

On the wall $q_{\alpha,r}=0$ the specialized Gram matrix has nullity at least $P(\nu-r\alpha)$. Consequently $q_{\alpha,r}^{P(\nu-r\alpha)}$ divides $D_\nu$.

**Lean declarations**

- [`BGG.Verma.root_wall_gram_kernel_lower_bound`](../BGG/Verma/RootWallGramKernel.lean#L89)
- [`BGG.Center.X_pow_corank_dvd_det`](../BGG/Center/RootWallMatrixOrder.lean#L25)
- [`BGG.Center.rootWallPolynomial_pow_dvd_shapovalovDeterminant`](../BGG/Center/RootWallDivisibility.lean#L120)

Statement dependencies · [The universal Gram matrix](chapter-5.md#stmt-shap_matrix) · [Embedding along an integral root](chapter-4.md#stmt-root_embedding)

<a id="proof-kernel_wall_power"></a>

**Proof**

The embedded Verma with highest weight $\lambda-r\alpha$ lies in the maximal submodule. Its part at weight $\lambda-\nu$ gives the required independent null vectors. Restrict the matrix to a line transverse to the wall, with parameter $t$. Choose a constant change of basis putting independent null vectors into the last columns at $t=0$. Each of these columns is divisible by $t$, and multilinearity gives the required order. Varying the point on the wall converts the order bound back into polynomial divisibility by the wall equation.

Proof dependencies · [Its radical is the maximal submodule](chapter-3.md#stmt-shap_radical) · [Weight coefficients of a Verma module](chapter-1.md#stmt-verma_character_coefficients)

<a id="stmt-uniform_wall_power"></a>

### Divisibility from uniform elements

*Lemma*

There is also a unitriangular polynomial change of basis $A$ for which $A^{\mathsf T}S_\nu A$ has $P(\nu-r\alpha)$ columns divisible by $q_{\alpha,r}$ and has determinant $D_\nu$.

**Lean declarations**

- [`BGG.Verma.uniform_wall_word`](../BGG/Verma/UniformWallWord.lean#L42)
- [`BGG.Verma.uniform_wall_congruence`](../BGG/Verma/UniformWallCongruence.lean#L39)
- [`BGG.Verma.root_wall_power_via_uniform_element`](../BGG/Verma/UniformWallCongruence.lean#L87)
- [`BGG.Center.shapovalov_factor_divides_via_uniform_elements`](../BGG/Center/ShapovalovUniformFormula.lean#L22)

Statement dependencies · [A uniform Shapovalov element](chapter-4.md#stmt-uniform_element) · [The universal Gram matrix](chapter-5.md#stmt-shap_matrix)

<a id="proof-uniform_wall_power"></a>

**Proof**

Multiply the PBW words of weight $-\nu+r\alpha$ by the normalized Shapovalov element. Their highest negative monomials are obtained by adding a fixed exponent vector, so they are distinct. Reserve the corresponding basis positions and leave the other columns unchanged. After sorting by negative degree all lower corrections are strictly triangular. Thus $\det A=1$.

The commutator condition forces the selected columns to vanish after restriction to the wall. Equivalently, their polynomial entries have the linear wall factor. Extracting it once from each selected column gives the desired power without invoking the kernel estimate.

Proof dependencies · [Leading terms of products](appendix-a.md#stmt-leading_product)

<a id="stmt-shap_divisibility"></a>

### Combining the wall factors

*Theorem*

The product $Q_\nu$ divides $D_\nu$.

**Lean declarations**

- [`BGG.Center.shapovalovFactorProduct_dvd_determinant`](../BGG/Center/ShapovalovDeterminantFormula.lean#L15)
- [`BGG.Center.rootWallPolynomial_associated_iff`](../BGG/Center/RootWallFactors.lean#L59)
- [`BGG.Center.rootWallPolynomial_prime`](../BGG/Center/RootWallFactors.lean#L93)

Statement dependencies · [The product over roots and integers](chapter-5.md#stmt-shap_product)

<a id="proof-shap_divisibility"></a>

**Proof**

Use either wall-power lemma. Distinct positive-root walls give nonassociate prime linear factors. In particular no factor occurs in two different indexed powers. The product of these powers divides the determinant in the polynomial ring.

Proof dependencies · [Divisibility from the kernel on a wall](chapter-5.md#stmt-kernel_wall_power) · [Divisibility from uniform elements](chapter-5.md#stmt-uniform_wall_power)

<a id="stmt-shap_scalar_comparison"></a>

### Comparing leading coefficients

*Lemma*

If nonzero polynomials $p,q$ over a field satisfy $q\mid p$ and $\deg p\leq\deg q$, then $p=cq$ for a nonzero scalar $c$.

**Lean declarations**

- [`BGG.Center.eq_C_mul_of_dvd_of_degree_le`](../BGG/Center/ShapovalovFactorProduct.lean#L34)

<a id="proof-shap_scalar_comparison"></a>

**Proof**

Write $p=qs$. Neither factor is zero. Degree additivity gives $\deg q+\deg s\leq\deg q$, so $s$ has degree zero and is a nonzero constant.

<a id="proof-shap_formula"></a>

### Proof of [The Shapovalov determinant formula](chapter-5.md#stmt-shap_formula)

The determinant is nonzero by specialization at $-\rho$. The product is nonzero and divides it. The upper bound on the determinant degree equals the product degree, leaving only a nonzero constant quotient.

Proof dependencies · [Combining the wall factors](chapter-5.md#stmt-shap_divisibility) · [Degree of a Gram entry](chapter-5.md#stmt-gram_degree_bound) · [Counting the degree by partitions](chapter-5.md#stmt-partition_degree) · [Comparing leading coefficients](chapter-5.md#stmt-shap_scalar_comparison) · [Nondegeneracy over the Cartan ring](chapter-3.md#stmt-universal_nondegeneracy)

<a id="proof-shap_degree"></a>

### Proof of [Exact degree of the determinant](chapter-5.md#stmt-shap_degree)

The nonzero constant does not affect the degree.

Proof dependencies · [Counting the degree by partitions](chapter-5.md#stmt-partition_degree)

<a id="stmt-sharp_degree"></a>

### The sharp off-diagonal estimate

*Theorem*

For distinct ordered words $u,v$ the sharp strict bound is

$$
2\deg c(u,v)<\ell(u)+\ell(v).
$$

On the diagonal equality holds. In particular the minimum bound is strict for different words of equal length.

**Lean declarations**

- [`BGG.Center.shapovalov_strict_off_diagonal`](../BGG/Center/ShapovalovStrictDegree.lean#L52)
- [`BGG.Center.shapovalov_twice_degree_eq_iff`](../BGG/Center/ShapovalovDiagonalDegree.lean#L85)
- [`BGG.Center.shapovalov_strict_min_of_length_eq`](../BGG/Center/ShapovalovStrictDegree.lean#L58)
- [`BGG.Examples.Sl3.strict_minimum_counterexample`](../BGG/Examples/Sl3/OffDiagonalDegree.lean#L59)

Statement dependencies · [Degree of a Gram entry](chapter-5.md#stmt-gram_degree_bound)

<a id="proof-sharp_degree"></a>

**Proof**

Unequal lengths give the strict doubled bound immediately. At equal length a top-degree Cartan contribution requires a complete matching of positive and negative root letters into opposite pairs. A commutator producing a root instead of a Cartan factor loses degree. Thus equality forces the same multiset, and ordered words with that multiset coincide. All nondiagonal determinant permutations lose degree. Since the determinant attains the full degree, each diagonal entry must attain its own bound.

Proof dependencies · [Exact degree of the determinant](chapter-5.md#stmt-shap_degree) · [The two-by-two matrix in type A2](chapter-5.md#stmt-a2_gram)

The strict minimum inequality for all unequal words would be false. In the matrix of Section 5.8 the off-diagonal entry $-b$ has degree one, equal to $\min(2,1)$. The doubled bound above is enough for the determinant argument.

[Back to the top](#top)

---

[← Chapter 4](chapter-4.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Chapter 6 →](chapter-6.md)
