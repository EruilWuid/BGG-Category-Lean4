<a id="top"></a>

# Chapter 3. Category O: Methods

[← Chapter 2](chapter-2.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Chapter 4 →](chapter-4.md)

**How can a projective cover be measured?**

The character of a module records how often each simple occurs. It forgets how those simples are joined. In this chapter we recover some of that information by testing against projectives, Verma modules and their restricted duals. BGG reciprocity is the point at which the three tests agree.

We write $\operatorname{Ext}^n$ for Ext in $\mathcal O$. In a short exact sequence $0\to Y\to E\to X\to0$, the first argument of the extension class is $X$. Reversing this convention would reverse several of the inequalities below.

## In this chapter

- [3.1. Hom and Ext](#book-3-1)
- [3.2. Duality in O](#book-3-2)
- [3.3. Duals of Highest Weight Modules](#book-3-3)
- [3.4. The Reflection Group $W_{[\lambda]}$](#book-3-4)
- [3.5. Dominant and Antidominant Weights](#book-3-5)
- [3.6. Tensoring Verma Modules with Finite Dimensional Modules](#book-3-6)
- [3.7. Standard Filtrations](#book-3-7)
- [3.8. Projectives in O](#book-3-8)
- [3.9. Indecomposable Projectives](#book-3-9)
- [3.10. Standard Filtrations of Projectives](#book-3-10)
- [3.11. BGG Reciprocity](#book-3-11)
- [3.12. Example: $\mathfrak{sl}_2(\mathbb C)$](#book-3-12)
- [3.13. Projective Generators and Finite Dimensional Algebras](#book-3-13)
- [3.14. Contravariant Forms](#book-3-14)
- [3.15. Universal Construction](#book-3-15)

**Suggested reading order**

[Restricted transpose duality](chapter-3.md#stmt-duality_restricted) · [Integral reflections generate the stabilizer](chapter-3.md#stmt-integral_stabilizer_theorem) · [The tensor product flag](chapter-3.md#stmt-proj_tensor_flag) · [Projective presentations by tensoring](chapter-3.md#stmt-proj_enough_flagged) · [Essential projective covers](chapter-3.md#stmt-proj_cover) · [BGG reciprocity](chapter-3.md#stmt-proj_reciprocity) · [Dual numbers and the Casimir](chapter-3.md#stmt-sl2_dual_numbers)

**Reading the Lean files**

A Verma filtration stores a chain of submodules, labels and equivalences for its factors. Cover data stores an essential epimorphism. The multiplicity formulas connect these choices to an invariant number, and the duality is a functor out of the opposite category. For explicit algebra, follow the regular rank-one projective to its endomorphism ring.

[Verso source](../blueprint/BGGBlueprint/Chapter3.lean)

<a id="book-3-1"></a>

## 3.1. Hom and Ext

Humphreys, p. 47 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L112)

A morphism between weight modules preserves individual weights. Consequently a map to a Verma module can often be lifted by lifting a single weight vector. For an extension in $\mathcal O$ the middle term must itself be a weight module.

<a id="stmt-verma_extension"></a>

### Extensions of highest-weight modules

*Theorem*

For a highest-weight module $Y$ of weight $\mu$, if $\lambda\not<\mu$ then $\operatorname{Ext}^1(M(\lambda),Y)=0$. This includes the self-extension of a Verma module and the case $Y=L(\mu)$ with $\mu\leq\lambda$.

**Lean declarations**

- [`BGG.StageFiveExt.verma_highestQuotient_subsingleton`](../BGG/CategoryO/StageFiveExt.lean#L54)
- [`BGG.StageFiveExt.verma_simple_subsingleton`](../BGG/CategoryO/StageFiveExt.lean#L33)
- [`BGG.StageFiveExt.verma_self_subsingleton`](../BGG/CategoryO/StageFiveExt.lean#L23)

Statement dependencies · [The abelian category structure](chapter-1.md#stmt-category_abelian) · [The top line and weight bound](chapter-1.md#stmt-cyclic_top)

<a id="proof-verma_extension"></a>

**Proof**

Lift $v_\lambda$ to a vector of weight $\lambda$ in the middle module. Applying a simple raising operator gives an element of $Y$ of strictly higher weight. Such a weight would force $\lambda<\mu$, so every raising operator kills the lift. The universal property produces a section whose composite with the quotient fixes the generator.

Proof dependencies · [Its universal property](chapter-1.md#stmt-verma_universal_property)

<a id="stmt-simple_extension"></a>

### Extensions between simple objects

*Corollary*

One has $\operatorname{Ext}^1(L(\lambda),L(\lambda))=0$. If $\mu<\lambda$ then

$$
\operatorname{Ext}^1(L(\lambda),L(\mu))
  \simeq\operatorname{Hom}(N(\lambda),L(\mu)).
$$

**Lean declarations**

- [`BGG.StageFiveExt.simpleExtHomEquiv`](../BGG/CategoryO/StageFiveExt.lean#L47)
- [`BGG.StageFiveExt.simple_self_subsingleton`](../BGG/CategoryO/StageFiveExt.lean#L28)

Statement dependencies · [Extensions of highest-weight modules](chapter-3.md#stmt-verma_extension)

<a id="proof-simple_extension"></a>

**Proof**

Apply the contravariant Hom sequence to the head sequence of $M(\lambda)$. The next Ext group vanishes. For a lower label there is no nonzero map from $M(\lambda)$ to $L(\mu)$, so the connecting map is an isomorphism. For the equal label the radical lacks the top weight, hence has no nonzero map to the top simple.

Proof dependencies · [The simple head of a cyclic module](chapter-1.md#stmt-cyclic_head)

<a id="stmt-jordan_extension"></a>

### A Jordan extension outside O

*Theorem*

For $\mathfrak{sl}_2$, take the two-dimensional Borel module on which $e=0$ and $h$ has one Jordan block of eigenvalue $\lambda$. Its induction is a nonsplit self-extension of $M(\lambda)$ in all $U$-modules, with middle term outside $\mathcal O$.

**Lean declarations**

- [`BGG.Sl2.jordan_plane`](../BGG/Examples/Sl2/JordanExtension.lean#L28)
- [`BGG.Sl2.jordan_exact`](../BGG/Examples/Sl2/JordanExtension.lean#L44)
- [`BGG.Sl2.jordan_nonsplit`](../BGG/Examples/Sl2/JordanExtension.lean#L61)
- [`BGG.Sl2.jordan_not_in_O`](../BGG/Examples/Sl2/JordanExtension.lean#L71)

Statement dependencies · [The rank-one string formulas](chapter-0.md#stmt-sl2_string)

<a id="proof-jordan_extension"></a>

**Proof**

The invariant line and its quotient have character $\lambda$, and PBW preserves their short exact sequence under induction. At the top the lift of the quotient generator satisfies $(h-\lambda)v=u$ with $u\ne0$ in the embedded top line. Adding a vector of the embedded Verma cannot cancel this defect, because the top component of $(h-\lambda)M(\lambda)$ is zero. Thus no weight lift exists. This also shows precisely where the previous splitting proof would fail.

Proof dependencies · [Bases for the triangular factors](appendix-a.md#stmt-pbw_blocks)

[Back to the top](#top)

<a id="book-3-2"></a>

## 3.2. Duality in O

Humphreys, p. 49 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L147)

The Chevalley anti-involution $\tau$ fixes $\mathfrak h$ and exchanges the chosen simple raising and lowering operators. Dualizing an infinite-dimensional module requires care. A functional in the full vector space dual can be nonzero on infinitely many different weight spaces.

<a id="stmt-duality_restricted"></a>

### Restricted transpose duality

*Definition*

The restricted contravariant dual of $V\in\mathcal O$ is

$$
D V=\bigoplus_\gamma (V_\gamma)^*,\qquad (x f)(v)=f(\tau(x)v).
$$

A morphism $a:V\to W$ induces $D a:D W\to D V$ by precomposition.
The direct sum means that each functional has finite weight support.

**Lean declarations**

- [`BGG.CategoryODuality.obj`](../BGG/CategoryO/Duality.lean#L61)
- [`BGG.CategoryODuality.map`](../BGG/CategoryO/Duality.lean#L73)

Statement dependencies · [The category O](chapter-1.md#stmt-category_o)

<a id="stmt-duality_closure"></a>

### Stability of O under duality

*Theorem*

For every $V\in\mathcal O$, its restricted dual is again in $\mathcal O$. In particular it is finitely generated over $U(\mathfrak g)$.

**Lean declarations**

- [`BGG.IsInCategoryO.weightDual`](../BGG/CategoryO/RestrictedDualClosure.lean#L285)

Statement dependencies · [Restricted transpose duality](chapter-3.md#stmt-duality_restricted)

<a id="proof-duality_closure"></a>

**Proof**

Weightwise duality gives finite-dimensional weight spaces and the same
weight support. Each vector has finite weight support. The weights reachable
from this support by positive roots and lying below one of the finitely
many upper bounds for $V$ form a finite set. Their finite-dimensional
weight spaces contain its positive-nilpotent orbit, proving local finiteness.
For finite generation use the Artinian property of $V$, supplied by its
finite length. An ascending chain of submodules of $D V$ gives a descending
chain of annihilators in $V$. Submodules are weight decomposed, and
finite-dimensional weightwise double annihilators recover them. Thus the
annihilator chain stabilizes only when the original chain stabilizes.
Consequently $D V$ is Noetherian and hence finitely generated. This argument
does not infer finite generation from finite weight spaces alone.

Proof dependencies · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length) · [Finite weight multiplicities](chapter-1.md#stmt-center_o_weight_spaces) · [Submodules and quotients of weight modules](chapter-1.md#stmt-weight_submodules)

<a id="stmt-duality_equivalence"></a>

### The contravariant equivalence

*Theorem*

Restricted duality is a contravariant equivalence of $\mathcal O$ with itself.
Evaluation gives a natural isomorphism $V\cong D D V$.

**Lean declarations**

- [`BGG.CategoryODuality.equivalence`](../BGG/CategoryO/Duality.lean#L178)
- [`BGG.CategoryODuality.bidualIso`](../BGG/CategoryO/Duality.lean#L161)

Statement dependencies · [Restricted transpose duality](chapter-3.md#stmt-duality_restricted)

<a id="proof-duality_equivalence"></a>

**Proof**

The restricted dual is stable under the twisted action and satisfies the
finite-generation, weight-decomposition and local-finiteness conditions
of category O. On each finite-dimensional weight space, evaluation into
the double dual is an isomorphism. Their direct sum is equivariant because
$\tau^2=1$. Precomposition is compatible with evaluation, giving naturality
and the two inverse-equivalence identities.

Proof dependencies · [Stability of O under duality](chapter-3.md#stmt-duality_closure)

<a id="stmt-dual_exact_components"></a>

### Exactness and central summands

*Theorem*

Restricted duality is exact, with $D(M^\chi)\simeq(DM)^\chi$ and $D(M\oplus N)\simeq DM\oplus DN$. It preserves indecomposability.

**Lean declarations**

- [`BGG.CategoryODuality.functor_preservesFiniteLimits`](../BGG/CategoryO/Duality.lean#L204)
- [`BGG.CategoryODuality.functor_preservesFiniteColimits`](../BGG/CategoryO/Duality.lean#L208)
- [`BGG.CentralDuality.projectDualIso`](../BGG/CategoryO/CentralDuality.lean#L106)
- [`BGG.CategoryODuality.dualBiprod`](../BGG/CategoryO/DualIndecomposable.lean#L62)
- [`BGG.CategoryODuality.dual_indecomposable`](../BGG/CategoryO/DualIndecomposable.lean#L69)

Statement dependencies · [Restricted transpose duality](chapter-3.md#stmt-duality_restricted)

<a id="proof-dual_exact_components"></a>

**Proof**

Apply ordinary duality on each finite-dimensional weight space. The resulting exact sequences fit together because maps preserve weights. The transpose fixes central elements, so generalized scalar action survives dualization. Uniqueness of the central decomposition identifies the projected factor. A decomposition of $DM$ would dualize to a decomposition of $M$.

Proof dependencies · [The contravariant equivalence](chapter-3.md#stmt-duality_equivalence) · [Transposition fixes the center](chapter-1.md#stmt-center_transpose) · [The central decomposition](chapter-1.md#stmt-central_decomposition)

<a id="stmt-duality_character"></a>

### Preservation of characters

*Theorem*

Duality satisfies $\operatorname{ch} D V=\operatorname{ch} V$ and
$[D V:L(\nu)]=[V:L(\nu)]$.

**Lean declarations**

- [`BGG.CategoryODuality.formalCharacter_obj`](../BGG/CategoryO/DualityCharacter.lean#L43)
- [`BGG.CategoryODuality.characterMultiplicity_obj`](../BGG/CategoryO/DualityCharacter.lean#L93)

Statement dependencies · [Restricted transpose duality](chapter-3.md#stmt-duality_restricted)

<a id="proof-duality_character"></a>

**Proof**

The weight space of weight $\gamma$ in the dual is the ordinary dual of
$V_\gamma$, so its dimension is unchanged. Equivalently for multiplicities,
dualize a finite composition series. Exact contravariant duality reverses
the series and fixes each simple isomorphism class.

Proof dependencies · [The contravariant equivalence](chapter-3.md#stmt-duality_equivalence) · [Simple modules are self-dual](chapter-3.md#stmt-duality_simple) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length)

<a id="stmt-dual_ext"></a>

### Duality on extension groups

*Theorem*

For all $n\geq0$ there is a $k$-linear equivalence

$$
\operatorname{Ext}^n(M,N)\simeq\operatorname{Ext}^n(DN,DM).
$$

In degree one it sends an extension to its dual sequence. In particular the Ext dimensions between simples are symmetric. Also $[DM]=[M]$ in $K_0(\mathcal O)$.

**Lean declarations**

- [`BGG.CategoryODuality.extDual`](../BGG/CategoryO/RestrictedDualExt.lean#L51)
- [`BGG.CategoryODuality.extDual_class`](../BGG/CategoryO/RestrictedDualExt.lean#L55)
- [`BGG.CategoryODuality.simpleExtSymmetry`](../BGG/CategoryO/RestrictedDualExt.lean#L81)
- [`BGG.CategoryODuality.dual_class`](../BGG/CategoryO/DualIndecomposable.lean#L54)

Statement dependencies · [Exactness and central summands](chapter-3.md#stmt-dual_exact_components)

<a id="proof-dual_ext"></a>

**Proof**

Transpose the morphisms and reverse the short exact sequences. Exactness makes the connecting maps compatible with dualization, and the bidual isomorphism supplies the inverse. The formal construction first treats the connecting class in degree one and then uses dimension shifting. For simple endpoints use their self-duality. In the Grothendieck group equality follows from the equal characters.

Proof dependencies · [Simple modules are self-dual](chapter-3.md#stmt-duality_simple) · [Preservation of characters](chapter-3.md#stmt-duality_character) · [The character lattice](chapter-1.md#stmt-character_group)

<a id="stmt-restricted_tensor"></a>

### Duals of tensor products

*Corollary*

For finite-dimensional $E$ and $M\in\mathcal O$, $D(E\otimes M)\simeq DE\otimes DM$.

**Lean declarations**

- [`BGG.RestrictedDualTensor.equiv`](../BGG/CategoryO/RestrictedDualTensor.lean#L162)
- [`BGG.RestrictedDualTensor.comparison_tmul`](../BGG/CategoryO/RestrictedDualTensor.lean#L86)

Statement dependencies · [Restricted transpose duality](chapter-3.md#stmt-duality_restricted) · [Tensoring with a finite module](chapter-1.md#stmt-finite_tensor_o)

<a id="proof-restricted_tensor"></a>

**Proof**

The product of two functionals gives the comparison on pure tensors. Evaluate a finite-support functional on a weight basis of $E$. Each slice is supported on only finitely many weights of $M$ because the basis is finite. The dual basis reconstructs the functional, giving surjectivity and injectivity.

[Back to the top](#top)

<a id="book-3-3"></a>

## 3.3. Duals of Highest Weight Modules

Humphreys, p. 51 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L235)

<a id="stmt-duality_simple"></a>

### Simple modules are self-dual

*Theorem*

For every weight $\lambda$, $D L(\lambda)\cong L(\lambda)$.

**Lean declarations**

- [`BGG.Verma.simpleQuotient_dual_equiv`](../BGG/CategoryO/HighestWeightDuality.lean#L39)

Statement dependencies · [Restricted transpose duality](chapter-3.md#stmt-duality_restricted) · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient)

<a id="proof-duality_simple"></a>

**Proof**

Duality preserves simplicity. The functional on the highest-weight line,
extended by zero on other weights, is a highest-weight vector of weight
$\lambda$. Indeed the action of a positive root operator on this functional
is computed by first lowering the argument, which gives zero on the top line. The universal property of the Verma
module gives a nonzero map to this simple dual. Its simple quotient is
therefore $L(\lambda)$.

Proof dependencies · [The contravariant equivalence](chapter-3.md#stmt-duality_equivalence)

<a id="stmt-dual_verma_socle"></a>

### The socle of a dual Verma module

*Theorem*

The costandard module $DM(\lambda)$ has a unique simple submodule, isomorphic to $L(\lambda)$. It is contained in every nonzero submodule. All remaining composition factors have lower labels.

**Lean declarations**

- [`BGG.Verma.dualVerma_existsUnique_simpleEnvelopingSubmodule`](../BGG/CategoryO/HighestWeightDualitySocle.lean#L108)
- [`BGG.Verma.dualSocle_le_of_ne_bot`](../BGG/CategoryO/HighestWeightDualitySocle.lean#L58)

Statement dependencies · [Restricted transpose duality](chapter-3.md#stmt-duality_restricted) · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient)

<a id="proof-dual_verma_socle"></a>

**Proof**

Dualize the simple-head projection. A simple submodule of the dual gives a simple quotient of the original Verma and hence has the prescribed label. The label occurs once. Every nonzero submodule contains a simple one by finite length. Character preservation gives the remaining assertion.

Proof dependencies · [Exactness and central summands](chapter-3.md#stmt-dual_exact_components) · [Simple modules are self-dual](chapter-3.md#stmt-duality_simple) · [The highest label occurs once](chapter-1.md#stmt-verma_top_multiplicity)

<a id="stmt-degree_one_orthogonality"></a>

### Hom and first Ext against a costandard

*Theorem*

A nonzero map $M(\mu)\to DM(\lambda)$ has image the simple socle. In particular

$$
\dim\operatorname{Hom}(M(\mu),DM(\lambda))=\delta_{\mu,\lambda},\qquad
\operatorname{Ext}^1(M(\mu),DM(\lambda))=0.
$$

**Lean declarations**

- [`BGG.Verma.finrank_hom_dualVerma`](../BGG/CategoryO/HighestWeightDualityHom.lean#L167)
- [`BGG.VermaDualImage.isZero_or_simple`](../BGG/CategoryO/VermaDualImage.lean#L58)
- [`BGG.StageFiveExt.verma_dualVerma_subsingleton`](../BGG/CategoryO/StageFiveExt.lean#L39)

Statement dependencies · [The socle of a dual Verma module](chapter-3.md#stmt-dual_verma_socle)

<a id="proof-degree_one_orthogonality"></a>

**Proof**

The source bounds the weights of the image by $\mu$, while its socle forces $\lambda\leq\mu$. The target bound gives $\mu\leq\lambda$. For equal labels the map through the head and socle is nonzero and the target top space is one dimensional, proving the image and Hom assertions. To split an extension, lift a highest vector if the target has no higher weight. In the other case dualize and use the same lifting argument with the labels exchanged.

Proof dependencies · [Its universal property](chapter-1.md#stmt-verma_universal_property) · [Extensions of highest-weight modules](chapter-3.md#stmt-verma_extension) · [Exactness and central summands](chapter-3.md#stmt-dual_exact_components)

<a id="stmt-reversed_ext"></a>

### A nonzero reversed extension

*Corollary*

Swapping the two types of modules can produce a nonzero first extension. In rank one, if $m\in\mathbb N$ and $b=-m-2$, then $\operatorname{Ext}^1(DM(b),M(m))\ne0$.

**Lean declarations**

- [`BGG.Sl2.reversed_verma_ext`](../BGG/Examples/Sl2/RegularBlock.lean#L79)
- [`BGG.TwoWeight.Pair.reversed_ext`](../BGG/CategoryO/ReversedVermaExt.lean#L52)

Statement dependencies · [Hom and first Ext against a costandard](chapter-3.md#stmt-degree_one_orthogonality)

<a id="proof-reversed_ext"></a>

**Proof**

Here $M(b)$ is simple and self-dual. The nonsplit projective-cover sequence in Section 3.12 has kernel $M(m)$ and quotient $M(b)$. Transport its nonzero extension class along the self-duality isomorphism.

Proof dependencies · [The regular rank-one projective](chapter-3.md#stmt-sl2_regular_cover)

[Back to the top](#top)

<a id="book-3-4"></a>

## 3.4. The Reflection Group $W_{[\lambda]}$

Humphreys, p. 52 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L281)

Fix $\lambda\in\mathfrak h^*$. A central character allows every label in $W\cdot\lambda$, while the root lattice may exclude some of them from the block. The following subgroup records exactly which labels remain.

<a id="stmt-integral_subsystem"></a>

### The integral roots

*Definition*

For $\xi\in\mathfrak h^*$, put

$$
\Phi_\xi=\{\alpha\in\Phi:\langle\xi,\alpha^\vee\rangle\in\mathbb Z\},\qquad W_{\mathrm{int}}(\xi)=\langle s_\alpha:\alpha\in\Phi_\xi\rangle\subseteq W.
$$

Here an integer is identified with its image in the characteristic-zero field.
The positive system on $\Phi_\xi$ is inherited from $\Phi$.

**Lean declarations**

- [`BGG.Weight.IntegralRoot`](../BGG/Weight/IntegralRoots.lean#L16)
- [`BGG.Weight.integralReflectionGroup`](../BGG/Weight/IntegralRoots.lean#L113)

<a id="stmt-integral_coset_stabilizer"></a>

### The root-coset stabilizer

*Definition*

The root-coset stabilizer of a weight is the actual subgroup

$$
W_{[\xi]}=\{w\in W:w\xi-\xi\in Q\}.
$$

It stabilizes the class of $\xi$ in the additive quotient $\mathfrak h^*/Q$.

**Lean declarations**

- [`BGG.rootLattice`](../BGG/Weight/RootCoset.lean#L17)
- [`BGG.Weight.rootCosetStabilizer`](../BGG/Weight/RootCosetStabilizer.lean#L38)

<a id="stmt-integral_root_system"></a>

### A root system on the integral span

*Theorem*

The integral roots form a reduced crystallographic root system on their span. Its positive roots are precisely $\Phi_\lambda\cap\Phi^+$.

**Lean declarations**

- [`BGG.Weight.integralRootPairing`](../BGG/Weight/IntegralRoots.lean#L51)
- [`BGG.Weight.integralRootSystem_isRootSystem`](../BGG/Weight/IntegralRoots.lean#L77)
- [`BGG.Weight.integralAmbientBase_isPos_iff`](../BGG/Weight/IntegralRootBase.lean#L174)

Statement dependencies · [The integral roots](chapter-3.md#stmt-integral_subsystem)

<a id="proof-integral_root_system"></a>

**Proof**

If $\alpha$ and $\beta$ are integral, reflecting $\beta^\vee$ in $\alpha$ changes it by an integral multiple of $\alpha^\vee$. Its pairing with $\lambda$ remains integral. Restrict the root pairing to the resulting stable subsystem and its span. The ambient positive height is nonzero on every root and selects the required base.

<a id="stmt-integral_stabilizer_theorem"></a>

### Integral reflections generate the stabilizer

*Theorem*

For every weight $\xi$,

$$
W_{\mathrm{int}}(\xi)=W_{[\xi]}.
$$

[Proof in §C.4](appendix-c.md#proof-integral_stabilizer_theorem)

**Lean declarations**

- [`BGG.Weight.integralReflectionGroup_eq_rootCosetStabilizer`](../BGG/Weight/RootCosetStabilizerTheorem.lean#L39)

Statement dependencies · [The integral roots](chapter-3.md#stmt-integral_subsystem) · [The root-coset stabilizer](chapter-3.md#stmt-integral_coset_stabilizer)

<a id="stmt-integral_rho_shift"></a>

### Adding the Weyl vector preserves the subgroup

*Lemma*

The unshifted coset stabilizer satisfies

$$
W_{[\lambda+\rho]}=W_{[\lambda]}.
$$

**Lean declarations**

- [`BGG.Weight.rootCosetStabilizer_add_rho`](../BGG/Weight/RootCosetRhoShift.lean#L31)

Statement dependencies · [The root-coset stabilizer](chapter-3.md#stmt-integral_coset_stabilizer)

<a id="proof-integral_rho_shift"></a>

**Proof**

For a simple reflection, $s_i\rho-\rho=-\alpha_i$ belongs to the root lattice.
The lattice is Weyl-stable, so induction on a reflection word gives
$w\rho-\rho\in Q$ for every $w\in W$. Adding this lattice element does
not change whether $w\lambda-\lambda$ belongs to $Q$.

The reflection generation statement is proved in [Appendix C](appendix-c.md#top). In particular the same subgroup controls the dot translates of $\lambda$ lying in $\lambda+Q$.

<a id="stmt-b2_short"></a>

### The short-root subsystem in type B2

*Corollary*

In type $B_2$ let $\alpha$ be the short simple root and $\beta$ the long one. At $\lambda=\alpha/2$ the integral roots are the four short roots. The positive subsystem has base $\{\alpha,s_\beta\alpha\}$, with $s_\beta\alpha=\alpha+\beta$.

**Lean declarations**

- [`BGG.Examples.TypeB2.IsB2.integral_base`](../BGG/Examples/TypeB2/IntegralBase.lean#L66)
- [`BGG.Examples.TypeB2.IsB2.card_integral`](../BGG/Examples/TypeB2/IntegralBase.lean#L90)
- [`BGG.Examples.TypeB2.IsB2.new_simple`](../BGG/Examples/TypeB2/IntegralBase.lean#L80)

Statement dependencies · [A root system on the integral span](chapter-3.md#stmt-integral_root_system)

<a id="proof-b2_short"></a>

**Proof**

The two short positive roots are orthogonal. Their coroot values at $\alpha/2$ are one and zero. The two long roots have half-integral, nonintegral values. Negation preserves integrality. The two positive short roots are independent and exhaust the positive subsystem, so both must be simple there.

[Back to the top](#top)

<a id="book-3-5"></a>

## 3.5. Dominant and Antidominant Weights

Humphreys, p. 54 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L337)

<a id="stmt-integral_shifted_dominance"></a>

### Shifted dominance

*Definition*

A weight $\lambda$ is shifted dominant here if, for every positive root
$\alpha$, the value $\langle\lambda+\rho,\alpha^\vee\rangle$ is not a
negative integer. This allows nonintegral and singular weights.

**Lean declarations**

- [`BGG.Verma.ShiftedDominant`](../BGG/Verma/NonintegralDominant.lean#L16)

<a id="stmt-antidominance"></a>

### Antidominance

*Definition*

A weight is antidominant when no positive root has a strictly positive integral pairing with $\lambda+\rho$. Its integral dot orbit is $W_{[\lambda]}\cdot\lambda$. Dominance and antidominance allow zero pairings.

**Lean declarations**

- [`BGG.Weight.ShiftedAntidominant`](../BGG/Weight/IntegralSimpleSigns.lean#L82)
- [`BGG.Weight.integralDotOrbit`](../BGG/Weight/IntegralDotOrbit.lean#L32)

Statement dependencies · [The integral roots](chapter-3.md#stmt-integral_subsystem) · [The shifted Weyl action](chapter-1.md#stmt-dot_action)

<a id="stmt-integral_antidominance"></a>

### Simple tests for antidominance

*Definition*

A weight $\lambda$ is shifted regular antidominant here if every integral
value $\langle\lambda+\rho,\alpha^\vee\rangle$, for $\alpha>0$, is a
strictly negative integer. No condition orders its nonintegral values.

**Lean declarations**

- [`BGG.Jantzen.Deformation.ShiftedRegularAntidominant`](../BGG/Jantzen/IntegralSubsystemLength.lean#L51)

<a id="stmt-orbit_extrema"></a>

### Extremal labels in each joint fiber

*Theorem*

A weight $\lambda$ is antidominant precisely when its shifted pairings on the simple coroots of the integral subsystem are nonpositive. This is equivalent to $\lambda\le s_\alpha\cdot\lambda$ for those simple roots, and to $\lambda$ being least in its integral dot orbit. Dually there is a greatest, dominant label. Both extrema are unique.

**Lean declarations**

- [`BGG.Weight.antidominant_iff_simple_nonpos`](../BGG/Weight/IntegralSimpleSigns.lean#L85)
- [`BGG.Weight.antidominant_iff_le_simple`](../BGG/Weight/IntegralOrbitExtrema.lean#L46)
- [`BGG.Weight.antidominant_iff_least`](../BGG/Weight/IntegralOrbitExtrema.lean#L109)
- [`BGG.Weight.dominant_iff_greatest`](../BGG/Weight/IntegralOrbitExtrema.lean#L91)
- [`BGG.Weight.unique_antidominant`](../BGG/Weight/IntegralDotOrbit.lean#L109)
- [`BGG.Weight.unique_dominant`](../BGG/Weight/IntegralDotOrbit.lean#L83)

Statement dependencies · [Antidominance](chapter-3.md#stmt-antidominance) · [Shifted dominance](chapter-3.md#stmt-integral_shifted_dominance)

<a id="proof-orbit_extrema"></a>

**Proof**

Every positive coroot of the subsystem is a nonnegative integral combination of its simple coroots. The formula for one reflection gives the simple inequalities. A reduced word for $w$ then expresses $w\cdot\lambda-\lambda$ as a sum of positive roots with nonnegative integral coefficients, by the length criterion. Starting anywhere in the finite orbit, successive descents terminate at a label satisfying the simple inequalities. Antisymmetry gives uniqueness. Reverse the inequalities for the greatest label.

Proof dependencies · [Integral reflections generate the stabilizer](chapter-3.md#stmt-integral_stabilizer_theorem) · [A root system on the integral span](chapter-3.md#stmt-integral_root_system) · [Descent and strong exchange](chapter-0.md#stmt-weyl_descent)

<a id="stmt-integral_orbit"></a>

### Integral dot orbits

*Corollary*

The intersection $(W\cdot\lambda)\cap(\lambda+Q)$ equals the integral dot orbit. The nonempty intersections of this central fiber with root-lattice cosets have the same size. At the least label $\eta$ the Verma module is simple.

**Lean declarations**

- [`BGG.Weight.orbit_coset_iff`](../BGG/Weight/IntegralDotOrbit.lean#L48)
- [`BGG.Weight.integralOrbitEquiv`](../BGG/Weight/IntegralOrbitComparison.lean#L60)
- [`BGG.Weight.integralOrbit_card`](../BGG/Weight/IntegralOrbitComparison.lean#L72)
- [`BGG.Verma.simple_of_dot_minimal`](../BGG/Verma/OrbitSimplicity.lean#L18)

Statement dependencies · [Extremal labels in each joint fiber](chapter-3.md#stmt-orbit_extrema)

<a id="proof-integral_orbit"></a>

**Proof**

Transport differences by the ordinary Weyl action. It preserves $Q$, giving bijections between the nonempty intersections. All labels of composition factors of $M(\eta)$ lie in the same intersection and are at most $\eta$. At the least label no lower factor is possible, and the head occurs just once.

Proof dependencies · [The affine translation identity](chapter-1.md#stmt-affine_dot) · [Central characters and dot orbits](chapter-1.md#stmt-center_character_orbits) · [Splitting into root-lattice cosets](chapter-1.md#stmt-coset_decomposition)

[Back to the top](#top)

<a id="book-3-6"></a>

## 3.6. Tensoring Verma Modules with Finite Dimensional Modules

Humphreys, p. 56 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L375)

<a id="stmt-tensor_identity"></a>

### The tensor identity for induction

*Theorem*

For a Lie algebra homomorphism $\mathfrak a\to\mathfrak g$, a $\mathfrak g$-module $E$ and an $\mathfrak a$-module $V$, there is an isomorphism natural in both arguments

$$
\operatorname{Ind}(\operatorname{Res}E\otimes V)\simeq E\otimes\operatorname{Ind}V .
$$

**Lean declarations**

- [`BGG.TensorIdentity.tensorIdentityNatIso`](../BGG/Verma/TensorIdentityNatural.lean#L53)
- [`BGG.TensorIdentity.tensorIdentityIso_unit`](../BGG/Verma/TensorIdentityNatural.lean#L34)

Statement dependencies · [Lie modules and enveloping actions](chapter-0.md#stmt-lie_and_uea)

<a id="proof-tensor_identity"></a>

**Proof**

Send $1\otimes(e\otimes v)$ to $e\otimes(1\otimes v)$. The diagonal Lie action makes the seed compatible with the balancing equations, so induction extends it. For the inverse use the same seed in the reverse direction, curried into a Hom space with its commutator action. The composites agree with the identity on the generating tensors. Checking those tensors again proves both naturality identities.

<a id="stmt-proj_tensor_flag"></a>

### The tensor product flag

*Theorem*

If $E$ is any finite-dimensional $\mathfrak g$-module, then
$E\otimes M(\lambda)$ has a Verma flag of length $\dim E$, with
multiplicity $\dim E_{\mu-\lambda}$ at $\mu$.

**Lean declarations**

- [`BGG.Verma.exists_finite_tensorVermaFiltration_with_multiplicities`](../BGG/Verma/FiniteTensorMultiplicity.lean#L46)

Statement dependencies · [Standard filtrations](chapter-3.md#stmt-proj_verma_flag)

<a id="proof-proj_tensor_flag"></a>

**Proof**

Restrict $E$ to the Borel. Lie's theorem supplies a flag with
one-dimensional quotients, and Cartan semisimplicity counts those
quotients by ordinary weight-space dimension. Tensor this flag with the
one-dimensional Borel module of character $\lambda$. Induction to
$\mathfrak g$ is exact because PBW makes its enveloping algebra free as
a right Borel enveloping module. The tensor identity identifies the
induced module with the stated tensor product. A Borel quotient of weight
$\eta$ induces $M(\lambda+\eta)$, proving both assertions.

<a id="stmt-direct_tensor_flag"></a>

### A direct construction by weight lines

*Theorem*

There is a second construction of this flag by ordering a homogeneous basis of $E$. The tensor product contains $M(\lambda+\eta)$ for any maximal weight $\eta$ of $E$, and surjects onto $M(\lambda+\zeta)$ for any minimal weight $\zeta$.

**Lean declarations**

- [`BGG.DirectVermaFlag.tensor_verma_flag`](../BGG/Verma/DirectTensorFlag.lean#L72)
- [`BGG.DirectVermaFlag.layerMap_bijective`](../BGG/Verma/DirectTensorFlag.lean#L45)
- [`BGG.DirectVermaFlag.right_contains_maximal`](../BGG/Verma/DirectTensorExtremes.lean#L79)
- [`BGG.DirectVermaFlag.right_surjects_minimal`](../BGG/Verma/DirectTensorExtremes.lean#L86)

Statement dependencies · [Standard filtrations](chapter-3.md#stmt-proj_verma_flag)

<a id="proof-direct_tensor_flag"></a>

**Proof**

Order the weight basis so larger weights enter first, breaking ties arbitrarily. Adjoin the tensors of the basis vectors with $v_\lambda$ successively. These tensors generate, by moving Lie operators between the two factors. The image of each new tensor is maximal modulo the preceding submodule and gives a Verma surjection onto that layer. The sum of the proposed Verma characters is the character of the tensor product. At each weight the sum of the kernel dimensions is therefore zero. Every layer map is an isomorphism. The ordering can start at any chosen maximal weight or end at a chosen minimal one.

Proof dependencies · [The formal character in O](chapter-1.md#stmt-category_character) · [The Verma series](chapter-1.md#stmt-verma_series) · [Its universal property](chapter-1.md#stmt-verma_universal_property)

<a id="stmt-sl2_tensor_blocks"></a>

### Central summands in rank one

*Corollary*

For $\mathfrak{sl}_2$, $L(m)\otimes M(0)$ has a top component $M(m)$. For every $j>0$ with $k=m-2j\geq0$ it also has a component $P(-k-2)$. When $m$ is odd there is in addition the singular component $M(-1)$.

**Lean declarations**

- [`BGG.Sl2.tensorZero_decomposition`](../BGG/Examples/Sl2/TensorProjectiveBlocks.lean#L143)
- [`BGG.Sl2.top_component`](../BGG/Examples/Sl2/TensorProjectiveBlocks.lean#L78)
- [`BGG.Sl2.singular_component`](../BGG/Examples/Sl2/TensorProjectiveBlocks.lean#L85)
- [`BGG.Sl2.paired_component`](../BGG/Examples/Sl2/TensorProjectiveBlocks.lean#L93)

Statement dependencies · [The tensor product flag](chapter-3.md#stmt-proj_tensor_flag) · [The central decomposition](chapter-1.md#stmt-central_decomposition)

<a id="proof-sl2_tensor_blocks"></a>

**Proof**

The Verma labels are $m,m-2,\ldots,-m$. Pair those having equal Casimir eigenvalues. The top label has no mate, and $-1$ is fixed if present. Each two-label component has a flag containing each member once. The tensor product is projective, so these flag multiplicities and the rank-one cover calculation identify its summands.

Proof dependencies · [The regular rank-one projective](chapter-3.md#stmt-sl2_regular_cover) · [Tensoring preserves projectivity](chapter-3.md#stmt-projective_finite_tensor)

[Back to the top](#top)

<a id="book-3-7"></a>

## 3.7. Standard Filtrations

Humphreys, p. 58 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L424)

<a id="stmt-proj_verma_flag"></a>

### Standard filtrations

*Definition*

A Verma flag of $V$ is a finite chain of submodules
$0=V_0\subset V_1\subset\cdots\subset V_r=V$ together with weights
$\lambda_i$ and isomorphisms $V_i/V_{i-1}\cong M(\lambda_i)$.
Its multiplicity at $\mu$ is the number of indices with $\lambda_i=\mu$.

**Lean declarations**

- [`BGG.StandardFiltration`](../BGG/CategoryO/StandardFiltration.lean#L13)
- [`BGG.VermaFiltration`](../BGG/CategoryO/StandardFiltrationCharacter.lean#L18)

Statement dependencies · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="stmt-flag_invariants"></a>

### Multiplicities in a flag

*Theorem*

The flag multiplicities $(V:M(\mu))$ and the total length are independent of the chosen Verma flag.

**Lean declarations**

- [`BGG.StandardFiltration.verma_multiplicity_independent`](../BGG/CategoryO/StandardFiltrationCharacter.lean#L83)
- [`BGG.StandardFiltration.verma_length_independent`](../BGG/CategoryO/StandardFiltrationCharacter.lean#L99)
- [`BGG.StandardFiltration.verma_character`](../BGG/CategoryO/StandardFiltrationCharacter.lean#L50)

Statement dependencies · [Standard filtrations](chapter-3.md#stmt-proj_verma_flag)

<a id="proof-flag_invariants"></a>

**Proof**

The character of the filtered object is the sum of its Verma characters. Their independence makes each multiplicity a coordinate. The sum of the multiplicities equals the flag length.

Proof dependencies · [Simple and standard character bases](chapter-1.md#stmt-two_character_bases)

<a id="stmt-flag_maximum"></a>

### Extracting a maximal standard

*Theorem*

At a maximal weight $\mu$ of a Verma-filtered module a nonzero highest vector generates a copy of $M(\mu)$ with Verma-filtered quotient.

**Lean declarations**

- [`BGG.StandardFiltration.extract_at_vector`](../BGG/CategoryO/MaximalWeightFlag.lean#L33)
- [`BGG.StandardFiltration.extract_maximal`](../BGG/CategoryO/MaximalWeightFlag.lean#L48)

Statement dependencies · [Standard filtrations](chapter-3.md#stmt-proj_verma_flag)

<a id="proof-flag_maximum"></a>

**Proof**

Follow the map from $M(\mu)$ into the first step of the flag containing its image. Its projection to that step's Verma quotient is nonzero. Maximality forces equality of the two highest weights. The projection is a nonzero scalar endomorphism, hence an isomorphism. Split off that layer and pass the remaining flag to the quotient.

Proof dependencies · [Its universal property](chapter-1.md#stmt-verma_universal_property) · [The simple head of a cyclic module](chapter-1.md#stmt-cyclic_head)

<a id="stmt-proj_flag_retract"></a>

### Closure under direct summands

*Theorem*

Every module direct summand of a Verma-filtered object of category O
has a Verma flag.

**Lean declarations**

- [`BGG.StandardFiltration.of_retract`](../BGG/CategoryO/StandardFiltrationSummandRetract.lean#L22)

Statement dependencies · [Standard filtrations](chapter-3.md#stmt-proj_verma_flag)

<a id="proof-proj_flag_retract"></a>

**Proof**

Write the object as $N\oplus N'$ and induct on flag length. Choose a
maximal weight among the flag labels. It occurs as a nonzero highest-weight
vector, and at least one of its projections to the two summands is nonzero.
The maximal-label reduction theorem for Verma flags says that the resulting
map from the Verma module is injective, and quotienting its image in that
summand leaves a product with a Verma flag of strictly shorter length.
Apply induction to this product, then prepend the removed Verma submodule
to the flag of the affected summand. A retract is such a product via its
section and the kernel of its retraction, so the assertion follows.

<a id="stmt-flag_free"></a>

### A free negative basis

*Corollary*

A module with a Verma flag of length $m$ is free of rank $m$ over $U^-$.

**Lean declarations**

- [`BGG.StandardFiltration.negativeBasis`](../BGG/CategoryO/VermaFlagFree.lean#L81)
- [`BGG.StandardFiltration.free_negative`](../BGG/CategoryO/VermaFlagFree.lean#L88)

Statement dependencies · [Standard filtrations](chapter-3.md#stmt-proj_verma_flag)

<a id="proof-flag_free"></a>

**Proof**

Each step is an extension with a free rank-one quotient after restriction to $U^-$. Split there and concatenate the bases. No splitting over $\mathfrak g$ is required.

Proof dependencies · [A free module over the negative part](chapter-1.md#stmt-verma_negative_realization)

<a id="stmt-flag_kernel"></a>

### Kernels of epimorphisms

*Theorem*

The kernel of a surjection between Verma-filtered modules has a Verma flag. A cokernel of an injection between such modules can fail to have one.

**Lean declarations**

- [`BGG.StandardFiltrationCriterion.kernel_of_verma_quotient`](../BGG/CategoryO/VermaFlagKernels.lean#L55)
- [`BGG.StandardFiltrationCriterion.kernel_has_vermaFiltration`](../BGG/CategoryO/VermaFlagKernels.lean#L26)
- [`BGG.Sl2.Verma.reflected_cokernel_counterexample`](../BGG/Examples/Sl2/VermaFlagCokernel.lean#L63)

Statement dependencies · [Standard filtrations](chapter-3.md#stmt-proj_verma_flag)

<a id="proof-flag_kernel"></a>

**Proof**

Apply Hom into each dual Verma module. The vanishing in degrees one and two for the outer filtered modules gives degree-one vanishing for the kernel, so the criterion of Section 6.13 applies. In rank one the embedding $M(-m-2)\to M(m)$ has nonzero finite-dimensional cokernel. Such a module cannot be free of positive rank over the polynomial algebra $U^-$.

Proof dependencies · [The rank-one Verma sequence](chapter-1.md#stmt-sl2_verma_sequence) · [A free negative basis](chapter-3.md#stmt-flag_free) · [The Ext criterion for a standard filtration](chapter-6.md#stmt-flag_ext_test)

<a id="stmt-flag_hom"></a>

### Counting standards by Hom

*Theorem*

For any Verma-filtered $V$ the multiplicity $(V:M(\mu))$ is $\dim\operatorname{Hom}(V,DM(\mu))$.

**Lean declarations**

- [`BGG.StandardFiltration.finrank_hom_dualVerma_eq_multiplicity`](../BGG/CategoryO/StandardFiltrationHomMultiplicity.lean#L20)

Statement dependencies · [Standard filtrations](chapter-3.md#stmt-proj_verma_flag) · [Restricted transpose duality](chapter-3.md#stmt-duality_restricted)

<a id="proof-flag_hom"></a>

**Proof**

Apply Hom into $DM(\mu)$ to each short exact sequence of the flag. First Ext vanishing gives exactness at the last Hom space. A Verma factor contributes one for a matching label and zero otherwise.

Proof dependencies · [Hom and first Ext against a costandard](chapter-3.md#stmt-degree_one_orthogonality)

[Back to the top](#top)

<a id="book-3-8"></a>

## 3.8. Projectives in O

Humphreys, p. 60 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L494)

An object $P$ is projective if every map out of it lifts along every epimorphism. A good first candidate is a Verma module whose generator has no room to move upwards.

<a id="stmt-dominant_projective"></a>

### Dominant standards are projective

*Theorem*

A shifted dominant Verma module is projective in $\mathcal O$. For any $\lambda$, $M(\lambda)$ is projective in the full subcategory of objects supported on weights at most $\lambda$.

**Lean declarations**

- [`BGG.CategoryO.verma_projective_in_categoryO`](../BGG/CategoryO/ProjectiveGlobal.lean#L124)
- [`BGG.CategoryO.boundedVerma_projective`](../BGG/CategoryO/VermaTruncation.lean#L52)

Statement dependencies · [Shifted dominance](chapter-3.md#stmt-integral_shifted_dominance) · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-dominant_projective"></a>

**Proof**

In the truncated category lift the generator as a weight vector. The support bound makes the lift maximal. In the full category first project to the central character and root coset of the source. All simple labels there are at most the dominant label, so the same argument applies to the projected epimorphism. Compose the lift with the summand inclusion.

Proof dependencies · [Extremal labels in each joint fiber](chapter-3.md#stmt-orbit_extrema) · [The central decomposition](chapter-1.md#stmt-central_decomposition) · [Its universal property](chapter-1.md#stmt-verma_universal_property)

<a id="stmt-projective_finite_tensor"></a>

### Tensoring preserves projectivity

*Theorem*

Tensoring on either side by a finite-dimensional representation preserves projectives and injectives.

**Lean declarations**

- [`BGG.CategoryO.finiteTensorObject_projective`](../BGG/CategoryO/ProjectiveTensorCategory.lean#L74)
- [`BGG.FiniteTensorInjective.rightTensor_projective`](../BGG/CategoryO/FiniteTensorInjective.lean#L70)
- [`BGG.FiniteTensorInjective.tensor_injective`](../BGG/CategoryO/FiniteTensorInjective.lean#L45)
- [`BGG.FiniteTensorInjective.rightTensor_injective`](../BGG/CategoryO/FiniteTensorInjective.lean#L66)

Statement dependencies · [Tensoring with a finite module](chapter-1.md#stmt-finite_tensor_o)

<a id="proof-projective_finite_tensor"></a>

**Proof**

Tensoring by the ordinary dual is both a left and a right adjoint of tensoring by the given finite module. Both functors are exact. Adjunction therefore turns the required lifting or extension problem into one for the original projective or injective. The tensor flip exchanges the two orders.

<a id="stmt-proj_enough_flagged"></a>

### Projective presentations by tensoring

*Theorem*

Every object of $\mathcal O$ is a quotient of a projective object with a
Verma flag.

**Lean declarations**

- [`BGG.CategoryO.verma_projectivePresentation_with_filtration`](../BGG/CategoryO/ProjectiveEnoughVerma.lean#L24)
- [`BGG.CategoryO.projectivePresentation_with_filtration`](../BGG/CategoryO/ProjectiveEnoughFlagged.lean#L110)

Statement dependencies · [Standard filtrations](chapter-3.md#stmt-proj_verma_flag)

<a id="proof-proj_enough_flagged"></a>

**Proof**

For a weight $\lambda$, choose a sufficiently large dominant integral
shift $\nu=n\rho$ so that $\lambda+\nu$ is maximal in its Weyl dot orbit
for the root order. The maximal-weight projectivity theorem makes
$M(\lambda+\nu)$ projective in the full category O. The ordinary
contragredient dual $E=L(\nu)^*$ is finite dimensional, and tensor-Hom
adjunction shows that tensoring by $E$ preserves projectives. The Borel
character quotient of $E$ of weight $-\nu$, together with the tensor
identity, gives a surjection
$E\otimes M(\lambda+\nu)\twoheadrightarrow M(\lambda)$.
The tensor flag theorem supplies its source with a Verma flag. Composing
with simple-head quotients gives such presentations of simples. For the induction step along
a finite composition series, lift the projective presentation of
the quotient across the extension and add the presentation of the
subobject. The direct sum maps surjectively onto the extension, remains
projective, and has the concatenated Verma flag.

Proof dependencies · [The tensor product flag](chapter-3.md#stmt-proj_tensor_flag) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length)

<a id="stmt-enough_both"></a>

### Enough projectives and injectives

*Corollary*

The category has enough projectives and enough injectives.

**Lean declarations**

- [`BGG.CategoryO.enoughProjectives`](../BGG/CategoryO/ProjectiveEnough.lean#L80)
- [`BGG.CategoryO.enoughInjectives`](../BGG/CategoryO/ProjectiveEnoughInjectives.lean#L17)

Statement dependencies · [The abelian category structure](chapter-1.md#stmt-category_abelian)

<a id="proof-enough_both"></a>

**Proof**

Use the preceding surjections. To embed $X$ into an injective, choose a projective surjecting onto $DX$ and dualize. The dual of a projective is injective by exact contravariant equivalence, and evaluation identifies $X$ with its bidual.

Proof dependencies · [Projective presentations by tensoring](chapter-3.md#stmt-proj_enough_flagged) · [Exactness and central summands](chapter-3.md#stmt-dual_exact_components)

[Back to the top](#top)

<a id="book-3-9"></a>

## 3.9. Indecomposable Projectives

Humphreys, p. 62 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L549)

<a id="stmt-proj_cover"></a>

### Essential projective covers

*Definition*

A projective cover of $V$ is a surjection $q:P\to V$ with $P$ projective
and $q$ essential, meaning that every submodule $S\subseteq P$ with $q(S)=V$
equals $P$. Projectivity means that maps from $P$ lift across surjections
in $\mathcal O$.

**Lean declarations**

- [`BGG.FiniteLengthProjectiveCover.Cover`](../BGG/CategoryO/FiniteLengthProjectiveCover.lean#L47)

Statement dependencies · [The category O](chapter-1.md#stmt-category_o)

<a id="stmt-proj_covers_exist"></a>

### Existence of covers

*Theorem*

Every object of $\mathcal O$ has a projective cover.

**Lean declarations**

- [`BGG.ProjectiveClassification.exists_cover`](../BGG/CategoryO/ProjectiveClassification.lean#L36)

Statement dependencies · [Essential projective covers](chapter-3.md#stmt-proj_cover)

<a id="proof-proj_covers_exist"></a>

**Proof**

The enough-projectives construction gives a projective object surjecting
onto the given object. Among its direct summands still surjecting, choose
one of minimal length. If the resulting surjection were not essential,
projectivity and the finite-length Fitting decomposition would produce a
proper direct summand still surjecting. This contradicts minimality.
The use of finite length here concerns objects of category O, not
finite-dimensionality as vector spaces.

Proof dependencies · [Projective presentations by tensoring](chapter-3.md#stmt-proj_enough_flagged) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length)

<a id="stmt-proj_simple_cover"></a>

### Covers of simple objects

*Definition*

Choose a projective cover $P(\lambda)\twoheadrightarrow L(\lambda)$.
The symbol $P(\lambda)$ denotes its source in the full category O.

**Lean declarations**

- [`BGG.ProjectiveClassification.P`](../BGG/CategoryO/ProjectiveClassification.lean#L48)
- [`BGG.ProjectiveClassification.simpleCover`](../BGG/CategoryO/ProjectiveClassification.lean#L44)

Statement dependencies · [Essential projective covers](chapter-3.md#stmt-proj_cover) · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient)

<a id="stmt-proj_indecomposable"></a>

### Indecomposability of simple covers

*Theorem*

The module $P(\lambda)$ is indecomposable and has a unique maximal
submodule, namely the kernel of its simple-head quotient.

**Lean declarations**

- [`BGG.ProjectiveClassification.P_indecomposable`](../BGG/CategoryO/ProjectiveClassification.lean#L53)
- [`BGG.ProjectiveClassification.P_unique_maximal`](../BGG/CategoryO/ProjectiveCoverFlags.lean#L26)

Statement dependencies · [Covers of simple objects](chapter-3.md#stmt-proj_simple_cover)

<a id="proof-proj_indecomposable"></a>

**Proof**

Every proper submodule has proper image in the simple head, since a
surjective restriction would contradict essentiality. Its image is
therefore zero, placing it in the kernel. This proves uniqueness of the
maximal submodule. In a decomposition into two proper summands both would
lie in that kernel, an impossibility.

<a id="stmt-proj_classification"></a>

### Classifying the indecomposable projectives

*Theorem*

Every nonzero indecomposable projective object is isomorphic to
$P(\lambda)$ for exactly one weight $\lambda$.

**Lean declarations**

- [`BGG.ProjectiveClassification.existsUnique_projective_weight`](../BGG/CategoryO/ProjectiveClassification.lean#L167)
- [`BGG.ProjectiveClassification.P_iso_iff`](../BGG/CategoryO/ProjectiveClassification.lean#L141)

Statement dependencies · [Covers of simple objects](chapter-3.md#stmt-proj_simple_cover)

<a id="proof-proj_classification"></a>

**Proof**

Choose a simple quotient of the finite-length projective. Fitting's lemma
makes the quotient essential when its source is indecomposable. Projective
covers of the same simple object are isomorphic by lifting their quotient
maps in both directions and using essentiality. Finally, isomorphic covers
have isomorphic simple heads, and simple highest-weight modules determine
their highest weights uniquely.

Proof dependencies · [Existence of covers](chapter-3.md#stmt-proj_covers_exist) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length)

<a id="stmt-proj_surjects_verma"></a>

### A cover of the standard

*Theorem*

The cover map lifts to a surjection $P(\lambda)\twoheadrightarrow M(\lambda)$
whose composite with the simple-head quotient is the original cover.

**Lean declarations**

- [`BGG.ProjectiveClassification.P_surjects_verma`](../BGG/CategoryO/ProjectiveCoverFlags.lean#L36)

Statement dependencies · [Covers of simple objects](chapter-3.md#stmt-proj_simple_cover) · [The Verma module](chapter-1.md#stmt-verma_module)

<a id="proof-proj_surjects_verma"></a>

**Proof**

Projectivity gives a lift. If its image were proper, it would lie in the
unique maximal submodule of the Verma module. Its composite to the simple
head would then be zero, contradicting the surjectivity of the cover map.

Proof dependencies · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient)

<a id="stmt-proj_central_membership"></a>

### The generalized character of a cover

*Theorem*

Let $\chi_\lambda:Z(U(\mathfrak g))\to k$ be the central character of
$M(\lambda)$. Then $P(\lambda)$ has generalized central character
$\chi_\lambda$. For each central element $z$ and vector $v$, some power
of $z-\chi_\lambda(z)$ annihilates $v$.

**Lean declarations**

- [`BGG.ProjectiveClassification.P_hasGeneralizedCentralCharacter`](../BGG/CategoryO/ProjectiveCentralBlock.lean#L37)

Statement dependencies · [Covers of simple objects](chapter-3.md#stmt-proj_simple_cover) · [The character attached to a weight](chapter-1.md#stmt-center_character)

<a id="proof-proj_central_membership"></a>

**Proof**

Exactness of central projection shows that the generalized-character
component of the projective cover surjects onto its simple head. By
essentiality this component is the whole cover. This proves membership in
the full central-character subcategory, without presupposing that the
cover was chosen there.

<a id="stmt-injective_hulls"></a>

### Injective hulls by duality

*Theorem*

The restricted dual $Q(\lambda)=DP(\lambda)$ is an injective hull of $L(\lambda)$. Each indecomposable injective occurs for exactly one label.

**Lean declarations**

- [`BGG.InjectiveClassification.Q_injective`](../BGG/CategoryO/InjectiveHulls.lean#L36)
- [`BGG.InjectiveClassification.hull_essential`](../BGG/CategoryO/InjectiveHulls.lean#L76)
- [`BGG.InjectiveClassification.existsUnique_injective_weight`](../BGG/CategoryO/InjectiveHulls.lean#L84)

Statement dependencies · [Covers of simple objects](chapter-3.md#stmt-proj_simple_cover)

<a id="proof-injective_hulls"></a>

**Proof**

Dualize the essential projection onto $L(\lambda)$. Exactness gives a monomorphism and reverses the essentiality test. The dual equivalence preserves indecomposability and takes projectives to injectives. Applying it again recovers the cover.

Proof dependencies · [Classifying the indecomposable projectives](chapter-3.md#stmt-proj_classification) · [Exactness and central summands](chapter-3.md#stmt-dual_exact_components) · [Simple modules are self-dual](chapter-3.md#stmt-duality_simple)

<a id="stmt-proj_hom_multiplicity"></a>

### Measuring composition multiplicities by Hom

*Theorem*

For $V\in\mathcal O$,

$$
\dim_k\operatorname{Hom}(P(\nu),V)=[V:L(\nu)].
$$

**Lean declarations**

- [`BGG.ProjectiveMultiplicity.finrank_P_hom_eq_characterMultiplicity`](../BGG/CategoryO/ProjectiveMultiplicity.lean#L154)

Statement dependencies · [Covers of simple objects](chapter-3.md#stmt-proj_simple_cover)

<a id="proof-proj_hom_multiplicity"></a>

**Proof**

On a simple object, the Hom space is zero unless its highest weight is
$\nu$. For $L(\nu)$ it is one dimensional. Every map to a simple
factors through the unique simple head, and an
endomorphism of the simple highest-weight module is scalar because its
highest-weight line is one dimensional and generates it.
Projectivity makes Hom exact, and the Hom spaces are finite dimensional.
Induction on a composition series therefore adds one precisely for each
factor isomorphic to $L(\nu)$.

Proof dependencies · [Indecomposability of simple covers](chapter-3.md#stmt-proj_indecomposable) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length)

<a id="stmt-cover_counts"></a>

### Counting projective summands

*Theorem*

A projective $P$ is a finite direct sum of covers. In any such decomposition the number of copies of $P(\lambda)$ is $\dim\operatorname{Hom}(P,L(\lambda))$. In particular $\dim\operatorname{End}P(\lambda)=[P(\lambda):L(\lambda)]$.

**Lean declarations**

- [`BGG.ProjectiveClassification.finite_cover_sum`](../BGG/CategoryO/ProjectiveDecomposition.lean#L42)
- [`BGG.ProjectiveClassification.summand_count`](../BGG/CategoryO/ProjectiveSummandCount.lean#L63)
- [`BGG.ProjectiveClassification.cover_count`](../BGG/CategoryO/ProjectiveSummandCount.lean#L84)

Statement dependencies · [Covers of simple objects](chapter-3.md#stmt-proj_simple_cover)

<a id="proof-cover_counts"></a>

**Proof**

A summand of a projective is projective. Apply the classification and take maps into a simple module. Only summands with that simple head contribute, each by one dimension. The endomorphism formula is the projective Hom calculation applied to the cover itself.

Proof dependencies · [Krull–Schmidt decomposition](chapter-1.md#stmt-krull_schmidt) · [Classifying the indecomposable projectives](chapter-3.md#stmt-proj_classification) · [Measuring composition multiplicities by Hom](chapter-3.md#stmt-proj_hom_multiplicity)

<a id="stmt-dominant_tensor_hom"></a>

### Hom from a dominant tensor product

*Corollary*

If $\lambda$ is shifted dominant and $E$ is finite dimensional, then

$$
\dim\operatorname{Hom}(M(\lambda)\otimes E,M(\mu))=\dim E_{\mu-\lambda}.
$$

**Lean declarations**

- [`BGG.ProjectiveClassification.dominant_tensor_hom`](../BGG/CategoryO/DominantTensorHom.lean#L61)

Statement dependencies · [Dominant standards are projective](chapter-3.md#stmt-dominant_projective) · [The tensor product flag](chapter-3.md#stmt-proj_tensor_flag)

<a id="proof-dominant_tensor_hom"></a>

**Proof**

Move $E$ to the second argument as $E^*$. The source is the projective cover $M(\lambda)$, so Hom counts occurrences of $L(\lambda)$. Among the Verma factors of $E^*\otimes M(\mu)$ only $M(\lambda)$ can contribute, since $\lambda$ is greatest in its block. Its multiplicity is the dimension of the weight $\lambda-\mu$ in $E^*$.

Proof dependencies · [Measuring composition multiplicities by Hom](chapter-3.md#stmt-proj_hom_multiplicity)

[Back to the top](#top)

<a id="book-3-10"></a>

## 3.10. Standard Filtrations of Projectives

Humphreys, p. 64 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L676)

<a id="stmt-proj_all_flags"></a>

### Standard filtrations of projectives

*Theorem*

Every projective object of $\mathcal O$ admits a Verma flag.

**Lean declarations**

- [`BGG.CategoryO.projective_has_vermaFiltration`](../BGG/CategoryO/ProjectiveFlags.lean#L18)

Statement dependencies · [Standard filtrations](chapter-3.md#stmt-proj_verma_flag)

<a id="proof-proj_all_flags"></a>

**Proof**

The flagged enough-projectives construction supplies a surjection from a
projective object already equipped with a Verma flag. Projectivity splits
this surjection. The direct-summand theorem for Verma-filtered objects
then transfers a flag to the retract. The last step is a specific theorem
about Verma filtrations. It is not a general property of arbitrary flags.

Proof dependencies · [Projective presentations by tensoring](chapter-3.md#stmt-proj_enough_flagged) · [Closure under direct summands](chapter-3.md#stmt-proj_flag_retract)

<a id="stmt-cover_flag_shape"></a>

### The kernel of a cover onto a standard

*Theorem*

Every label $\mu$ of a Verma flag of $P(\lambda)$ satisfies $\mu\ge\lambda$. The label $\lambda$ occurs once. The kernel of a surjection $P(\lambda)\to M(\lambda)$ has a flag with all labels strictly greater than $\lambda$.

**Lean declarations**

- [`BGG.ProjectiveClassification.P_flag_label_le`](../BGG/CategoryO/ProjectiveCoverFlagConstraints.lean#L30)
- [`BGG.ProjectiveClassification.P_flag_self_multiplicity`](../BGG/CategoryO/ProjectiveCoverFlagConstraints.lean#L41)
- [`BGG.ProjectiveClassification.P_verma_kernel_has_strict_vermaFiltration`](../BGG/CategoryO/ProjectiveCoverKernelFlags.lean#L84)

Statement dependencies · [Covers of simple objects](chapter-3.md#stmt-proj_simple_cover) · [Standard filtrations of projectives](chapter-3.md#stmt-proj_all_flags)

<a id="proof-cover_flag_shape"></a>

**Proof**

Test a flag against $DM(\mu)$. Its Hom dimension counts occurrences of $L(\lambda)$ in this costandard object. The support bound and the single top line give the two constraints. To obtain the strict kernel flag, place the unique lowest label last using the splitting criterion for extensions of standards. A surjection to $M(\lambda)$ is zero on the earlier higher layers and induces an invertible map on the last quotient.

Proof dependencies · [Measuring composition multiplicities by Hom](chapter-3.md#stmt-proj_hom_multiplicity) · [Counting standards by Hom](chapter-3.md#stmt-flag_hom) · [Preservation of characters](chapter-3.md#stmt-duality_character)

<a id="stmt-projective_character"></a>

### A projective is determined by its character

*Theorem*

The classes of indecomposable projectives form a basis of their span in $K_0(\mathcal O)$. Two projective objects are isomorphic exactly when their formal characters agree.

**Lean declarations**

- [`BGG.GrothendieckGroup.projectiveClass_linearIndependent`](../BGG/CategoryO/ProjectiveGrothendieckBasis.lean#L46)
- [`BGG.GrothendieckGroup.projectiveBasis`](../BGG/CategoryO/ProjectiveGrothendieckBasis.lean#L63)
- [`BGG.ProjectiveClassification.projective_iso_iff_character`](../BGG/CategoryO/ProjectiveCharacterIso.lean#L53)

Statement dependencies · [The kernel of a cover onto a standard](chapter-3.md#stmt-cover_flag_shape)

<a id="proof-projective_character"></a>

**Proof**

In any finite relation among cover classes select a minimal label with nonzero coefficient. Its Verma coordinate receives only its own contribution, with coefficient one, a contradiction. Equality of projective characters now implies equality of the multiplicities of all covers, and matching those summands gives the isomorphism.

Proof dependencies · [Simple and standard character bases](chapter-1.md#stmt-two_character_bases) · [Counting projective summands](chapter-3.md#stmt-cover_counts)

[Back to the top](#top)

<a id="book-3-11"></a>

## 3.11. BGG Reciprocity

Humphreys, p. 65 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L710)

<a id="stmt-proj_reciprocity"></a>

### BGG reciprocity

*Theorem*

For every $\lambda,\mu\in\mathfrak h^*$, BGG reciprocity gives

$$
(P(\lambda):M(\mu))=[M(\mu):L(\lambda)] .
$$

The left side counts standard layers, while the right side counts simple factors.

**Lean declarations**

- [`BGG.Reciprocity.bgg_reciprocity`](../BGG/CategoryO/BGGReciprocity.lean#L36)
- [`BGG.Reciprocity.bgg_reciprocity_nat`](../BGG/CategoryO/BGGReciprocity.lean#L44)
- [`BGG.Reciprocity.exists_reciprocal_projective_flag`](../BGG/CategoryO/BGGReciprocity.lean#L51)

Statement dependencies · [Covers of simple objects](chapter-3.md#stmt-proj_simple_cover) · [Standard filtrations](chapter-3.md#stmt-proj_verma_flag)

<a id="proof-proj_reciprocity"></a>

**Proof**

A Verma flag exists by projectivity. Apply the two Hom calculations to the same vector space. The flag formula gives

$$
(P(\lambda):M(\mu))=\dim\operatorname{Hom}(P(\lambda),DM(\mu)).
$$

The cover formula identifies this dimension with $[DM(\mu):L(\lambda)]$. Restricted duality preserves simple composition multiplicities. This gives the required identity and explains the reversed order of the labels.

Proof dependencies · [Standard filtrations of projectives](chapter-3.md#stmt-proj_all_flags) · [Counting standards by Hom](chapter-3.md#stmt-flag_hom) · [Measuring composition multiplicities by Hom](chapter-3.md#stmt-proj_hom_multiplicity) · [Preservation of characters](chapter-3.md#stmt-duality_character)

<a id="stmt-projective_criterion"></a>

### The projectivity criterion for a Verma module

*Corollary*

The Verma module $M(\lambda)$ is projective if and only if $\lambda$ is shifted dominant.

**Lean declarations**

- [`BGG.CategoryO.verma_projective_iff_shiftedDominant`](../BGG/CategoryO/ProjectiveVermaCriterion.lean#L94)
- [`BGG.CategoryO.exists_larger_verma_of_not_dominant`](../BGG/CategoryO/ProjectiveVermaCriterion.lean#L66)

Statement dependencies · [Dominant standards are projective](chapter-3.md#stmt-dominant_projective)

<a id="proof-projective_criterion"></a>

**Proof**

If $M(\lambda)$ were projective it would be the cover of its simple head. For a nondominant label there is an embedding into a Verma module of a strictly higher label. Its image contributes $L(\lambda)$ as a factor, forcing an additional standard layer of $P(\lambda)$ by reciprocity. This is incompatible with the one-step flag of $M(\lambda)$. The other implication was proved in Section 3.8.

Proof dependencies · [BGG reciprocity](chapter-3.md#stmt-proj_reciprocity)

[Back to the top](#top)

<a id="book-3-12"></a>

## 3.12. Example: $\mathfrak{sl}_2(\mathbb C)$

Humphreys, p. 66 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L740)

For the regular integral central character of $\mathfrak{sl}_2$, use $a=m\in\mathbb N$, $b=-m-2$ and $c=m(m+2)$. There are two simple labels. The modules $M(a)=P(a)$ and $M(b)=L(b)$ are already known.

<a id="stmt-sl2_regular_cover"></a>

### The regular rank-one projective

*Theorem*

The remaining cover $P(b)$ is self-dual. There is a nonsplit sequence

$$
0\longrightarrow M(a)\longrightarrow P(b)\longrightarrow M(b)\longrightarrow0 .
$$

Its submodules form a chain, with simple layers $L(b),L(a),L(b)$ in order from head to socle.

**Lean declarations**

- [`BGG.Sl2.regular_pair`](../BGG/Examples/Sl2/Indecomposables.lean#L63)
- [`BGG.TwoWeight.Pair.cover_sequence`](../BGG/CategoryO/TwoWeightCover.lean#L58)
- [`BGG.Sl2.lower_cover_self_dual`](../BGG/Examples/Sl2/Indecomposables.lean#L75)
- [`BGG.Sl2.projective_submodules`](../BGG/Examples/Sl2/ProjectiveLayers.lean#L85)

Statement dependencies · [The rank-one Verma sequence](chapter-1.md#stmt-sl2_verma_sequence) · [BGG reciprocity](chapter-3.md#stmt-proj_reciprocity)

<a id="proof-sl2_regular_cover"></a>

**Proof**

Reciprocity gives one standard of each label, and the head forces $M(b)$ to be the quotient. A split sequence would contradict indecomposability. Every proper submodule lies in the unique maximal submodule $M(a)$, whose only nonzero proper submodule is $L(b)$. Thus the socle is essential. Embedding $P(b)$ into the injective hull of $L(b)$ and comparing their finite lengths shows that it is already that hull.

Proof dependencies · [The kernel of a cover onto a standard](chapter-3.md#stmt-cover_flag_shape) · [Injective hulls by duality](chapter-3.md#stmt-injective_hulls)

<a id="stmt-sl2_dual_numbers"></a>

### Dual numbers and the Casimir

*Theorem*

On $P(b)$ write $\epsilon=h^2+2h+4fe-c$. Then $\epsilon\ne0$, $\epsilon^2=0$, and

$$
\operatorname{End}_{\mathcal O}(P(b))\simeq\mathbb C[\epsilon]/(\epsilon^2).
$$

The image of $\epsilon$ is the socle and its kernel is the radical.

**Lean declarations**

- [`BGG.Sl2.casimirEnd_ne`](../BGG/Examples/Sl2/ProjectiveCasimir.lean#L88)
- [`BGG.Sl2.casimirEnd_square`](../BGG/Examples/Sl2/ProjectiveCasimir.lean#L91)
- [`BGG.Sl2.endomorphismAlgebra`](../BGG/Examples/Sl2/ProjectiveCasimir.lean#L97)
- [`BGG.Sl2.endomorphismAlgebra_eps`](../BGG/Examples/Sl2/ProjectiveCasimir.lean#L100)
- [`BGG.Sl2.projective_socle`](../BGG/Examples/Sl2/ProjectiveLayers.lean#L104)
- [`BGG.Sl2.projective_radical`](../BGG/Examples/Sl2/ProjectiveLayers.lean#L117)

Statement dependencies · [The regular rank-one projective](chapter-3.md#stmt-sl2_regular_cover) · [The rank-one Casimir calculation](chapter-1.md#stmt-casimir_rank_one)

<a id="proof-sl2_dual_numbers"></a>

**Proof**

Both standard factors have Casimir scalar $c$, so the defect maps the cover into the kernel of the quotient and kills that kernel. If it were zero, a weight lift of the lower generator would be maximal by the rank-one Casimir relation, giving a forbidden splitting. The defect is thus a nonzero square-zero endomorphism. The cover has two copies of $L(b)$, so its endomorphism space is two dimensional. The identity and the defect are independent and form a basis. The submodule chain identifies the image and kernel.

Proof dependencies · [Counting projective summands](chapter-3.md#stmt-cover_counts)

<a id="stmt-sl2_five"></a>

### Five indecomposables of a regular rank-one block

*Theorem*

Up to isomorphism the five indecomposable objects of this regular integral block are

$$
L(a),\quad L(b),\quad M(a),\quad DM(a),\quad P(b).
$$

In a singular or nonintegral central category every indecomposable is simple.

**Lean declarations**

- [`BGG.Sl2.indecomposable_cases`](../BGG/Examples/Sl2/Indecomposables.lean#L82)
- [`BGG.Sl2.regular_distinct`](../BGG/Examples/Sl2/RegularBlock.lean#L39)
- [`BGG.Sl2.regular_members`](../BGG/Examples/Sl2/RegularBlock.lean#L61)
- [`BGG.Sl2.nonintegral_indecomposable`](../BGG/Examples/Sl2/OtherBlocks.lean#L84)
- [`BGG.Sl2.singular_indecomposable`](../BGG/Examples/Sl2/OtherBlocks.lean#L72)

Statement dependencies · [The regular rank-one projective](chapter-3.md#stmt-sl2_regular_cover)

<a id="proof-sl2_five"></a>

**Proof**

Take a simple quotient of an indecomposable $X$ and lift its projective cover to $X$. For head $L(a)$, the only nontrivial kernel possible in the small cover is its simple socle. If the lift is injective, extending along the inclusion into the large injective cover either gives a retraction or exhibits the large cover as a summand. This leaves $L(a),M(a),P(b)$. For head $L(b)$ the three-step submodule chain in the large cover gives $L(b)$, an embedded injective $DM(a)$ or an embedded injective $P(b)$. An injective subobject splits off. The lengths and simple heads or socles distinguish the five. Outside the regular integral case the simples are projective, so a simple quotient splits immediately.

Proof dependencies · [Classifying the indecomposable projectives](chapter-3.md#stmt-proj_classification) · [Injective hulls by duality](chapter-3.md#stmt-injective_hulls)

[Back to the top](#top)

<a id="book-3-13"></a>

## 3.13. Projective Generators and Finite Dimensional Algebras

Humphreys, p. 68 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L784)

Even when most objects are infinite dimensional over $k$, the endomorphism algebra of one projective generator is finite dimensional. The variance of Hom matters. An endomorphism $a$ acts on $f:G\to M$ by $f\cdot a=f\circ a$, a right action.

<a id="stmt-proj_central_equivalence"></a>

### A finite algebra for a central summand

*Theorem*

Fix $\lambda$ and put $\chi=\chi_\lambda$. Let $G$ be the finite sum
of the chosen central-category projective covers of $L(w\mathbin{\cdot}\lambda)$
over the Weyl group. Repeated weights are allowed. Set
$A=\operatorname{End}(G)$. This is a finite-dimensional algebra, and
$\operatorname{Hom}(G,-)$ is an equivalence from the full generalized
central-character category $\mathcal O_\chi$ to finite-dimensional right
$A$-modules. The right action is precomposition.

**Lean declarations**

- [`BGG.CategoryO.centralCategoryEquivalence`](../BGG/CategoryO/CentralEquivalence.lean#L50)
- [`BGG.CategoryO.centralEndAlgebra_finite`](../BGG/CategoryO/CentralAlgebra.lean#L23)

<a id="proof-proj_central_equivalence"></a>

**Proof**

The classification of central characters places every simple object of
this category among the Weyl dot translates used in $G$. Its projective
summands therefore detect every nonzero object. Induction on length gives
a surjection from finitely many copies of $G$ onto any object. Thus $G$
is a projective generator, and Hom from it is faithful and full, as can
be checked on finite presentations by copies of $G$. Hom finiteness in
category O makes both $A$ and each resulting Hom module finite dimensional.
Conversely a finite-dimensional right $A$-module has a finite presentation
by finite free modules. Realize its matrix of relations as a map between
finite sums of $G$ and take its cokernel. Exactness of Hom realizes the
prescribed module, proving essential surjectivity and the equivalence.

Proof dependencies · [Existence of covers](chapter-3.md#stmt-proj_covers_exist) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length) · [Central characters and dot orbits](chapter-1.md#stmt-center_character_orbits)

<a id="stmt-generator_choices"></a>

### Varying the projective generator

*Theorem*

More generally, choose any finite family of labels with character $\chi$ containing every distinct label at least once. The sum $G$ of their projective covers yields an equivalence with finite-dimensional right $\operatorname{End}(G)$-modules. The same holds for any projective generator whose finite sums surject onto every object of $\mathcal O_\chi$.

**Lean declarations**

- [`BGG.CategoryO.Generator.of_cover_family`](../BGG/CategoryO/GeneratorEquivalence.lean#L91)
- [`BGG.CategoryO.Generator.finite_copies`](../BGG/CategoryO/GeneratorEquivalence.lean#L78)
- [`BGG.CategoryO.Generator.equivalence`](../BGG/CategoryO/GeneratorEquivalence.lean#L49)

Statement dependencies · [Covers of simple objects](chapter-3.md#stmt-proj_simple_cover) · [A generalized central character](chapter-1.md#stmt-central_subcategory)

<a id="proof-generator_choices"></a>

**Proof**

Every nonzero object has a simple quotient. Its cover occurs in $G$ and lifts to give a nonzero map from $G$. Repeat in the quotient by the image and lift again. Noetherianity produces a surjection from a finite sum of copies, and applying this to its kernel supplies a presentation. Hom is exact and faithful. A module map between two images lifts to the presentation by free modules, hence comes from a morphism of the presented objects. Every finite-dimensional module is finitely presented over the finite-dimensional endomorphism algebra. Its relation matrix can be interpreted between sums of $G$, so taking a cokernel proves essential surjectivity.

Proof dependencies · [Measuring composition multiplicities by Hom](chapter-3.md#stmt-proj_hom_multiplicity) · [Finite-dimensional morphism spaces](chapter-1.md#stmt-hom_finiteness) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length)

[Back to the top](#top)

<a id="book-3-14"></a>

## 3.14. Contravariant Forms

Humphreys, p. 68 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L824)

<a id="stmt-contravariant_form"></a>

### Contravariant forms

*Definition*

A contravariant form is a symmetric $k$-bilinear form $B$ such that $B(uv,w)=B(v,\tau(u)w)$ for $u\in U$. We use the Cartan-fixing Chevalley anti-involution of Section 3.2.

**Lean declarations**

- [`BGG.ContravariantForm`](../BGG/Enveloping/ContravariantForm.lean#L21)
- [`BGG.IsContravariant`](../BGG/Enveloping/ContravariantForm.lean#L17)
- [`BGG.Chevalley.rootAntiInvolution`](../BGG/Lie/ChevalleyExistence.lean#L96)

Statement dependencies · [Lie modules and enveloping actions](chapter-0.md#stmt-lie_and_uea)

<a id="stmt-contravariant_orthogonality"></a>

### Weight and central orthogonality

*Theorem*

Different weight spaces are orthogonal. The orthogonal complement of a submodule is a submodule. In $\mathcal O$, distinct generalized central components are orthogonal. Any contravariant form on a highest-weight module pairs its maximal submodule to zero.

**Lean declarations**

- [`BGG.ContravariantForm.root_weight_orthogonal`](../BGG/Enveloping/ContravariantForm.lean#L114)
- [`BGG.IsContravariant.orthogonal`](../BGG/Enveloping/ContravariantForm.lean#L30)
- [`BGG.ContravariantForm.central_orthogonal`](../BGG/CategoryO/ContravariantOrthogonality.lean#L53)
- [`BGG.Verma.form_zero_on_maximal`](../BGG/Verma/HighestWeightContravariance.lean#L46)

Statement dependencies · [Contravariant forms](chapter-3.md#stmt-contravariant_form)

<a id="proof-contravariant_orthogonality"></a>

**Proof**

Move a Cartan element that separates two weights across the form. For a submodule transfer an enveloping element to the other argument using $\tau$. For distinct central characters choose a separating $z$. A large power of $z-\chi(z)$ kills the vector on one side and is invertible on the finite cyclic generalized space on the other. The center is fixed by $\tau$, so the pairing vanishes. Finally a proper submodule has no component in the highest line. Transfer a negative word across the form to reduce every pairing with a proper submodule to that line.

Proof dependencies · [Transposition fixes the center](chapter-1.md#stmt-center_transpose) · [The simple head of a cyclic module](chapter-1.md#stmt-cyclic_head)

<a id="stmt-tensor_form"></a>

### Tensor products of forms

*Theorem*

The rule $B(v\otimes x,w\otimes y)=B_1(v,w)B_2(x,y)$ gives a contravariant form. It is nondegenerate if both factors are nondegenerate, with no dimension restriction.

**Lean declarations**

- [`BGG.ContravariantForm.tensor`](../BGG/Enveloping/ContravariantTensor.lean#L63)
- [`BGG.ContravariantForm.tensor_apply`](../BGG/Enveloping/ContravariantTensor.lean#L87)
- [`BGG.ContravariantForm.tensor_nondegenerate`](../BGG/Enveloping/ContravariantTensor.lean#L91)

Statement dependencies · [Contravariant forms](chapter-3.md#stmt-contravariant_form)

<a id="proof-tensor_form"></a>

**Proof**

The two terms of the diagonal Lie action transfer separately across the pairing. For nondegeneracy express a nonzero tensor using finitely many independent vectors in one factor. Pairing in the other factor gives a nonzero linear combination for a suitable test vector. A second test vector detects this combination. Symmetry gives both kernels.

<a id="stmt-sl2_form"></a>

### The form on a rank-one string

*Corollary*

On the simple rank-one module the normalized form is diagonal on the surviving vectors $f^i v_\lambda$, with diagonal entry $\prod_{j=0}^{i-1}(j+1)(\lambda-j)$.

**Lean declarations**

- [`BGG.Sl2.simple_pairing`](../BGG/Examples/Sl2/SimpleExplicitForm.lean#L64)
- [`BGG.Sl2.explicitSimpleForm_nondegenerate`](../BGG/Examples/Sl2/SimpleExplicitForm.lean#L47)

Statement dependencies · [The rank-one string formulas](chapter-0.md#stmt-sl2_string) · [Contravariant forms](chapter-3.md#stmt-contravariant_form)

<a id="proof-sl2_form"></a>

**Proof**

Move one $f$ across as $e$ and use the raising formula. Iteration gives the product with initial value one. When $\lambda=m\in\mathbb N$ the first zero occurs at $m+1$, precisely where the finite quotient starts killing vectors.

Proof dependencies · [Weight and central orthogonality](chapter-3.md#stmt-contravariant_orthogonality)

[Back to the top](#top)

<a id="book-3-15"></a>

## 3.15. Universal Construction

Humphreys, p. 70 · [Verso source](../blueprint/BGGBlueprint/Chapter3.lean#L858)

<a id="stmt-universal_pairing"></a>

### The universal pairing

*Definition*

For $u,v\in U^-$ define the Cartan-valued pairing $C(u,v)=\operatorname{pr}(\tau(u)v)$. Evaluation at a weight gives a scalar pairing on the negative PBW model of its Verma module.

**Lean declarations**

- [`BGG.Shapovalov.universalPairing`](../BGG/Center/Shapovalov.lean#L73)
- [`BGG.Shapovalov.universalPairing_symmetric`](../BGG/Center/TransposeProjection.lean#L96)

Statement dependencies · [The Cartan projection](chapter-1.md#stmt-center_projection) · [Contravariant forms](chapter-3.md#stmt-contravariant_form)

<a id="stmt-shap_form"></a>

### The Shapovalov form

*Definition*

Let $\tau$ be the Chevalley anti-involution, fixing the Cartan and interchanging positive and negative generators, and let $\operatorname{HC}:U(\mathfrak g)\to U(\mathfrak h)$ be the triangular Cartan projection. The Shapovalov form on $M(\mu)$ is induced by

$$
B_\mu(uv_\mu,wv_\mu)=\operatorname{ev}_\mu\operatorname{HC}(\tau(u)w).
$$

The defining Verma relations lie in the kernels in both variables, so this is well defined. It is symmetric, satisfies $B_\mu(ax,y)=B_\mu(x,\tau(a)y)$, and is normalized by $B_\mu(v_\mu,v_\mu)=1$.

**Lean declarations**

- [`BGG.Verma.shapovalovForm`](../BGG/Verma/ShapovalovForm.lean#L106)
- [`BGG.Verma.shapovalovBilin_generator`](../BGG/Verma/ShapovalovForm.lean#L111)

Statement dependencies · [The Verma module](chapter-1.md#stmt-verma_module) · [The Cartan projection](chapter-1.md#stmt-center_projection)

<a id="stmt-shap_radical"></a>

### Its radical is the maximal submodule

*Theorem*

The radical of $B_\mu$ is the unique maximal proper submodule of $M(\mu)$.

**Lean declarations**

- [`BGG.Verma.shapovalovForm_radical`](../BGG/Verma/ShapovalovForm.lean#L122)

Statement dependencies · [The Shapovalov form](chapter-3.md#stmt-shap_form)

<a id="proof-shap_radical"></a>

**Proof**

Contravariance makes the radical a submodule. Normalization makes it proper. Every proper submodule has zero highest-weight space. If $x$ lies in such a submodule, pair it against a negative PBW monomial applied to the highest vector and transfer that monomial across the form by contravariance. The result remains in the proper submodule and has zero pairing with the highest vector by weight orthogonality, since its highest-weight component vanishes. PBW spanning then puts the entire proper submodule in the radical. Thus the radical contains every proper submodule and equals the unique maximal one.

Proof dependencies · [The unique simple quotient](chapter-1.md#stmt-verma_unique_simple_quotient)

<a id="stmt-highest_form"></a>

### Forms on highest-weight quotients

*Theorem*

On a highest-weight module with chosen generator there is exactly one contravariant form taking value one on the generator paired with itself. Every other form is a scalar multiple. For each nonzero form its radical is the maximal proper submodule. The form is nondegenerate exactly when the module is simple.

**Lean declarations**

- [`BGG.Verma.existsUnique_highestWeightQuotientForm`](../BGG/Verma/HighestWeightForm.lean#L74)
- [`BGG.Verma.highestWeightQuotientForm_radical`](../BGG/Verma/HighestWeightForm.lean#L83)
- [`BGG.Verma.nondegenerate_iff_simple`](../BGG/Verma/HighestWeightContravariance.lean#L71)
- [`BGG.Verma.highestWeightQuotientForm_eq_smul`](../BGG/Verma/HighestWeightForm.lean#L54)

Statement dependencies · [Contravariant forms](chapter-3.md#stmt-contravariant_form) · [The top line and weight bound](chapter-1.md#stmt-cyclic_top)

<a id="proof-highest_form"></a>

**Proof**

Present the module as a nonzero quotient of a Verma module. The kernel is contained in the radical of the normalized Verma form, which therefore descends in both variables. Moving products to the second argument reduces all pairings to the top coefficient of a vector. This proves uniqueness from the normalization. The radical in the quotient is the image of the Verma radical, hence is the unique maximal submodule.

Proof dependencies · [Its radical is the maximal submodule](chapter-3.md#stmt-shap_radical) · [Weight and central orthogonality](chapter-3.md#stmt-contravariant_orthogonality)

<a id="stmt-universal_nondegeneracy"></a>

### Nondegeneracy over the Cartan ring

*Theorem*

For every root deficit $\nu\in Q_+$ the restriction of $C$ to the finite-dimensional space $U^-_{-\nu}$ is nondegenerate as a polynomial-valued pairing. In particular its Gram determinant is a nonzero polynomial.

**Lean declarations**

- [`BGG.Verma.negativePiece_finite`](../BGG/Verma/UniversalWeightPairing.lean#L63)
- [`BGG.Verma.piecePairing_specialize`](../BGG/Verma/UniversalWeightPairing.lean#L76)
- [`BGG.Verma.piecePairing_nondegenerate`](../BGG/Verma/UniversalWeightPairing.lean#L84)

Statement dependencies · [The universal pairing](chapter-3.md#stmt-universal_pairing)

<a id="proof-universal_nondegeneracy"></a>

**Proof**

Specialize at $-\rho$. The corresponding Verma module is simple. Orthogonality of different weight spaces makes the form nondegenerate on each weight space separately. In a PBW basis the evaluated determinant is nonzero, so the original determinant cannot have been the zero polynomial. Chapter 5 determines every irreducible factor and its multiplicity.

Proof dependencies · [The highest label occurs once](chapter-1.md#stmt-verma_top_multiplicity) · [Forms on highest-weight quotients](chapter-3.md#stmt-highest_form)

[Back to the top](#top)

---

[← Chapter 2](chapter-2.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Chapter 4 →](chapter-4.md)
