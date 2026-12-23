<a id="top"></a>

# Chapter 7. Translation Functors

[← Chapter 6](chapter-6.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Appendix A →](appendix-a.md)

**What survives translation to a wall?**

A translation changes the central character in a controlled way. Its effect on a Verma module is read from the extremal weights of a finite-dimensional representation. Its effect on a simple depends on which side of a wall the label occupies. We retain two distinctions throughout. A generalized central character can contain several root-lattice blocks, and the source of a translation can be either an entire category or the indicated summand.

Unless otherwise specified, $a$ will denote an antidominant weight. Thus longer elements of the integral Weyl group generally move $a$ *up* in the highest-weight order. This reverses the direction used for a dominant label in Chapter 6.

## In this chapter

- [7.1. Translation Functors](#book-7-1)
- [7.2. Adjoint Functor Property](#book-7-2)
- [7.3. Weyl Group Geometry](#book-7-3)
- [7.4. Nonintegral Weights](#book-7-4)
- [7.5. Key Lemma](#book-7-5)
- [7.6. Translation Functors and Verma Modules](#book-7-6)
- [7.7. Translation Functors and Simple Modules](#book-7-7)
- [7.8. Application: Category Equivalences](#book-7-8)
- [7.9. Translation to Upper Closures](#book-7-9)
- [7.10. Character Formulas](#book-7-10)
- [7.11. Translation Functors and Projective Modules](#book-7-11)
- [7.12. Translation From a Facet Closure](#book-7-12)
- [7.13. Example](#book-7-13)
- [7.14. Translation From a Wall](#book-7-14)
- [7.15. Wall-Crossing Functors](#book-7-15)
- [7.16. Self-Dual Projectives](#book-7-16)

**Suggested reading order**

[Compatible parameters and translation](chapter-7.md#stmt-translation) · [Biadjunction and higher Ext](chapter-7.md#stmt-translation_adjunction) · [Translating standards and costandards](chapter-7.md#stmt-translated_standards) · [Survival and the upper closure](chapter-7.md#stmt-upper_survival) · [The multiplicity-one reverse flag](chapter-7.md#stmt-reverse_flag) · [Independence of the point on the wall](chapter-7.md#stmt-wall_independence) · [The self-dual projective covers](chapter-7.md#stmt-self_dual_cover)

**Reading the Lean files**

Keep track of the domain of each functor. The global version projects first, the central version acts on a fixed generalized character, and the joint version also remembers the root-lattice coset. The transitivity files distinguish equality of characters from natural isomorphism. The last theorem uses the integral Weyl group of the particular weight.

[Verso source](../blueprint/BGGBlueprint/Chapter7.lean)

<a id="book-7-1"></a>

## 7.1. Translation Functors

Humphreys, p. 130 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L115)

<a id="stmt-translation"></a>

### Compatible parameters and translation

*Definition*

Call $\lambda,\mu$ compatible when $\nu=\mu-\lambda\in P$. Write $\nu^+$ for the dominant member of the ordinary orbit $W\nu$ and $\operatorname{pr}_\lambda$ for projection onto generalized central character $\chi_\lambda$. The global translation is

$$
T_\lambda^\mu X
  =\operatorname{pr}_\mu\bigl(L(\nu^+)\otimes\operatorname{pr}_\lambda X\bigr).
$$

On the source central category omit its redundant initial projection. For compatible parameters the integral root systems coincide since the difference pairs integrally with every coroot.

**Lean declarations**

- [`BGG.TranslationFunctors.representative`](../BGG/CategoryO/TranslationFunctors.lean#L121)
- [`BGG.TranslationFunctors.representative_dominant`](../BGG/CategoryO/TranslationFunctors.lean#L124)
- [`BGG.TranslationFunctors.translation`](../BGG/CategoryO/TranslationFunctors.lean#L129)
- [`BGG.TranslationOnCategory.functor`](../BGG/CategoryO/TranslationOnCategory.lean#L34)

Statement dependencies · [The finite-dimensional simple modules](chapter-1.md#stmt-finite_simple_criterion) · [The central decomposition](chapter-1.md#stmt-central_decomposition)

<a id="stmt-translation_exact"></a>

### Exactness, duality and projectivity

*Theorem*

Translation is exact and linear, commutes naturally with restricted duality, and sends projectives to projectives. These assertions hold for the global functor and for translation between central categories.

**Lean declarations**

- [`BGG.TranslationOnCategory.exact_pair`](../BGG/CategoryO/TranslationOnCategory.lean#L58)
- [`BGG.TranslationOnCategory.dualIso`](../BGG/CategoryO/TranslationOnCategory.lean#L70)
- [`BGG.TranslationOnCategory.preserves_projectives`](../BGG/CategoryO/TranslationOnCategory.lean#L54)
- [`BGG.TranslationDuality.translationDualIso`](../BGG/CategoryO/TranslationDuality.lean#L202)
- [`BGG.TranslationHomological.translation_projective`](../BGG/CategoryO/TranslationHomological.lean#L109)

Statement dependencies · [Compatible parameters and translation](chapter-7.md#stmt-translation)

<a id="proof-translation_exact"></a>

**Proof**

Central projection is exact on the direct-sum decomposition. Tensoring over the field is exact, with the finite-dimensional tensor factor ensuring that the result remains in $\mathcal O$. The restricted dual distributes over this tensor product and fixes the finite simple up to isomorphism. It commutes with the central decomposition. For projectivity move translation across Hom by the adjunction in Section 7.2 and use exactness of the reverse translation.

Proof dependencies · [Tensoring with a finite module](chapter-1.md#stmt-finite_tensor_o) · [Duals of tensor products](chapter-3.md#stmt-restricted_tensor) · [Simple modules are self-dual](chapter-3.md#stmt-duality_simple) · [Biadjunction and higher Ext](chapter-7.md#stmt-translation_adjunction)

[Back to the top](#top)

<a id="book-7-2"></a>

## 7.2. Adjoint Functor Property

Humphreys, p. 131 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L138)

<a id="stmt-tensor_adjoint"></a>

### Tensor adjunction

*Lemma*

For finite-dimensional $E$ and $X,Y\in\mathcal O$ there is a natural linear isomorphism

$$
\operatorname{Hom}_{\mathcal O}(E\otimes X,Y)
   \simeq\operatorname{Hom}_{\mathcal O}(X,E^*\otimes Y).
$$

Here $E^*$ is the ordinary dual with action $(x f)(v)=-f(xv)$.

**Lean declarations**

- [`BGG.TensorCategoryAdjunction.homEquiv`](../BGG/CategoryO/TensorCategoryAdjunction.lean#L40)
- [`BGG.TensorCategoryAdjunction.dualTensorIso`](../BGG/CategoryO/TensorCategoryAdjunction.lean#L94)
- [`BGG.TensorCategoryAdjunction.adjunction`](../BGG/CategoryO/TensorCategoryAdjunction.lean#L63)

Statement dependencies · [Tensoring with a finite module](chapter-1.md#stmt-finite_tensor_o)

<a id="proof-tensor_adjoint"></a>

**Proof**

Curry a map on the tensor product and identify $\operatorname{Hom}_k(E,Y)$ with $E^*\otimes Y$ by evaluation on a basis and its dual basis. Equivariance of a curried map is exactly equivariance for the action $x f=x_Y f-f x_E$. The evaluation and coevaluation identities give inverse maps, natural in both variables.

<a id="stmt-translation_adjunction"></a>

### Biadjunction and higher Ext

*Theorem*

The translations $T_\lambda^\mu$ and $T_\mu^\lambda$ are adjoint in both orders. For all $n\geq0$ there is a linear isomorphism

$$
\operatorname{Ext}^n(T_\lambda^\mu X,Y)
   \simeq \operatorname{Ext}^n(X,T_\mu^\lambda Y).
$$

It holds on the indicated central categories and on $\mathcal O$.

**Lean declarations**

- [`BGG.TranslationAdjunction.representative_reverse`](../BGG/CategoryO/TranslationAdjunction.lean#L84)
- [`BGG.TranslationAdjunction.adjunction`](../BGG/CategoryO/TranslationAdjunction.lean#L108)
- [`BGG.TranslationOnCategory.adjunction`](../BGG/CategoryO/TranslationOnCategory.lean#L37)
- [`BGG.TranslationHomological.translationExt`](../BGG/CategoryO/TranslationHomological.lean#L91)
- [`BGG.TranslationOnCategory.extEquiv`](../BGG/CategoryO/TranslationOnCategory.lean#L65)

Statement dependencies · [Compatible parameters and translation](chapter-7.md#stmt-translation) · [Tensor adjunction](chapter-7.md#stmt-tensor_adjoint)

<a id="proof-translation_adjunction"></a>

**Proof**

The highest weight of $L(\nu^+)^*$ is $-w_0\nu^+$, the dominant representative of $-\nu$. Central projection is both adjoints to inclusion. Compose these adjunctions with tensor adjunction and interchange the parameters to obtain the two directions. Both composites are exact, so the exact adjunction gives the Ext comparison in every degree.

Proof dependencies · [The central decomposition](chapter-1.md#stmt-central_decomposition)

<a id="stmt-opposite_translation"></a>

### Opposite translations in rank one

*Corollary*

In $\mathfrak{sl}_2$, for $m\in\mathbb N$, the translation from $m$ to $-m-2$ sends $M(m)$ to $P(-m-2)$. In particular $T_1^{-3}M(1)$ is not a Verma module.

**Lean declarations**

- [`BGG.Sl2.Translation.opposite_cover`](../BGG/Examples/Sl2/TranslationFromWall.lean#L67)
- [`BGG.Sl2.Translation.opposite_not_verma`](../BGG/Examples/Sl2/TranslationFromWall.lean#L84)
- [`BGG.Sl2.Translation.one_to_minus_three`](../BGG/Examples/Sl2/TranslationFromWall.lean#L92)

Statement dependencies · [Compatible parameters and translation](chapter-7.md#stmt-translation)

<a id="proof-opposite_translation"></a>

**Proof**

The tensor factor has highest weight $2m+2$. Its weight string contributes the two retained factors $M(m)$ and $M(-m-2)$ exactly once. The result is projective, so these flag multiplicities identify the larger indecomposable projective. Its character differs from that of any single standard. The two parameters are compatible but their shifted coordinates have opposite signs.

Proof dependencies · [The regular rank-one projective](chapter-3.md#stmt-sl2_regular_cover) · [Exactness, duality and projectivity](chapter-7.md#stmt-translation_exact) · [The tensor product flag](chapter-3.md#stmt-proj_tensor_flag)

[Back to the top](#top)

<a id="book-7-3"></a>

## 7.3. Weyl Group Geometry

Humphreys, p. 132 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L178)

<a id="stmt-facet"></a>

### Facets and their closures

*Definition*

In an ordered root space record the signs of $\langle x,\alpha^\vee\rangle$ for all positive roots, using shifted points $x=\lambda+\rho$. A facet consists of all points with one sign pattern. A chamber has no zero signs. In the weak closure zeros remain zero, and nonzero signs may become zero. In the upper closure $\widehat F$ only negative signs may become zero. In the lower closure only positive signs may become zero.

**Lean declarations**

- [`BGG.Weight.FacetSigns.facet`](../BGG/Weight/FacetSigns.lean#L19)
- [`BGG.Weight.FacetSigns.weak`](../BGG/Weight/FacetSigns.lean#L20)
- [`BGG.Weight.FacetSigns.upper`](../BGG/Weight/FacetSigns.lean#L21)
- [`BGG.Weight.FacetSigns.lower`](../BGG/Weight/FacetSigns.lean#L22)
- [`BGG.Weight.FacetSigns.regular`](../BGG/Weight/FacetSigns.lean#L23)

Statement dependencies · [The shifted Weyl action](chapter-1.md#stmt-dot_action)

<a id="stmt-closure_geometry"></a>

### Chambers and upper closure

*Theorem*

For real root spaces the weak closure equals the topological closure. Both weak and upper closures are unions of the facets allowed by their sign rules. Each facet lies in the upper closure of a unique chamber $C$, and $\widehat F\subseteq\widehat C$. The chambers are the distinct Weyl translates of the dominant chamber.

**Lean declarations**

- [`BGG.Weight.FacetSigns.closure_eq_weak`](../BGG/Weight/FacetTopology.lean#L71)
- [`BGG.Weight.FacetSigns.closure_union`](../BGG/Weight/FacetTopology.lean#L75)
- [`BGG.Weight.FacetSigns.upper_union`](../BGG/Weight/FacetSigns.lean#L87)
- [`BGG.Weight.FacetSigns.upper_trans`](../BGG/Weight/FacetSigns.lean#L70)
- [`BGG.Weight.FacetSigns.exists_upper_chamber`](../BGG/Weight/FacetChambers.lean#L77)
- [`BGG.Weight.FacetSigns.unique_upper_chamber`](../BGG/Weight/FacetChambers.lean#L92)
- [`BGG.Weight.WeylFacet.unique_chamber_translate`](../BGG/Weight/WeylChamberAction.lean#L85)

Statement dependencies · [Facets and their closures](chapter-7.md#stmt-facet)

<a id="proof-closure_geometry"></a>

**Proof**

Weak inequalities give a closed set. For the other inclusion, approach a point satisfying the weak inequalities along the segment from a point of the facet. Every interior point has the original signs. Upper closure is transitive by inspection of signs. Move a point of $F$ a sufficiently small distance in a strictly negative direction to obtain a regular point. This leaves the nonzero signs unchanged and turns every zero into a negative sign. These signs also prove uniqueness. To classify chambers, reflect negative simple coordinates toward the dominant chamber. On a regular orbit the dominant point is unique and no nonidentity Weyl element fixes it.

Proof dependencies · [Descent and strong exchange](chapter-0.md#stmt-weyl_descent)

<a id="stmt-facet_linkage"></a>

### Specializing strong linkage

*Theorem*

For compatible weights with target in the closure of the source facet in the integral subsystem, strong linkage of two source labels specializes to strong linkage of their corresponding target labels. For a common facet strict linkage remains strict.

**Lean declarations**

- [`BGG.TranslationExercises.linkage_in_closure`](../BGG/CategoryO/TranslationLinkage.lean#L63)
- [`BGG.TranslationExercises.strict_in_same_facet`](../BGG/CategoryO/TranslationLinkage.lean#L71)

Statement dependencies · [Strong linkage](chapter-5.md#stmt-linkage_chain) · [Facets and their closures](chapter-7.md#stmt-facet)

<a id="proof-facet_linkage"></a>

**Proof**

Each step is controlled by one integral coroot. At specialization a positive shifted value remains positive or becomes zero, in which case the reflection step disappears. Transport the remaining steps by the same Weyl elements. Within a common facet the reverse specialization is also allowed, so distinct endpoints cannot merge.

Proof dependencies · [Integral reflections generate the stabilizer](chapter-3.md#stmt-integral_stabilizer_theorem)

<a id="stmt-facet_order_failure"></a>

### A change of ordinary order within one chamber

*Corollary*

An ordinary root-order comparison between two Weyl translates can fail at another point of the same chamber. In type $A_3$ take shifted coordinates $x=(5,-3,0,-2)$ and $y=(3,-5,2,0)$ and let $u=s_2s_3s_2s_1s_2$. Then $u\cdot(x-\rho)<x-\rho$, whereas $u\cdot(y-\rho)\nleq y-\rho$.

**Lean declarations**

- [`BGG.Examples.Sl4.facet_weight_order_counterexample`](../BGG/Examples/Sl4/FacetOrder.lean#L107)
- [`BGG.Examples.Sl4.first_difference`](../BGG/Examples/Sl4/FacetOrder.lean#L59)
- [`BGG.Examples.Sl4.second_difference`](../BGG/Examples/Sl4/FacetOrder.lean#L65)

Statement dependencies · [Root order on weights](chapter-0.md#stmt-weight_order) · [Facets and their closures](chapter-7.md#stmt-facet)

<a id="proof-facet_order_failure"></a>

**Proof**

Both lists are strictly decreasing in positions $1,3,4,2$. Hence all coroot signs agree. In the simple root basis, $x-ux$ has coordinates $(5,4,7)$ and $y-uy$ has coordinates $(1,-4,3)$. The negative middle coordinate rules out the second comparison. This distinction matters when using the order remark in Section 7.3.

[Back to the top](#top)

<a id="book-7-4"></a>

## 7.4. Nonintegral Weights

Humphreys, p. 134 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L212)

The coefficient field need not be ordered. The signs just used can be read in the rational span of the integral roots, where the relevant coroot values are integers.

<a id="stmt-integral_part"></a>

### The integral part

*Definition*

Write $p_\Psi$ for projection to the span of a root subsystem $\Psi$ preserving the pairings with its coroots. Set $\lambda^\natural=p_{\Phi_\lambda}(\lambda)$. Its remainder annihilates every integral coroot. For the dot action, use the projected shift $p_{\Phi_\lambda}(\rho)$.

**Lean declarations**

- [`BGG.Weight.RootCosetIntegralPart.project`](../BGG/Weight/RootCosetIntegralPart.lean#L32)
- [`BGG.Weight.RootCosetIntegralPart.project_coroot`](../BGG/Weight/RootCosetIntegralPart.lean#L56)
- [`BGG.Weight.RootCosetIntegralPart.project_mem_rational`](../BGG/Weight/RootCosetIntegralPart.lean#L110)
- [`BGG.Weight.RootCosetIntegralPart.integralPart`](../BGG/Weight/IntegralPartAddition.lean#L24)

Statement dependencies · [A root system on the integral span](chapter-3.md#stmt-integral_root_system)

<a id="stmt-integral_part_geometry"></a>

### Displacement and the facet stabilizer

*Theorem*

For $w\in W_{[\lambda]}$ one has

$$
\lambda-w\cdot\lambda=\lambda^\natural-w\cdot\lambda^\natural,\qquad
(w\cdot\lambda)^\natural=w\cdot\lambda^\natural.
$$

The dot stabilizer $W_\lambda^\circ$ is the pointwise stabilizer of the integral facet containing the projected label, equivalently of its closure.

**Lean declarations**

- [`BGG.Weight.RootCosetIntegralPart.integralPart_dot`](../BGG/Weight/IntegralPartDot.lean#L36)
- [`BGG.Weight.RootCosetIntegralPart.dot_displacement`](../BGG/Weight/IntegralPartDot.lean#L39)
- [`BGG.Weight.RootCosetIntegralPart.full_dot_stabilizer`](../BGG/Weight/IntegralPartDot.lean#L53)
- [`BGG.Weight.IntegralFacet.pointwise_dot`](../BGG/Weight/IntegralFacetFixed.lean#L80)
- [`BGG.Weight.IntegralFacet.pointwise_dot_closure`](../BGG/Weight/IntegralFacetFixed.lean#L87)

Statement dependencies · [The integral part](chapter-7.md#stmt-integral_part)

<a id="proof-integral_part_geometry"></a>

**Proof**

The integral reflections fix the remainder, so projection preserves displacements. Translation by a root-lattice difference preserves the integral subsystem. Together these observations give equivariance. Move the projected point to a closed chamber. Its stabilizer is generated by the simple reflections in the vanishing walls. Each fixes the whole closed facet, and any element fixing that set fixes the original point.

Proof dependencies · [Integral reflections generate the stabilizer](chapter-3.md#stmt-integral_stabilizer_theorem) · [Chambers and upper closure](chapter-7.md#stmt-closure_geometry)

<a id="stmt-integral_part_addition"></a>

### When integral parts add

*Theorem*

Suppose $\Phi_\lambda=\Phi_\mu=\Psi$. Then $p_\Psi(\lambda+\mu)=\lambda^\natural+\mu^\natural$. Equality with $(\lambda+\mu)^\natural$ holds exactly when the remainder $\lambda+\mu-\lambda^\natural-\mu^\natural$ kills every coroot integral for the sum. In particular it holds if the integral subsystem has not grown.

**Lean declarations**

- [`BGG.Weight.RootCosetIntegralPart.projected_sum`](../BGG/Weight/IntegralPartAddition.lean#L46)
- [`BGG.Weight.RootCosetIntegralPart.integralPart_add`](../BGG/Weight/IntegralPartAddition.lean#L52)
- [`BGG.Weight.RootCosetIntegralPart.integralPart_add_iff`](../BGG/Weight/IntegralPartAddition.lean#L64)
- [`BGG.Sl2.integral_part_additivity_counterexample`](../BGG/Examples/Sl2/IntegralPartSum.lean#L47)

Statement dependencies · [The integral part](chapter-7.md#stmt-integral_part)

<a id="proof-integral_part_addition"></a>

**Proof**

Fixed projection is linear. The integral subsystem of the sum contains $\Psi$. The proposed sum of projections thus lies in the larger span, where the required coroot values determine a unique vector. For a rank-one counterexample to unconditional additivity, take both weights to have simple-coroot value $1/2$. Both integral parts vanish, but the sum has value one and is its own integral part. This is why the proof uses fixed projections when adding weights.

[Back to the top](#top)

<a id="book-7-5"></a>

## 7.5. Key Lemma

Humphreys, p. 135 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L245)

<a id="stmt-face_condition"></a>

### The face condition

*Definition*

For compatible $\lambda,\mu$, choose a simple system of the common integral root system on which both shifted labels are nonnegative. Require that every zero simple coordinate of the shifted source is also zero for the shifted target. This expresses membership of the target in the closed source facet.

**Lean declarations**

- [`BGG.TranslationRootCosetFacet.InFace`](../BGG/CategoryO/TranslationRootCosetFacet.lean#L34)
- [`BGG.TranslationRootCosetFacet.rational_face`](../BGG/CategoryO/TranslationRootCosetFacet.lean#L41)

Statement dependencies · [Facets and their closures](chapter-7.md#stmt-facet) · [The integral part](chapter-7.md#stmt-integral_part)

<a id="stmt-translation_key"></a>

### The extremal displacement lemma

*Lemma*

Under this condition, if $\theta$ is a weight of $L((\mu-\lambda)^+)$ and $\lambda+\theta\in W_{[\lambda]}\cdot\mu$, then $\theta=\mu-\lambda$.

**Lean declarations**

- [`BGG.TranslationRootCosetFacet.key`](../BGG/CategoryO/TranslationRootCosetFacet.lean#L76)
- [`BGG.TranslationIntegralFacet.key`](../BGG/CategoryO/TranslationIntegralFacet.lean#L50)

Statement dependencies · [The face condition](chapter-7.md#stmt-face_condition) · [Compatible parameters and translation](chapter-7.md#stmt-translation)

<a id="proof-translation_key"></a>

**Proof**

Work with rational representatives $x,y$ of the shifted labels preserving their integral Weyl displacements and satisfying $y-x=\mu-\lambda$. This choice retains the common fixed directions as needed. For some integral Weyl element $v$ one has $x+\theta=vy$. Use a positive Weyl-invariant form. The weight bound and the closed-chamber inequality give

$$
\|vy-x\|^2=\|\theta\|^2\leq\|y-x\|^2\leq\|vy-x\|^2.
$$

For the second inequality, making a negative simple coordinate of $vy$ positive can only increase its inner product with $x$. Equality means that only walls fixing $x$ were needed. Each of them fixes $y$ by the face condition. Thus $vy=y$, giving the asserted displacement.

Proof dependencies · [Displacement and the facet stabilizer](chapter-7.md#stmt-integral_part_geometry) · [The weight diagram and its convex hull](chapter-2.md#stmt-weight_diagram) · [A unique nearest orbit point](chapter-7.md#stmt-orbit_distance)

<a id="stmt-orbit_distance"></a>

### A unique nearest orbit point

*Corollary*

In the distance calculation, the nearest point of the integral Weyl orbit of $y$ to $x$ is $y$ itself, even when either label has nontrivial stabilizer.

**Lean declarations**

- [`BGG.Weight.RootCosetRationalPart.exists_shifted_rationalParts`](../BGG/Weight/RootCosetRationalPart.lean#L98)
- [`BGG.Weight.RootCosetSubsystemDistance.orbit_distance`](../BGG/Weight/RootCosetSubsystemDistance.lean#L61)
- [`BGG.Verma.FiniteSimpleRationalNorm.simple_weight_norm_le`](../BGG/Verma/FiniteSimpleRationalNorm.lean#L131)

Statement dependencies · [The face condition](chapter-7.md#stmt-face_condition)

<a id="proof-orbit_distance"></a>

**Proof**

A reflection reducing the distance strictly is forced whenever a wrong sign occurs at a nonzero simple coordinate of $x$. If all the corrections have zero cost, they belong to the stabilizer of $x$, a subgroup of the stabilizer of $y$. This proves uniqueness of the nearest point without requiring uniqueness of its Weyl representative.

Proof dependencies · [Displacement and the facet stabilizer](chapter-7.md#stmt-integral_part_geometry)

[Back to the top](#top)

<a id="book-7-6"></a>

## 7.6. Translation Functors and Verma Modules

Humphreys, p. 137 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L275)

For the next sections assume compatibility and the face condition of Section 7.5. Use $F=T_\lambda^\mu$, $R=T_\mu^\lambda$. Write $M_w^\lambda=M(w\cdot\lambda)$ and use the same subscript convention for simples and projective covers.

<a id="stmt-translated_standards"></a>

### Translating standards and costandards

*Theorem*

For $w\in W$ in the full central categories one has

$$
F M_w^\lambda\simeq M_w^\mu,\qquad
F D M_w^\lambda\simeq D M_w^\mu.
$$

Translation preserves standard filtrations. It sends the joint block of $\lambda$ into the joint block of $\mu$. On these blocks the labels may be taken in $W_{[\lambda]}$.

**Lean declarations**

- [`BGG.TranslationRootCosetVerma.translated_verma`](../BGG/CategoryO/TranslationRootCosetVerma.lean#L43)
- [`BGG.TranslationRootCosetVerma.translated_dual_verma`](../BGG/CategoryO/TranslationRootCosetVerma.lean#L106)
- [`BGG.TranslationRootCosetFlag.translation_flag`](../BGG/CategoryO/TranslationRootCosetFlag.lean#L83)
- [`BGG.TranslationBlockClasses.carries_block`](../BGG/CategoryO/JointTranslation.lean#L77)

Statement dependencies · [Compatible parameters and translation](chapter-7.md#stmt-translation) · [The face condition](chapter-7.md#stmt-face_condition)

<a id="proof-translated_standards"></a>

**Proof**

The tensor flag has labels $w\cdot\lambda+\theta$, with multiplicity the weight multiplicity of $\theta$ in the tensor factor. All weights of that factor are congruent to $\mu-\lambda$ modulo $Q$. Comparing with $w\cdot\mu$ puts any retained label in the corresponding root-lattice coset. Undo $w$ and apply the key lemma. The only possible displacement is $w(\mu-\lambda)$, which does occur with multiplicity one as an extremal weight. Projection leaves one flag term. Duality gives the second formula, exactness gives the assertion about flags, and the same congruence proves the block statement.

Proof dependencies · [The tensor product flag](chapter-3.md#stmt-proj_tensor_flag) · [The extremal displacement lemma](chapter-7.md#stmt-translation_key) · [Exactness, duality and projectivity](chapter-7.md#stmt-translation_exact) · [Integral dot orbits](chapter-3.md#stmt-integral_orbit)

The rank-one example of Section 7.2 explains why the location of the target relative to the source facet was needed. A translation in the opposite direction out of a wall can leave several standard terms.

[Back to the top](#top)

<a id="book-7-7"></a>

## 7.7. Translation Functors and Simple Modules

Humphreys, p. 138 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L298)

<a id="stmt-simple_translation"></a>

### The image of a simple

*Theorem*

For every $w$, the object $F L_w^\lambda$ is zero or isomorphic to $L_w^\mu$.

**Lean declarations**

- [`BGG.TranslationRootCosetEquivalence.isZero_or_simple`](../BGG/CategoryO/TranslationRootCosetEquivalence.lean#L32)
- [`BGG.TranslationSimple.isZero_or_simple_of_verma_iso`](../BGG/CategoryO/TranslationSimple.lean#L38)

Statement dependencies · [Translating standards and costandards](chapter-7.md#stmt-translated_standards)

<a id="proof-simple_translation"></a>

**Proof**

Translate the maps $M_w^\lambda\twoheadrightarrow L_w^\lambda\hookrightarrow DM_w^\lambda$. They remain an epimorphism followed by a monomorphism. If the middle term is nonzero it is the image of a nonzero map from the standard of label $w\cdot\mu$ to its costandard. Such an image is the simple socle.

Proof dependencies · [Hom and first Ext against a costandard](chapter-3.md#stmt-degree_one_orthogonality) · [Exactness, duality and projectivity](chapter-7.md#stmt-translation_exact)

<a id="stmt-surviving_count"></a>

### Preserving the multiplicity of a survivor

*Corollary*

If $w\in W_{[\lambda]}$ and $F L_w^\lambda\ne0$, then for arbitrary $X\in\mathcal O$ the global translation satisfies

$$
[X:L_w^\lambda]=[T_\lambda^\mu X:L_w^\mu].
$$

**Lean declarations**

- [`BGG.TranslationExercises.projection_multiplicity`](../BGG/CategoryO/TranslationSurvivingMultiplicity.lean#L33)
- [`BGG.TranslationExercises.block_multiplicity`](../BGG/CategoryO/TranslationSurvivingMultiplicity.lean#L48)
- [`BGG.TranslationExercises.surviving_multiplicity`](../BGG/CategoryO/TranslationSurvivingMultiplicity.lean#L71)

Statement dependencies · [The image of a simple](chapter-7.md#stmt-simple_translation)

<a id="proof-surviving_count"></a>

**Proof**

Projecting onto the source central character preserves the indicated multiplicity. Measure the target multiplicity by Hom from $P_w^\mu$. Move translation to the projective by adjunction. The reverse translation of this projective is $P_w^\lambda$ by Section 7.11, giving the source count.

Proof dependencies · [Reverse translation of projective covers](chapter-7.md#stmt-reverse_projective) · [Measuring composition multiplicities by Hom](chapter-3.md#stmt-proj_hom_multiplicity) · [Biadjunction and higher Ext](chapter-7.md#stmt-translation_adjunction)

<a id="stmt-rank_one_wall"></a>

### Translating onto the rank-one wall

*Corollary*

For $m\geq0$ integral in rank one, the translation to $-1$ sends both $M(m)$ and $M(-m-2)$ to $M(-1)$. It kills $L(m)$ and sends $L(-m-2)$ to $L(-1)$.

**Lean declarations**

- [`BGG.Sl2.Translation.upper_verma_to_wall`](../BGG/Examples/Sl2/TranslationToWall.lean#L68)
- [`BGG.Sl2.Translation.lower_verma_to_wall`](../BGG/Examples/Sl2/TranslationToWall.lean#L76)
- [`BGG.Sl2.Translation.lower_simple_to_wall`](../BGG/Examples/Sl2/TranslationToWall.lean#L84)
- [`BGG.Sl2.Translation.upper_simple_killed`](../BGG/Examples/Sl2/TranslationKillsUpper.lean#L50)

Statement dependencies · [Translating standards and costandards](chapter-7.md#stmt-translated_standards)

<a id="proof-rank_one_wall"></a>

**Proof**

The lower standard and the wall standard are simple. Translate the inclusion of the lower standard into the upper one. This gives an injective endomorphism of the wall simple, hence an isomorphism. Its cokernel is the translated upper simple.

Proof dependencies · [The rank-one Verma sequence](chapter-1.md#stmt-sl2_verma_sequence) · [Exactness, duality and projectivity](chapter-7.md#stmt-translation_exact)

[Back to the top](#top)

<a id="book-7-8"></a>

## 7.8. Application: Category Equivalences

Humphreys, p. 138 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L330)

<a id="stmt-facet_equivalence"></a>

### Equivalence inside a facet

*Theorem*

If the face condition holds in both directions, the translations are inverse equivalences on the generalized central categories and restrict to inverse equivalences of the joint blocks. Each $L_w^\lambda$ goes to $L_w^\mu$.

**Lean declarations**

- [`BGG.TranslationRootCosetEquivalence.simple_iso`](../BGG/CategoryO/TranslationRootCosetEquivalence.lean#L44)
- [`BGG.TranslationRootCosetEquivalence.equivalence`](../BGG/CategoryO/TranslationRootCosetEquivalence.lean#L55)
- [`BGG.TranslationRootCosetBlock.equivalence`](../BGG/CategoryO/TranslationRootCosetBlock.lean#L158)

Statement dependencies · [The face condition](chapter-7.md#stmt-face_condition)

<a id="proof-facet_equivalence"></a>

**Proof**

Both composites take each Verma to an isomorphic Verma. The adjunction unit there is nonzero since its adjoint is the identity on the nonzero translated standard. It is an isomorphism by the scalar endomorphism property. Equivalently one can test the two composites on the two Verma character bases. Exactness then rules out a killed simple. On simples the adjunction maps are nonzero maps between isomorphic simples and are invertible. Induct on a composition series, applying the short five lemma to the unit and counit. The coset calculation of Section 7.6 restricts the equivalence.

Proof dependencies · [Translating standards and costandards](chapter-7.md#stmt-translated_standards) · [The image of a simple](chapter-7.md#stmt-simple_translation) · [Biadjunction and higher Ext](chapter-7.md#stmt-translation_adjunction) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length)

<a id="stmt-translated_bases"></a>

### Transporting the two class bases

*Corollary*

The induced isomorphism of the two joint Grothendieck groups takes the basis of simple classes to the corresponding basis of simple classes and does the same for the standard bases.

**Lean declarations**

- [`BGG.TranslationBlockClasses.jointTranslation`](../BGG/CategoryO/JointTranslation.lean#L94)
- [`BGG.TranslationBlockClasses.push_class`](../BGG/CategoryO/JointTranslation.lean#L101)
- [`BGG.TranslationBlockClasses.action_simple`](../BGG/CategoryO/TranslationGrothendieck.lean#L71)
- [`BGG.TranslationBlockClasses.action_verma`](../BGG/CategoryO/TranslationGrothendieck.lean#L64)
- [`BGG.TranslationBlockClasses.action_bases`](../BGG/CategoryO/JointBasisTranslation.lean#L86)

Statement dependencies · [Equivalence inside a facet](chapter-7.md#stmt-facet_equivalence)

<a id="proof-translated_bases"></a>

**Proof**

The equivalence is exact, so its action on classes respects the defining relations. The equality of stabilizers makes the map on distinct weight labels bijective. Apply the formulas for individual objects.

Proof dependencies · [Simple and standard character bases](chapter-1.md#stmt-two_character_bases)

<a id="stmt-translation_transitivity"></a>

### Transitivity along closed faces

*Theorem*

For three compatible parameters with $\mu$ in the closed facet of $\lambda$ and $\nu$ in the closed facet of $\mu$, every object $X$ of the source central category satisfies

$$
\operatorname{ch} T_\mu^\nu T_\lambda^\mu X
   = \operatorname{ch} T_\lambda^\nu X.
$$

For a regular antidominant source $\lambda$ the two functors are naturally isomorphic on this central category and on the corresponding joint block.

**Lean declarations**

- [`BGG.TranslationExercises.inFace_trans`](../BGG/CategoryO/TranslationNestedFaces.lean#L70)
- [`BGG.TranslationExercises.two_step_character`](../BGG/CategoryO/TranslationTransitivity.lean#L41)
- [`BGG.TranslationExercises.two_step_multiplicity`](../BGG/CategoryO/TranslationTransitivity.lean#L56)
- [`BGG.TranslationComposition.transitive`](../BGG/CategoryO/TranslationNaturalTransitivity.lean#L97)
- [`BGG.TranslationComposition.joint_transitive`](../BGG/CategoryO/JointWallIndependence.lean#L62)

Statement dependencies · [The face condition](chapter-7.md#stmt-face_condition)

<a id="proof-translation_transitivity"></a>

**Proof**

The composite and the direct functor agree on standard characters, and these form a basis. For the natural assertion, split the source by root-lattice coset and choose its lowest label. Move within the same regular facet to a sufficiently deep label so that the required finite tensor factors have aligned extremal directions. Use the tensor comparison below there and cancel the auxiliary equivalence. Gluing along the central category's coset decomposition gives a natural isomorphism.

Proof dependencies · [Translating standards and costandards](chapter-7.md#stmt-translated_standards) · [Equivalence inside a facet](chapter-7.md#stmt-facet_equivalence) · [Comparing tensor constructions](chapter-7.md#stmt-translation_comparison)

<a id="stmt-translation_comparison"></a>

### Comparing tensor constructions

*Lemma*

On a fixed coset, after a sufficiently deep compatible shift as above, comparison of the two tensor constructions gives an isomorphism. It suffices to check a natural comparison on the Verma modules generating the coset.

**Lean declarations**

- [`BGG.TranslationComposition.deep_dominant`](../BGG/CategoryO/TranslationLargeShift.lean#L116)
- [`BGG.TranslationComposition.local_comparison`](../BGG/CategoryO/TranslationLocalComparison.lean#L60)
- [`BGG.TranslationComposition.iso_of_verma_test`](../BGG/CategoryO/TranslationVermaDetection.lean#L85)
- [`BGG.TranslationComposition.glue`](../BGG/CategoryO/CentralCosetGlue.lean#L96)

Statement dependencies · [Translating standards and costandards](chapter-7.md#stmt-translated_standards)

<a id="proof-translation_comparison"></a>

**Proof**

The shift grows linearly in a strictly dominant direction after applying the chosen Weyl element. Finitely many inequalities make one bound suffice. The distinguished extremal tensor component defines the comparison after projection. Evaluate it at the lowest Verma on the corresponding extremal vector. Its retained component is nonzero. The embeddings from that simple Verma into the other standards propagate nonvanishing by naturality. Each resulting map between isomorphic Vermas is a scalar isomorphism. Use a standard filtration on projectives and then a projective presentation to pass to all objects.

Proof dependencies · [The general simplicity criterion](chapter-4.md#stmt-simple_verma) · [Nonzero Verma maps are injective](chapter-4.md#stmt-verma_nonzero_maps_injective) · [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length)

[Back to the top](#top)

<a id="book-7-9"></a>

## 7.9. Translation to Upper Closures

Humphreys, p. 140 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L373)

<a id="stmt-upper_fiber"></a>

### The fiber condition

*Definition*

In the fiber over $w\cdot\mu$ consider the distinct source weights $v\cdot\lambda$ with $v\cdot\mu=w\cdot\mu$. The condition named `MaximalInFiber` in Lean means that no *strictly lower* strongly linked source weight belongs to the same fiber. This convention tracks the order of embeddings as well as that of highest weights.

**Lean declarations**

- [`BGG.TranslationRootCosetSurvival.MaximalInFiber`](../BGG/CategoryO/TranslationRootCosetSurvival.lean#L32)
- [`BGG.TranslationRootCosetUpperClosure.upperWalls`](../BGG/CategoryO/TranslationRootCosetUpperClosure.lean#L39)

Statement dependencies · [Strong linkage](chapter-5.md#stmt-linkage_chain) · [The face condition](chapter-7.md#stmt-face_condition)

<a id="stmt-upper_survival"></a>

### Survival and the upper closure

*Theorem*

For $w\in W_{[\lambda]}$ the following are equivalent. The simple $L_w^\lambda$ survives translation. Its source label satisfies the preceding fiber condition. The shifted target lies in the upper closure of the translated source facet. In particular every strictly positive integral coroot coordinate at the translated source must remain positive at the target, with signs tested on positive roots.

**Lean declarations**

- [`BGG.TranslationRootCosetSurvival.nonzero_iff`](../BGG/CategoryO/TranslationRootCosetSurvival.lean#L47)
- [`BGG.TranslationRootCosetUpperClosure.nonzero_iff_upperWalls`](../BGG/CategoryO/TranslationRootCosetUpperClosure.lean#L139)
- [`BGG.TranslationWallVanish.isZero_of_collapsed_linkage`](../BGG/CategoryO/TranslationWallVanish.lean#L44)

Statement dependencies · [The fiber condition](chapter-7.md#stmt-upper_fiber) · [The image of a simple](chapter-7.md#stmt-simple_translation)

<a id="proof-upper_survival"></a>

**Proof**

If a proper embedded standard has the same translated label, its translated inclusion is an isomorphism. The simple quotient of the larger standard is killed. Conversely, if that simple is killed, the radical must supply the target head after translation. Some lower composition factor maps to it, giving a collapsed linkage by the BGG theorem. Along such a chain the endpoints specialize to the same weight. Every step must therefore collapse. A collapsed first descent is exactly a positive coordinate becoming zero. Reflecting across such a wall constructs the converse obstruction.

Proof dependencies · [The BGG theorem](chapter-5.md#stmt-bgg_criterion) · [Translating standards and costandards](chapter-7.md#stmt-translated_standards) · [Specializing strong linkage](chapter-7.md#stmt-facet_linkage) · [Uniqueness up to a scalar](chapter-4.md#stmt-hom_dimension)

<a id="stmt-projected_cover_nonzero"></a>

### Projective covers survive translation

*Corollary*

No projective cover $P_w^\lambda$ is killed under the face condition, even if its simple head is killed.

**Lean declarations**

- [`BGG.TranslationExercises.projective_verma_quotient`](../BGG/CategoryO/TranslationProjectiveNonzero.lean#L57)
- [`BGG.TranslationExercises.projective_nonzero`](../BGG/CategoryO/TranslationProjectiveNonzero.lean#L67)

Statement dependencies · [Compatible parameters and translation](chapter-7.md#stmt-translation)

<a id="proof-projected_cover_nonzero"></a>

**Proof**

Translate the quotient $P_w^\lambda\twoheadrightarrow M_w^\lambda$. Its target remains a nonzero Verma module, so its source cannot vanish.

Proof dependencies · [Translating standards and costandards](chapter-7.md#stmt-translated_standards) · [A cover of the standard](chapter-3.md#stmt-proj_surjects_verma)

[Back to the top](#top)

<a id="book-7-10"></a>

## 7.10. Character Formulas

Humphreys, p. 142 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L399)

<a id="stmt-fiber_coefficients"></a>

### Collecting coefficients along a fiber

*Theorem*

Suppose $L_w^\lambda$ survives, and write its character as $\sum_i b_i\operatorname{ch} M_{v_i}^\lambda$. Then the coefficient of $\operatorname{ch} M(\eta)$ in $\operatorname{ch} L_w^\mu$ is

$$
\sum_{\{i\,:\,v_i\cdot\mu=\eta\}} b_i .
$$

In a common facet no distinct labels merge. For a regular source the indices over $v\cdot\mu$ form the coset $vW_\mu^\circ$ when all Weyl labels are included.

**Lean declarations**

- [`BGG.TranslationRootCosetCharacters.simple_character_eq_sum`](../BGG/CategoryO/TranslationRootCosetCharacters.lean#L33)
- [`BGG.TranslationRootCosetCharacters.simple_coordinate_eq_fiber_sum`](../BGG/CategoryO/TranslationRootCosetCharacters.lean#L66)
- [`BGG.TranslationExercises.translation_character_map`](../BGG/CategoryO/TranslationCharacterTest.lean#L60)

Statement dependencies · [Survival and the upper closure](chapter-7.md#stmt-upper_survival)

<a id="proof-fiber_coefficients"></a>

**Proof**

Apply the additive character map to the given finite sum. Each standard goes to the corresponding standard, and the simple survives by hypothesis. Read the indicated coordinate in the target basis. The stabilizer describes exactly when two translated labels coincide.

Proof dependencies · [Translating standards and costandards](chapter-7.md#stmt-translated_standards) · [Transporting the two class bases](chapter-7.md#stmt-translated_bases)

<a id="stmt-joint_fiber_sum"></a>

### A canonical sum on the joint Grothendieck groups

*Theorem*

There is a canonical version of this rule on the joint Grothendieck groups. Let $\pi$ send a distinct source weight to its target weight. Write $b_\lambda(x,z)$ for the coefficient of the standard class at $z$ in the simple class at $x$. Then

$$
\sum_{\pi(z)=y}b_\lambda(x,z)=
  \begin{cases}
  b_\mu(\pi(x),y)&\text{if the simple at }x\text{ survives},\\
  0&\text{if it is killed}.
  \end{cases}
$$

The map on Grothendieck groups is surjective, and in a common facet the coefficients are unchanged.

**Lean declarations**

- [`BGG.TranslationBlockClasses.expansion`](../BGG/CategoryO/JointWeightExpansion.lean#L95)
- [`BGG.TranslationBlockClasses.coefficient_outside`](../BGG/CategoryO/JointWeightExpansion.lean#L99)
- [`BGG.TranslationBlockClasses.verma_coordinates`](../BGG/CategoryO/JointCharacterFibers.lean#L53)
- [`BGG.TranslationBlockClasses.fiber_sum`](../BGG/CategoryO/JointCharacterFibers.lean#L69)
- [`BGG.TranslationBlockClasses.same_facet_coefficient`](../BGG/CategoryO/JointCharacterFibers.lean#L91)
- [`BGG.TranslationBlockClasses.push_surjective`](../BGG/CategoryO/JointCharacterFibers.lean#L107)

Statement dependencies · [Translating standards and costandards](chapter-7.md#stmt-translated_standards) · [Survival and the upper closure](chapter-7.md#stmt-upper_survival)

<a id="proof-joint_fiber_sum"></a>

**Proof**

Expand any class in the standard basis of the source joint summand and apply the homomorphism induced by translation. Taking the coordinate at $y$ leaves precisely the indices over $y$. For a simple class, the left side is computed by this sum and the right side by the simple translation test. The formula includes all cancellations for killed simples. Every target weight has a lift, so lifting standard basis vectors proves surjectivity. In a common facet the weight map is bijective, making the sum a single term.

Proof dependencies · [Transporting the two class bases](chapter-7.md#stmt-translated_bases) · [Collecting coefficients along a fiber](chapter-7.md#stmt-fiber_coefficients)

<a id="stmt-a2_fiber"></a>

### Cancellation on an A2 wall

*Corollary*

In type $A_2$ let the source be regular antidominant, and translate to the single $\beta$-wall in its closure. For $w=s_\beta s_\alpha$ one obtains

$$
\operatorname{ch} L_w^\mu
=\operatorname{ch} M_w^\mu-\operatorname{ch} M_{s_\alpha}^\mu .
$$

**Lean declarations**

- [`BGG.Examples.Sl3.simple_character_table`](../BGG/Examples/Sl3/PrincipalCharacters.lean#L51)
- [`BGG.Examples.Sl3.betaWallMultiplicity_table`](../BGG/Examples/Sl3/SingularBetaCharacters.lean#L88)
- [`BGG.Examples.Sl3.singular_chain_table`](../BGG/Examples/Sl3/SingularVermaChain.lean#L21)

Statement dependencies · [Collecting coefficients along a fiber](chapter-7.md#stmt-fiber_coefficients)

<a id="proof-a2_fiber"></a>

**Proof**

The four source terms have labels $w,s_\alpha,s_\beta,1$ with signs $+,-,-,+$. The element $w$ is shortest in its right stabilizer coset and survives. The last two labels become equal on the wall and their coefficients cancel. The two remaining labels are distinct. The rank-two tables also compute the singular chain by its composition multiplicities.

Proof dependencies · [Jantzen layers in type A2](chapter-5.md#stmt-a2_layers)

[Back to the top](#top)

<a id="book-7-11"></a>

## 7.11. Translation Functors and Projective Modules

Humphreys, p. 143 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L444)

<a id="stmt-fiber_unique"></a>

### One surviving weight in each fiber

*Lemma*

Over each target label in the joint block there is exactly one surviving source *weight*. Different elements of the source stabilizer can give the same weight.

**Lean declarations**

- [`BGG.TranslationRootCosetUpperClosure.source_eq_of_common_target`](../BGG/CategoryO/TranslationRootCosetFiberUniqueness.lean#L90)
- [`BGG.TranslationRootCosetProjective.existsUnique_surviving_weight`](../BGG/CategoryO/TranslationRootCosetProjective.lean#L58)

Statement dependencies · [Survival and the upper closure](chapter-7.md#stmt-upper_survival)

<a id="proof-fiber_unique"></a>

**Proof**

In the subsystem fixing the target, choose the source representative on the nonpositive side of its positive walls. Such a representative exists by the chamber decomposition. It is the unique point of that orbit in the closed antidominant chamber of this subsystem. These are precisely the extra signs in the upper-closure test. Repetitions from source walls leave the weight unchanged.

Proof dependencies · [Displacement and the facet stabilizer](chapter-7.md#stmt-integral_part_geometry) · [Chambers and upper closure](chapter-7.md#stmt-closure_geometry)

<a id="stmt-reverse_projective"></a>

### Reverse translation of projective covers

*Theorem*

Let $w\in W_{[\lambda]}$ represent the survivor. Then $R P_w^\mu\simeq P_w^\lambda$.

**Lean declarations**

- [`BGG.TranslationRootCosetProjective.finrank_hom_simple`](../BGG/CategoryO/TranslationRootCosetProjective.lean#L84)
- [`BGG.TranslationRootCosetProjective.projective_iso`](../BGG/CategoryO/TranslationRootCosetProjective.lean#L157)

Statement dependencies · [One surviving weight in each fiber](chapter-7.md#stmt-fiber_unique)

<a id="proof-reverse_projective"></a>

**Proof**

The translated object is projective. To find its indecomposable summands, compute Hom to each source simple by moving $R$ across the pairing. Killed simples give zero. Of the survivors, only the one over $w\cdot\mu$ contributes, and it contributes one dimension. The decomposition of projectives identifies the object.

Proof dependencies · [Classifying the indecomposable projectives](chapter-3.md#stmt-proj_classification) · [Measuring composition multiplicities by Hom](chapter-3.md#stmt-proj_hom_multiplicity) · [Biadjunction and higher Ext](chapter-7.md#stmt-translation_adjunction) · [Exactness, duality and projectivity](chapter-7.md#stmt-translation_exact)

The direction of translation is important. For example a translation into a wall can send a projective to several copies of a projective, whereas the displayed functor translates away from the closed face.

[Back to the top](#top)

<a id="book-7-12"></a>

## 7.12. Translation From a Facet Closure

Humphreys, p. 144 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L468)

<a id="stmt-reverse_flag"></a>

### The multiplicity-one reverse flag

*Theorem*

The inclusion $W_\lambda^\circ\subseteq W_\mu^\circ$ gives a coset set of size $N=[W_\mu^\circ:W_\lambda^\circ]$. The reverse translation $R M_w^\mu$ has a standard filtration. Its character is

$$
\operatorname{ch} R M_w^\mu =
  \sum_{z W_\lambda^\circ\in W_\mu^\circ/W_\lambda^\circ}
     \operatorname{ch} M_{w z}^\lambda .
$$

Every displayed standard occurs once in every standard filtration. The quotient notation denotes cosets, without any normality assumption.

**Lean declarations**

- [`BGG.TranslationFiber.reverse_labels`](../BGG/CategoryO/TranslationFiberIndex.lean#L58)
- [`BGG.TranslationFiber.cosetWeight_range`](../BGG/CategoryO/TranslationCosetFormula.lean#L69)
- [`BGG.TranslationFiber.reverse_coset_flag`](../BGG/CategoryO/TranslationCosetFormula.lean#L80)
- [`BGG.TranslationFiber.reverse_coset_character`](../BGG/CategoryO/TranslationCosetFormula.lean#L105)
- [`BGG.TranslationFiber.all_reverse_flags`](../BGG/CategoryO/TranslationLongestFlag.lean#L55)

Statement dependencies · [The face condition](chapter-7.md#stmt-face_condition)

<a id="proof-reverse_flag"></a>

**Proof**

Reverse translation carries a standard flag to a standard flag by tensoring and projection. Test the multiplicity at a given source label by Hom to its costandard. Adjunction moves that costandard to its forward translate, so the answer is one precisely when the labels match on the target. Equality of target labels is indexed by $W_\mu^\circ$, and equalities of source labels identify the right factors differing by $W_\lambda^\circ$. This gives the asserted coset count.

Proof dependencies · [Counting standards by Hom](chapter-3.md#stmt-flag_hom) · [Biadjunction and higher Ext](chapter-7.md#stmt-translation_adjunction) · [Translating standards and costandards](chapter-7.md#stmt-translated_standards) · [Hom and first Ext against a costandard](chapter-3.md#stmt-degree_one_orthogonality)

<a id="stmt-round_trip"></a>

### The projected round trip

*Corollary*

In the central category of $\mu$ the character of $F R Y$ equals $N\operatorname{ch}Y$. For arbitrary $Y\in\mathcal O$ the global statement is

$$
\operatorname{ch} T_\lambda^\mu T_\mu^\lambda Y
    = N\operatorname{ch}(\operatorname{pr}_\mu Y).
$$

**Lean declarations**

- [`BGG.TranslationFiber.index`](../BGG/CategoryO/TranslationFiberIndex.lean#L42)
- [`BGG.TranslationFiber.return_verma`](../BGG/CategoryO/TranslationReturnCharacter.lean#L45)
- [`BGG.TranslationFiber.round_trip`](../BGG/CategoryO/TranslationReturnCharacter.lean#L66)
- [`BGG.TranslationFiber.projected_round_trip`](../BGG/CategoryO/TranslationReturnCharacter.lean#L84)

Statement dependencies · [The multiplicity-one reverse flag](chapter-7.md#stmt-reverse_flag)

<a id="proof-round_trip"></a>

**Proof**

Translate every standard in the reverse flag forward. All $N$ labels collapse to the same target label. Extend by the standard character basis. The global functor first projects to the prescribed source central character, so a summand of another character contributes zero.

Proof dependencies · [Translating standards and costandards](chapter-7.md#stmt-translated_standards) · [Triangular bases in one central summand](chapter-1.md#stmt-central_triangular_basis)

[Back to the top](#top)

<a id="book-7-13"></a>

## 7.13. Example

Humphreys, p. 145 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L499)

<a id="stmt-longest_translation"></a>

### Translating the dominant projective off a face

*Theorem*

Suppose $\lambda$ is regular antidominant and $\mu$ antidominant. Write $u$ for the longest element of $W_{[\lambda]}$ and $t$ for the longest element of $W_\mu^\circ$. Then

$$
R M_u^\mu\simeq P_{ut}^\lambda,\qquad
(P_{ut}^\lambda:M_z^\lambda)=
  \begin{cases}1&z\in uW_\mu^\circ,\\0&z\notin uW_\mu^\circ.\end{cases}
$$

The projective in the flag assertion has the same label $ut$ as in the isomorphism.

**Lean declarations**

- [`BGG.TranslationRootCosetDominant.reverse_dominant_verma`](../BGG/CategoryO/TranslationRootCosetDominant.lean#L76)
- [`BGG.TranslationRootCosetSingleWall.longest_product_projective`](../BGG/CategoryO/TranslationRootCosetLongest.lean#L115)
- [`BGG.TranslationFiber.longest_projective_flags`](../BGG/CategoryO/TranslationLongestFlag.lean#L82)

Statement dependencies · [The face condition](chapter-7.md#stmt-face_condition)

<a id="proof-longest_translation"></a>

**Proof**

The weight $u\cdot\mu$ is shifted dominant. Its standard is already its projective cover. Inside the stabilizer coset of $u$, multiplication by the longest stabilizer element places the source on the required side of every collapsed wall. Apply the reverse-projective formula at this representative. Regularity makes the source stabilizer trivial, so the reverse flag has one term for each element of $uW_\mu^\circ$.

Proof dependencies · [The projectivity criterion for a Verma module](chapter-3.md#stmt-projective_criterion) · [Reverse translation of projective covers](chapter-7.md#stmt-reverse_projective) · [The multiplicity-one reverse flag](chapter-7.md#stmt-reverse_flag) · [Survival and the upper closure](chapter-7.md#stmt-upper_survival)

For integral regular $\lambda$ take $\mu=-\rho$. The stabilizer is then all of $W$, so $ut=1$. The result recovers the large projective in Section 4.10.

[Back to the top](#top)

<a id="book-7-14"></a>

## 7.14. Translation From a Wall

Humphreys, p. 146 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L521)

Let $\lambda$ be regular antidominant. Suppose $\mu$ is antidominant and lies on just one wall in the indicated closed chamber. Write $s$ for its simple reflection in the integral Weyl group, and choose $w$ with $\ell(ws)=\ell(w)+1$ in that group. Thus $w$ is the surviving representative.

<a id="stmt-wall_verma"></a>

### The nonsplit two-term standard flag

*Theorem*

There is a nonsplit short exact sequence

$$
0\longrightarrow M_{ws}^\lambda\longrightarrow R M_w^\mu
  \longrightarrow M_w^\lambda\longrightarrow0.
$$

The middle term has simple head $L_w^\lambda$ and is indecomposable.

**Lean declarations**

- [`BGG.TranslationRootCosetSingleWall.fiber_iff`](../BGG/CategoryO/TranslationRootCosetSingleWall.lean#L74)
- [`BGG.TranslationRootCosetSingleWall.paired_isZero`](../BGG/CategoryO/TranslationRootCosetSingleWall.lean#L117)
- [`BGG.TranslationRootCosetSingleWall.reverse_verma_sequence`](../BGG/CategoryO/TranslationRootCosetWallVerma.lean#L54)
- [`BGG.TranslationRootCosetSingleWall.reverse_verma_head`](../BGG/CategoryO/TranslationRootCosetWallVerma.lean#L135)

Statement dependencies · [The multiplicity-one reverse flag](chapter-7.md#stmt-reverse_flag) · [Survival and the upper closure](chapter-7.md#stmt-upper_survival)

<a id="proof-wall_verma"></a>

**Proof**

The fiber consists of $w$ and $ws$. The larger highest weight belongs to the latter, so its standard embeds as the first flag term. By adjunction the only simple quotient of the middle term is $L_w^\lambda$, with Hom dimension one. This forces the head assertion and prevents a direct-sum splitting.

Proof dependencies · [Extracting a maximal standard](chapter-3.md#stmt-flag_maximum) · [Biadjunction and higher Ext](chapter-7.md#stmt-translation_adjunction) · [One surviving weight in each fiber](chapter-7.md#stmt-fiber_unique)

<a id="stmt-wall_simple"></a>

### Head, socle and composition factors

*Theorem*

The module $Z=R L_w^\mu$ is self-dual and indecomposable. Its head and socle are both $L_w^\lambda$, and

$$
[Z:L_w^\lambda]=2,\qquad [Z:L_{ws}^\lambda]=1 .
$$

Every other constituent with label $v\cdot\lambda\ne w\cdot\lambda$, including the partner, is killed by $F$. Equivalently $vs\cdot\lambda<v\cdot\lambda$ for those labels.

**Lean declarations**

- [`BGG.TranslationRootCosetReverseSimple.head_and_socle`](../BGG/CategoryO/TranslationRootCosetHeadSocle.lean#L150)
- [`BGG.TranslationRootCosetSingleWall.reverse_simple_self_dual`](../BGG/CategoryO/TranslationRootCosetWallVerma.lean#L161)
- [`BGG.TranslationRootCosetSingleWall.surviving_multiplicity_two`](../BGG/CategoryO/TranslationRootCosetWallMultiplicity.lean#L83)
- [`BGG.TranslationRootCosetSingleWall.paired_multiplicity_one`](../BGG/CategoryO/TranslationRootCosetWallMultiplicity.lean#L131)
- [`BGG.TranslationRootCosetSingleWall.other_factor_isZero`](../BGG/CategoryO/TranslationRootCosetWallMultiplicity.lean#L207)

Statement dependencies · [The nonsplit two-term standard flag](chapter-7.md#stmt-wall_verma)

<a id="proof-wall_simple"></a>

**Proof**

Adjunction determines all maps to and from simples. These give the asserted head and socle. Duality commutes with translation, and a simple head rules out a nontrivial direct sum. The twofold character formula for $FZ$ gives multiplicity two at the survivor and excludes any other surviving label. The partner occurs at most once in the two-step standard flag above $Z$. If its submodule mapped to zero in $Z$, then $Z$ would be a quotient of $M_w^\lambda$, which has the surviving label only once. Thus the image is nonzero and has the partner as a simple quotient.

Proof dependencies · [Exactness, duality and projectivity](chapter-7.md#stmt-translation_exact) · [Simple modules are self-dual](chapter-3.md#stmt-duality_simple) · [The projected round trip](chapter-7.md#stmt-round_trip) · [Preserving the multiplicity of a survivor](chapter-7.md#stmt-surviving_count)

<a id="stmt-wall_ext"></a>

### A radical Hom formula and a bound

*Corollary*

For any source simple $S$ killed by $F$,

$$
\operatorname{Ext}^1_{\mathcal O}(L_w^\lambda,S)
 \simeq\operatorname{Hom}_{\mathcal O}(\operatorname{Rad} Z,S).
$$

For every source simple $S$ in the block one has $[Z:S]\leq 2[M_{ws}^\lambda:S]$.

**Lean declarations**

- [`BGG.TranslationRootCosetReverseSimple.extOne_equiv_radicalHom`](../BGG/CategoryO/TranslationRootCosetRadicalExt.lean#L79)
- [`BGG.TranslationWallExt.ext_subsingleton_of_compatible_forward_isZero`](../BGG/CategoryO/TranslationWallExt.lean#L27)
- [`BGG.TranslationExercises.reverse_simple_le_twice`](../BGG/CategoryO/TranslationWallBound.lean#L76)

Statement dependencies · [Head, socle and composition factors](chapter-7.md#stmt-wall_simple)

<a id="proof-wall_ext"></a>

**Proof**

Hom and first Ext from $Z$ to a killed simple vanish by adjunction. Apply the long exact sequence to the head quotient of $Z$. For the estimate, $Z$ is a quotient of the translated Verma and $M_w^\lambda$ embeds into its partner. Each of the two standard terms therefore contributes at most the partner's multiplicity.

Proof dependencies · [Biadjunction and higher Ext](chapter-7.md#stmt-translation_adjunction) · [Linkage forced by an embedding](chapter-4.md#stmt-linkage_embedding)

<a id="stmt-bottom_layers"></a>

### Three radical layers at the bottom

*Corollary*

At the antidominant end $w=1$ the three nonzero radical layers of $R L_1^\mu$, from the head downwards, are $L_1^\lambda,L_s^\lambda,L_1^\lambda$.

**Lean declarations**

- [`BGG.TranslationRootCosetSingleWall.bottom_extension`](../BGG/CategoryO/TranslationBottomLayers.lean#L58)
- [`BGG.TranslationRootCosetSingleWall.bottom_three_layers`](../BGG/CategoryO/TranslationBottomLayers.lean#L89)

Statement dependencies · [Head, socle and composition factors](chapter-7.md#stmt-wall_simple)

<a id="proof-bottom_layers"></a>

**Proof**

Here $L_1^\mu=M_1^\mu$ and $L_1^\lambda=M_1^\lambda$. The kernel in the preceding Verma sequence is the radical, namely $M_s^\lambda$. Only the bottom label can occur below $s$. Its multiplicity in this kernel is one by subtraction from the two copies in the middle term. Thus the radical of the kernel is the simple bottom module. With antidominant indexing the surviving element is $1$, while $s$ is killed.

Proof dependencies · [The general simplicity criterion](chapter-4.md#stmt-simple_verma) · [The BGG theorem](chapter-5.md#stmt-bgg_criterion)

<a id="stmt-wall_support"></a>

### Support in dominant indexing

*Corollary*

In the dominant integral indexing of Chapter 6, put $d\in P^+$ and $\ell(vs)=\ell(v)+1$. The wall crossing of $L(vs\cdot d)$ contains that simple as a submodule and as a quotient. Any constituent $L(t\cdot d)$ either has $t=v$ or satisfies $\ell(t)>\ell(v)$.

**Lean declarations**

- [`BGG.WallCrossingSimpleSupport.support`](../BGG/CategoryO/WallCrossingSimpleSupport.lean#L33)
- [`BGG.TranslationSingleWall.nonzero_iff_length_decreases`](../BGG/CategoryO/TranslationSingleWall.lean#L99)
- [`BGG.TranslationSimpleWallCrossing.exists_mono_epi`](../BGG/CategoryO/TranslationSimpleWallCrossing.lean#L99)

Statement dependencies · [Head, socle and composition factors](chapter-7.md#stmt-wall_simple)

<a id="proof-wall_support"></a>

**Proof**

In this indexing it is the longer element $vs$ which survives. The two standards over the wall bound the support of the crossing. Their composition factors have Weyl labels above $v$ in Bruhat order. Equality of lengths on that interval forces equality of labels.

Proof dependencies · [Bruhat order from a dominant label](chapter-5.md#stmt-dominant_bruhat)

[Back to the top](#top)

<a id="book-7-15"></a>

## 7.15. Wall-Crossing Functors

Humphreys, p. 148 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L583)

<a id="stmt-wall_crossing"></a>

### Crossing one wall

*Definition*

Write $\Theta_s=R F$ for crossing the wall. It is an exact self-adjoint endofunctor. On standards the character rule is $[\Theta_s M_w^\lambda]=[M_w^\lambda]+[M_{ws}^\lambda]$.

**Lean declarations**

- [`BGG.TranslationRootCosetSingleWall.wallCrossing`](../BGG/CategoryO/TranslationRootCosetWallVerma.lean#L114)
- [`BGG.TranslationShuffling.globalCrossing`](../BGG/CategoryO/TranslationShuffling.lean#L45)
- [`BGG.TranslationRootCosetSingleWall.wall_verma_character`](../BGG/CategoryO/TranslationRootCosetWallAction.lean#L50)

Statement dependencies · [Compatible parameters and translation](chapter-7.md#stmt-translation) · [The nonsplit two-term standard flag](chapter-7.md#stmt-wall_verma)

<a id="stmt-wall_independence"></a>

### Independence of the point on the wall

*Theorem*

For a regular antidominant source, two compatible antidominant targets on the same single wall in its closed chamber yield naturally isomorphic crossing functors. This holds on the central category, on its joint block and for the global endofunctors of $\mathcal O$.

**Lean declarations**

- [`BGG.TranslationComposition.block_change_target`](../BGG/CategoryO/TranslationWallIndependence.lean#L65)
- [`BGG.TranslationComposition.wall_independence`](../BGG/CategoryO/TranslationWallIndependence.lean#L97)
- [`BGG.TranslationComposition.joint_wall_independence`](../BGG/CategoryO/JointWallIndependence.lean#L76)

Statement dependencies · [Crossing one wall](chapter-7.md#stmt-wall_crossing)

<a id="proof-wall_independence"></a>

**Proof**

Let $E$ be the equivalence from the first wall category to the second. Natural transitivity identifies the second forward translation with $E F$. Uniqueness of right adjoints identifies its reverse with $R E^{-1}$. Contract the middle equivalence in the composite. The construction respects the joint summands. Inserting projection and inclusion gives the global comparison.

Proof dependencies · [Transitivity along closed faces](chapter-7.md#stmt-translation_transitivity) · [Equivalence inside a facet](chapter-7.md#stmt-facet_equivalence) · [Biadjunction and higher Ext](chapter-7.md#stmt-translation_adjunction)

<a id="stmt-shuffle"></a>

### The shuffling functor

*Definition*

The identity on $F X$ corresponds under adjunction to the unit $\eta_X:X\to\Theta_s X$. The shuffling functor is the cokernel, so

$$
X\xrightarrow{\eta_X}\Theta_s X\longrightarrow\operatorname{Sh}_s X
  \longrightarrow0
$$

is exact. There is no initial zero in this display.

**Lean declarations**

- [`BGG.TranslationShuffling.unit_is_adjoint`](../BGG/CategoryO/TranslationShuffling.lean#L57)
- [`BGG.TranslationShuffling.shuffle`](../BGG/CategoryO/TranslationShuffling.lean#L41)
- [`BGG.TranslationShuffling.sequence`](../BGG/CategoryO/TranslationShuffling.lean#L61)
- [`BGG.TranslationShuffling.globalShuffle`](../BGG/CategoryO/TranslationShuffling.lean#L51)
- [`BGG.TranslationShuffling.global_sequence`](../BGG/CategoryO/TranslationShuffling.lean#L80)

Statement dependencies · [Crossing one wall](chapter-7.md#stmt-wall_crossing)

<a id="stmt-rank_one_shuffle"></a>

### Wall crossing and shuffling in rank one

*Corollary*

In rank one put $a=-m-2$ with $m\in\mathbb N$. On $M(m),M(a)=L(a),L(m)$ respectively, the two functors give

$$
\begin{array}{c|ccc}
 & M(m)&L(a)&L(m)\\ \hline
\Theta_s & P(a)&P(a)&0\\
\operatorname{Sh}_s & L(a)&DM(m)&0
\end{array}
$$

**Lean declarations**

- [`BGG.TranslationShuffling.unit_zero_iff`](../BGG/CategoryO/TranslationShuffling.lean#L71)
- [`BGG.Sl2.Translation.upper_unit_not_mono`](../BGG/Examples/Sl2/TranslationKillsUpper.lean#L81)
- [`BGG.Sl2.Translation.wall_and_shuffle`](../BGG/Examples/Sl2/ShufflingTable.lean#L93)

Statement dependencies · [The shuffling functor](chapter-7.md#stmt-shuffle)

<a id="proof-rank_one_shuffle"></a>

**Proof**

Translation onto the wall sends the first two objects to its simple standard and kills the last. Translation back gives the large projective. The unit is nonzero on each surviving object since it corresponds to an identity. On $M(m)$ its image is the standard submodule of $P(a)$ and on $L(a)$ it is the simple socle. The respective quotients are $L(a)$ and $DM(m)$. The killed nonzero simple has zero unit, which gives the failure of injectivity.

Proof dependencies · [Translating onto the rank-one wall](chapter-7.md#stmt-rank_one_wall) · [The regular rank-one projective](chapter-3.md#stmt-sl2_regular_cover)

[Back to the top](#top)

<a id="book-7-16"></a>

## 7.16. Self-Dual Projectives

Humphreys, p. 149 · [Verso source](../blueprint/BGGBlueprint/Chapter7.lean#L624)

We now allow an arbitrary antidominant weight $a$. Neither regularity nor integrality in the ambient root system will be imposed on the final result.

<a id="stmt-bottom_once"></a>

### Bottom multiplicity in a regular orbit

*Lemma*

If $a$ is regular, then $[M(w\cdot a):L(a)]=1$ for every $w\in W_{[a]}$.

**Lean declarations**

- [`BGG.TranslationRootCosetSingleWall.exists_compatible_target`](../BGG/CategoryO/TranslationRootCosetCompatibleWall.lean#L82)
- [`BGG.TranslationRootCosetSingleWall.neighbor_multiplicity_eq`](../BGG/CategoryO/TranslationRootCosetWallInvariance.lean#L74)
- [`BGG.TranslationRootCosetSingleWall.regular_antidominant_multiplicity_one`](../BGG/CategoryO/TranslationRootCosetAntidominantMultiplicity.lean#L63)

Statement dependencies · [Antidominance](chapter-3.md#stmt-antidominance)

<a id="proof-bottom_once"></a>

**Proof**

For each simple reflection of the integral subsystem choose a compatible target on its wall and on no other. This uses a weight pairing to one with the chosen coroot and a sufficiently large integral displacement parallel to the wall. The bottom simple survives. The two standards indexed by $v$ and $vs$ translate to the same standard, so their multiplicities at the bottom agree by the surviving multiplicity formula. Equivalently compute the sum of those two multiplicities by translation back. Connect $w$ to $1$ by a word in the integral simple reflections. At $1$ the assertion follows from the simple top.

Proof dependencies · [The nonsplit two-term standard flag](chapter-7.md#stmt-wall_verma) · [Preserving the multiplicity of a survivor](chapter-7.md#stmt-surviving_count) · [The projected round trip](chapter-7.md#stmt-round_trip)

<a id="stmt-arbitrary_antidominant_flag"></a>

### The general antidominant flag

*Theorem*

For any antidominant $a$ and any $\nu$ one has

$$
(P(a):M(\nu))=[M(\nu):L(a)]
 =\begin{cases}
 1 & \nu\in W_{[a]}\cdot a,\\
 0 & \text{otherwise}.
 \end{cases}
$$

The factors of the standard flag are indexed by distinct weights, including on singular faces.

**Lean declarations**

- [`BGG.TranslationRootCosetSingleWall.exists_regular_antidominant_source`](../BGG/CategoryO/TranslationRootCosetAntidominantFlag.lean#L66)
- [`BGG.TranslationRootCosetSingleWall.antidominant_multiplicity_one`](../BGG/CategoryO/TranslationRootCosetAntidominantFlag.lean#L142)
- [`BGG.TranslationRootCosetSingleWall.antidominant_projective_flag`](../BGG/CategoryO/TranslationRootCosetAntidominantFlag.lean#L176)

Statement dependencies · [Antidominance](chapter-3.md#stmt-antidominance) · [Standard filtrations](chapter-3.md#stmt-proj_verma_flag)

<a id="proof-arbitrary_antidominant_flag"></a>

**Proof**

Choose a compatible regular antidominant source by moving sufficiently far into the chamber. Translate to $a$. The bottom simple survives and the standards specialize to all the desired standards, preserving the bottom multiplicity. Outside the joint block that multiplicity is zero. Apply BGG reciprocity. This is the general multiplicity-one assertion used in the length calculation of Section 5.3.

Proof dependencies · [Bottom multiplicity in a regular orbit](chapter-7.md#stmt-bottom_once) · [Preserving the multiplicity of a survivor](chapter-7.md#stmt-surviving_count) · [Translating standards and costandards](chapter-7.md#stmt-translated_standards) · [BGG reciprocity](chapter-3.md#stmt-proj_reciprocity) · [Identifying the actual blocks](chapter-4.md#stmt-actual_blocks)

<a id="stmt-wall_chain"></a>

### An injective cover by a chain of crossings

*Lemma*

For regular antidominant $a$ there are objects $Y\subseteq X$ with $X$ projective and standard-filtered, $Y$ self-dual, and $[Y:L(a)]=[X:L(a)]$. They can be chosen with $M(a)$ occurring in a standard flag of $X$. Consequently $P(a)$ is injective.

**Lean declarations**

- [`BGG.TranslationRootCosetSingleWall.wallChain_of_word`](../BGG/CategoryO/TranslationRootCosetWallChain.lean#L137)
- [`BGG.TranslationRootCosetSingleWall.wallChain_flag_pos`](../BGG/CategoryO/TranslationRootCosetWallChainStart.lean#L126)
- [`BGG.TranslationRootCosetSingleWall.wallChain_cover_injective`](../BGG/CategoryO/TranslationRootCosetWallChainSplit.lean#L67)

Statement dependencies · [Crossing one wall](chapter-7.md#stmt-wall_crossing)

<a id="proof-wall_chain"></a>

**Proof**

Start with the embedding of $L(a)$ into the dominant standard. Apply a sequence of wall crossings whose product takes the dominant label to the bottom. Each crossing doubles the list of standard characters, preserving projectivity on the larger object and self-duality on the smaller. Both lists have equal length, so the bottom multiplicities agree by the preceding calculation. The prescribed path ensures that the larger flag contains $M(a)$.

Since $DM(a)=L(a)$, there is a surjection $X\to L(a)$. Its restriction to $Y$ is nonzero, for otherwise the quotient $X/Y$ would contain $L(a)$. Lift the map on $X$ through $P(a)$ by projectivity. The induced map $Y\to P(a)$ surjects by essentiality of the cover. Dualizing embeds $DP(a)$ in $Y$ and hence in $X$. This injective subobject splits off the projective $X$. Its dual $P(a)$ is injective.

Proof dependencies · [Bottom multiplicity in a regular orbit](chapter-7.md#stmt-bottom_once) · [The general simplicity criterion](chapter-4.md#stmt-simple_verma) · [Dominant standards are projective](chapter-3.md#stmt-dominant_projective) · [Counting standards by Hom](chapter-3.md#stmt-flag_hom)

<a id="stmt-self_dual_cover"></a>

### The self-dual projective covers

*Theorem*

A projective cover $P(\lambda)$ is self-dual exactly when $\lambda$ is antidominant.

**Lean declarations**

- [`BGG.TranslationRootCosetSingleWall.antidominant_cover_injective`](../BGG/CategoryO/TranslationRootCosetSelfDual.lean#L52)
- [`BGG.TranslationRootCosetSingleWall.antidominant_cover_self_dual`](../BGG/CategoryO/TranslationRootCosetSelfDual.lean#L111)
- [`BGG.TranslationRootCosetSingleWall.projective_self_dual_iff`](../BGG/CategoryO/TranslationRootCosetSelfDual.lean#L119)

Statement dependencies · [Covers of simple objects](chapter-3.md#stmt-proj_simple_cover) · [Restricted transpose duality](chapter-3.md#stmt-duality_restricted)

<a id="proof-self_dual_cover"></a>

**Proof**

The regular case gives an injective cover. Translate it to a possibly singular antidominant label. The resulting object is projective and injective by exact biadjunction, and it surjects onto the surviving bottom simple. Its projective cover splits off, hence is injective. This indecomposable injective has only the bottom simple as a possible socle, so it is the injective hull of that simple, the dual of the cover. The converse follows from the socle calculation in Section 4.8.

Proof dependencies · [An injective cover by a chain of crossings](chapter-7.md#stmt-wall_chain) · [A projective has isotypic socle](chapter-4.md#stmt-projective_socle) · [Exactness, duality and projectivity](chapter-7.md#stmt-translation_exact) · [Survival and the upper closure](chapter-7.md#stmt-upper_survival) · [Injective hulls by duality](chapter-3.md#stmt-injective_hulls)

<a id="stmt-a2_wall_words"></a>

### The two longest words in type A2

*Corollary*

In type $A_2$ let $d\in P^+$, $a=w_0\cdot d$, and take the crossing word $iji$ for $\{i,j\}=\{1,2\}$ in the dominant indexing. Applied to $M(d)$ it gives $P(a)\oplus P(s_i\cdot d)$. Both the image of $M(d)$ and that of $L(a)$ have eight standard factors. The image of $L(d)$ is zero.

**Lean declarations**

- [`BGG.TranslationWallWord.word_vermaFlag_length`](../BGG/CategoryO/TranslationWallWord.lean#L168)
- [`BGG.TranslationWallWord.word_kills_dominant`](../BGG/CategoryO/DominantWallWord.lean#L60)
- [`BGG.Examples.Sl3.two_wall_words_antidominantSimple_flags`](../BGG/Examples/Sl3/WallWordProjectives.lean#L57)
- [`BGG.Examples.Sl3.dominantWallWord_projective_sum`](../BGG/Examples/Sl3/WallWordProjectives.lean#L199)
- [`BGG.Examples.Sl3.wall_word_comparison`](../BGG/Examples/Sl3/DominantWallWord.lean#L43)

Statement dependencies · [Crossing one wall](chapter-7.md#stmt-wall_crossing)

<a id="proof-a2_wall_words"></a>

**Proof**

Starting at the identity, replace each Weyl label $v$ by $v,vs$ at the next letter $s$. The eight labels consist of all six elements plus another $1$ and $s_i$. Reciprocity identifies these last two terms with the flag of the extra projective. Starting at the opposite end gives a flag of the same length since the bottom simple is a Verma. The dominant simple is killed at the very first wall. Thus the eight-term assertion on the dominant side must use the dominant standard.

Proof dependencies · [The general antidominant flag](chapter-7.md#stmt-arbitrary_antidominant_flag) · [Jantzen layers in type A2](chapter-5.md#stmt-a2_layers) · [Survival and the upper closure](chapter-7.md#stmt-upper_survival)

[Back to the top](#top)

---

[← Chapter 6](chapter-6.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Appendix A →](appendix-a.md)
