<a id="top"></a>

# Appendix D. Length in the ambient and integral Weyl groups

[← Appendix C](appendix-c.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Appendix E →](appendix-e.md)

**Which length counts integral root walls?**

The length in Section 0.3 is a minimum over words. In Section 5.3 it is the minimum over a different alphabet, the simple reflections of the integral subsystem. Here we verify both counts and explain which group action is being used.

## In this appendix

- [D.1. A minimal word and its inversions](#book-d-1)
- [D.2. Realizing subsystem words](#book-d-2)
- [D.3. Counting the Jantzen walls](#book-d-3)

**Suggested reading order**

[One letter and its inversion](appendix-d.md#stmt-length_step) · [Equality of the two minima](appendix-d.md#stmt-subsystem_minimum) · [Bijection of walls and inverse inversions](appendix-d.md#stmt-positive_wall_bijection)

[Verso source](../blueprint/BGGBlueprint/AppendixD.lean)

<a id="book-d-1"></a>

## D.1. A minimal word and its inversions

<a id="stmt-length_step"></a>

### One letter and its inversion

*Lemma*

Let $N(w)=\{\alpha>0:w\alpha<0\}$. Right multiplication by $s_i$ changes $|N(w)|$ by $+1$ when $w\alpha_i>0$ and by $-1$ otherwise. If $w\alpha_i<0$, a word for $ws_i$ can be obtained from a word for $w$ by deleting a letter.

**Lean declarations**

- [`BGG.RootWords.exists_length_word`](../BGG/Weight/RootPairingLength.lean#L19)
- [`BGG.RootWords.length_inv`](../BGG/Weight/RootPairingLength.lean#L28)
- [`BGG.RootWords.card_inversions_mul_simple_of_isPos`](../BGG/Weight/RootPairingLength.lean#L93)
- [`BGG.RootWords.card_inversions_mul_simple_of_not_isPos`](../BGG/Weight/RootPairingLength.lean#L107)
- [`BGG.RootWords.root_exchange`](../BGG/Weight/RootPairingWords.lean#L126)

Statement dependencies · [Length and reduced expressions](chapter-0.md#stmt-weyl_length) · [Simple reflections and positivity](chapter-0.md#stmt-simple_positivity)

<a id="proof-length_step"></a>

**Proof**

The simple reflection permutes all positive roots except $\alpha_i$. The contribution of that one root is reversed. For deletion, move $\alpha_i$ through the word from right to left until its sign first changes. The root immediately before that change is the simple root of the letter. Conjugating the reflection in $\alpha_i$ by the suffix identifies it with that letter, so the pair cancels.

<a id="proof-integral_length_inversions"></a>

### Proof of [The inversion formula for length](chapter-0.md#stmt-integral_length_inversions)

Every prefix of a shortest word is shortest. At each new letter the inversion count increases, since a decrease would allow deletion in the preceding prefix and contradict minimality. The count starts at zero and ends at the number of letters. Reversing any word represents the inverse and preserves minimality in both directions, giving the inverse inversion count as well.

Proof dependencies · [One letter and its inversion](appendix-d.md#stmt-length_step)

[Back to the top](#top)

<a id="book-d-2"></a>

## D.2. Realizing subsystem words

<a id="stmt-subsystem_words"></a>

### Ambient and subsystem words

*Definition*

For a weight $\xi$, take the positive system inherited by $\Phi_\xi$. A word in its simple roots determines both a product in the subsystem Weyl group and the corresponding product of the original reflections. The two products have the same weight action.

**Lean declarations**

- [`BGG.Jantzen.Deformation.integralSubsystemElement`](../BGG/Jantzen/IntegralSubsystemLength.lean#L80)
- [`BGG.Jantzen.Deformation.integralSubsystemLength`](../BGG/Jantzen/IntegralSubsystemLength.lean#L90)
- [`BGG.Jantzen.Deformation.integralSimpleWord`](../BGG/Jantzen/IntegralSubsystemLength.lean#L95)
- [`BGG.Jantzen.Deformation.integralSimpleWord_weightEquiv`](../BGG/Jantzen/IntegralSubsystemLength.lean#L100)

Statement dependencies · [A root system on the integral span](chapter-3.md#stmt-integral_root_system) · [Integral reflections generate the stabilizer](chapter-3.md#stmt-integral_stabilizer_theorem)

<a id="stmt-subsystem_minimum"></a>

### Equality of the two minima

*Lemma*

Every element of the integral reflection group is represented by an ambient word in these generators, and its minimum word length in them equals the subsystem length.

**Lean declarations**

- [`BGG.Jantzen.Deformation.integralSubsystemElement_weightEquiv`](../BGG/Jantzen/IntegralSubsystemLength.lean#L85)
- [`BGG.Jantzen.Deformation.exists_minimal_integralSimpleWord`](../BGG/Jantzen/IntegralSubsystemLength.lean#L117)

Statement dependencies · [Ambient and subsystem words](appendix-d.md#stmt-subsystem_words)

<a id="proof-subsystem_minimum"></a>

**Proof**

Read the reflections of the same word in the two root pairings. Their coroot formulas agree on the ambient weight space. Equality of the actions identifies the resulting Weyl elements. A shortest subsystem word therefore gives an ambient word of the stated length. Any shorter ambient expression would give the same subsystem action and contradict the minimum there. The ambient length using the original simple roots is a different quantity.

Proof dependencies · [The inversion formula for length](chapter-0.md#stmt-integral_length_inversions)

[Back to the top](#top)

<a id="book-d-3"></a>

## D.3. Counting the Jantzen walls

<a id="stmt-positive_wall_bijection"></a>

### Bijection of walls and inverse inversions

*Lemma*

For a regular antidominant weight $\lambda$ and $w\in W_{[\lambda]}$, the positive integral walls at $\mu=w\cdot\lambda$ correspond to the positive integral roots made negative by $w^{-1}$.

**Lean declarations**

- [`BGG.Jantzen.Deformation.integralRoot_iff_of_sub_mem_rootLattice`](../BGG/Jantzen/IntegralSubsystemLength.lean#L36)
- [`BGG.Jantzen.Deformation.shiftedRegularAntidominant_positive_value_iff`](../BGG/Jantzen/IntegralSubsystemLength.lean#L56)
- [`BGG.Jantzen.Deformation.positiveWallIntegralInversionEquiv`](../BGG/Jantzen/IntegralSubsystemLength.lean#L151)

Statement dependencies · [Ambient and subsystem words](appendix-d.md#stmt-subsystem_words) · [Simple tests for antidominance](chapter-3.md#stmt-integral_antidominance)

<a id="proof-positive_wall_bijection"></a>

**Proof**

The difference $(\mu+\rho)-(\lambda+\rho)$ is in the root lattice and has integral coroot pairings. Thus the two shifted points have the same integral roots. For such a root,

$$
\langle\mu+\rho,\alpha^\vee\rangle
   =\langle\lambda+\rho,(w^{-1}\alpha)^\vee\rangle .
$$

By regular antidominance the right side is a positive integer exactly when $w^{-1}\alpha$ is a negative integral root. The bijection keeps the underlying root and changes the proof of its membership.

Proof dependencies · [Adding the Weyl vector preserves the subgroup](chapter-3.md#stmt-integral_rho_shift)

<a id="proof-integral_wall_length"></a>

### Proof of [Wall count as subsystem length](chapter-5.md#stmt-integral_wall_length)

Count the inverse inversions in the integral subsystem and apply the minimum-word identity above. The ambient realization of a shortest subsystem word also gives the attainment assertion of Section 5.3.

Proof dependencies · [Bijection of walls and inverse inversions](appendix-d.md#stmt-positive_wall_bijection) · [Equality of the two minima](appendix-d.md#stmt-subsystem_minimum) · [The inversion formula for length](chapter-0.md#stmt-integral_length_inversions)

[Back to the top](#top)

---

[← Appendix C](appendix-c.md) · [Contents](README.md) · [Lean guide](lean-guide.md) · [Appendix E →](appendix-e.md)
