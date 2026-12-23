import Verso
import VersoManual
import VersoBlueprint
import BGGBlueprint.Chapter0
import BGGBlueprint.Chapter5
import BGG.Jantzen.IntegralSubsystemLength
import BGG.Weight.RootPairingLength
import BGG.Weight.RootPairingWords

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.numbering "global"
set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.externalCode.strictResolve true
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

#doc (Manual) "Appendix D. Length in the ambient and integral Weyl groups" =>
%%%
tag := "appendix-d"
number := false
htmlSplit := .never
file := "appendix-d"
%%%

The length in Section 0.3 is a minimum over words. In Section 5.3 it is the minimum over a different alphabet, the simple reflections of the integral subsystem. Here we verify both counts and explain which group action is being used.

# D.1. A minimal word and its inversions
%%%
tag := "book-d-1"
number := false
%%%

:::lemma_ "length_step" (lean := "BGG.RootWords.exists_length_word, BGG.RootWords.length_inv, BGG.RootWords.card_inversions_mul_simple_of_isPos, BGG.RootWords.card_inversions_mul_simple_of_not_isPos, BGG.RootWords.root_exchange") (uses := "weyl_length, simple_positivity")
Let $`N(w)=\{\alpha>0:w\alpha<0\}`. Right multiplication by $`s_i` changes $`|N(w)|` by $`+1` when $`w\alpha_i>0` and by $`-1` otherwise. If $`w\alpha_i<0`, a word for $`ws_i` can be obtained from a word for $`w` by deleting a letter.
:::

:::proof "length_step"
The simple reflection permutes all positive roots except $`\alpha_i`. The contribution of that one root is reversed. For deletion, move $`\alpha_i` through the word from right to left until its sign first changes. The root immediately before that change is the simple root of the letter. Conjugating the reflection in $`\alpha_i` by the suffix identifies it with that letter, so the pair cancels.
:::

:::proof "integral_length_inversions" (uses := "length_step")
Every prefix of a shortest word is shortest. At each new letter the inversion count increases, since a decrease would allow deletion in the preceding prefix and contradict minimality. The count starts at zero and ends at the number of letters. Reversing any word represents the inverse and preserves minimality in both directions, giving the inverse inversion count as well.
:::

# D.2. Realizing subsystem words
%%%
tag := "book-d-2"
number := false
%%%

:::definition "subsystem_words" (lean := "BGG.Jantzen.Deformation.integralSubsystemElement, BGG.Jantzen.Deformation.integralSubsystemLength, BGG.Jantzen.Deformation.integralSimpleWord, BGG.Jantzen.Deformation.integralSimpleWord_weightEquiv") (uses := "integral_root_system, integral_stabilizer_theorem")
For a weight $`\xi`, take the positive system inherited by $`\Phi_\xi`. A word in its simple roots determines both a product in the subsystem Weyl group and the corresponding product of the original reflections. The two products have the same weight action.
:::

:::lemma_ "subsystem_minimum" (lean := "BGG.Jantzen.Deformation.integralSubsystemElement_weightEquiv, BGG.Jantzen.Deformation.exists_minimal_integralSimpleWord") (uses := "subsystem_words")
Every element of the integral reflection group is represented by an ambient word in these generators, and its minimum word length in them equals the subsystem length.
:::

:::proof "subsystem_minimum" (uses := "integral_length_inversions")
Read the reflections of the same word in the two root pairings. Their coroot formulas agree on the ambient weight space. Equality of the actions identifies the resulting Weyl elements. A shortest subsystem word therefore gives an ambient word of the stated length. Any shorter ambient expression would give the same subsystem action and contradict the minimum there. The ambient length using the original simple roots is a different quantity.
:::

# D.3. Counting the Jantzen walls
%%%
tag := "book-d-3"
number := false
%%%

:::lemma_ "positive_wall_bijection" (lean := "BGG.Jantzen.Deformation.integralRoot_iff_of_sub_mem_rootLattice, BGG.Jantzen.Deformation.shiftedRegularAntidominant_positive_value_iff, BGG.Jantzen.Deformation.positiveWallIntegralInversionEquiv") (uses := "subsystem_words, integral_antidominance")
For a regular antidominant weight $`\lambda` and $`w\in W_{[\lambda]}`, the positive integral walls at $`\mu=w\cdot\lambda` correspond to the positive integral roots made negative by $`w^{-1}`.
:::

:::proof "positive_wall_bijection" (uses := "integral_rho_shift")
The difference $`(\mu+\rho)-(\lambda+\rho)` is in the root lattice and has integral coroot pairings. Thus the two shifted points have the same integral roots. For such a root,

$$`\langle\mu+\rho,\alpha^\vee\rangle
   =\langle\lambda+\rho,(w^{-1}\alpha)^\vee\rangle .`

By regular antidominance the right side is a positive integer exactly when $`w^{-1}\alpha` is a negative integral root. The bijection keeps the underlying root and changes the proof of its membership.
:::

:::proof "integral_wall_length" (uses := "positive_wall_bijection, subsystem_minimum, integral_length_inversions")
Count the inverse inversions in the integral subsystem and apply the minimum-word identity above. The ambient realization of a shortest subsystem word also gives the attainment assertion of Section 5.3.
:::
