import Verso
import VersoManual
import VersoBlueprint
import BGG.CategoryO.DominantMultiplicityLift
import BGG.Center.LeftCartanCoefficient
import BGG.Center.QuadraticSlope
import BGG.Center.RootWallDivisibility
import BGG.Center.RootWallFactors
import BGG.Center.RootWallMatrixOrder
import BGG.Center.RootWallPolynomial
import BGG.Center.ShapovalovDegree
import BGG.Center.ShapovalovDeterminantDegree
import BGG.Center.ShapovalovDeterminantFormula
import BGG.Center.ShapovalovDiagonalDegree
import BGG.Center.ShapovalovFactorProduct
import BGG.Center.ShapovalovStrictDegree
import BGG.Center.ShapovalovUniformFormula
import BGG.Examples.Sl3.JantzenLayerTable
import BGG.Examples.Sl3.JantzenLoewy
import BGG.Examples.Sl3.JantzenSemisimple
import BGG.Examples.Sl3.NegativeGammaBasis
import BGG.Examples.Sl3.OffDiagonalDegree
import BGG.Examples.Sl3.PrincipalCharacters
import BGG.Examples.Sl3.UniversalShapovalovExample
import BGG.Examples.Sl4.Counterexample
import BGG.Examples.Sl4.MultiplicityConverse
import BGG.Jantzen.ActualCharacterSum
import BGG.Jantzen.ActualFiltration
import BGG.Jantzen.ArbitraryLength
import BGG.Jantzen.ArbitrarySocleMultiplicity
import BGG.Jantzen.DeformationFormReduction
import BGG.Jantzen.GlobalLayerForms
import BGG.Jantzen.IntegralSubsystemLength
import BGG.Jantzen.LengthLayers
import BGG.Jantzen.NoGap
import BGG.Jantzen.PIDFiltration
import BGG.Jantzen.PIDLayerForms
import BGG.Jantzen.ParameterSquareCentral
import BGG.Jantzen.PlateauLift
import BGG.Jantzen.RootValuation
import BGG.Jantzen.SmithFiltration
import BGG.Jantzen.TerminalSocle
import BGG.Jantzen.Theorem
import BGG.Verma.BGGNecessity
import BGG.Verma.GeneralStrongLinkage
import BGG.Verma.MultiplicityFreeMaximal
import BGG.Verma.PartitionDegree
import BGG.Verma.RootWallGramKernel
import BGG.Verma.ShapovalovMatrix
import BGG.Verma.StrongLinkage
import BGG.Verma.UniformWallCongruence
import BGG.Verma.UniformWallWord
import BGG.Weight.DominantDotBruhat
import BGG.Weight.DotBruhat

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.numbering "global"
set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.externalCode.strictResolve true
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

#doc (Manual) "Chapter 5. Highest Weight Modules II" =>
%%%
tag := "book-chapter-5"
number := false
htmlSplit := .never
file := "chapter-5"
%%%

Which simples occur in $`M(\lambda)`? Chapter 4 constructs embeddings along descending reflection chains. The difficult implication starts with a composition factor and produces such a chain. A deformation of the contravariant form extracts the missing information. Its determinant measures the total size of a filtration, and positivity of composition multiplicities turns this total into an existence statement.

The order of the sections follows the book. For a first reading of the proof, start at the determinant in Sections 5.8 and 5.9, then use the elementary divisor calculation in Section 5.6 to read Section 5.7. The argument for the BGG theorem in Section 5.5 then becomes short.

# 5.1. BGG Theorem
%%%
tag := "book-5-1"
number := false
%%%

:::definition "linkage_chain" (lean := "BGG.Verma.StrongLinkage")
A directed step from $`\lambda` down to $`\mu` means $`\mu=\lambda-n\alpha`, where $`\alpha>0`, $`n>0` is an integer, and $`\langle\lambda+\rho,\alpha^\vee\rangle=n`. Strong linkage is the reflexive transitive closure of these steps.
:::

:::theorem "linkage_embeds" (lean := "BGG.Verma.strongLinkage_embeds, BGG.Verma.strongLinkageStep_embeds") (uses := "linkage_chain, linkage_embedding")
If $`\mu` is strongly linked below $`\lambda`, then $`M(\mu)\hookrightarrow M(\lambda)`.
:::

:::proof "linkage_embeds" (uses := "root_embedding")
The empty chain gives the identity. Each downward reflection step supplies an embedding by Section 4.7. Compose them in the reverse direction to the descent of the labels.
:::

:::corollary "linkage_multiplicity" (lean := "BGG.Verma.characterMultiplicity_pos_of_strongLinkage") (uses := "linkage_embeds")
If $`\mu` is strongly linked below $`\lambda`, then $`[M(\lambda):L(\mu)]>0`.
:::

:::proof "linkage_multiplicity" (uses := "verma_unique_simple_quotient")
The embedded copy of $`M(\mu)` has simple quotient $`L(\mu)`. Additivity of composition multiplicities for the submodule and its quotient therefore forces positive multiplicity in $`M(\lambda)`.
:::

:::theorem "bgg_criterion" (lean := "BGG.Verma.characterMultiplicity_pos_iff_strongLinkage, BGG.Verma.embeds_iff_strongLinkage") (uses := "linkage_chain, linkage_embedding, composition_numbers")
For arbitrary highest weights, write $`\mu\uparrow\lambda` for strong linkage from $`\lambda` down to $`\mu`. The BGG theorem states

$$`[M(\lambda):L(\mu)]>0
\quad\Longleftrightarrow\quad \mu\uparrow\lambda
\quad\Longleftrightarrow\quad M(\mu)\hookrightarrow M(\lambda).`
:::

Section 5.5 proves the remaining implication. The statement concerns positivity. The dimension of a nonzero Verma Hom space is always one, but a composition multiplicity can be larger.

:::corollary "multiplicity_free_radical" (lean := "BGG.Verma.properVermaSum_eq_maximal, BGG.Verma.properVermaSum_le_maximal") (uses := "bgg_criterion")
If each composition multiplicity in $`M(\lambda)` is at most one, the sum of its proper Verma submodules equals $`N(\lambda)`.
:::

:::proof "multiplicity_free_radical" (uses := "verma_top_multiplicity")
Every proper embedded Verma lies in the radical. For each label of a factor of the radical the criterion supplies an embedded Verma with that simple head. The sum of the images therefore accounts for at least one copy of each required label. Since there is at most one, the quotient of the radical by the sum has zero character and must vanish.
:::

:::theorem "multiplicity_converse" (lean := "BGG.Examples.Sl4.Singular.converse_fails, BGG.TranslationExercises.lift_to_principal") (uses := "multiplicity_free_radical")
In type $`A_3` the radical of $`M(0)` is a sum of embedded Verma submodules although $`M(0)` has a repeated composition factor.
:::

:::proof "multiplicity_converse" (uses := "finite_presentation, singular_obstruction, surviving_count")
Section 2.6 gives the generation statement at zero. At the singular highest weight $`\varpi_2-\rho`, the explicit obstruction in Section 6.5 shows that such generation fails. The preceding implication therefore forces a repeated factor there. Translation from the principal label to this wall sends $`M(0)` to the singular Verma. The surviving-label multiplicity identity of Section 7.7 lifts its repeated count to $`M(0)`.
:::

# 5.2. Bruhat Ordering
%%%
tag := "book-5-2"
number := false
%%%

:::theorem "bruhat_bgg" (lean := "BGG.Weight.weylBruhatLE_iff_strongLinkage, BGG.Verma.characterMultiplicity_pos_iff_weylBruhatLE, BGG.Verma.embeds_iff_weylBruhatLE") (uses := "bgg_criterion, bruhat_order")
Let $`a` be regular, integral and antidominant. For $`x,y\in W`,

$$`x\leq y\quad\Longleftrightarrow\quad
x\cdot a\uparrow y\cdot a
\quad\Longleftrightarrow\quad
[M(y\cdot a):L(x\cdot a)]>0 .`
:::

:::proof "bruhat_bgg" (uses := "weyl_descent")
For $`\alpha>0` the shifted pairing at $`y\cdot a` is $`(a+\rho)(h_{y^{-1}\alpha})`. It is a positive integer exactly when $`y^{-1}\alpha<0`. These are exactly the left reflections decreasing length. Iteration compares the two transitive closures. Apply the BGG theorem for the last equivalence.
:::

:::corollary "dominant_bruhat" (lean := "BGG.Weight.dominant_strongLinkage_iff_weylBruhatLE") (uses := "bruhat_bgg")
For an ordinary dominant integral $`\lambda` the labels have reversed order. One has $`x\cdot\lambda\uparrow y\cdot\lambda` exactly when $`y\leq x`.
:::

:::proof "dominant_bruhat"
Pass to the antidominant translate by the longest Weyl element. Multiplying both indices on the right by $`w_0` reverses Bruhat order. This reverses the displayed indexing while preserving the underlying relation between weights.
:::

Only the comparison for a single reflecting step uses the ordinary weight inequality. Its transitive closure over such steps is strong linkage. The ordinary order on an orbit can compare additional pairs, as in Section 5.5.

# 5.3. Jantzen Filtration
%%%
tag := "book-5-3"
number := false
%%%

:::definition "jantzen_reduced" (lean := "BGG.Jantzen.Deformation.reducedFiltration, BGG.Jantzen.Deformation.ActualLayer") (uses := "jantzen_lattice")
For a deformation of $`M(\lambda)` in direction $`\rho`, let $`J^i` be the image at $`t=0` of the lattice on which all form values are divisible by $`t^i`. Write $`\operatorname{gr}_J^i=J^i/J^{i+1}`. These are the reduced submodules and their successive layers.
:::

:::lemma_ "jantzen_descending" (lean := "BGG.Jantzen.Deformation.reducedFiltration_antitone") (uses := "jantzen_reduced")
If $`i\leq j`, then $`J^jM(\mu)\subseteq J^iM(\mu)`.
:::

:::lemma_ "jantzen_zero" (lean := "BGG.Jantzen.Deformation.reducedFiltration_zero") (uses := "jantzen_reduced")
$`J^0M(\mu)=M(\mu)`.
:::

:::theorem "jantzen_first" (lean := "BGG.Jantzen.Deformation.reducedFiltration_one") (uses := "jantzen_reduced")
$`J^1M(\mu)` is the unique maximal proper submodule of $`M(\mu)`.
:::

:::theorem "layer_pairings" (lean := "BGG.Jantzen.Deformation.exists_actualLayerForm, BGG.Jantzen.Deformation.jantzen_filtration") (uses := "jantzen_reduced")
Every layer admits a symmetric nondegenerate contravariant form. It is induced by dividing the deformed form by $`t^i` on the $`i`th lattice before taking residues.
:::

:::theorem "jantzen_sum" (lean := "BGG.Jantzen.Deformation.actual_character_sum, BGG.Jantzen.Deformation.actual_weight_sum_positiveWalls") (uses := "jantzen_reduced")
Put $`R_\lambda=\{\alpha\in\Phi^+:(\lambda+\rho)(h_\alpha)\in\mathbb Z_{>0}\}`. The filtration eventually vanishes, and

$$`\sum_{i>0}\operatorname{ch}J^i
   =\sum_{\alpha\in R_\lambda}\operatorname{ch}M(s_\alpha\cdot\lambda).`

The summands on the left are submodules. A simple constituent in layer $`j` contributes $`j` times to this sum.
:::

:::theorem "jantzen_no_gap" (lean := "BGG.Jantzen.Deformation.reducedFiltration_succ_lt") (uses := "jantzen_descending, jantzen_first")
For every highest weight $`\mu` and every $`n\geq0`, if $`J^nM(\mu)\ne0`, then $`J^{n+1}M(\mu)\subsetneq J^nM(\mu)`. Neither regularity nor integrality is assumed.
:::

:::theorem "jantzen_length" (lean := "BGG.Jantzen.Deformation.arbitrary_last_index, BGG.Jantzen.Deformation.layer_nonzero_iff_wall_count, BGG.Jantzen.Deformation.layer_card, BGG.Jantzen.Deformation.terminal_eq_socle, BGG.Jantzen.Deformation.terminal_label") (uses := "jantzen_sum, jantzen_no_gap")
For every $`\lambda`, put $`m=|R_\lambda|`. The nonzero layers have indices $`0,\ldots,m`. The last term $`J^m` is the simple socle $`L(a)`, with $`a` the antidominant label in the integral dot orbit of $`\lambda`.
:::

:::proof "jantzen_length" (uses := "verma_socle, nondegenerate_submodule, arbitrary_antidominant_flag, root_embedding, layer_pairings")
The simple socle lies in every nonzero submodule. Its ambient multiplicity is one by Section 7.16, so its multiplicity in each such submodule is exactly one. Apply this coordinate to the sum formula. Every reflected Verma on the right embeds in $`M(\lambda)` and contributes one. Thus the number of positive nonzero terms is $`m`. There are no repeated nonzero terms. The final term is itself a layer and has a nondegenerate contravariant form, so Section 4.1 identifies it with the socle.
:::

:::theorem "integral_wall_length" (lean := "BGG.Jantzen.Deformation.exists_minimal_integralSimpleWord, BGG.Jantzen.Deformation.card_positiveWall_eq_rootCosetWeylLength") (uses := "integral_antidominance, integral_coset_stabilizer")
Assume additionally that $`k` is algebraically closed. Let $`\lambda` be
shifted regular antidominant and $`w\in W_{[\lambda]}`.
Put $`\mu=w\mathbin{\cdot}\lambda`. Then
$$`|\{\alpha>0:\langle\mu+\rho,\alpha^\vee\rangle\in\mathbb Z_{>0}\}|=\ell_\lambda(w),`
where $`\ell_\lambda` is shortest-word length in the simple reflections of
the integral root subsystem for $`\lambda+\rho`. The minimum is attained by
an actual word in the original ambient reflections.
:::

:::corollary "jantzen_regular" (lean := "BGG.Jantzen.Deformation.nat_card_nonzero_actualLayers, BGG.Jantzen.Deformation.layer_card_integral_length") (uses := "jantzen_length, integral_wall_length")
For regular antidominant $`a` and $`w\in W_{[a]}`, the filtration of $`M(w\cdot a)` has $`\ell_a(w)+1` nonzero layers. In the integral case the length is the ordinary Weyl length.
:::

:::proof "jantzen_regular"
Count the positive integral walls by inversions of the subsystem element as in {ref "appendix-d"}[Appendix D], then add the degree-zero layer.
:::

Section 5.7 gives the construction and the proofs of the filtration statements. Nondegeneracy of a layer does not by itself prove semisimplicity. The general questions on uniqueness and compatibility with all Verma embeddings lead into later theory. The following example permits a direct calculation.

# 5.4. Example: $`\mathfrak{sl}_3(\mathbb C)`
%%%
tag := "book-5-4"
number := false
%%%

Fix a regular integral antidominant weight $`a` for $`\mathfrak{sl}_3(\mathbb C)`. Write $`M_x=M(x\cdot a)` and $`L_x=L(x\cdot a)`, with indices in the order $`1,s,t,st,ts,w_0`.

:::theorem "a2_layers" (lean := "BGG.Examples.Sl3.vermaMultiplicity_table, BGG.Examples.Sl3.layerMultiplicity_table, BGG.Examples.Sl3.actualLayer_semisimple_table, BGG.Examples.Sl3.jantzen_eq_loewy") (uses := "jantzen_sum, bruhat_bgg")
Each $`M_x` is multiplicity-free. Its $`i`th Jantzen layer is the direct sum of the $`L_y` with $`y\le x` and $`\ell(x)-\ell(y)=i`. In this case the Jantzen terms coincide with the radical series.
:::

:::proof "a2_layers" (uses := "jantzen_length, integral_big_projective")
For $`x=st` the sum of positive terms is the sum of the characters of $`M_s` and $`M_t`. Their common socle occurs twice in this sum, so it accounts for both positive terms. Each neighbor occurs once in $`J^1` and hence disappears at $`J^2`. The same argument applies to $`ts`. Substituting these rows in the longest-element sum gives successively

$$`L_{w_0},\quad L_{st}\oplus L_{ts},\quad L_s\oplus L_t,\quad L_1 .`

Each layer has a nondegenerate form and each constituent has multiplicity one, so a simple submodule pairs nontrivially with itself and splits off. Induction gives semisimplicity. The embeddings through adjacent ranks give the reverse inclusions needed to identify the radical series.
:::

:::theorem "a2_principal_weights" (lean := "BGG.Examples.Sl3.principal_simple_weightCharacter, BGG.Examples.Sl3.principal_simple_weightCharacter_eq_zero_off_cone, BGG.Examples.Sl3.principal_simple_nonzero_weight_dim") (uses := "a2_layers")
In the principal block put $`a=-2\rho`. At weight $`x\cdot a-p\alpha-q\beta` with $`p,q\geq0`, the dimensions in the six simple modules, measured from their respective tops, are

$$`\left(1+\min(p,q),\
\mathbf 1_{p\le q},\
\mathbf 1_{q\le p},\
\mathbf 1_{p\le q+1},\
\mathbf 1_{q\le p+1},\
\mathbf 1_{p=q=0}\right).`

All coefficients outside the appropriate downward cones are zero.
:::

:::proof "a2_principal_weights" (uses := "verma_series")
The multiplicity of the nonsimple root in a partition is any integer between zero and $`\min(p,q)`. Thus the Verma coefficient is $`1+\min(p,q)`. Use the six triangular composition rows above and subtract lower rows, translating the origin of each row to its own highest weight. The resulting differences give the five indicator functions. In particular every occurring weight space for $`x\ne1` is a line.
:::

# 5.5. Application to BGG Theorem
%%%
tag := "book-5-5"
number := false
%%%

:::proof "bgg_criterion" (uses := "jantzen_sum, jantzen_first, linkage_embeds, linkage_multiplicity, center_character_orbits")
Induct on the finite set of lower weights in the central-character orbit. The top label gives the empty chain. A lower factor $`L(\mu)` must occur in $`J^1`. Applying its multiplicity coordinate to the Jantzen sum gives a positive left side, so at least one reflected Verma on the right contains that factor. Its highest weight is strictly lower. Apply induction there and prepend the reflecting step. This proves necessity. The embeddings and their consequences in Section 5.1 give both converse implications.
:::

:::lemma_ "descending_factor" (lean := "BGG.Verma.exists_wall_of_characterMultiplicity_pos, BGG.Verma.strongLinkage_of_characterMultiplicity_pos") (uses := "jantzen_sum")
In particular, for $`\mu\ne\lambda` with positive multiplicity one can choose a first positive integral wall across which $`L(\mu)` still occurs in the reflected Verma.
:::

:::proof "descending_factor" (uses := "jantzen_first, composition_numbers")
The simple head contributes zero to this coordinate. The contribution from $`J^1` is positive, while every other coordinate in the sum is nonnegative. At least one right-hand term must contribute positively.
:::

:::theorem "a3_order_counterexample" (lean := "BGG.Examples.Sl4.actual_counterexample, BGG.Examples.Sl4.not_strongLinkage_lower_counter, BGG.Examples.Sl4.lower_compositionMultiplicity_zero") (uses := "bgg_criterion, weight_order")
In $`\mathfrak{sl}_4` let $`\lambda=\alpha_1-\rho` and $`\mu=-\alpha_3-\rho`. Then $`\mu<\lambda` and the two are linked, but $`M(\mu)` does not embed in $`M(\lambda)` and $`[M(\lambda):L(\mu)]=0`.
:::

:::proof "a3_order_counterexample"
The difference is $`\alpha_1+\alpha_3`, and $`s_2s_3s_2s_1s_2` sends $`\lambda+\rho` to $`\mu+\rho`. In matrix coordinates use the roots $`\varepsilon_i-\varepsilon_j` with indices $`1,\ldots,4`. Starting with $`\varepsilon_1-\varepsilon_2`, a positive integral descending reflection keeps the index of the negative entry at most two. This follows by considering the positions interchanged by the reflection. The proposed endpoint $`\varepsilon_4-\varepsilon_3` violates that invariant. The BGG criterion gives both conclusions.
:::

# 5.6. Key Lemma
%%%
tag := "book-5-6"
number := false
%%%

Let $`A` be a principal ideal domain with prime element $`\pi`, residue field $`\kappa=A/(\pi)` and normalized valuation $`v_\pi`. Let $`B` be a symmetric bilinear form on a finite free $`A`-module $`F`, with nonzero Gram determinant $`D`. Define

$$`F^i=\{x\in F:B(x,F)\subseteq\pi^iA\},\qquad
\bar F^i=(F^i+\pi F)/\pi F.`

The image in the fixed residue space is important. Taking $`F^i/\pi F^i` would give the wrong dimensions.

:::theorem "pid_sum" (lean := "BGG.Jantzen.PID.filtration_sum_det, BGG.Jantzen.filtration_sum_det")
The reduced spaces vanish for large $`i` and satisfy

$$`v_\pi(D)=\sum_{i>0}\dim_\kappa \bar F^i .`
:::

:::proof "pid_sum"
Use Smith bases for the map $`F\to F^*` induced by $`B`. Source and target bases can be different. The diagonal entries $`d_j` have valuations $`a_j`. The $`j`th input coordinate must be divisible by $`\pi^{\max(i-a_j,0)}`. It survives reduction precisely for $`i\leq a_j`. Thus it contributes $`a_j` times to the positive-index sum. Their sum is the valuation of the determinant, since a change of basis contributes only a unit.
:::

:::theorem "pid_forms" (lean := "BGG.Jantzen.PID.exists_layerForm, BGG.Jantzen.PID.residueLatticeForm_radical, BGG.Jantzen.PID.radical_lift_iff") (uses := "pid_sum")
Dividing the form by $`\pi^i` on $`F^i` and reducing modulo $`\pi` induces a nondegenerate symmetric pairing on $`\bar F^i/\bar F^{i+1}`.
:::

:::proof "pid_forms"
Changing either representative by an element of $`\pi F` changes the divided value by a multiple of $`\pi`, using symmetry and the defining condition on the other argument. The radical of the residue pairing is $`\bar F^{i+1}`. In dual Smith coordinates, pairing trivially after division forces the coefficients with $`a_j=i` to vanish modulo $`\pi`. The surviving coefficients with $`a_j>i` have lifts in $`F^{i+1}`. Quotienting by precisely this radical gives the assertion.
:::

# 5.7. Proof of Jantzen’s Theorem
%%%
tag := "book-5-7"
number := false
%%%

Deform the highest weight along $`\lambda+t\rho`. The parameter belongs to the local ring $`A=k[t]_{(t)}`, whose residue field is $`k`. A basis of negative PBW words identifies the special fiber with the original Verma module.

:::definition "jantzen_lattice" (lean := "BGG.Jantzen.Deformation.formLattice, BGG.Jantzen.Deformation.form_reduction") (uses := "shap_form")
Let $`\widetilde M` denote the deformed Verma and $`B_t` its normalized contravariant form. Set

$$`\widetilde M^i=\{x:B_t(x,\widetilde M)\subseteq t^iA\}.`

Contravariance makes these lattices stable under the enveloping algebra. Their images under specialization are the terms in Section 5.3.
:::

:::proof "jantzen_descending" (uses := "jantzen_lattice")
Divisibility by $`t^j` implies divisibility by $`t^i`, hence inclusion of the corresponding lattices. Taking their images under the same evaluation map preserves inclusion.
:::

:::proof "jantzen_zero" (uses := "jantzen_lattice")
Every form value is divisible by one, so the zeroth lattice is the whole local module. Evaluation is surjective onto the original Verma module.
:::

:::proof "jantzen_first" (uses := "verma_unique_simple_quotient, shap_radical")
A local scalar reduces to zero precisely when it is divisible by $`t`. Compatibility of the deformed form with reduction therefore identifies the first image with the radical of the original Shapovalov form. That radical is the maximal Verma submodule. Surjectivity of evaluation proves both inclusions.
:::

:::proof "layer_pairings" (uses := "pid_forms, jantzen_lattice")
Use the lemma over the local principal ideal domain on every relative weight space. These spaces are finite free with the prescribed word bases and have nonzero determinants over the local ring. Distinct relative weights are orthogonal. Since each vector has finite weight support, reduction and taking the radical may be checked one weight at a time. The divided form still satisfies the transpose identity, so the resulting nondegenerate form on the whole layer is contravariant.
:::

:::lemma_ "wall_valuation" (lean := "BGG.Jantzen.Deformation.local_rootWall_addVal, BGG.Jantzen.Deformation.local_weightMatrix_addVal") (uses := "shap_specialization")
On the relative weight space of weight $`-\nu` the valuation of the deformed determinant is

$$`\sum_{\alpha\in R_\lambda}p(-\nu+r_\alpha\alpha),
\qquad r_\alpha=(\lambda+\rho)(h_\alpha).`
:::

:::proof "wall_valuation" (uses := "shap_formula")
The factor for $`(\alpha,r)` becomes $`(\lambda+\rho)(h_\alpha)-r+t\rho(h_\alpha)`. Its valuation is zero if its constant term is nonzero. Otherwise it is one, since $`\rho` is nonzero on each positive coroot. The scalar in the determinant formula is a unit. Add the valuations with their partition exponents.
:::

:::proof "jantzen_sum" (uses := "pid_sum, wall_valuation, verma_series, center_category_o_finite_length")
Weight by weight the elementary divisor calculation identifies the character sum with the determinant valuation. For a contributing root the partition number is the dimension of the same absolute weight in $`M(s_\alpha\cdot\lambda)`. This gives the identity coefficientwise.

The descending chain stabilizes by finite length. If the stable term were nonzero it would contain a nonzero weight vector. That weight space vanishes at sufficiently high index by the finite-rank calculation, a contradiction. Thus there is one common bound on the indices for the whole module.
:::

:::lemma_ "plateau_obstruction" (lean := "BGG.Jantzen.Deformation.exists_plateau_lift, BGG.Jantzen.Deformation.central_character_difference_mem_parameter_sq, BGG.Center.quadraticSlope_ne_zero_of_weightLE") (uses := "jantzen_lattice")
If two consecutive positive terms were equal and nonzero, a nonzero vector at a maximal weight $`\nu` of that term would admit a lift killed by all simple raising operators modulo $`t^2`. The central action precludes such a lift when $`\nu<\lambda`.
:::

:::proof "plateau_obstruction" (uses := "center_hc_isomorphism, center_verma_action")
Choose a weight lift from the deeper of the equal lattices. Each simple raise specializes to zero, so it is divisible by $`t`. Dividing once places the result in the preceding lattice, at a weight above the chosen maximal weight. Its specialization is again zero. Thus every raise is divisible by $`t^2`.

Modulo $`t^2` the lift now satisfies the highest-weight equations for $`\nu+t\rho`. Any central operator acts both by that character and by the character of $`\lambda+t\rho`. Use a central lift of the invariant quadratic form. Its two evaluations have equal constants, but the linear coefficient of their difference is nonzero for the strictly positive root deficit $`\lambda-\nu`. A nonzero multiple of $`t` cannot annihilate a lift with nonzero reduction modulo $`t^2`.
:::

:::proof "jantzen_no_gap" (uses := "jantzen_first, plateau_obstruction")
The first inclusion is strict because the first term is a proper maximal submodule. At any positive index a repeated nonzero term is proper and has a maximal weight different from the highest label. Its weight is strictly lower. Apply the obstruction just proved.
:::

# 5.8. Determinant Formula
%%%
tag := "book-5-8"
number := false
%%%

Use the positive deficit $`\nu\in Q_+`. Several Lean declarations take the *relative weight* $`-\nu` as argument. To avoid a sign error let $`P(\delta)=p(-\delta)` here, so $`P` counts partitions into positive roots.

:::definition "shap_matrix" (lean := "BGG.Verma.shapovalovMatrix, BGG.Verma.shapovalovDeterminant, BGG.Verma.shapovalovDeterminant_specialize") (uses := "universal_pairing, verma_weight_basis")
Let $`W_\nu` be the set of ordered negative PBW words of weight $`-\nu`. Define the universal Gram matrix $`S_\nu=(\operatorname{pr}(\tau(u)v))_{u,v\in W_\nu}` and put $`D_\nu=\det S_\nu`. Its evaluation at $`\lambda` is the determinant of the weight form on $`M(\lambda)_{\lambda-\nu}`.
:::

:::definition "shap_product" (lean := "BGG.Center.shapovalovFactorProduct, BGG.Center.rootWallPolynomial, BGG.Verma.partitionDegreeBound") (uses := "shap_matrix")
For $`q_{\alpha,r}(\lambda)=(\lambda+\rho)(h_\alpha)-r` put

$$`Q_\nu=\prod_{\alpha>0}\prod_{r\geq1}
      q_{\alpha,r}^{P(\nu-r\alpha)},\qquad
d_\nu=\sum_{u\in W_\nu}\ell(u).`

Here $`\ell(u)` denotes the number of letters in a word. Only finitely many exponents are nonzero.
:::

:::theorem "shap_formula" (lean := "BGG.Center.shapovalovDeterminant_formula, BGG.Center.shapovalov_formula_via_uniform_elements") (uses := "shap_product, shap_matrix")
The Shapovalov determinant satisfies $`D_\nu=c_\nu Q_\nu` for some nonzero scalar $`c_\nu`. Changing the ground-field basis multiplies the determinant by the square of a nonzero determinant of change of basis.
:::

:::corollary "shap_degree" (lean := "BGG.Center.shapovalovDeterminant_totalDegree_eq") (uses := "shap_formula")
The degree of $`D_\nu` is exactly $`d_\nu`.
:::

:::corollary "shap_specialization" (lean := "BGG.Center.shapovalovDeterminant_formula_map, BGG.Verma.simple_iff_shapovalovDeterminants") (uses := "shap_formula")
The factorization can be specialized by every algebra map from the Cartan polynomial ring to a commutative $`k`-algebra. In particular $`M(\lambda)` is simple if and only if every weight determinant at $`\lambda` is nonzero.
:::

:::proof "shap_specialization" (uses := "shap_radical")
An algebra map preserves products, powers and determinants. At a field-valued weight the kernel of the specialized weight form is precisely the corresponding part of the radical. All parts vanish exactly when the Verma is simple.
:::

:::theorem "a2_gram" (lean := "BGG.Examples.Sl3.rankTwoUniversalGram_eq, BGG.Examples.Sl3.rankTwoUniversalGram_det, BGG.Examples.Sl3.gamma_gram") (uses := "shap_matrix")
For $`A_2` at $`\nu=\alpha+\beta`, with basis $`(f_\alpha f_\beta,f_{\alpha+\beta})` and $`a=h_\alpha`, $`b=h_\beta`, one gets

$$`S_\nu=\begin{pmatrix}(a+1)b&-b\\-b&a+b\end{pmatrix},
\qquad D_\nu=ab(a+b+1).`
:::

:::proof "a2_gram" (uses := "a2_uniform_vector, simple_powers")
Transfer the first lowering operator across the pairing. Raising $`f_\alpha f_\beta v_\lambda` by $`e_\alpha` gives $`(a+1)f_\beta v_\lambda`, and raising the nonsimple root vector gives $`-f_\beta v_\lambda`. The last diagonal entry is the coroot value $`a+b`. Multiply the diagonal entries and subtract $`b^2`. The third factor is the nonsimple wall of Section 4.12.
:::

# 5.9. Details of Shapovalov’s Proof
%%%
tag := "book-5-9"
number := false
%%%

The determinant proof has two parts. A degree bound leaves just enough room for the wall factors. The divisibility proof has two independent implementations, one using the rank of the specialized matrix and one using the uniform element.

:::lemma_ "gram_degree_bound" (lean := "BGG.Center.iota_mul_negative_mem_left, BGG.Center.shapovalov_coefficient_totalDegree, BGG.Center.shapovalovDeterminant_totalDegree") (uses := "shap_matrix")
Modulo $`U\mathfrak n^+`, a positive root operator applied to a negative word is a sum of negative words with Cartan coefficients of degree at most one. For the Gram entry $`c(u,v)`,

$$`\deg c(u,v)\leq\min(\ell(u),\ell(v)),\qquad \deg D_\nu\leq d_\nu.`
:::

:::proof "gram_degree_bound" (uses := "simple_powers, center_projection_formula")
Move the raising operator past the first negative letter. Its commutator is zero, a Cartan element, a negative root vector or a positive root vector. Only the last case needs a further commutation of a positive operator through a shorter word. Reordering Cartan coefficients translates their linear variables without increasing degree. Repeating for the letters of $`u` gives one bound, and symmetry gives the other. In each determinant product take the row bounds and sum them.
:::

:::lemma_ "partition_degree" (lean := "BGG.Verma.partitionDegreeBound_eq_sum_partitions, BGG.Center.shapovalovFactorProduct_totalDegree") (uses := "shap_product")
The root product has degree $`d_\nu=\sum_{\alpha>0}\sum_{r>0}P(\nu-r\alpha)`.
:::

:::proof "partition_degree"
A partition containing $`m` copies of $`\alpha` contributes once to each threshold $`1,\ldots,m`. Removing $`r` copies bijects partitions meeting the $`r`th threshold with those of $`\nu-r\alpha`. Sum over thresholds and roots. Each wall polynomial has degree one.
:::

:::lemma_ "kernel_wall_power" (lean := "BGG.Verma.root_wall_gram_kernel_lower_bound, BGG.Center.X_pow_corank_dvd_det, BGG.Center.rootWallPolynomial_pow_dvd_shapovalovDeterminant") (uses := "shap_matrix, root_embedding")
On the wall $`q_{\alpha,r}=0` the specialized Gram matrix has nullity at least $`P(\nu-r\alpha)`. Consequently $`q_{\alpha,r}^{P(\nu-r\alpha)}` divides $`D_\nu`.
:::

:::proof "kernel_wall_power" (uses := "shap_radical, verma_character_coefficients")
The embedded Verma with highest weight $`\lambda-r\alpha` lies in the maximal submodule. Its part at weight $`\lambda-\nu` gives the required independent null vectors. Restrict the matrix to a line transverse to the wall, with parameter $`t`. Choose a constant change of basis putting independent null vectors into the last columns at $`t=0`. Each of these columns is divisible by $`t`, and multilinearity gives the required order. Varying the point on the wall converts the order bound back into polynomial divisibility by the wall equation.
:::

:::lemma_ "uniform_wall_power" (lean := "BGG.Verma.uniform_wall_word, BGG.Verma.uniform_wall_congruence, BGG.Verma.root_wall_power_via_uniform_element, BGG.Center.shapovalov_factor_divides_via_uniform_elements") (uses := "uniform_element, shap_matrix")
There is also a unitriangular polynomial change of basis $`A` for which $`A^{\mathsf T}S_\nu A` has $`P(\nu-r\alpha)` columns divisible by $`q_{\alpha,r}` and has determinant $`D_\nu`.
:::

:::proof "uniform_wall_power" (uses := "leading_product")
Multiply the PBW words of weight $`-\nu+r\alpha` by the normalized Shapovalov element. Their highest negative monomials are obtained by adding a fixed exponent vector, so they are distinct. Reserve the corresponding basis positions and leave the other columns unchanged. After sorting by negative degree all lower corrections are strictly triangular. Thus $`\det A=1`.

The commutator condition forces the selected columns to vanish after restriction to the wall. Equivalently, their polynomial entries have the linear wall factor. Extracting it once from each selected column gives the desired power without invoking the kernel estimate.
:::

:::theorem "shap_divisibility" (lean := "BGG.Center.shapovalovFactorProduct_dvd_determinant, BGG.Center.rootWallPolynomial_associated_iff, BGG.Center.rootWallPolynomial_prime") (uses := "shap_product")
The product $`Q_\nu` divides $`D_\nu`.
:::

:::proof "shap_divisibility" (uses := "kernel_wall_power, uniform_wall_power")
Use either wall-power lemma. Distinct positive-root walls give nonassociate prime linear factors. In particular no factor occurs in two different indexed powers. The product of these powers divides the determinant in the polynomial ring.
:::

:::lemma_ "shap_scalar_comparison" (lean := "BGG.Center.eq_C_mul_of_dvd_of_degree_le")
If nonzero polynomials $`p,q` over a field satisfy $`q\mid p` and $`\deg p\leq\deg q`, then $`p=cq` for a nonzero scalar $`c`.
:::

:::proof "shap_scalar_comparison"
Write $`p=qs`. Neither factor is zero. Degree additivity gives $`\deg q+\deg s\leq\deg q`, so $`s` has degree zero and is a nonzero constant.
:::

:::proof "shap_formula" (uses := "shap_divisibility, gram_degree_bound, partition_degree, shap_scalar_comparison, universal_nondegeneracy")
The determinant is nonzero by specialization at $`-\rho`. The product is nonzero and divides it. The upper bound on the determinant degree equals the product degree, leaving only a nonzero constant quotient.
:::

:::proof "shap_degree" (uses := "partition_degree")
The nonzero constant does not affect the degree.
:::

:::theorem "sharp_degree" (lean := "BGG.Center.shapovalov_strict_off_diagonal, BGG.Center.shapovalov_twice_degree_eq_iff, BGG.Center.shapovalov_strict_min_of_length_eq, BGG.Examples.Sl3.strict_minimum_counterexample") (uses := "gram_degree_bound")
For distinct ordered words $`u,v` the sharp strict bound is

$$`2\deg c(u,v)<\ell(u)+\ell(v).`

On the diagonal equality holds. In particular the minimum bound is strict for different words of equal length.
:::

:::proof "sharp_degree" (uses := "shap_degree, a2_gram")
Unequal lengths give the strict doubled bound immediately. At equal length a top-degree Cartan contribution requires a complete matching of positive and negative root letters into opposite pairs. A commutator producing a root instead of a Cartan factor loses degree. Thus equality forces the same multiset, and ordered words with that multiset coincide. All nondiagonal determinant permutations lose degree. Since the determinant attains the full degree, each diagonal entry must attain its own bound.
:::

The strict minimum inequality for all unequal words would be false. In the matrix of Section 5.8 the off-diagonal entry $`-b` has degree one, equal to $`\min(2,1)`. The doubled bound above is enough for the determinant argument.
