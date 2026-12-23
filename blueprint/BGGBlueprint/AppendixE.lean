import Verso
import VersoManual
import VersoBlueprint
import BGGBlueprint.Chapter1
import BGGBlueprint.Chapter4
import BGG.CategoryO.DominantTensorExtension
import BGG.CategoryO.DominantVermaEnvelope
import BGG.CategoryO.IntegralTensorRetract
import BGG.CategoryO.KrullSchmidtCorner
import BGG.CategoryO.KrullSchmidtExchange
import BGG.CategoryO.KrullSchmidtExistence
import BGG.CategoryO.KrullSchmidtUnique
import BGG.CategoryO.StroppelSocle
import BGG.CategoryO.VermaExtensionIntoTensor
import BGG.CategoryO.VermaRestriction

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.numbering "global"
set_option verso.blueprint.foldCodeBlocks true
set_option verso.blueprint.externalCode.strictResolve true
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

#doc (Manual) "Appendix E. Finite length and exchange" =>
%%%
tag := "appendix-e"
number := false
htmlSplit := .never
file := "appendix-e"
%%%

Finite length controls composition factors, but it does not by itself identify a module from its character. To understand decompositions one needs information about the endomorphism rings of the summands. We give the argument for the theorem in Section 1.11 over an arbitrary ring $`R` with identity. Every module is a left module and products used as direct sums are finite.

# E.1. Fitting decomposition
%%%
tag := "book-e-1"
number := false
%%%

:::theorem "artinian_splitting" (lean := "BGG.KrullSchmidt.Decomposes, BGG.KrullSchmidt.smaller, BGG.KrullSchmidt.decomposes")
Every artinian module is a finite direct sum of indecomposable modules. A summand must be nonzero to count as indecomposable.
:::

:::proof "artinian_splitting"
Induct on the submodule lattice ordered by strict inclusion. The zero module is the empty sum, and an indecomposable module gives a singleton. Otherwise there are nonzero complementary submodules. Both are proper, so we may decompose each and concatenate their families. The descending chain condition is exactly what makes this induction valid.
:::

:::lemma_ "fitting_local" (lean := "BGG.KrullSchmidt.local_end")
For a finite-length indecomposable module $`A` the ring $`\operatorname{End}_R(A)` is local. In particular any finite sum of endomorphisms equal to the identity contains an invertible summand.
:::

:::proof "fitting_local"
For an endomorphism $`f` choose $`n` so that both the kernels and the images of its powers have stabilized. Then

$$`A=\ker f^n\oplus\operatorname{im} f^n.`

Indeed $`f^{2n}y=0` implies $`f^ny=0`, which gives the zero intersection. Write $`f^nx=f^{2n}y` to decompose any $`x` as $`(x-f^ny)+f^ny`. Indecomposability implies that $`f` is nilpotent or injective. In the first case $`1-f` is invertible by a finite geometric sum. In the second case the stable image and injectivity give surjectivity. Thus one of $`f,1-f` is always a unit. The nonunits in a local ring are closed under addition.
:::

# E.2. Exchanging one factor
%%%
tag := "book-e-2"
number := false
%%%

:::lemma_ "exchange_entry" (lean := "BGG.KrullSchmidt.entry, BGG.KrullSchmidt.diagonal, BGG.KrullSchmidt.corner_bijective") (uses := "fitting_local")
Suppose $`e:\bigoplus_i P_i\to\bigoplus_j Q_j` is an isomorphism, $`P_i` is a fixed finite-length indecomposable summand and every $`Q_j` is indecomposable. At least one matrix entry $`e_{ji}:P_i\to Q_j` is an isomorphism.
:::

:::proof "exchange_entry"
Let $`p_{ij}` denote the entries of $`e^{-1}`. The diagonal entry of $`e^{-1}e` gives $`\sum_j p_{ij}e_{ji}=1_{P_i}`. Choose a unit summand. In $`Q_j` the image of $`e_{ji}` is then complementary to $`\ker p_{ij}`. To decompose $`y\in Q_j`, solve $`p_{ij}e_{ji}x=p_{ij}y` and write $`y=e_{ji}x+(y-e_{ji}x)`. The image is nonzero and $`Q_j` is indecomposable. Thus $`e_{ji}` is surjective, and the invertible composite already made it injective.
:::

# E.3. Cancelling a corner
%%%
tag := "book-e-3"
number := false
%%%

:::lemma_ "cancel_corner" (lean := "BGG.KrullSchmidt.cancel")
Given an isomorphism $`e:A\oplus B\to C\oplus D` with invertible corner $`u:A\to C`, there is an isomorphism $`B\simeq D`.
:::

:::proof "cancel_corner"
Write the first output of $`e(a,b)` as $`u(a)+x(b)`. To make it zero one must take $`a=-u^{-1}x(b)`. On this graph the second output depends linearly on $`b` and determines $`b` by injectivity of $`e`. Every $`d\in D` occurs, since a preimage of $`(0,d)` necessarily lies on the graph. The second output therefore gives the required isomorphism.
:::

:::theorem "matching_families" (lean := "BGG.KrullSchmidt.exchange, BGG.KrullSchmidt.matched, BGG.KrullSchmidt.unique") (uses := "exchange_entry, cancel_corner")
Two finite indecomposable decompositions of the same finite-length module have pairwise isomorphic summands after reindexing.
:::

:::proof "matching_families"
Choose a summand on the first side. The exchange lemma picks its partner, and cancelling this corner gives an isomorphism of the two remaining products. Repeat with the smaller index sets. An empty product on one side precludes a nonzero summand on the other. Extending the resulting bijection of complements by the selected pair constructs the matching at each step.
:::

# E.4. Passage to category O
%%%
tag := "book-e-4"
number := false
%%%

:::proof "krull_schmidt" (uses := "artinian_splitting, matching_families, center_category_o_finite_length, category_abelian")
Apply existence to the underlying $`U(\mathfrak g)`-module. Each summand is a submodule and belongs to $`\mathcal O`. The product comparison is a linear equivalence, so the matching theorem applies. Each resulting linear equivalence of factors is an isomorphism of $`\mathcal O` because the subcategory is full.
:::

This argument distinguishes the two kinds of uniqueness used in the book. Equality in the Grothendieck group compares composition factors. Krull–Schmidt compares summands of isomorphic modules. A nonsplit extension and the direct sum of its ends agree in the first sense and differ in the second.

# E.5. Counting the socle of an integral projective
%%%
tag := "book-e-5"
number := false
%%%

Take the integral orbit of Section 4.8, with lowest label $`a` and highest label $`d`. There is an embedding $`i:L(a)\hookrightarrow M(d)`. We compute the number of copies of $`L(a)` in the socle by proving that restriction along $`i` is an isomorphism on maps to $`P(\mu)`.

:::lemma_ "restrict_injective" (lean := "BGG.SocleCount.map_zero_of_kernel, BGG.SocleCount.restrict_injective") (uses := "flag_free")
Let $`i:X\to M(d)` be a nonzero morphism. For a standard-filtered object $`Y`, precomposition gives an injection $`\operatorname{Hom}(M(d),Y)\to\operatorname{Hom}(X,Y)`.
:::

:::proof "restrict_injective" (uses := "verma_negative_realization, pbw_domain")
After restriction to $`U^-` the source is the regular left module and the target is free. A map out of the regular module is given in each coordinate by right multiplication by a fixed element. If it kills one nonzero vector, the domain property forces every one of these elements to be zero. Apply this to a nonzero vector in the image of $`i`.
:::

:::lemma_ "tensor_extension" (lean := "BGG.SocleCount.extend_in_kernel, BGG.SocleCount.dominant_tensor_extend, BGG.exists_dominantVerma_embedding_antidominantProjective") (uses := "restrict_injective")
For any dominant integral $`\zeta`, any finite-dimensional module $`E` and any nonzero monomorphism $`i:X\to M(d)`, every map from $`X` to $`E\otimes M(\zeta)` extends along $`i`.
:::

:::proof "tensor_extension" (uses := "integral_big_projective, flag_maximum, projective_finite_tensor, proj_tensor_flag")
In the flag of $`P(w_0\cdot\zeta)` the maximal standard $`M(\zeta)` occurs once. Extract it as a submodule with standard-filtered quotient. Tensor the resulting short exact sequence by $`E`. The middle term is injective and the final one is standard-filtered, since tensoring preserves flags by refinement of each standard factor.

Compose the proposed map with the inclusion into this injective middle term and extend across $`i`. Its composite to the last term is zero on $`X`. By injectivity of restriction the composite is zero everywhere. Hence the extension takes values in $`E\otimes M(\zeta)`.
:::

:::theorem "socle_restriction" (lean := "BGG.SocleCount.integral_tensor_retract, BGG.SocleCount.integral_restriction") (uses := "tensor_extension, proj_simple_cover")
If $`\mu` is integral, restriction along any nonzero monomorphism $`i:X\hookrightarrow M(d)` induces a linear isomorphism

$$`\operatorname{Hom}(M(d),P(\mu))\simeq\operatorname{Hom}(X,P(\mu)).`
:::

:::proof "socle_restriction" (uses := "proj_enough_flagged, proj_all_flags, restrict_injective")
Choose $`n` sufficiently large that $`\zeta=\mu+n\rho` is dominant integral. The tensor construction in Section 3.8 gives a projective $`L(n\rho)^*\otimes M(\zeta)` surjecting onto $`L(\mu)`. Its map to the simple head lifts onto the projective cover by essentiality. Projectivity of the cover then makes it a retract. Include a proposed map into this larger tensor, extend it by the preceding lemma and project back. For uniqueness use the Verma flag of the cover.
:::

:::proof "stroppel_socle" (uses := "socle_restriction, flag_hom, dominant_projective, projective_socle, proj_reciprocity")
Take $`X=L(a)` and the inclusion into $`M(d)`. Every map from $`L(a)` to $`P(\mu)` lands in the socle. The dimension of this Hom space counts its simple copies by Schur's lemma. By restriction it is also $`\dim\operatorname{Hom}(M(d),P(\mu))`. Since $`M(d)` is projective, this dimension depends only on the composition multiplicities of the target and is unchanged by replacing it with $`DP(\mu)`. Transpose the resulting maps to obtain $`\operatorname{Hom}(P(\mu),DM(d))`. Its dimension is exactly the flag multiplicity of $`M(d)`, which equals $`[M(d):L(\mu)]` by reciprocity.
:::
