# Lean modules · Examples

[Book](README.md) · [Lean guide](lean-guide.md) · [Import conventions](../VERIFICATION.md)

The 107 modules below are grouped by directory. Each row points to a source file and one place to read about the mathematics. A **citation** names a declaration in that file. An **import** follows a shortest path from a cited file to a supporting module. A **related** section is an editorial suggestion for an additional example or lemma. The API lists the import path and the other citations.

| Lean source | Role | Book entry |
| --- | --- | --- |
| [`Sl2.Cartan`](../BGG/Examples/Sl2/Cartan.lean) | Standard Cartan data and Killing form for the concrete two by two matrices. | [Import §1.5](chapter-1.md#stmt-sl2_verma_sequence) |
| [`Sl2.Casimir`](../BGG/Examples/Sl2/Casimir.lean) | The rank-one Casimir with the normalization used in §3.12. | [Import §1.9](chapter-1.md#stmt-casimir_rank_one) |
| [`Sl2.CasimirSplitting`](../BGG/Examples/Sl2/CasimirSplitting.lean) | A scalar Casimir forces a two-Verma extension to split in rank one. | [Import §3.12](chapter-3.md#stmt-sl2_dual_numbers) |
| [`Sl2.CrossingImages`](../BGG/Examples/Sl2/CrossingImages.lean) | Ranges of nonzero maps into the large projective in rank one. | [Import §7.15](chapter-7.md#stmt-rank_one_shuffle) |
| [`Sl2.Embedding`](../BGG/Examples/Sl2/Embedding.lean) | Shift a rank-one string to embed the reflected Verma module at an integral parameter. | [Import §0.9](chapter-0.md#stmt-sl2_finite) |
| [`Sl2.ExactSequence`](../BGG/Examples/Sl2/ExactSequence.lean) | Identify the image of the shift with the kernel of projection onto the finite-dimensional string. | [Import §1.5](chapter-1.md#stmt-sl2_verma_sequence) |
| [`Sl2.ExplicitForm`](../BGG/Examples/Sl2/ExplicitForm.lean) | Explicit contravariant matrix for the ordinary transpose in rank one (§3.14). | [Import §3.14](chapter-3.md#stmt-sl2_form) |
| [`Sl2.FiniteCharacter`](../BGG/Examples/Sl2/FiniteCharacter.lean) | Ordinary weights of the simple quotient in the rank-one tensor exercise of §3.6. | [Import §3.6](chapter-3.md#stmt-sl2_tensor_blocks) |
| [`Sl2.FiniteQuotient`](../BGG/Examples/Sl2/FiniteQuotient.lean) | Truncate a string and verify the induced action and simplicity of the finite quotient. | [Citation §0.9](chapter-0.md#stmt-sl2_finite) |
| [`Sl2.FiniteRepresentation`](../BGG/Examples/Sl2/FiniteRepresentation.lean) | Construct the finite rank-one representation, compute its dimension and prove irreducibility. | [Citation §0.9](chapter-0.md#stmt-sl2_finite) |
| [`Sl2.GeneralHighestWeight`](../BGG/Examples/Sl2/GeneralHighestWeight.lean) | Compare the explicit rank-one relation quotient with the general highest-weight construction. | [Import §3.14](chapter-3.md#stmt-sl2_form) |
| [`Sl2.HarishChandra`](../BGG/Examples/Sl2/HarishChandra.lean) | The rank one Casimir example of §§1.8–1.10. | [Citation §1.9](chapter-1.md#stmt-casimir_rank_one) |
| [`Sl2.InCategoryO`](../BGG/Examples/Sl2/InCategoryO.lean) | Check the defining conditions of category O for the rank-one Verma representation. | [Import §1.5](chapter-1.md#stmt-sl2_infinite_tensor) |
| [`Sl2.Indecomposables`](../BGG/Examples/Sl2/Indecomposables.lean) | The five possibilities for indecomposables in a regular integral sl2 block (§3.12). | [Citation §3.12](chapter-3.md#stmt-sl2_regular_cover) |
| [`Sl2.IntegralKernel`](../BGG/Examples/Sl2/IntegralKernel.lean) | The maximal submodule in the integral rank-one example of §1.5. | [Import §1.5](chapter-1.md#stmt-sl2_verma_sequence) |
| [`Sl2.IntegralLattice`](../BGG/Examples/Sl2/IntegralLattice.lean) | The complete submodule lattice in the integral rank-one case. | [Citation §1.5](chapter-1.md#stmt-sl2_verma_sequence) |
| [`Sl2.IntegralPartSum`](../BGG/Examples/Sl2/IntegralPartSum.lean) | Testing §7.4(c) on the defining rank one root system. Two identical weights with empty integral subsystem can have a nonzero integral sum. | [Citation §7.4](chapter-7.md#stmt-integral_part_addition) |
| [`Sl2.JordanExtension`](../BGG/Examples/Sl2/JordanExtension.lean) | The explicit nonsplit self-extension in the exercise of §3.1. | [Citation §3.1](chapter-3.md#stmt-jordan_extension) |
| [`Sl2.Linkage`](../BGG/Examples/Sl2/Linkage.lean) | Rank-one dominance, linkage and projectivity with the matrix weights. | [Import §1.9](chapter-1.md#stmt-casimir_rank_one) |
| [`Sl2.LocalNilpotence`](../BGG/Examples/Sl2/LocalNilpotence.lean) | Iterating the raising operator kills every vector in the infinite rank-one string. | [Import §1.5](chapter-1.md#stmt-sl2_verma_sequence) |
| [`Sl2.Model`](../BGG/Examples/Sl2/Model.lean) | Define the lowering, raising and Cartan operators on the rank-one basis and verify their commutators. | [Citation §0.9](chapter-0.md#stmt-sl2_string) |
| [`Sl2.OtherBlocks`](../BGG/Examples/Sl2/OtherBlocks.lean) | The fixed central fibre and nonintegral rank-one central fibres (§3.12). | [Citation §3.12](chapter-3.md#stmt-sl2_five) |
| [`Sl2.ProjectiveCasimir`](../BGG/Examples/Sl2/ProjectiveCasimir.lean) | Casimir action and the endomorphism algebra of the lower projective in §3.12. | [Citation §3.12](chapter-3.md#stmt-sl2_dual_numbers) |
| [`Sl2.ProjectiveLayers`](../BGG/Examples/Sl2/ProjectiveLayers.lean) | The kernel and image of the shifted Casimir identify the radical and socle of the large rank-one projective. | [Citation §3.12](chapter-3.md#stmt-sl2_regular_cover) |
| [`Sl2.Quotient`](../BGG/Examples/Sl2/Quotient.lean) | Construct the equivalence from the relation quotient to the explicit rank-one basis model. | [Import §0.9](chapter-0.md#stmt-sl2_finite) |
| [`Sl2.QuotientWeights`](../BGG/Examples/Sl2/QuotientWeights.lean) | Transport the weight basis and local nilpotence to the relation quotient. | [Import §1.5](chapter-1.md#stmt-sl2_verma_sequence) |
| [`Sl2.RegularBlock`](../BGG/Examples/Sl2/RegularBlock.lean) | All five isomorphism classes in §3.12 are attained. Also the exercise after §3.3(d). | [Citation §3.3](chapter-3.md#stmt-reversed_ext) |
| [`Sl2.RootBase`](../BGG/Examples/Sl2/RootBase.lean) | The reduced root system of the diagonal Cartan in rank one. | [Import §1.5](chapter-1.md#stmt-sl2_verma_sequence) |
| [`Sl2.RootVerma`](../BGG/Examples/Sl2/RootVerma.lean) | Identification of the chosen positive subalgebra and both Verma constructions. | [Citation §1.5](chapter-1.md#stmt-sl2_verma_sequence) |
| [`Sl2.ShufflingTable`](../BGG/Examples/Sl2/ShufflingTable.lean) | Exercise §7.15. Compute the cokernels of the adjunction units in the rank one regular integral blocks. | [Citation §7.15](chapter-7.md#stmt-rank_one_shuffle) |
| [`Sl2.SimpleExplicitForm`](../BGG/Examples/Sl2/SimpleExplicitForm.lean) | Normalized explicit contravariant forms on every simple sl2 highest-weight module. | [Citation §3.14](chapter-3.md#stmt-sl2_form) |
| [`Sl2.Simplicity`](../BGG/Examples/Sl2/Simplicity.lean) | Simplicity of the concrete rank-one Verma modules for all complex parameters. | [Citation §1.5](chapter-1.md#stmt-sl2_verma_sequence) |
| [`Sl2.Stage2`](../BGG/Examples/Sl2/Stage2.lean) | The rank-one Verma sequence as an exact sequence of module maps. | [Citation §1.5](chapter-1.md#stmt-sl2_verma_sequence) |
| [`Sl2.TensorCentralFlags`](../BGG/Examples/Sl2/TensorCentralFlags.lean) | Project the tensor of a finite simple with the weight-zero Verma to each central summand and count the standard factors. | [Import §3.6](chapter-3.md#stmt-sl2_tensor_blocks) |
| [`Sl2.TensorNotInO`](../BGG/Examples/Sl2/TensorNotInO.lean) | A tensor product of two rank-one Verma modules fails finite generation (§1.5). | [Citation §1.5](chapter-1.md#stmt-sl2_infinite_tensor) |
| [`Sl2.TensorProjectiveBlocks`](../BGG/Examples/Sl2/TensorProjectiveBlocks.lean) | Isomorphism types of every central component in the example after §3.6. | [Citation §3.6](chapter-3.md#stmt-sl2_tensor_blocks) |
| [`Sl2.TensorString`](../BGG/Examples/Sl2/TensorString.lean) | Determine which central characters occur along the weight string of a finite rank-one simple. | [Import §3.6](chapter-3.md#stmt-sl2_tensor_blocks) |
| [`Sl2.TranslationBlocks`](../BGG/Examples/Sl2/TranslationBlocks.lean) | Compare translation to the singular wall from the two integral labels of a regular rank-one block. | [Import §7.7](chapter-7.md#stmt-rank_one_wall) |
| [`Sl2.TranslationFlags`](../BGG/Examples/Sl2/TranslationFlags.lean) | Translate a Verma in rank one. Every retained weight of the finite string supplies a factor once. | [Import §7.7](chapter-7.md#stmt-rank_one_wall) |
| [`Sl2.TranslationFromWall`](../BGG/Examples/Sl2/TranslationFromWall.lean) | The rank one counterexample in Exercise §7.2 and the wall-crossing values on both Verma modules and the lower simple. | [Citation §7.2](chapter-7.md#stmt-opposite_translation) |
| [`Sl2.TranslationKillsUpper`](../BGG/Examples/Sl2/TranslationKillsUpper.lean) | Rank one §§7.7, 7.15. A nonzero simple with zero translation gives a concrete unit which fails to be a monomorphism. | [Citation §7.7](chapter-7.md#stmt-rank_one_wall) |
| [`Sl2.TranslationParameters`](../BGG/Examples/Sl2/TranslationParameters.lean) | Parametrize regular antidominant rank-one weights compatible with the singular wall. | [Related §7.15](chapter-7.md#book-7-15) |
| [`Sl2.TranslationToWall`](../BGG/Examples/Sl2/TranslationToWall.lean) | In the rank one regular block translation to the wall identifies the two Verma modules, and retains the lower simple. | [Citation §7.7](chapter-7.md#stmt-rank_one_wall) |
| [`Sl2.TranslationWeights`](../BGG/Examples/Sl2/TranslationWeights.lean) | Compute the ordinary and shifted parameters of translation between the two regular labels and the wall. | [Import §7.7](chapter-7.md#stmt-rank_one_wall) |
| [`Sl2.TwoRetainedWeights`](../BGG/Examples/Sl2/TwoRetainedWeights.lean) | A projective translated from a Verma with two retained string weights is the lower projective cover. This applies both within the regular block and on the way out of the singular block. | [Import §7.2](chapter-7.md#stmt-opposite_translation) |
| [`Sl2.VermaFlagCokernel`](../BGG/Examples/Sl2/VermaFlagCokernel.lean) | A monomorphism between Verma-filtered objects with non-Verma-filtered cokernel (§3.7). | [Citation §3.7](chapter-3.md#stmt-flag_kernel) |
| [`Sl2.VermaTensorFiltration`](../BGG/Examples/Sl2/VermaTensorFiltration.lean) | The increasing filtration of a tensor product of two rank-one Verma modules (§1.5). | [Import §1.5](chapter-1.md#stmt-sl2_infinite_tensor) |
| [`Sl2.Weights`](../BGG/Examples/Sl2/Weights.lean) | Compute the one-dimensional eigenspaces of the Cartan operator and their direct sum. | [Import §1.5](chapter-1.md#stmt-sl2_verma_sequence) |
| [`Sl3.Base`](../BGG/Examples/Sl3/Base.lean) | A proved simple-root base for the root system of sl3. | [Import §4.6](chapter-4.md#stmt-nonsimple_a2) |
| [`Sl3.Bruhat`](../BGG/Examples/Sl3/Bruhat.lean) | Length, Bruhat order, and Verma composition support for sl3. | [Import §4.6](chapter-4.md#stmt-nonsimple_a2) |
| [`Sl3.Coordinates`](../BGG/Examples/Sl3/Coordinates.lean) | Explicit eight-dimensional coordinates for the complex matrix Lie algebra. | [Import §4.6](chapter-4.md#stmt-nonsimple_a2) |
| [`Sl3.Coroots`](../BGG/Examples/Sl3/Coroots.lean) | Matrix coroots, identified with canonical Killing-theoretic coroots. | [Import §4.6](chapter-4.md#stmt-nonsimple_a2) |
| [`Sl3.DominantWallWord`](../BGG/Examples/Sl3/DominantWallWord.lean) | Both reduced words in §7.16 kill the dominant simple. The eight-term projective example uses the dominant Verma module. | [Citation §7.16](chapter-7.md#stmt-a2_wall_words) |
| [`Sl3.ExteriorSubsets`](../BGG/Examples/Sl3/ExteriorSubsets.lean) | List the eight exterior monomials for a nilradical in type A2. | [Import §6.4](chapter-6.md#stmt-a2_exterior) |
| [`Sl3.ExteriorWeightTable`](../BGG/Examples/Sl3/ExteriorWeightTable.lean) | Give all weight multiplicities of exterior powers in type A2 and prove vanishing outside the table. | [Citation §6.4](chapter-6.md#stmt-a2_exterior) |
| [`Sl3.ExteriorWeylTable`](../BGG/Examples/Sl3/ExteriorWeylTable.lean) | Separate the six dot translates from the repeated exterior weight in the rank-two example. | [Citation §6.4](chapter-6.md#stmt-a2_exterior) |
| [`Sl3.GammaPBW`](../BGG/Examples/Sl3/GammaPBW.lean) | An ordered basis of the negative nilradical containing the three root vectors of §4.12. | [Import §5.9](chapter-5.md#stmt-sharp_degree) |
| [`Sl3.JantzenLayerTable`](../BGG/Examples/Sl3/JantzenLayerTable.lean) | Composition tables obtained from Jantzen submodules and quotients. | [Citation §5.4](chapter-5.md#stmt-a2_layers) |
| [`Sl3.JantzenLayers`](../BGG/Examples/Sl3/JantzenLayers.lean) | Exact lengths and composition sums of the six genuine Jantzen filtrations. | [Import §5.4](chapter-5.md#stmt-a2_layers) |
| [`Sl3.JantzenLoewy`](../BGG/Examples/Sl3/JantzenLoewy.lean) | The Jantzen filtration is exactly the Loewy radical series in the regular A2 blocks. | [Citation §5.4](chapter-5.md#stmt-a2_layers) |
| [`Sl3.JantzenSemisimple`](../BGG/Examples/Sl3/JantzenSemisimple.lean) | Semisimplicity of the six A2 Jantzen quotient filtrations. | [Citation §5.4](chapter-5.md#stmt-a2_layers) |
| [`Sl3.JantzenWalls`](../BGG/Examples/Sl3/JantzenWalls.lean) | The positive walls and six Jantzen character sums for the matrix Lie algebra sl3. | [Import §4.6](chapter-4.md#stmt-nonsimple_a2) |
| [`Sl3.Killing`](../BGG/Examples/Sl3/Killing.lean) | Killing form and semisimplicity of the complex three by three trace-zero algebra. | [Import §4.6](chapter-4.md#stmt-nonsimple_a2) |
| [`Sl3.Matrices`](../BGG/Examples/Sl3/Matrices.lean) | The complex trace-zero matrix algebra and its standard diagonal Cartan. | [Import §4.6](chapter-4.md#stmt-nonsimple_a2) |
| [`Sl3.NegativeGammaBasis`](../BGG/Examples/Sl3/NegativeGammaBasis.lean) | The negative weight space in §4.12(b), and the universal Gram matrix of §5.8. | [Citation §5.8](chapter-5.md#stmt-a2_gram) |
| [`Sl3.NonSimpleRootExample`](../BGG/Examples/Sl3/NonSimpleRootExample.lean) | Compute a step in the rank-two orbit that needs a nonsimple reflection. | [Citation §4.6](chapter-4.md#stmt-nonsimple_a2) |
| [`Sl3.OffDiagonalDegree`](../BGG/Examples/Sl3/OffDiagonalDegree.lean) | The suggestion following the degree calculation in §5.9 cannot hold for different word lengths. This counterexample uses the very same pair as §5.8. | [Citation §5.9](chapter-5.md#stmt-sharp_degree) |
| [`Sl3.OrbitCoordinates`](../BGG/Examples/Sl3/OrbitCoordinates.lean) | Explicit root coordinates on the six regular antidominant dot-orbit weights. | [Import §5.4](chapter-5.md#stmt-a2_layers) |
| [`Sl3.Partition`](../BGG/Examples/Sl3/Partition.lean) | A2 PBW partitions, through the negative-root basis and exponent fibers. | [Import §5.4](chapter-5.md#stmt-a2_layers) |
| [`Sl3.PrincipalCharacters`](../BGG/Examples/Sl3/PrincipalCharacters.lean) | Simple characters in the A2 principal integral block. | [Citation §4.11](chapter-4.md#stmt-a2_short_labels) |
| [`Sl3.RankTwoProducts`](../BGG/Examples/Sl3/RankTwoProducts.lean) | Ordered enveloping products for the selected simple triples of sl3 (§4.12(a,b)). | [Citation §4.12](chapter-4.md#stmt-a2_uniform_vector) |
| [`Sl3.RankTwoSingularVector`](../BGG/Examples/Sl3/RankTwoSingularVector.lean) | The two scalar equations and all their solutions in the sl3 Verma module (§4.12(d)). | [Import §4.12](chapter-4.md#stmt-a2_uniform_vector) |
| [`Sl3.RankTwoWall`](../BGG/Examples/Sl3/RankTwoWall.lean) | The nonsimple affine hyperplane and coefficient dependence of §4.12(c,d). | [Citation §4.12](chapter-4.md#stmt-a2_uniform_vector) |
| [`Sl3.Roots`](../BGG/Examples/Sl3/Roots.lean) | The six roots are proved to be the roots of the matrix Cartan. | [Import §4.6](chapter-4.md#stmt-nonsimple_a2) |
| [`Sl3.ShapovalovExample`](../BGG/Examples/Sl3/ShapovalovExample.lean) | Compute the Gram matrix at the sum of the simple roots of the traceless three-by-three matrix algebra. | [Import §5.8](chapter-5.md#stmt-a2_gram) |
| [`Sl3.SingularBetaCharacters`](../BGG/Examples/Sl3/SingularBetaCharacters.lean) | Compute the composition multiplicities of the standards on the second singular wall in type A2. | [Citation §4.11](chapter-4.md#stmt-a2_singular) |
| [`Sl3.SingularCharacters`](../BGG/Examples/Sl3/SingularCharacters.lean) | Compute the three Verma characters on the first singular wall in type A2. | [Citation §4.11](chapter-4.md#stmt-a2_singular) |
| [`Sl3.SingularVermaChain`](../BGG/Examples/Sl3/SingularVermaChain.lean) | Determine characters on both three-weight singular chains in type A2. | [Citation §7.10](chapter-7.md#stmt-a2_fiber) |
| [`Sl3.UniformGammaElement`](../BGG/Examples/Sl3/UniformGammaElement.lean) | A single element of the lower Borel for the entire nonsimple wall of §4.12(e). | [Citation §4.12](chapter-4.md#stmt-a2_uniform_vector) |
| [`Sl3.UniversalShapovalovExample`](../BGG/Examples/Sl3/UniversalShapovalovExample.lean) | Compute the rank-two Gram matrix over the Cartan polynomial ring. | [Citation §5.8](chapter-5.md#stmt-a2_gram) |
| [`Sl3.WallWordLabels`](../BGG/Examples/Sl3/WallWordLabels.lean) | The finite label expansions for the two simple wall words in Humphreys 7.16. | [Import §7.16](chapter-7.md#stmt-a2_wall_words) |
| [`Sl3.WallWordProjectives`](../BGG/Examples/Sl3/WallWordProjectives.lean) | Identify the eight flag factors of each longest crossing word and the resulting direct sum of projectives. | [Citation §7.16](chapter-7.md#stmt-a2_wall_words) |
| [`Sl3.Weyl`](../BGG/Examples/Sl3/Weyl.lean) | Simple reflections of sl3 and their finite Weyl group. | [Import §4.6](chapter-4.md#stmt-nonsimple_a2) |
| [`Sl4.Base`](../BGG/Examples/Sl4/Base.lean) | The three adjacent coordinate differences form the standard base of the matrix root system. | [Import §5.5](chapter-5.md#stmt-a3_order_counterexample) |
| [`Sl4.Coordinates`](../BGG/Examples/Sl4/Coordinates.lean) | Explicit coordinates and a basis for the Lie algebra of traceless four-by-four matrices. | [Import §5.5](chapter-5.md#stmt-a3_order_counterexample) |
| [`Sl4.Coroots`](../BGG/Examples/Sl4/Coroots.lean) | Matrix coroots, identified with canonical Killing-theoretic coroots. | [Import §5.5](chapter-5.md#stmt-a3_order_counterexample) |
| [`Sl4.Counterexample`](../BGG/Examples/Sl4/Counterexample.lean) | An ordinary comparison in one shifted orbit need not give a Verma embedding. | [Citation §5.5](chapter-5.md#stmt-a3_order_counterexample) |
| [`Sl4.ExtraPrimitive`](../BGG/Examples/Sl4/ExtraPrimitive.lean) | The primitive word is nonzero modulo the middle Verma image and has zero image in the simple head. | [Citation §6.5](chapter-6.md#stmt-singular_obstruction) |
| [`Sl4.FacetComparison`](../BGG/Examples/Sl4/FacetComparison.lean) | Check that the two shifted weights in the root-order counterexample belong to one open chamber. | [Import §7.3](chapter-7.md#stmt-facet_order_failure) |
| [`Sl4.FacetOrder`](../BGG/Examples/Sl4/FacetOrder.lean) | Compute two points of one open chamber on which the same ordinary order comparison gives different answers. | [Citation §7.3](chapter-7.md#stmt-facet_order_failure) |
| [`Sl4.Killing`](../BGG/Examples/Sl4/Killing.lean) | Killing form and semisimplicity of the complex four by four trace-zero algebra. | [Import §5.5](chapter-5.md#stmt-a3_order_counterexample) |
| [`Sl4.Matrices`](../BGG/Examples/Sl4/Matrices.lean) | The complex trace-zero matrix algebra and its standard diagonal Cartan. | [Import §5.5](chapter-5.md#stmt-a3_order_counterexample) |
| [`Sl4.MultiplicityConverse`](../BGG/Examples/Sl4/MultiplicityConverse.lean) | A repeated composition factor in the principal Verma can coexist with a radical generated by Verma submodules. | [Citation §5.1](chapter-5.md#stmt-multiplicity_converse) |
| [`Sl4.PrimitiveWord`](../BGG/Examples/Sl4/PrimitiveWord.lean) | The extra primitive vector in the singular type A3 example, written as a difference of two lowering words in the Verma module. | [Import §6.5](chapter-6.md#stmt-singular_obstruction) |
| [`Sl4.Reflections`](../BGG/Examples/Sl4/Reflections.lean) | Compute how the standard reflections act on matrix roots and characterize positivity by index order. | [Import §5.5](chapter-5.md#stmt-a3_order_counterexample) |
| [`Sl4.Roots`](../BGG/Examples/Sl4/Roots.lean) | The twelve roots are proved to be the roots of the matrix Cartan. | [Import §5.5](chapter-5.md#stmt-a3_order_counterexample) |
| [`Sl4.SingularLinkage`](../BGG/Examples/Sl4/SingularLinkage.lean) | Every proper Verma image in this singular Verma module is already contained in the one generated by the middle simple lowering. | [Import §6.5](chapter-6.md#stmt-singular_obstruction) |
| [`Sl4.SingularParameter`](../BGG/Examples/Sl4/SingularParameter.lean) | The singular weight of the example in §6.5 for the matrix algebra sl(4). Its rho shift is the second fundamental weight. | [Import §6.5](chapter-6.md#stmt-singular_obstruction) |
| [`Sl4.SingularRadical`](../BGG/Examples/Sl4/SingularRadical.lean) | The failure of generation of the maximal submodule by embedded Verma modules, and the resulting obstruction to a Verma resolution starting with the canonical simple quotient in §6.5. | [Citation §6.5](chapter-6.md#stmt-singular_obstruction) |
| [`TypeB2.HalfShortRoot`](../BGG/Examples/TypeB2/HalfShortRoot.lean) | At half a short simple root in type B2 the four short roots form the integral subsystem. | [Import §3.4](chapter-3.md#stmt-b2_short) |
| [`TypeB2.IntegralBase`](../BGG/Examples/TypeB2/IntegralBase.lean) | Identify the simple roots of the short integral subsystem in type B2. | [Citation §3.4](chapter-3.md#stmt-b2_short) |
| [`TypeB2.Roots`](../BGG/Examples/TypeB2/Roots.lean) | Recover the eight roots in type B2 from its two Cartan integers. | [Import §3.4](chapter-3.md#stmt-b2_short) |
| [`TypeD4.GeneratorActions`](../BGG/Examples/TypeD4/GeneratorActions.lean) | Define the simple-root generators and their enveloping actions for the rank-four branching diagram. | [Citation §4.14](chapter-4.md#stmt-d4_counterexample) |
| [`TypeD4.InfiniteSubmodules`](../BGG/Examples/TypeD4/InfiniteSubmodules.lean) | Construct infinitely many submodules outside the finite collection of sums of Verma submodules. | [Citation §4.14](chapter-4.md#stmt-d4_counterexample) |
| [`TypeD4.NegativeBasis`](../BGG/Examples/TypeD4/NegativeBasis.lean) | Extend seven explicit negative root vectors to an ordered PBW basis. | [Import §4.14](chapter-4.md#stmt-d4_counterexample) |
| [`TypeD4.PrimitiveVectors`](../BGG/Examples/TypeD4/PrimitiveVectors.lean) | Explicit primitive vectors in the quotient by the central lowering submodule. | [Import §4.14](chapter-4.md#stmt-d4_counterexample) |
| [`TypeD4.WordActions`](../BGG/Examples/TypeD4/WordActions.lean) | Word actions and the Verma submodule from the central simple reflection in type D4. | [Import §4.14](chapter-4.md#stmt-d4_counterexample) |
