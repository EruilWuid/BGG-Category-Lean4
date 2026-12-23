# Lean modules · Lie theory

[Book](README.md) · [Lean guide](lean-guide.md) · [Import conventions](../VERIFICATION.md)

The 97 modules below are grouped by directory. Each row points to a source file and one place to read about the mathematics. A **citation** names a declaration in that file. An **import** follows a shortest path from a cited file to a supporting module. A **related** section is an editorial suggestion for an additional example or lemma. The API lists the import path and the other citations.

| Lean source | Role | Book entry |
| --- | --- | --- |
| [`AlternatingSplitQuotient`](../BGG/Lie/AlternatingSplitQuotient.lean) | Descend an alternating map along a split quotient by checking vanishing on a single kernel slot. | [Import §6.3](chapter-6.md#stmt-relative_boundary) |
| [`BorelCharacter`](../BGG/Lie/BorelCharacter.lean) | Extending a Cartan weight to the upper Borel character. | [Import §1.3](chapter-1.md#stmt-verma_module) |
| [`BorelExteriorWeights`](../BGG/Lie/BorelExteriorWeights.lean) | Genuine Cartan weight spaces of the exterior powers of the Borel quotient. | [Import §6.2](chapter-6.md#stmt-weak_terms) |
| [`BorelFlag`](../BGG/Lie/BorelFlag.lean) | Highest-weight lines in finite dimensional modules for the positive Borel. Ordinary Cartan weight semisimplicity remains an explicit hypothesis. | [Import §1.3](chapter-1.md#stmt-finite_borel_induction) |
| [`BorelFlagCharacter`](../BGG/Lie/BorelFlagCharacter.lean) | Weight multiplicities count the one-dimensional factors of Borel flags. | [Import §6.2](chapter-6.md#stmt-weak_terms) |
| [`BorelFlagTensor`](../BGG/Lie/BorelFlagTensor.lean) | Ordinary Cartan weights for diagonal tensor products of Borel weight modules. | [Import §1.3](chapter-1.md#stmt-finite_borel_induction) |
| [`BorelFlagTwist`](../BGG/Lie/BorelFlagTwist.lean) | Tensoring a finite Borel weight module by a one-dimensional character shifts weights. | [Import §1.3](chapter-1.md#stmt-finite_borel_induction) |
| [`BorelQuotient`](../BGG/Lie/BorelQuotient.lean) | The Borel quotient and its negative-root basis. | [Import §6.2](chapter-6.md#stmt-weak_terms) |
| [`CEAcyclicCoefficients`](../BGG/Lie/CEAcyclicCoefficients.lean) | Positive-degree CE acyclicity is closed under extensions and direct summands of coefficients. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CEAugmentation`](../BGG/Lie/CEAugmentation.lean) | Exactness of the augmented free left enveloping-algebra complex at degree zero. | [Import §6.3](chapter-6.md#stmt-relative_bgg_exact) |
| [`CEBracketBoundary`](../BGG/Lie/CEBracketBoundary.lean) | Low-degree Chevalley–Eilenberg boundaries in the left-module convention. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`CECoinduced`](../BGG/Lie/CECoinduced.lean) | Ordinary Lie algebra cohomology of coinduced coefficient modules. | [Import §1.3](chapter-1.md#stmt-verma_induced) |
| [`CEDegreeTwo`](../BGG/Lie/CEDegreeTwo.lean) | The degree-two boundary on the exterior tensor chain group. | [Related §6.3](chapter-6.md#book-6-3) |
| [`CEFreeAction`](../BGG/Lie/CEFreeAction.lean) | Define the action part of the free Chevalley–Eilenberg boundary on wedge generators. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`CEFreeActionHead`](../BGG/Lie/CEFreeActionHead.lean) | Expand the action boundary after inserting a leading exterior factor. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`CEFreeActionSquare`](../BGG/Lie/CEFreeActionSquare.lean) | Compute the twice-applied action term before cancelling the bracket contribution. | [Import §6.2](chapter-6.md#stmt-weak_terms) |
| [`CEFreeAlternatizedBracket`](../BGG/Lie/CEFreeAlternatizedBracket.lean) | Construct the bracket term by alternation and cancel the commutator from the action term. | [Import §6.2](chapter-6.md#stmt-weak_terms) |
| [`CEFreeAugmented`](../BGG/Lie/CEFreeAugmented.lean) | Identify degrees zero and one and prove exactness at the augmentation of the free complex. | [Import §6.6](chapter-6.md#stmt-bott_coordinates) |
| [`CEFreeBracketHead`](../BGG/Lie/CEFreeBracketHead.lean) | Separate the leading argument in the signed sum over pairs of wedge positions. | [Import §6.2](chapter-6.md#stmt-weak_terms) |
| [`CEFreeBracketInsertion`](../BGG/Lie/CEFreeBracketInsertion.lean) | Expand the alternated bracket term after prepending a vector and track the signs. | [Import §6.2](chapter-6.md#stmt-weak_terms) |
| [`CEFreeCartanOperators`](../BGG/Lie/CEFreeCartanOperators.lean) | Compare exterior insertion with the action operators in the Cartan identity. | [Import §6.2](chapter-6.md#stmt-weak_terms) |
| [`CEFreeChain`](../BGG/Lie/CEFreeChain.lean) | The free Chevalley–Eilenberg chain complex in enveloping modules. | [Citation §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`CEFreeCochains`](../BGG/Lie/CEFreeCochains.lean) | Evaluation on the free coefficient identifies enveloping-linear and ordinary CE cochains. | [Import §6.6](chapter-6.md#stmt-bott_coordinates) |
| [`CEFreeCohomology`](../BGG/Lie/CEFreeCohomology.lean) | The ordinary Chevalley–Eilenberg cohomology quotient and its comparison with Ext. | [Import §6.6](chapter-6.md#stmt-bott_coordinates) |
| [`CEFreeCohomologyTransport`](../BGG/Lie/CEFreeCohomologyTransport.lean) | Transport ordinary Chevalley–Eilenberg cohomology along Lie and coefficient maps. | [Import §6.6](chapter-6.md#stmt-bott_theorem) |
| [`CEFreeComplex`](../BGG/Lie/CEFreeComplex.lean) | Assemble the free boundary, establish the Cartan identity and prove that the differential squares to zero. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`CEFreeDegreeTwo`](../BGG/Lie/CEFreeDegreeTwo.lean) | The free left enveloping-algebra boundary in degree two. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`CEFreeExactness`](../BGG/Lie/CEFreeExactness.lean) | Exactness of the native free Chevalley–Eilenberg differential in positive degrees. | [Citation §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`CEFreeExt`](../BGG/Lie/CEFreeExt.lean) | Ordinary Chevalley–Eilenberg cocycles represent classes in the enveloping Ext. | [Import §6.6](chapter-6.md#stmt-bott_coordinates) |
| [`CEFreeNaturality`](../BGG/Lie/CEFreeNaturality.lean) | Construct the chain map induced by a Lie homomorphism and check compatibility with the boundary. | [Import §6.3](chapter-6.md#stmt-relative_bgg_exact) |
| [`CEFreeProjectiveResolution`](../BGG/Lie/CEFreeProjectiveResolution.lean) | Upgrade the augmented free complex to a projective resolution of the trivial module. | [Import §6.15](chapter-6.md#stmt-verma_positive_cohomology) |
| [`CEFreeShuffle`](../BGG/Lie/CEFreeShuffle.lean) | Define the bracket contribution to the higher Chevalley–Eilenberg boundary using exterior products. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`CEFreeShuffleEvaluation`](../BGG/Lie/CEFreeShuffleEvaluation.lean) | Compute the higher differential of the free complex on elementary wedge tensors. | [Import §6.2](chapter-6.md#stmt-weak_terms) |
| [`CEFreeSignedComparison`](../BGG/Lie/CEFreeSignedComparison.lean) | The signed transpose compares the positive and negative free CE complexes. | [Import §1.3](chapter-1.md#stmt-verma_induced) |
| [`CENegativeCartan`](../BGG/Lie/CENegativeCartan.lean) | The free negative Chevalley–Eilenberg boundary is equivariant for the Cartan operators. | [Import §6.15](chapter-6.md#stmt-verma_positive_cohomology) |
| [`CENegativeWeightedAugmentation`](../BGG/Lie/CENegativeWeightedAugmentation.lean) | The negative Chevalley–Eilenberg augmentation is Cartan equivariant. | [Import §6.15](chapter-6.md#stmt-verma_positive_cohomology) |
| [`CENegativeWeightedResolution`](../BGG/Lie/CENegativeWeightedResolution.lean) | Compatible weight data for the free negative Chevalley–Eilenberg chain complex. | [Import §6.15](chapter-6.md#stmt-verma_positive_cohomology) |
| [`CEPBWBoundarySymbol`](../BGG/Lie/CEPBWBoundarySymbol.lean) | The symbol of the full free boundary is the polynomial Koszul boundary. | [Citation §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`CEPBWFiltration`](../BGG/Lie/CEPBWFiltration.lean) | Give the free complex its combined word and exterior degree filtration. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`CEPBWSymbol`](../BGG/Lie/CEPBWSymbol.lean) | Identify the highest degree part of the action boundary with multiplication by polynomial variables. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`CEPBWSymbolKernel`](../BGG/Lie/CEPBWSymbolKernel.lean) | Exhaustion and the kernel of a homogeneous PBW symbol on a coefficient level. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`CartanQuotient`](../BGG/Lie/CartanQuotient.lean) | The Cartan quotient and the exterior input to relative Lie algebra cochains. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeAugmentation`](../BGG/Lie/CartanRelativeAugmentation.lean) | The relative projective complex has its exact augmentation to the trivial module. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeBoundaryFormula`](../BGG/Lie/CartanRelativeBoundaryFormula.lean) | The relative projective boundary on exterior and enveloping generators. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeBoundarySymbol`](../BGG/Lie/CartanRelativeBoundarySymbol.lean) | The Cartan-relative boundary has the ordinary quotient-space Koszul symbol. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeChainCoordinates`](../BGG/Lie/CartanRelativeChainCoordinates.lean) | Root PBW coefficient coordinates of the relative projective chain. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeCochains`](../BGG/Lie/CartanRelativeCochains.lean) | Relative Chevalley–Eilenberg cochain spaces for the pair of a Lie algebra and its Cartan. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeCohomology`](../BGG/Lie/CartanRelativeCohomology.lean) | The relative Cartan Chevalley–Eilenberg cohomology quotient. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeDegreeZero`](../BGG/Lie/CartanRelativeDegreeZero.lean) | Degree-zero relative cohomology is the invariant subspace. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeDifferential`](../BGG/Lie/CartanRelativeDifferential.lean) | The relative Chevalley–Eilenberg differential and its square-zero identity. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeEvaluation`](../BGG/Lie/CartanRelativeEvaluation.lean) | Evaluation of relative cochains on a finite exterior weight basis. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeExactness`](../BGG/Lie/CartanRelativeExactness.lean) | Exactness and the projective resolution of the trivial Cartan-weight module. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeInsertion`](../BGG/Lie/CartanRelativeInsertion.lean) | Cartan equivariance and horizontality of the coboundary of a relative CE cochain. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeLeadingMultiplication`](../BGG/Lie/CartanRelativeLeadingMultiplication.lean) | Leading multiplication by a root vector in the Cartan quotient coefficients. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeNaturality`](../BGG/Lie/CartanRelativeNaturality.lean) | Functoriality of Chevalley–Eilenberg cochains in their coefficients. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativePBW`](../BGG/Lie/CartanRelativePBW.lean) | Triangular PBW coordinates with all Cartan factors on the right. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativePolynomial`](../BGG/Lie/CartanRelativePolynomial.lean) | Polynomial coordinates and the zero-Cartan specialization for the relative PBW symbols. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativePolynomialChains`](../BGG/Lie/CartanRelativePolynomialChains.lean) | Polynomial exterior coordinates on the relative chain and the filtration of its generators. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeProjectiveTerms`](../BGG/Lie/CartanRelativeProjectiveTerms.lean) | Projective terms representing the relative Cartan cochains. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeSymbolProjection`](../BGG/Lie/CartanRelativeSymbolProjection.lean) | The Cartan coefficient evaluation preserves filtration and agrees with zero-Cartan specialization on leading symbols. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanRelativeWeightCohomology`](../BGG/Lie/CartanRelativeWeightCohomology.lean) | Relative cohomology sees exactly the weight part of arbitrary coefficients. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`CartanWeightProjectiveCoordinates`](../BGG/Lie/CartanWeightProjectiveCoordinates.lean) | The free weight projectives have their root PBW coefficient coordinates. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`Chevalley`](../BGG/Lie/Chevalley.lean) | Obtain generator and Cartan identities from an explicitly specified Lie anti-involution. | [Import §3.14](chapter-3.md#stmt-contravariant_form) |
| [`ChevalleyExistence`](../BGG/Lie/ChevalleyExistence.lean) | Existence of the Chevalley anti-involution over an algebraically closed field of characteristic zero, from a semisimple generator basis. | [Citation §3.14](chapter-3.md#stmt-contravariant_form) |
| [`ChevalleyGraph`](../BGG/Lie/ChevalleyGraph.lean) | Construct a Lie equivalence carrying one Chevalley basis to another using the graph inside a product. | [Import §3.14](chapter-3.md#stmt-contravariant_form) |
| [`ChevalleyNilradicalEnveloping`](../BGG/Lie/ChevalleyNilradicalEnveloping.lean) | The Chevalley transpose as an anti-equivalence of nilradical enveloping algebras. | [Import §1.3](chapter-1.md#stmt-verma_induced) |
| [`ChevalleyNilradicalEquiv`](../BGG/Lie/ChevalleyNilradicalEquiv.lean) | The negative of the Chevalley transpose exchanges the nilradicals as Lie algebras. | [Import §6.6](chapter-6.md#stmt-bott_theorem) |
| [`ChevalleyTranspose`](../BGG/Lie/ChevalleyTranspose.lean) | The Chevalley transpose exchanges the two nilpotent factors and fixes the Cartan enveloping factor, with augmentation preserved. | [Import §1.10](chapter-1.md#stmt-center_transpose) |
| [`ExteriorPowerAction`](../BGG/Lie/ExteriorPowerAction.lean) | The infinitesimal action of an endomorphism on the exterior power. | [Import §6.2](chapter-6.md#stmt-weak_terms) |
| [`ExteriorPowerWeights`](../BGG/Lie/ExteriorPowerWeights.lean) | Weight addition for the natural exterior-power Lie action. | [Import §6.2](chapter-6.md#stmt-weak_terms) |
| [`FilteredExactness`](../BGG/Lie/FilteredExactness.lean) | Lift graded primitives by decreasing filtration degree to recover exactness of filtered maps. | [Related §6.3](chapter-6.md#book-6-3) |
| [`FiniteRepresentationBorel`](../BGG/Lie/FiniteRepresentationBorel.lean) | Find a filtration by character lines for a finite-dimensional Borel representation over an algebraically closed field. | [Import §1.3](chapter-1.md#stmt-finite_borel_induction) |
| [`FiniteRepresentationCartan`](../BGG/Lie/FiniteRepresentationCartan.lean) | Ordinary Cartan weights in arbitrary finite-dimensional representations. | [Citation §0.8](chapter-0.md#stmt-finite_cartan_splitting) |
| [`FiniteRepresentationSemisimple`](../BGG/Lie/FiniteRepresentationSemisimple.lean) | Finite-dimensional highest-weight modules and the Weyl complete-reducibility argument. | [Citation §B.1](appendix-b.md#stmt-cyclic_finite_simple) |
| [`FiniteRepresentationSl2`](../BGG/Lie/FiniteRepresentationSl2.lean) | Casimir identities for arbitrary representations of an sl2 triple. | [Citation §B.1](appendix-b.md#stmt-coroot_operator) |
| [`FiniteRepresentationSplitting`](../BGG/Lie/FiniteRepresentationSplitting.lean) | Split off simple complements and establish complete reducibility of finite-dimensional modules. | [Citation §0.8](chapter-0.md#stmt-finite_complete_reducibility) |
| [`FullRootBasis`](../BGG/Lie/FullRootBasis.lean) | A basis of the Cartan together with all root directions. | [Citation §0.1](chapter-0.md#stmt-triangular_decomposition) |
| [`GradedCartan`](../BGG/Lie/GradedCartan.lean) | A graded Cartan relation gives square-zero by induction on insertion generators. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`Line`](../BGG/Lie/Line.lean) | Construct the Lie subalgebra spanned by one element. | [Import §3.14](chapter-3.md#stmt-sl2_form) |
| [`LocalFinite`](../BGG/Lie/LocalFinite.lean) | Local nilpotence of a single operator implies local finiteness for its Lie line. | [Import §1.5](chapter-1.md#stmt-sl2_infinite_tensor) |
| [`LoweringObstruction`](../BGG/Lie/LoweringObstruction.lean) | An sl2 string obstruction for a vector of weight -2. Only the lowering string of the vector itself has to terminate. | [Import §6.5](chapter-6.md#stmt-singular_obstruction) |
| [`PolynomialKoszulActiveContraction`](../BGG/Lie/PolynomialKoszulActiveContraction.lean) | Signed insertion at any chosen active polynomial coordinate. | [Citation §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`PolynomialKoszulAdmissible`](../BGG/Lie/PolynomialKoszulAdmissible.lean) | Native polynomial Koszul exactness in each nonzero multidegree, allowing inactive variables. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`PolynomialKoszulDifferential`](../BGG/Lie/PolynomialKoszulDifferential.lean) | Polynomial-linear Koszul maps and their signed native wedge-basis matrices. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`PolynomialKoszulExteriorBasis`](../BGG/Lie/PolynomialKoszulExteriorBasis.lean) | Native fixed-degree exterior bases and monomial slots for polynomial Koszul fibers. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`PolynomialKoszulFaceArray`](../BGG/Lie/PolynomialKoszulFaceArray.lean) | Express homogeneous Koszul cycles as face coefficients and construct a primitive. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`PolynomialKoszulFiber`](../BGG/Lie/PolynomialKoszulFiber.lean) | Signed Koszul boundaries in the squarefree exterior coordinates of a polynomial multidegree. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`PolynomialKoszulFiltration`](../BGG/Lie/PolynomialKoszulFiltration.lean) | The coefficient-degree filtration on ordinary polynomial exterior tensors. | [Import §6.15](chapter-6.md#stmt-category_o_relative_ext) |
| [`PolynomialKoszulHomogeneous`](../BGG/Lie/PolynomialKoszulHomogeneous.lean) | Project the Koszul complex to fixed polynomial degree and control its constant component. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`PolynomialKoszulIncidence`](../BGG/Lie/PolynomialKoszulIncidence.lean) | Encode deletion of a wedge position and the resulting boundary signs. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`PolynomialKoszulMultidegree`](../BGG/Lie/PolynomialKoszulMultidegree.lean) | Decompose a polynomial Koszul chain by multidegree and lift each component of a cycle. | [Import §6.3](chapter-6.md#stmt-free_ce_exact) |
| [`RootBasis`](../BGG/Lie/RootBasis.lean) | A finite homogeneous basis of the negative-root Lie algebra. | [Import §1.3](chapter-1.md#stmt-verma_module) |
| [`RootProjection`](../BGG/Lie/RootProjection.lean) | Cartan projection and the diagonal root bracket in full root coordinates. | [Import §B.2](appendix-b.md#stmt-center_invariant_restriction) |
| [`RootTriangular`](../BGG/Lie/RootTriangular.lean) | Triangular decomposition directly from a base of the Cartan root system. | [Citation §0.1](chapter-0.md#stmt-triangular_parts) |
| [`Sl2`](../BGG/Lie/Sl2.lean) | The rank-one Lie algebra, its generators and a representation constructed from the three bracket relations. | [Import §0.9](chapter-0.md#stmt-sl2_finite) |
| [`Triangular`](../BGG/Lie/Triangular.lean) | Construct the triangular factors from mathlib’s generator and Cartan basis. | [Import §0.1](chapter-0.md#stmt-triangular_parts) |
| [`WeightBasisFiber`](../BGG/Lie/WeightBasisFiber.lean) | Weight spaces of a module with an eigenbasis. | [Import §6.6](chapter-6.md#stmt-bott_theorem) |
