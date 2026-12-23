# Reading the Lean library

[Contents](README.md) · [Seven examples](examples.md) · [Verification](../VERIFICATION.md)

Start with an object, find its universal property, then follow the lemmas that move between concrete modules and categorical statements. Each chapter below links a short route through the arguments. Every numbered section in the reading copies contains its own full list of supporting declarations.

Import `BGG` for the complete library or copy a module import from a source file to reduce the startup cost. The section headings follow the book. The directories group files by mathematical subject, so a single argument can cross directories.

## All modules by subject

These lists give a short English description and a reading link for every file. Import paths come from the compiler. They show how to reach a module and can include helpers that a proof does not use directly.

- [Category O](modules-CategoryO.md) · 403 modules
- [Center](modules-Center.md) · 78 modules
- [Enveloping algebras](modules-Enveloping.md) · 60 modules
- [Examples](modules-Examples.md) · 107 modules
- [Jantzen filtration](modules-Jantzen.md) · 47 modules
- [Lie theory](modules-Lie.md) · 97 modules
- [Verma modules](modules-Verma.md) · 201 modules
- [Weights and roots](modules-Weight.md) · 203 modules

<a id="guide-0"></a>

## [Chapter 0. Review of Semisimple Lie Algebras](chapter-0.md)

The choice of positive roots gives two nilpotent Lie algebras. Ordering their root vectors on opposite sides of a Cartan basis turns the triangular decomposition into a factorization of the enveloping algebra. This is the linear algebra behind the free negative part of a Verma module.

The PBW construction takes an explicit finite basis indexed by Fin n over a commutative ring. The order lives on these indices. In the weight files, a base of the root system supplies the simple-root indices. Choosing either basis has mathematical consequences for the formulas, so both choices are visible arguments.

| Section | Mathematical step | Lean entry point |
| --- | --- | --- |
| 0.1 | [Triangular decomposition](chapter-0.md#stmt-triangular_decomposition) | [`BGG.Lie.RootTriangular.triangularEquiv`](../BGG/Lie/RootTriangular.lean#L60) |
| 0.3 | [Length and reduced expressions](chapter-0.md#stmt-weyl_length) | [`BGG.Weight.weylLength`](../BGG/Weight/WeylLength.lean#L79) |
| 0.4 | [The reduced subword criterion](chapter-0.md#stmt-bruhat_subword) | [`BGG.Weight.weylBruhatLE_iff_reduced_subword`](../BGG/Weight/WeylBruhat.lean#L222) |
| 0.5 | [The Poincaré–Birkhoff–Witt theorem](chapter-0.md#stmt-pbw_basis) | [`BGG.PBW.orderedMonomialBasis`](../BGG/Enveloping/PBW/Basis.lean#L81) |
| 0.5 | [The negative and Borel factors](chapter-0.md#stmt-verma_triangular_factorization) | [`BGG.Enveloping.negativeBorelPBWEquiv`](../BGG/Enveloping/Triangular.lean#L32) |

<details>
<summary>All 26 modules cited by Chapter 0</summary>

- [`BGG.Center.DotOrbit`](../BGG/Center/DotOrbit.lean)
- [`BGG.Enveloping.Action`](../BGG/Enveloping/Action.lean)
- [`BGG.Enveloping.Domain`](../BGG/Enveloping/Domain.lean)
- [`BGG.Enveloping.Noetherian`](../BGG/Enveloping/Noetherian.lean)
- [`BGG.Enveloping.PBW.Basis`](../BGG/Enveloping/PBW/Basis.lean)
- [`BGG.Enveloping.PBW.NormalForm`](../BGG/Enveloping/PBW/NormalForm.lean)
- [`BGG.Enveloping.Restriction`](../BGG/Enveloping/Restriction.lean)
- [`BGG.Enveloping.Submodules`](../BGG/Enveloping/Submodules.lean)
- [`BGG.Enveloping.Triangular`](../BGG/Enveloping/Triangular.lean)
- [`BGG.Examples.Sl2.FiniteQuotient`](../BGG/Examples/Sl2/FiniteQuotient.lean)
- [`BGG.Examples.Sl2.FiniteRepresentation`](../BGG/Examples/Sl2/FiniteRepresentation.lean)
- [`BGG.Examples.Sl2.Model`](../BGG/Examples/Sl2/Model.lean)
- [`BGG.Lie.FiniteRepresentationCartan`](../BGG/Lie/FiniteRepresentationCartan.lean)
- [`BGG.Lie.FiniteRepresentationSplitting`](../BGG/Lie/FiniteRepresentationSplitting.lean)
- [`BGG.Lie.FullRootBasis`](../BGG/Lie/FullRootBasis.lean)
- [`BGG.Lie.RootTriangular`](../BGG/Lie/RootTriangular.lean)
- [`BGG.Verma.Dominant`](../BGG/Verma/Dominant.lean)
- [`BGG.Weight.IntegralCharacterLattice`](../BGG/Weight/IntegralCharacterLattice.lean)
- [`BGG.Weight.LongestWeylRho`](../BGG/Weight/LongestWeylRho.lean)
- [`BGG.Weight.Order`](../BGG/Weight/Order.lean)
- [`BGG.Weight.RootPairingLength`](../BGG/Weight/RootPairingLength.lean)
- [`BGG.Weight.RootPairingWords`](../BGG/Weight/RootPairingWords.lean)
- [`BGG.Weight.WeylBruhat`](../BGG/Weight/WeylBruhat.lean)
- [`BGG.Weight.WeylBruhatThinness`](../BGG/Weight/WeylBruhatThinness.lean)
- [`BGG.Weight.WeylInversions`](../BGG/Weight/WeylInversions.lean)
- [`BGG.Weight.WeylLength`](../BGG/Weight/WeylLength.lean)

</details>

<a id="guide-1"></a>

## [Chapter 1. Category O: Basics](chapter-1.md)

Begin with the action of a raising operator on a single vector. Universality gives a map from a Verma module, PBW identifies its weight spaces, and the unique highest line gives the simple quotient. The center then constrains which highest weights can occur in a fixed module. Combining these restrictions with finite weight multiplicities proves finite length.

The library distinguishes a predicate on an existing enveloping module from the full subcategory of objects satisfying that predicate. BGG.Verma.Space is the concrete quotient. Its generator and the unique lift give the simplest entry into the code. Later declarations use categorical objects and a Grothendieck group to turn exact sequences into character identities.

| Section | Mathematical step | Lean entry point |
| --- | --- | --- |
| 1.1 | [The category O](chapter-1.md#stmt-category_o) | [`BGG.IsInCategoryO`](../BGG/CategoryO/Basic.lean#L23) |
| 1.3 | [The Verma module](chapter-1.md#stmt-verma_module) | [`BGG.Verma.Space`](../BGG/Verma/PBW.lean#L19) |
| 1.3 | [Its universal property](chapter-1.md#stmt-verma_universal_property) | [`BGG.HighestWeightQuotient.existsUnique_lift`](../BGG/Verma/HighestWeight.lean#L86) |
| 1.3 | [A PBW basis in each weight](chapter-1.md#stmt-verma_weight_basis) | [`BGG.Verma.monomialBasis`](../BGG/Verma/PBW.lean#L102) |
| 1.10 | [The Harish-Chandra isomorphism](chapter-1.md#stmt-center_hc_isomorphism) | [`BGG.Center.harishChandraEquiv`](../BGG/Center/Surjective.lean#L55) |
| 1.11 | [Finite length in O](chapter-1.md#stmt-center_category_o_finite_length) | [`BGG.IsInCategoryO.isFiniteLength`](../BGG/CategoryO/FiniteLengthTheorem.lean#L27) |
| 1.16 | [Simple and standard character bases](chapter-1.md#stmt-two_character_bases) | [`BGG.vermaCharacterBasis`](../BGG/CategoryO/VermaCharacterBasis.lean#L113) |

<details>
<summary>All 95 modules cited by Chapter 1</summary>

- [`BGG.CategoryO.Abelian`](../BGG/CategoryO/Abelian.lean)
- [`BGG.CategoryO.Basic`](../BGG/CategoryO/Basic.lean)
- [`BGG.CategoryO.BlockLinkage`](../BGG/CategoryO/BlockLinkage.lean)
- [`BGG.CategoryO.Category`](../BGG/CategoryO/Category.lean)
- [`BGG.CategoryO.CentralBlock`](../BGG/CategoryO/CentralBlock.lean)
- [`BGG.CategoryO.CentralCategory`](../BGG/CategoryO/CentralCategory.lean)
- [`BGG.CategoryO.CentralGrothendieckBasis`](../BGG/CategoryO/CentralGrothendieckBasis.lean)
- [`BGG.CategoryO.CentralStandardBases`](../BGG/CategoryO/CentralStandardBases.lean)
- [`BGG.CategoryO.CentralVermaChain`](../BGG/CategoryO/CentralVermaChain.lean)
- [`BGG.CategoryO.Character`](../BGG/CategoryO/Character.lean)
- [`BGG.CategoryO.CharacterExpansion`](../BGG/CategoryO/CharacterExpansion.lean)
- [`BGG.CategoryO.Closure`](../BGG/CategoryO/Closure.lean)
- [`BGG.CategoryO.ExtOneBlockLinkage`](../BGG/CategoryO/ExtOneBlockLinkage.lean)
- [`BGG.CategoryO.FiniteBorelInduction`](../BGG/CategoryO/FiniteBorelInduction.lean)
- [`BGG.CategoryO.FiniteLengthTheorem`](../BGG/CategoryO/FiniteLengthTheorem.lean)
- [`BGG.CategoryO.FiniteWeights`](../BGG/CategoryO/FiniteWeights.lean)
- [`BGG.CategoryO.Grothendieck`](../BGG/CategoryO/Grothendieck.lean)
- [`BGG.CategoryO.HighestWeight`](../BGG/CategoryO/HighestWeight.lean)
- [`BGG.CategoryO.HighestWeightFiltration`](../BGG/CategoryO/HighestWeightFiltration.lean)
- [`BGG.CategoryO.HomFinite`](../BGG/CategoryO/HomFinite.lean)
- [`BGG.CategoryO.HomFiniteCategory`](../BGG/CategoryO/HomFiniteCategory.lean)
- [`BGG.CategoryO.IndecomposableWeightSupport`](../BGG/CategoryO/IndecomposableWeightSupport.lean)
- [`BGG.CategoryO.KrullSchmidt`](../BGG/CategoryO/KrullSchmidt.lean)
- [`BGG.CategoryO.LoewyNaturality`](../BGG/CategoryO/LoewyNaturality.lean)
- [`BGG.CategoryO.LoewyRadicalSeries`](../BGG/CategoryO/LoewyRadicalSeries.lean)
- [`BGG.CategoryO.LoewySeriesComparison`](../BGG/CategoryO/LoewySeriesComparison.lean)
- [`BGG.CategoryO.LoewySocleSeries`](../BGG/CategoryO/LoewySocleSeries.lean)
- [`BGG.CategoryO.Multiplicity`](../BGG/CategoryO/Multiplicity.lean)
- [`BGG.CategoryO.NegativeFinite`](../BGG/CategoryO/NegativeFinite.lean)
- [`BGG.CategoryO.Predicates`](../BGG/CategoryO/Predicates.lean)
- [`BGG.CategoryO.RelativeBorelInductionAdjunction`](../BGG/CategoryO/RelativeBorelInductionAdjunction.lean)
- [`BGG.CategoryO.Simple`](../BGG/CategoryO/Simple.lean)
- [`BGG.CategoryO.Subobjects`](../BGG/CategoryO/Subobjects.lean)
- [`BGG.CategoryO.TensorFinite`](../BGG/CategoryO/TensorFinite.lean)
- [`BGG.CategoryO.TranslationFunctors`](../BGG/CategoryO/TranslationFunctors.lean)
- [`BGG.CategoryO.VermaCharacterBasis`](../BGG/CategoryO/VermaCharacterBasis.lean)
- [`BGG.CategoryO.VermaFrobenius`](../BGG/CategoryO/VermaFrobenius.lean)
- [`BGG.CategoryO.WeightSubmodule`](../BGG/CategoryO/WeightSubmodule.lean)
- [`BGG.Center.Blocks`](../BGG/Center/Blocks.lean)
- [`BGG.Center.CentralCharacterSpectrum`](../BGG/Center/CentralCharacterSpectrum.lean)
- [`BGG.Center.CentralizerKernel`](../BGG/Center/CentralizerKernel.lean)
- [`BGG.Center.CentralizerProjection`](../BGG/Center/CentralizerProjection.lean)
- [`BGG.Center.ChangePositiveSystem`](../BGG/Center/ChangePositiveSystem.lean)
- [`BGG.Center.CharacterFiniteness`](../BGG/Center/CharacterFiniteness.lean)
- [`BGG.Center.ChevalleyDegrees`](../BGG/Center/ChevalleyDegrees.lean)
- [`BGG.Center.DotInvariant`](../BGG/Center/DotInvariant.lean)
- [`BGG.Center.DotOrbit`](../BGG/Center/DotOrbit.lean)
- [`BGG.Center.HarishChandra`](../BGG/Center/HarishChandra.lean)
- [`BGG.Center.Injective`](../BGG/Center/Injective.lean)
- [`BGG.Center.RootCosetBlocks`](../BGG/Center/RootCosetBlocks.lean)
- [`BGG.Center.RootCosetCompatibility`](../BGG/Center/RootCosetCompatibility.lean)
- [`BGG.Center.SimpleCharacter`](../BGG/Center/SimpleCharacter.lean)
- [`BGG.Center.SimpleReflection`](../BGG/Center/SimpleReflection.lean)
- [`BGG.Center.Surjective`](../BGG/Center/Surjective.lean)
- [`BGG.Center.TransposeProjection`](../BGG/Center/TransposeProjection.lean)
- [`BGG.Center.TwistedHarishChandra`](../BGG/Center/TwistedHarishChandra.lean)
- [`BGG.Center.VermaCharacter`](../BGG/Center/VermaCharacter.lean)
- [`BGG.Enveloping.SimplePowerCommutators`](../BGG/Enveloping/SimplePowerCommutators.lean)
- [`BGG.Enveloping.TensorExact`](../BGG/Enveloping/TensorExact.lean)
- [`BGG.Examples.Sl2.HarishChandra`](../BGG/Examples/Sl2/HarishChandra.lean)
- [`BGG.Examples.Sl2.IntegralLattice`](../BGG/Examples/Sl2/IntegralLattice.lean)
- [`BGG.Examples.Sl2.RootVerma`](../BGG/Examples/Sl2/RootVerma.lean)
- [`BGG.Examples.Sl2.Simplicity`](../BGG/Examples/Sl2/Simplicity.lean)
- [`BGG.Examples.Sl2.Stage2`](../BGG/Examples/Sl2/Stage2.lean)
- [`BGG.Examples.Sl2.TensorNotInO`](../BGG/Examples/Sl2/TensorNotInO.lean)
- [`BGG.Jantzen.CentralSelfAdjoint`](../BGG/Jantzen/CentralSelfAdjoint.lean)
- [`BGG.Verma.Character`](../BGG/Verma/Character.lean)
- [`BGG.Verma.CharacterIndependence`](../BGG/Verma/CharacterIndependence.lean)
- [`BGG.Verma.CharacterSymmetryCriterion`](../BGG/Verma/CharacterSymmetryCriterion.lean)
- [`BGG.Verma.CharacterTranslation`](../BGG/Verma/CharacterTranslation.lean)
- [`BGG.Verma.CompositionSupport`](../BGG/Verma/CompositionSupport.lean)
- [`BGG.Verma.Dominant`](../BGG/Verma/Dominant.lean)
- [`BGG.Verma.DominantFinite`](../BGG/Verma/DominantFinite.lean)
- [`BGG.Verma.FiniteSimpleOrdinaryDual`](../BGG/Verma/FiniteSimpleOrdinaryDual.lean)
- [`BGG.Verma.HighestQuotient`](../BGG/Verma/HighestQuotient.lean)
- [`BGG.Verma.HighestWeight`](../BGG/Verma/HighestWeight.lean)
- [`BGG.Verma.InCategoryO`](../BGG/Verma/InCategoryO.lean)
- [`BGG.Verma.Indecomposable`](../BGG/Verma/Indecomposable.lean)
- [`BGG.Verma.InductionCharacter`](../BGG/Verma/InductionCharacter.lean)
- [`BGG.Verma.IntegrableHighestQuotient`](../BGG/Verma/IntegrableHighestQuotient.lean)
- [`BGG.Verma.IntegrableWeights`](../BGG/Verma/IntegrableWeights.lean)
- [`BGG.Verma.IntegralReflection`](../BGG/Verma/IntegralReflection.lean)
- [`BGG.Verma.Irreducible`](../BGG/Verma/Irreducible.lean)
- [`BGG.Verma.OrbitSimplicity`](../BGG/Verma/OrbitSimplicity.lean)
- [`BGG.Verma.PBW`](../BGG/Verma/PBW.lean)
- [`BGG.Verma.SimpleSchur`](../BGG/Verma/SimpleSchur.lean)
- [`BGG.Verma.SubmoduleMultiplicity`](../BGG/Verma/SubmoduleMultiplicity.lean)
- [`BGG.Verma.WeakBGGExteriorZero`](../BGG/Verma/WeakBGGExteriorZero.lean)
- [`BGG.Verma.Weights`](../BGG/Verma/Weights.lean)
- [`BGG.Weight.FiniteCharacter`](../BGG/Weight/FiniteCharacter.lean)
- [`BGG.Weight.FiniteModuleCharacter`](../BGG/Weight/FiniteModuleCharacter.lean)
- [`BGG.Weight.FiniteRootStrings`](../BGG/Weight/FiniteRootStrings.lean)
- [`BGG.Weight.FormalRing`](../BGG/Weight/FormalRing.lean)
- [`BGG.Weight.IntegralModuleCharacter`](../BGG/Weight/IntegralModuleCharacter.lean)
- [`BGG.Weight.TensorCharacter`](../BGG/Weight/TensorCharacter.lean)

</details>

<a id="guide-2"></a>

## [Chapter 2. Characters of Finite Dimensional Modules](chapter-2.md)

Cancel the common Verma denominator in the alternating character identity. Taking one coefficient gives Kostant’s formula. A different linear functional extracts the dimension without substituting at a singular denominator. The chapter finishes by recovering the finite module from the lowering relations and locating its weights in the Weyl polytope.

The negative partition convention matters when reading a coefficient. Look for the relative weight in ordered-word coordinates before converting it to a positive deficit. The dimension theorem has a denominator-free companion in the ground field. The character argument uses the resolution from Chapter 6, an intentional cross-chapter dependency.

| Section | Mathematical step | Lean entry point |
| --- | --- | --- |
| 2.3 | [Forms of the denominator identity](chapter-2.md#stmt-denominator_forms) | [`BGG.Verma.WeylDenominatorForms.q_eq_half_product`](../BGG/Verma/WeylDenominatorForms.lean#L47) |
| 2.4 | [The Weyl character formula](chapter-2.md#stmt-weyl_character) | [`BGG.Verma.WeylDenominatorForms.character_mul_q`](../BGG/Verma/WeylDenominatorAlternation.lean#L107) |
| 2.4 | [Kostant’s multiplicity formula](chapter-2.md#stmt-kostant_formula) | [`BGG.Verma.KostantStabilization.kostant_sum`](../BGG/Verma/KostantStabilization.lean#L35) |
| 2.5 | [The Weyl dimension formula](chapter-2.md#stmt-weyl_dimension) | [`BGG.Verma.WeylDimensionFormula.weyl_dimension_formula`](../BGG/Verma/WeylDimensionFormula.lean#L72) |
| 2.6 | [Generators and relations for a finite simple](chapter-2.md#stmt-finite_presentation) | [`BGG.Verma.DominantMaximal.maximalSubmodule_eq_lowering_spans`](../BGG/Verma/DominantMaximal.lean#L179) |
| 2.7 | [The weight diagram and its convex hull](chapter-2.md#stmt-weight_diagram) | [`BGG.Verma.WeightDiagram.occurs_iff_mem_hull`](../BGG/Verma/WeightDiagramHull.lean#L136) |

<details>
<summary>All 19 modules cited by Chapter 2</summary>

- [`BGG.Verma.BGGCharacterEuler`](../BGG/Verma/BGGCharacterEuler.lean)
- [`BGG.Verma.CharacterTranslation`](../BGG/Verma/CharacterTranslation.lean)
- [`BGG.Verma.DominantMaximal`](../BGG/Verma/DominantMaximal.lean)
- [`BGG.Verma.DominantPresentation`](../BGG/Verma/DominantPresentation.lean)
- [`BGG.Verma.FiniteWeightDiagram`](../BGG/Verma/FiniteWeightDiagram.lean)
- [`BGG.Verma.FiniteWeylCharacter`](../BGG/Verma/FiniteWeylCharacter.lean)
- [`BGG.Verma.FundamentalTensor`](../BGG/Verma/FundamentalTensor.lean)
- [`BGG.Verma.KostantStabilization`](../BGG/Verma/KostantStabilization.lean)
- [`BGG.Verma.PartitionDenominator`](../BGG/Verma/PartitionDenominator.lean)
- [`BGG.Verma.PositiveRootSeries`](../BGG/Verma/PositiveRootSeries.lean)
- [`BGG.Verma.SignedVermaClasses`](../BGG/Verma/SignedVermaClasses.lean)
- [`BGG.Verma.WeightDiagramHull`](../BGG/Verma/WeightDiagramHull.lean)
- [`BGG.Verma.WeylCharacterIdentity`](../BGG/Verma/WeylCharacterIdentity.lean)
- [`BGG.Verma.WeylDenominatorAlternation`](../BGG/Verma/WeylDenominatorAlternation.lean)
- [`BGG.Verma.WeylDenominatorForms`](../BGG/Verma/WeylDenominatorForms.lean)
- [`BGG.Verma.WeylDimensionFormula`](../BGG/Verma/WeylDimensionFormula.lean)
- [`BGG.Weight.DominantDotBruhat`](../BGG/Weight/DominantDotBruhat.lean)
- [`BGG.Weight.FiniteCharacterDifference`](../BGG/Weight/FiniteCharacterDifference.lean)
- [`BGG.Weight.FundamentalWeightSum`](../BGG/Weight/FundamentalWeightSum.lean)

</details>

<a id="guide-3"></a>

## [Chapter 3. Category O: Methods](chapter-3.md)

Dual Verma modules detect standard factors by Hom. Tensoring a dominant standard with a suitable finite simple gives enough projectives with standard filtrations. Once projective covers split off these objects, the two computations of Hom from a cover to a costandard give reciprocity.

A Verma filtration stores a chain of submodules, labels and equivalences for its factors. Cover data stores an essential epimorphism. The multiplicity formulas connect these choices to an invariant number, and the duality is a functor out of the opposite category. For explicit algebra, follow the regular rank-one projective to its endomorphism ring.

| Section | Mathematical step | Lean entry point |
| --- | --- | --- |
| 3.2 | [Restricted transpose duality](chapter-3.md#stmt-duality_restricted) | [`BGG.CategoryODuality.obj`](../BGG/CategoryO/Duality.lean#L61) |
| 3.4 | [Integral reflections generate the stabilizer](chapter-3.md#stmt-integral_stabilizer_theorem) | [`BGG.Weight.integralReflectionGroup_eq_rootCosetStabilizer`](../BGG/Weight/RootCosetStabilizerTheorem.lean#L39) |
| 3.6 | [The tensor product flag](chapter-3.md#stmt-proj_tensor_flag) | [`BGG.Verma.exists_finite_tensorVermaFiltration_with_multiplicities`](../BGG/Verma/FiniteTensorMultiplicity.lean#L46) |
| 3.8 | [Projective presentations by tensoring](chapter-3.md#stmt-proj_enough_flagged) | [`BGG.CategoryO.projectivePresentation_with_filtration`](../BGG/CategoryO/ProjectiveEnoughFlagged.lean#L110) |
| 3.9 | [Essential projective covers](chapter-3.md#stmt-proj_cover) | [`BGG.FiniteLengthProjectiveCover.Cover`](../BGG/CategoryO/FiniteLengthProjectiveCover.lean#L47) |
| 3.11 | [BGG reciprocity](chapter-3.md#stmt-proj_reciprocity) | [`BGG.Reciprocity.bgg_reciprocity`](../BGG/CategoryO/BGGReciprocity.lean#L36) |
| 3.12 | [Dual numbers and the Casimir](chapter-3.md#stmt-sl2_dual_numbers) | [`BGG.Sl2.endomorphismAlgebra`](../BGG/Examples/Sl2/ProjectiveCasimir.lean#L97) |

<details>
<summary>All 85 modules cited by Chapter 3</summary>

- [`BGG.CategoryO.BGGReciprocity`](../BGG/CategoryO/BGGReciprocity.lean)
- [`BGG.CategoryO.CentralAlgebra`](../BGG/CategoryO/CentralAlgebra.lean)
- [`BGG.CategoryO.CentralDuality`](../BGG/CategoryO/CentralDuality.lean)
- [`BGG.CategoryO.CentralEquivalence`](../BGG/CategoryO/CentralEquivalence.lean)
- [`BGG.CategoryO.ContravariantOrthogonality`](../BGG/CategoryO/ContravariantOrthogonality.lean)
- [`BGG.CategoryO.DominantTensorHom`](../BGG/CategoryO/DominantTensorHom.lean)
- [`BGG.CategoryO.DualIndecomposable`](../BGG/CategoryO/DualIndecomposable.lean)
- [`BGG.CategoryO.Duality`](../BGG/CategoryO/Duality.lean)
- [`BGG.CategoryO.DualityCharacter`](../BGG/CategoryO/DualityCharacter.lean)
- [`BGG.CategoryO.FiniteLengthProjectiveCover`](../BGG/CategoryO/FiniteLengthProjectiveCover.lean)
- [`BGG.CategoryO.FiniteTensorInjective`](../BGG/CategoryO/FiniteTensorInjective.lean)
- [`BGG.CategoryO.GeneratorEquivalence`](../BGG/CategoryO/GeneratorEquivalence.lean)
- [`BGG.CategoryO.HighestWeightDuality`](../BGG/CategoryO/HighestWeightDuality.lean)
- [`BGG.CategoryO.HighestWeightDualityHom`](../BGG/CategoryO/HighestWeightDualityHom.lean)
- [`BGG.CategoryO.HighestWeightDualitySocle`](../BGG/CategoryO/HighestWeightDualitySocle.lean)
- [`BGG.CategoryO.InjectiveHulls`](../BGG/CategoryO/InjectiveHulls.lean)
- [`BGG.CategoryO.MaximalWeightFlag`](../BGG/CategoryO/MaximalWeightFlag.lean)
- [`BGG.CategoryO.ProjectiveCentralBlock`](../BGG/CategoryO/ProjectiveCentralBlock.lean)
- [`BGG.CategoryO.ProjectiveCharacterIso`](../BGG/CategoryO/ProjectiveCharacterIso.lean)
- [`BGG.CategoryO.ProjectiveClassification`](../BGG/CategoryO/ProjectiveClassification.lean)
- [`BGG.CategoryO.ProjectiveCoverFlagConstraints`](../BGG/CategoryO/ProjectiveCoverFlagConstraints.lean)
- [`BGG.CategoryO.ProjectiveCoverFlags`](../BGG/CategoryO/ProjectiveCoverFlags.lean)
- [`BGG.CategoryO.ProjectiveCoverKernelFlags`](../BGG/CategoryO/ProjectiveCoverKernelFlags.lean)
- [`BGG.CategoryO.ProjectiveDecomposition`](../BGG/CategoryO/ProjectiveDecomposition.lean)
- [`BGG.CategoryO.ProjectiveEnough`](../BGG/CategoryO/ProjectiveEnough.lean)
- [`BGG.CategoryO.ProjectiveEnoughFlagged`](../BGG/CategoryO/ProjectiveEnoughFlagged.lean)
- [`BGG.CategoryO.ProjectiveEnoughInjectives`](../BGG/CategoryO/ProjectiveEnoughInjectives.lean)
- [`BGG.CategoryO.ProjectiveEnoughVerma`](../BGG/CategoryO/ProjectiveEnoughVerma.lean)
- [`BGG.CategoryO.ProjectiveFlags`](../BGG/CategoryO/ProjectiveFlags.lean)
- [`BGG.CategoryO.ProjectiveGlobal`](../BGG/CategoryO/ProjectiveGlobal.lean)
- [`BGG.CategoryO.ProjectiveGrothendieckBasis`](../BGG/CategoryO/ProjectiveGrothendieckBasis.lean)
- [`BGG.CategoryO.ProjectiveMultiplicity`](../BGG/CategoryO/ProjectiveMultiplicity.lean)
- [`BGG.CategoryO.ProjectiveSummandCount`](../BGG/CategoryO/ProjectiveSummandCount.lean)
- [`BGG.CategoryO.ProjectiveTensorCategory`](../BGG/CategoryO/ProjectiveTensorCategory.lean)
- [`BGG.CategoryO.ProjectiveVermaCriterion`](../BGG/CategoryO/ProjectiveVermaCriterion.lean)
- [`BGG.CategoryO.RestrictedDualClosure`](../BGG/CategoryO/RestrictedDualClosure.lean)
- [`BGG.CategoryO.RestrictedDualExt`](../BGG/CategoryO/RestrictedDualExt.lean)
- [`BGG.CategoryO.RestrictedDualTensor`](../BGG/CategoryO/RestrictedDualTensor.lean)
- [`BGG.CategoryO.ReversedVermaExt`](../BGG/CategoryO/ReversedVermaExt.lean)
- [`BGG.CategoryO.StageFiveExt`](../BGG/CategoryO/StageFiveExt.lean)
- [`BGG.CategoryO.StandardFiltration`](../BGG/CategoryO/StandardFiltration.lean)
- [`BGG.CategoryO.StandardFiltrationCharacter`](../BGG/CategoryO/StandardFiltrationCharacter.lean)
- [`BGG.CategoryO.StandardFiltrationHomMultiplicity`](../BGG/CategoryO/StandardFiltrationHomMultiplicity.lean)
- [`BGG.CategoryO.StandardFiltrationSummandRetract`](../BGG/CategoryO/StandardFiltrationSummandRetract.lean)
- [`BGG.CategoryO.TwoWeightCover`](../BGG/CategoryO/TwoWeightCover.lean)
- [`BGG.CategoryO.VermaDualImage`](../BGG/CategoryO/VermaDualImage.lean)
- [`BGG.CategoryO.VermaFlagFree`](../BGG/CategoryO/VermaFlagFree.lean)
- [`BGG.CategoryO.VermaFlagKernels`](../BGG/CategoryO/VermaFlagKernels.lean)
- [`BGG.CategoryO.VermaTruncation`](../BGG/CategoryO/VermaTruncation.lean)
- [`BGG.Center.Shapovalov`](../BGG/Center/Shapovalov.lean)
- [`BGG.Center.TransposeProjection`](../BGG/Center/TransposeProjection.lean)
- [`BGG.Enveloping.ContravariantForm`](../BGG/Enveloping/ContravariantForm.lean)
- [`BGG.Enveloping.ContravariantTensor`](../BGG/Enveloping/ContravariantTensor.lean)
- [`BGG.Examples.Sl2.Indecomposables`](../BGG/Examples/Sl2/Indecomposables.lean)
- [`BGG.Examples.Sl2.JordanExtension`](../BGG/Examples/Sl2/JordanExtension.lean)
- [`BGG.Examples.Sl2.OtherBlocks`](../BGG/Examples/Sl2/OtherBlocks.lean)
- [`BGG.Examples.Sl2.ProjectiveCasimir`](../BGG/Examples/Sl2/ProjectiveCasimir.lean)
- [`BGG.Examples.Sl2.ProjectiveLayers`](../BGG/Examples/Sl2/ProjectiveLayers.lean)
- [`BGG.Examples.Sl2.RegularBlock`](../BGG/Examples/Sl2/RegularBlock.lean)
- [`BGG.Examples.Sl2.SimpleExplicitForm`](../BGG/Examples/Sl2/SimpleExplicitForm.lean)
- [`BGG.Examples.Sl2.TensorProjectiveBlocks`](../BGG/Examples/Sl2/TensorProjectiveBlocks.lean)
- [`BGG.Examples.Sl2.VermaFlagCokernel`](../BGG/Examples/Sl2/VermaFlagCokernel.lean)
- [`BGG.Examples.TypeB2.IntegralBase`](../BGG/Examples/TypeB2/IntegralBase.lean)
- [`BGG.Jantzen.IntegralSubsystemLength`](../BGG/Jantzen/IntegralSubsystemLength.lean)
- [`BGG.Lie.ChevalleyExistence`](../BGG/Lie/ChevalleyExistence.lean)
- [`BGG.Verma.DirectTensorExtremes`](../BGG/Verma/DirectTensorExtremes.lean)
- [`BGG.Verma.DirectTensorFlag`](../BGG/Verma/DirectTensorFlag.lean)
- [`BGG.Verma.FiniteTensorMultiplicity`](../BGG/Verma/FiniteTensorMultiplicity.lean)
- [`BGG.Verma.HighestWeightContravariance`](../BGG/Verma/HighestWeightContravariance.lean)
- [`BGG.Verma.HighestWeightForm`](../BGG/Verma/HighestWeightForm.lean)
- [`BGG.Verma.NonintegralDominant`](../BGG/Verma/NonintegralDominant.lean)
- [`BGG.Verma.OrbitSimplicity`](../BGG/Verma/OrbitSimplicity.lean)
- [`BGG.Verma.ShapovalovForm`](../BGG/Verma/ShapovalovForm.lean)
- [`BGG.Verma.TensorIdentityNatural`](../BGG/Verma/TensorIdentityNatural.lean)
- [`BGG.Verma.UniversalWeightPairing`](../BGG/Verma/UniversalWeightPairing.lean)
- [`BGG.Weight.IntegralDotOrbit`](../BGG/Weight/IntegralDotOrbit.lean)
- [`BGG.Weight.IntegralOrbitComparison`](../BGG/Weight/IntegralOrbitComparison.lean)
- [`BGG.Weight.IntegralOrbitExtrema`](../BGG/Weight/IntegralOrbitExtrema.lean)
- [`BGG.Weight.IntegralRootBase`](../BGG/Weight/IntegralRootBase.lean)
- [`BGG.Weight.IntegralRoots`](../BGG/Weight/IntegralRoots.lean)
- [`BGG.Weight.IntegralSimpleSigns`](../BGG/Weight/IntegralSimpleSigns.lean)
- [`BGG.Weight.RootCoset`](../BGG/Weight/RootCoset.lean)
- [`BGG.Weight.RootCosetRhoShift`](../BGG/Weight/RootCosetRhoShift.lean)
- [`BGG.Weight.RootCosetStabilizer`](../BGG/Weight/RootCosetStabilizer.lean)
- [`BGG.Weight.RootCosetStabilizerTheorem`](../BGG/Weight/RootCosetStabilizerTheorem.lean)

</details>

<a id="guide-4"></a>

## [Chapter 4. Highest Weight Modules I](chapter-4.md)

Realizing the negative parts as rank-one free modules turns a nonzero map into multiplication by a nonzero element of a domain. Two nonzero maps agree up to a scalar on the simple socle, forcing them to be proportional on the whole module. Integral reflections then build embeddings, and individual examples reveal what this still leaves undecided about arbitrary submodules.

Several interfaces are useful here. A concrete map can be tested for injectivity, existence of a nonzero map is expressed by the embedding predicate, and a uniform Shapovalov element records a whole root wall. The two forms of the construction are reused separately in the determinant argument.

| Section | Mathematical step | Lean entry point |
| --- | --- | --- |
| 4.1 | [The simple socle of a Verma module](chapter-4.md#stmt-verma_socle) | [`BGG.Verma.exists_least_simple_submodule`](../BGG/Verma/Socle.lean#L56) |
| 4.2 | [Nonzero Verma maps are injective](chapter-4.md#stmt-verma_nonzero_maps_injective) | [`BGG.Verma.hom_injective`](../BGG/Verma/Hom.lean#L39) |
| 4.2 | [Uniqueness up to a scalar](chapter-4.md#stmt-hom_dimension) | [`BGG.Verma.finrank_hom_le_one`](../BGG/Verma/HomDimension.lean#L67) |
| 4.7 | [Embedding along an integral root](chapter-4.md#stmt-root_embedding) | [`BGG.Verma.reflected_embedding_iff`](../BGG/Verma/ReflectionDichotomy.lean#L32) |
| 4.9 | [Identifying the actual blocks](chapter-4.md#stmt-actual_blocks) | [`BGG.ExtOneBlockLinkage.linked_iff_central_and_coset`](../BGG/CategoryO/ExtOneBlockLinkage.lean#L72) |
| 4.12 | [A uniform Shapovalov element](chapter-4.md#stmt-uniform_element) | [`BGG.Verma.exists_normalized_shapovalov_element`](../BGG/Verma/ShapovalovElement.lean#L106) |
| 4.14 | [Infinitely many submodules in type D4](chapter-4.md#stmt-d4_counterexample) | [`BGG.Examples.TypeD4.Diagram.infinite_submodules_not_generated`](../BGG/Examples/TypeD4/InfiniteSubmodules.lean#L192) |

<details>
<summary>All 46 modules cited by Chapter 4</summary>

- [`BGG.CategoryO.AntidominantEndomorphism`](../BGG/CategoryO/AntidominantEndomorphism.lean)
- [`BGG.CategoryO.AntidominantProjectiveDuality`](../BGG/CategoryO/AntidominantProjectiveDuality.lean)
- [`BGG.CategoryO.BlockOrthogonality`](../BGG/CategoryO/BlockOrthogonality.lean)
- [`BGG.CategoryO.ExtOneBlockLinkage`](../BGG/CategoryO/ExtOneBlockLinkage.lean)
- [`BGG.CategoryO.ProjectiveSelfDualConverse`](../BGG/CategoryO/ProjectiveSelfDualConverse.lean)
- [`BGG.CategoryO.ProjectiveSocleSum`](../BGG/CategoryO/ProjectiveSocleSum.lean)
- [`BGG.CategoryO.StroppelSocle`](../BGG/CategoryO/StroppelSocle.lean)
- [`BGG.Enveloping.EssentialPrincipalIdeal`](../BGG/Enveloping/EssentialPrincipalIdeal.lean)
- [`BGG.Enveloping.NilpotentOre`](../BGG/Enveloping/NilpotentOre.lean)
- [`BGG.Enveloping.NoetherianIntersection`](../BGG/Enveloping/NoetherianIntersection.lean)
- [`BGG.Examples.Sl3.NonSimpleRootExample`](../BGG/Examples/Sl3/NonSimpleRootExample.lean)
- [`BGG.Examples.Sl3.PrincipalCharacters`](../BGG/Examples/Sl3/PrincipalCharacters.lean)
- [`BGG.Examples.Sl3.RankTwoProducts`](../BGG/Examples/Sl3/RankTwoProducts.lean)
- [`BGG.Examples.Sl3.RankTwoWall`](../BGG/Examples/Sl3/RankTwoWall.lean)
- [`BGG.Examples.Sl3.SingularBetaCharacters`](../BGG/Examples/Sl3/SingularBetaCharacters.lean)
- [`BGG.Examples.Sl3.SingularCharacters`](../BGG/Examples/Sl3/SingularCharacters.lean)
- [`BGG.Examples.Sl3.UniformGammaElement`](../BGG/Examples/Sl3/UniformGammaElement.lean)
- [`BGG.Examples.TypeD4.GeneratorActions`](../BGG/Examples/TypeD4/GeneratorActions.lean)
- [`BGG.Examples.TypeD4.InfiniteSubmodules`](../BGG/Examples/TypeD4/InfiniteSubmodules.lean)
- [`BGG.Verma.AntidominantIntegralFlag`](../BGG/Verma/AntidominantIntegralFlag.lean)
- [`BGG.Verma.DominantRootCoset`](../BGG/Verma/DominantRootCoset.lean)
- [`BGG.Verma.Hom`](../BGG/Verma/Hom.lean)
- [`BGG.Verma.HomDimension`](../BGG/Verma/HomDimension.lean)
- [`BGG.Verma.IntegralReflection`](../BGG/Verma/IntegralReflection.lean)
- [`BGG.Verma.IntegralRootEmbedding`](../BGG/Verma/IntegralRootEmbedding.lean)
- [`BGG.Verma.OrbitSimplicity`](../BGG/Verma/OrbitSimplicity.lean)
- [`BGG.Verma.RaisingMatrix`](../BGG/Verma/RaisingMatrix.lean)
- [`BGG.Verma.ReflectionDichotomy`](../BGG/Verma/ReflectionDichotomy.lean)
- [`BGG.Verma.ReflectionTransfer`](../BGG/Verma/ReflectionTransfer.lean)
- [`BGG.Verma.RootCosetSocle`](../BGG/Verma/RootCosetSocle.lean)
- [`BGG.Verma.RootEmbeddingDensity`](../BGG/Verma/RootEmbeddingDensity.lean)
- [`BGG.Verma.RootOrderEmbedding`](../BGG/Verma/RootOrderEmbedding.lean)
- [`BGG.Verma.RootWallDensity`](../BGG/Verma/RootWallDensity.lean)
- [`BGG.Verma.ShapovalovElement`](../BGG/Verma/ShapovalovElement.lean)
- [`BGG.Verma.ShapovalovElementExistence`](../BGG/Verma/ShapovalovElementExistence.lean)
- [`BGG.Verma.ShapovalovElementOrder`](../BGG/Verma/ShapovalovElementOrder.lean)
- [`BGG.Verma.ShapovalovElementPolynomial`](../BGG/Verma/ShapovalovElementPolynomial.lean)
- [`BGG.Verma.ShapovalovElementRootStep`](../BGG/Verma/ShapovalovElementRootStep.lean)
- [`BGG.Verma.ShapovalovElementTransfer`](../BGG/Verma/ShapovalovElementTransfer.lean)
- [`BGG.Verma.ShapovalovElementUniqueness`](../BGG/Verma/ShapovalovElementUniqueness.lean)
- [`BGG.Verma.ShiftedDominantEmbeddings`](../BGG/Verma/ShiftedDominantEmbeddings.lean)
- [`BGG.Verma.SimplicityCriterion`](../BGG/Verma/SimplicityCriterion.lean)
- [`BGG.Verma.Socle`](../BGG/Verma/Socle.lean)
- [`BGG.Verma.SocleIdentification`](../BGG/Verma/SocleIdentification.lean)
- [`BGG.Verma.VermaSubmoduleFiniteness`](../BGG/Verma/VermaSubmoduleFiniteness.lean)
- [`BGG.Weight.IntegralSimpleSigns`](../BGG/Weight/IntegralSimpleSigns.lean)

</details>

<a id="guide-5"></a>

## [Chapter 5. Highest Weight Modules II](chapter-5.md)

The BGG criterion identifies occurrence with a chain of integral reflections. Deforming the contravariant form refines that information. Its valuation measures a sum of dimensions, and the determinant turns the sum into a character identity. A multiplicity-one result from Chapter 7 identifies the final nonzero term.

The actual filtration consists of submodules obtained from the deformed lattice. Distinguish the sum over its positive terms from the characters of the successive quotients. The determinant has two derivations, one using the rank lost on each wall and the other using uniform singular elements. The type A examples test the limits of several stronger assertions.

| Section | Mathematical step | Lean entry point |
| --- | --- | --- |
| 5.1 | [The BGG theorem](chapter-5.md#stmt-bgg_criterion) | [`BGG.Verma.embeds_iff_strongLinkage`](../BGG/Verma/BGGNecessity.lean#L118) |
| 5.3 | [The Jantzen sum formula](chapter-5.md#stmt-jantzen_sum) | [`BGG.Jantzen.Deformation.actual_character_sum`](../BGG/Jantzen/ActualCharacterSum.lean#L83) |
| 5.3 | [Last layer and exact length](chapter-5.md#stmt-jantzen_length) | [`BGG.Jantzen.Deformation.terminal_eq_socle`](../BGG/Jantzen/TerminalSocle.lean#L76) |
| 5.8 | [The Shapovalov determinant formula](chapter-5.md#stmt-shap_formula) | [`BGG.Center.shapovalovDeterminant_formula`](../BGG/Center/ShapovalovDeterminantFormula.lean#L23) |
| 5.9 | [Divisibility from the kernel on a wall](chapter-5.md#stmt-kernel_wall_power) | [`BGG.Center.rootWallPolynomial_pow_dvd_shapovalovDeterminant`](../BGG/Center/RootWallDivisibility.lean#L120) |
| 5.9 | [Divisibility from uniform elements](chapter-5.md#stmt-uniform_wall_power) | [`BGG.Verma.root_wall_power_via_uniform_element`](../BGG/Verma/UniformWallCongruence.lean#L87) |
| 5.9 | [The sharp off-diagonal estimate](chapter-5.md#stmt-sharp_degree) | [`BGG.Center.shapovalov_twice_degree_eq_iff`](../BGG/Center/ShapovalovDiagonalDegree.lean#L85) |

<details>
<summary>All 51 modules cited by Chapter 5</summary>

- [`BGG.CategoryO.DominantMultiplicityLift`](../BGG/CategoryO/DominantMultiplicityLift.lean)
- [`BGG.Center.LeftCartanCoefficient`](../BGG/Center/LeftCartanCoefficient.lean)
- [`BGG.Center.QuadraticSlope`](../BGG/Center/QuadraticSlope.lean)
- [`BGG.Center.RootWallDivisibility`](../BGG/Center/RootWallDivisibility.lean)
- [`BGG.Center.RootWallFactors`](../BGG/Center/RootWallFactors.lean)
- [`BGG.Center.RootWallMatrixOrder`](../BGG/Center/RootWallMatrixOrder.lean)
- [`BGG.Center.RootWallPolynomial`](../BGG/Center/RootWallPolynomial.lean)
- [`BGG.Center.ShapovalovDegree`](../BGG/Center/ShapovalovDegree.lean)
- [`BGG.Center.ShapovalovDeterminantDegree`](../BGG/Center/ShapovalovDeterminantDegree.lean)
- [`BGG.Center.ShapovalovDeterminantFormula`](../BGG/Center/ShapovalovDeterminantFormula.lean)
- [`BGG.Center.ShapovalovDiagonalDegree`](../BGG/Center/ShapovalovDiagonalDegree.lean)
- [`BGG.Center.ShapovalovFactorProduct`](../BGG/Center/ShapovalovFactorProduct.lean)
- [`BGG.Center.ShapovalovStrictDegree`](../BGG/Center/ShapovalovStrictDegree.lean)
- [`BGG.Center.ShapovalovUniformFormula`](../BGG/Center/ShapovalovUniformFormula.lean)
- [`BGG.Examples.Sl3.JantzenLayerTable`](../BGG/Examples/Sl3/JantzenLayerTable.lean)
- [`BGG.Examples.Sl3.JantzenLoewy`](../BGG/Examples/Sl3/JantzenLoewy.lean)
- [`BGG.Examples.Sl3.JantzenSemisimple`](../BGG/Examples/Sl3/JantzenSemisimple.lean)
- [`BGG.Examples.Sl3.NegativeGammaBasis`](../BGG/Examples/Sl3/NegativeGammaBasis.lean)
- [`BGG.Examples.Sl3.OffDiagonalDegree`](../BGG/Examples/Sl3/OffDiagonalDegree.lean)
- [`BGG.Examples.Sl3.PrincipalCharacters`](../BGG/Examples/Sl3/PrincipalCharacters.lean)
- [`BGG.Examples.Sl3.UniversalShapovalovExample`](../BGG/Examples/Sl3/UniversalShapovalovExample.lean)
- [`BGG.Examples.Sl4.Counterexample`](../BGG/Examples/Sl4/Counterexample.lean)
- [`BGG.Examples.Sl4.MultiplicityConverse`](../BGG/Examples/Sl4/MultiplicityConverse.lean)
- [`BGG.Jantzen.ActualCharacterSum`](../BGG/Jantzen/ActualCharacterSum.lean)
- [`BGG.Jantzen.ActualFiltration`](../BGG/Jantzen/ActualFiltration.lean)
- [`BGG.Jantzen.ArbitraryLength`](../BGG/Jantzen/ArbitraryLength.lean)
- [`BGG.Jantzen.ArbitrarySocleMultiplicity`](../BGG/Jantzen/ArbitrarySocleMultiplicity.lean)
- [`BGG.Jantzen.DeformationFormReduction`](../BGG/Jantzen/DeformationFormReduction.lean)
- [`BGG.Jantzen.GlobalLayerForms`](../BGG/Jantzen/GlobalLayerForms.lean)
- [`BGG.Jantzen.IntegralSubsystemLength`](../BGG/Jantzen/IntegralSubsystemLength.lean)
- [`BGG.Jantzen.LengthLayers`](../BGG/Jantzen/LengthLayers.lean)
- [`BGG.Jantzen.NoGap`](../BGG/Jantzen/NoGap.lean)
- [`BGG.Jantzen.PIDFiltration`](../BGG/Jantzen/PIDFiltration.lean)
- [`BGG.Jantzen.PIDLayerForms`](../BGG/Jantzen/PIDLayerForms.lean)
- [`BGG.Jantzen.ParameterSquareCentral`](../BGG/Jantzen/ParameterSquareCentral.lean)
- [`BGG.Jantzen.PlateauLift`](../BGG/Jantzen/PlateauLift.lean)
- [`BGG.Jantzen.RootValuation`](../BGG/Jantzen/RootValuation.lean)
- [`BGG.Jantzen.SmithFiltration`](../BGG/Jantzen/SmithFiltration.lean)
- [`BGG.Jantzen.TerminalSocle`](../BGG/Jantzen/TerminalSocle.lean)
- [`BGG.Jantzen.Theorem`](../BGG/Jantzen/Theorem.lean)
- [`BGG.Verma.BGGNecessity`](../BGG/Verma/BGGNecessity.lean)
- [`BGG.Verma.GeneralStrongLinkage`](../BGG/Verma/GeneralStrongLinkage.lean)
- [`BGG.Verma.MultiplicityFreeMaximal`](../BGG/Verma/MultiplicityFreeMaximal.lean)
- [`BGG.Verma.PartitionDegree`](../BGG/Verma/PartitionDegree.lean)
- [`BGG.Verma.RootWallGramKernel`](../BGG/Verma/RootWallGramKernel.lean)
- [`BGG.Verma.ShapovalovMatrix`](../BGG/Verma/ShapovalovMatrix.lean)
- [`BGG.Verma.StrongLinkage`](../BGG/Verma/StrongLinkage.lean)
- [`BGG.Verma.UniformWallCongruence`](../BGG/Verma/UniformWallCongruence.lean)
- [`BGG.Verma.UniformWallWord`](../BGG/Verma/UniformWallWord.lean)
- [`BGG.Weight.DominantDotBruhat`](../BGG/Weight/DominantDotBruhat.lean)
- [`BGG.Weight.DotBruhat`](../BGG/Weight/DotBruhat.lean)

</details>

<a id="guide-6"></a>

## [Chapter 6. Extensions and Resolutions](chapter-6.md)

The weak resolution has the correct standard factors in each degree. Vanishing of first extensions at equal Weyl length splits its terms. Restriction then gives free modules over the negative part, while dualizing gives an acyclic coresolution for a standard source. These two uses of the same sequence explain the cohomology and dimension formulas.

The files separate the complex from the choice of splittings. ResolutionMaps works with actual components of differentials, while the abelian-category declarations use native Ext and projective dimension. Vanishing is often expressed by Subsingleton. The two sides of the comparison with nilradical cohomology carry genuine weight-space data.

| Section | Mathematical step | Lean entry point |
| --- | --- | --- |
| 6.2 | [The weak BGG resolution](chapter-6.md#stmt-weak_bgg) | [`BGG.Verma.WeakBGGRegularSplitting.exists_regularFlag`](../BGG/Verma/WeakBGGRegularSplitting.lean#L29) |
| 6.5 | [The BGG resolution](chapter-6.md#stmt-bgg_exact) | [`BGG.Verma.ResolutionMaps.canonical_resolves`](../BGG/Verma/SignedResolution.lean#L40) |
| 6.6 | [Bott’s theorem](chapter-6.md#stmt-bott_theorem) | [`BGG.Verma.BottPositiveCohomologyCartan.eigenbasis_lie`](../BGG/Verma/BottPositiveCohomologyCartan.lean#L153) |
| 6.8 | [Uniqueness up to vertex scalars](chapter-6.md#stmt-bgg_uniqueness) | [`BGG.Verma.ResolutionMaps.resolves_iff_cover_conditions`](../BGG/Verma/SignedResolution.lean#L60) |
| 6.9 | [Dimensions of a regular integral block](chapter-6.md#stmt-pd_regular) | [`BGG.BlockDimensions.orbit_dimensions`](../BGG/CategoryO/BlockDimensions.lean#L33) |
| 6.13 | [The Ext criterion for a standard filtration](chapter-6.md#stmt-flag_ext_test) | [`BGG.StandardFiltrationCriterion.standardFiltration_criterion`](../BGG/CategoryO/StandardFiltrationCriterion.lean#L136) |
| 6.15 | [Positive nilradical cohomology](chapter-6.md#stmt-verma_positive_cohomology) | [`BGG.VermaExtPositiveCohomology.extEquiv`](../BGG/CategoryO/VermaExtPositiveCohomology.lean#L185) |

<details>
<summary>All 80 modules cited by Chapter 6</summary>

- [`BGG.CategoryO.ArbitraryPositiveVanishing`](../BGG/CategoryO/ArbitraryPositiveVanishing.lean)
- [`BGG.CategoryO.ArbitraryVermaExtBounds`](../BGG/CategoryO/ArbitraryVermaExtBounds.lean)
- [`BGG.CategoryO.BGGSelfExtShift`](../BGG/CategoryO/BGGSelfExtShift.lean)
- [`BGG.CategoryO.BGGVermaDimension`](../BGG/CategoryO/BGGVermaDimension.lean)
- [`BGG.CategoryO.BlockDimensions`](../BGG/CategoryO/BlockDimensions.lean)
- [`BGG.CategoryO.DominantExtConcentration`](../BGG/CategoryO/DominantExtConcentration.lean)
- [`BGG.CategoryO.DominantSimpleSelfExt`](../BGG/CategoryO/DominantSimpleSelfExt.lean)
- [`BGG.CategoryO.ExtEuler`](../BGG/CategoryO/ExtEuler.lean)
- [`BGG.CategoryO.ExtFinite`](../BGG/CategoryO/ExtFinite.lean)
- [`BGG.CategoryO.IntegralBlockGlobalDimension`](../BGG/CategoryO/IntegralBlockGlobalDimension.lean)
- [`BGG.CategoryO.RegularLinkageDistance`](../BGG/CategoryO/RegularLinkageDistance.lean)
- [`BGG.CategoryO.RegularProjectiveDimension`](../BGG/CategoryO/RegularProjectiveDimension.lean)
- [`BGG.CategoryO.RegularSimpleProjectiveDimension`](../BGG/CategoryO/RegularSimpleProjectiveDimension.lean)
- [`BGG.CategoryO.RelativeAmbientCohomology`](../BGG/CategoryO/RelativeAmbientCohomology.lean)
- [`BGG.CategoryO.RelativeAmbientExt`](../BGG/CategoryO/RelativeAmbientExt.lean)
- [`BGG.CategoryO.StandardFiltrationCriterion`](../BGG/CategoryO/StandardFiltrationCriterion.lean)
- [`BGG.CategoryO.StandardFiltrationCriterionExt`](../BGG/CategoryO/StandardFiltrationCriterionExt.lean)
- [`BGG.CategoryO.StandardFiltrationDualExt`](../BGG/CategoryO/StandardFiltrationDualExt.lean)
- [`BGG.CategoryO.StandardFiltrationHigherExt`](../BGG/CategoryO/StandardFiltrationHigherExt.lean)
- [`BGG.CategoryO.StrongLinkageDistance`](../BGG/CategoryO/StrongLinkageDistance.lean)
- [`BGG.CategoryO.VermaEulerCharacter`](../BGG/CategoryO/VermaEulerCharacter.lean)
- [`BGG.CategoryO.VermaEulerExpansion`](../BGG/CategoryO/VermaEulerExpansion.lean)
- [`BGG.CategoryO.VermaExtDominantCohomology`](../BGG/CategoryO/VermaExtDominantCohomology.lean)
- [`BGG.CategoryO.VermaExtPositiveCohomology`](../BGG/CategoryO/VermaExtPositiveCohomology.lean)
- [`BGG.CategoryO.VermaExtPositiveNaturality`](../BGG/CategoryO/VermaExtPositiveNaturality.lean)
- [`BGG.CategoryO.VermaExtensionBruhat`](../BGG/CategoryO/VermaExtensionBruhat.lean)
- [`BGG.CategoryO.VermaExtensionLinkage`](../BGG/CategoryO/VermaExtensionLinkage.lean)
- [`BGG.CategoryO.VermaFiniteProjectiveDimension`](../BGG/CategoryO/VermaFiniteProjectiveDimension.lean)
- [`BGG.CategoryO.VermaHigherExtBounds`](../BGG/CategoryO/VermaHigherExtBounds.lean)
- [`BGG.CategoryO.VermaSimpleHigherExtBounds`](../BGG/CategoryO/VermaSimpleHigherExtBounds.lean)
- [`BGG.Examples.Sl3.ExteriorWeightTable`](../BGG/Examples/Sl3/ExteriorWeightTable.lean)
- [`BGG.Examples.Sl3.ExteriorWeylTable`](../BGG/Examples/Sl3/ExteriorWeylTable.lean)
- [`BGG.Examples.Sl4.ExtraPrimitive`](../BGG/Examples/Sl4/ExtraPrimitive.lean)
- [`BGG.Examples.Sl4.SingularRadical`](../BGG/Examples/Sl4/SingularRadical.lean)
- [`BGG.Lie.CEFreeChain`](../BGG/Lie/CEFreeChain.lean)
- [`BGG.Lie.CEFreeExactness`](../BGG/Lie/CEFreeExactness.lean)
- [`BGG.Lie.CEPBWBoundarySymbol`](../BGG/Lie/CEPBWBoundarySymbol.lean)
- [`BGG.Lie.PolynomialKoszulActiveContraction`](../BGG/Lie/PolynomialKoszulActiveContraction.lean)
- [`BGG.Verma.BGGCharacterEuler`](../BGG/Verma/BGGCharacterEuler.lean)
- [`BGG.Verma.BottNegativeCohomology`](../BGG/Verma/BottNegativeCohomology.lean)
- [`BGG.Verma.BottNegativeCohomologyCartan`](../BGG/Verma/BottNegativeCohomologyCartan.lean)
- [`BGG.Verma.BottNegativeExt`](../BGG/Verma/BottNegativeExt.lean)
- [`BGG.Verma.BottNegativeHom`](../BGG/Verma/BottNegativeHom.lean)
- [`BGG.Verma.BottNegativeResolution`](../BGG/Verma/BottNegativeResolution.lean)
- [`BGG.Verma.BottNegativeSimple`](../BGG/Verma/BottNegativeSimple.lean)
- [`BGG.Verma.BottPositiveCohomology`](../BGG/Verma/BottPositiveCohomology.lean)
- [`BGG.Verma.BottPositiveCohomologyCartan`](../BGG/Verma/BottPositiveCohomologyCartan.lean)
- [`BGG.Verma.GabberJoseph`](../BGG/Verma/GabberJoseph.lean)
- [`BGG.Verma.NormalizedVermaMaps`](../BGG/Verma/NormalizedVermaMaps.lean)
- [`BGG.Verma.ParabolicRadical`](../BGG/Verma/ParabolicRadical.lean)
- [`BGG.Verma.RealResolutionSigns`](../BGG/Verma/RealResolutionSigns.lean)
- [`BGG.Verma.ResolutionComparison`](../BGG/Verma/ResolutionComparison.lean)
- [`BGG.Verma.ResolutionCovers`](../BGG/Verma/ResolutionCovers.lean)
- [`BGG.Verma.ResolutionEdges`](../BGG/Verma/ResolutionEdges.lean)
- [`BGG.Verma.ResolutionEntries`](../BGG/Verma/ResolutionEntries.lean)
- [`BGG.Verma.ResolutionSquare`](../BGG/Verma/ResolutionSquare.lean)
- [`BGG.Verma.SignedResolution`](../BGG/Verma/SignedResolution.lean)
- [`BGG.Verma.WeakBGGAugmentation`](../BGG/Verma/WeakBGGAugmentation.lean)
- [`BGG.Verma.WeakBGGCanonicalBiproduct`](../BGG/Verma/WeakBGGCanonicalBiproduct.lean)
- [`BGG.Verma.WeakBGGExteriorZero`](../BGG/Verma/WeakBGGExteriorZero.lean)
- [`BGG.Verma.WeakBGGExtremalTensorWeight`](../BGG/Verma/WeakBGGExtremalTensorWeight.lean)
- [`BGG.Verma.WeakBGGNegativeFree`](../BGG/Verma/WeakBGGNegativeFree.lean)
- [`BGG.Verma.WeakBGGPrincipalResolution`](../BGG/Verma/WeakBGGPrincipalResolution.lean)
- [`BGG.Verma.WeakBGGRegularResolution`](../BGG/Verma/WeakBGGRegularResolution.lean)
- [`BGG.Verma.WeakBGGRegularSplitting`](../BGG/Verma/WeakBGGRegularSplitting.lean)
- [`BGG.Verma.WeakBGGRelativeBoundary`](../BGG/Verma/WeakBGGRelativeBoundary.lean)
- [`BGG.Verma.WeakBGGRelativeChain`](../BGG/Verma/WeakBGGRelativeChain.lean)
- [`BGG.Verma.WeakBGGRelativeExactness`](../BGG/Verma/WeakBGGRelativeExactness.lean)
- [`BGG.Verma.WeakBGGRelativePBW`](../BGG/Verma/WeakBGGRelativePBW.lean)
- [`BGG.Verma.WeakBGGSquareSigns`](../BGG/Verma/WeakBGGSquareSigns.lean)
- [`BGG.Verma.WeakBGGTensorMultiplicity`](../BGG/Verma/WeakBGGTensorMultiplicity.lean)
- [`BGG.Verma.WeakBGGTermBounds`](../BGG/Verma/WeakBGGTermBounds.lean)
- [`BGG.Verma.WeakBGGTermCategoryO`](../BGG/Verma/WeakBGGTermCategoryO.lean)
- [`BGG.Verma.WeakBGGTermPBW`](../BGG/Verma/WeakBGGTermPBW.lean)
- [`BGG.Verma.WeakBGGTerms`](../BGG/Verma/WeakBGGTerms.lean)
- [`BGG.Verma.WeakBGGTopTerm`](../BGG/Verma/WeakBGGTopTerm.lean)
- [`BGG.Weight.ExteriorRootWeights`](../BGG/Weight/ExteriorRootWeights.lean)
- [`BGG.Weight.WeylBruhatGlobalPropagation`](../BGG/Weight/WeylBruhatGlobalPropagation.lean)
- [`BGG.Weight.WeylBruhatSigns`](../BGG/Weight/WeylBruhatSigns.lean)
- [`BGG.Weight.WeylBruhatSquareTransport`](../BGG/Weight/WeylBruhatSquareTransport.lean)

</details>

<a id="guide-7"></a>

## [Chapter 7. Translation Functors](chapter-7.md)

An extremal weight is singled out by a distance argument in a rational root space. This controls translated standards. A simple survives exactly on the required side of each collapsed wall. Adjunction converts that test into a projective-cover calculation. Iterating crossings proves self-duality even for nonintegral antidominant labels.

Keep track of the domain of each functor. The global version projects first, the central version acts on a fixed generalized character, and the joint version also remembers the root-lattice coset. The transitivity files distinguish equality of characters from natural isomorphism. The last theorem uses the integral Weyl group of the particular weight.

| Section | Mathematical step | Lean entry point |
| --- | --- | --- |
| 7.1 | [Compatible parameters and translation](chapter-7.md#stmt-translation) | [`BGG.TranslationFunctors.translation`](../BGG/CategoryO/TranslationFunctors.lean#L129) |
| 7.2 | [Biadjunction and higher Ext](chapter-7.md#stmt-translation_adjunction) | [`BGG.TranslationOnCategory.extEquiv`](../BGG/CategoryO/TranslationOnCategory.lean#L65) |
| 7.6 | [Translating standards and costandards](chapter-7.md#stmt-translated_standards) | [`BGG.TranslationRootCosetVerma.translated_verma`](../BGG/CategoryO/TranslationRootCosetVerma.lean#L43) |
| 7.9 | [Survival and the upper closure](chapter-7.md#stmt-upper_survival) | [`BGG.TranslationRootCosetUpperClosure.nonzero_iff_upperWalls`](../BGG/CategoryO/TranslationRootCosetUpperClosure.lean#L139) |
| 7.12 | [The multiplicity-one reverse flag](chapter-7.md#stmt-reverse_flag) | [`BGG.TranslationFiber.reverse_coset_character`](../BGG/CategoryO/TranslationCosetFormula.lean#L105) |
| 7.15 | [Independence of the point on the wall](chapter-7.md#stmt-wall_independence) | [`BGG.TranslationComposition.wall_independence`](../BGG/CategoryO/TranslationWallIndependence.lean#L97) |
| 7.16 | [The self-dual projective covers](chapter-7.md#stmt-self_dual_cover) | [`BGG.TranslationRootCosetSingleWall.projective_self_dual_iff`](../BGG/CategoryO/TranslationRootCosetSelfDual.lean#L119) |

<details>
<summary>All 88 modules cited by Chapter 7</summary>

- [`BGG.CategoryO.CentralCosetGlue`](../BGG/CategoryO/CentralCosetGlue.lean)
- [`BGG.CategoryO.DominantWallWord`](../BGG/CategoryO/DominantWallWord.lean)
- [`BGG.CategoryO.JointBasisTranslation`](../BGG/CategoryO/JointBasisTranslation.lean)
- [`BGG.CategoryO.JointCharacterFibers`](../BGG/CategoryO/JointCharacterFibers.lean)
- [`BGG.CategoryO.JointTranslation`](../BGG/CategoryO/JointTranslation.lean)
- [`BGG.CategoryO.JointWallIndependence`](../BGG/CategoryO/JointWallIndependence.lean)
- [`BGG.CategoryO.JointWeightExpansion`](../BGG/CategoryO/JointWeightExpansion.lean)
- [`BGG.CategoryO.TensorCategoryAdjunction`](../BGG/CategoryO/TensorCategoryAdjunction.lean)
- [`BGG.CategoryO.TranslationAdjunction`](../BGG/CategoryO/TranslationAdjunction.lean)
- [`BGG.CategoryO.TranslationBottomLayers`](../BGG/CategoryO/TranslationBottomLayers.lean)
- [`BGG.CategoryO.TranslationCharacterTest`](../BGG/CategoryO/TranslationCharacterTest.lean)
- [`BGG.CategoryO.TranslationCosetFormula`](../BGG/CategoryO/TranslationCosetFormula.lean)
- [`BGG.CategoryO.TranslationDuality`](../BGG/CategoryO/TranslationDuality.lean)
- [`BGG.CategoryO.TranslationFiberIndex`](../BGG/CategoryO/TranslationFiberIndex.lean)
- [`BGG.CategoryO.TranslationFunctors`](../BGG/CategoryO/TranslationFunctors.lean)
- [`BGG.CategoryO.TranslationGrothendieck`](../BGG/CategoryO/TranslationGrothendieck.lean)
- [`BGG.CategoryO.TranslationHomological`](../BGG/CategoryO/TranslationHomological.lean)
- [`BGG.CategoryO.TranslationIntegralFacet`](../BGG/CategoryO/TranslationIntegralFacet.lean)
- [`BGG.CategoryO.TranslationLargeShift`](../BGG/CategoryO/TranslationLargeShift.lean)
- [`BGG.CategoryO.TranslationLinkage`](../BGG/CategoryO/TranslationLinkage.lean)
- [`BGG.CategoryO.TranslationLocalComparison`](../BGG/CategoryO/TranslationLocalComparison.lean)
- [`BGG.CategoryO.TranslationLongestFlag`](../BGG/CategoryO/TranslationLongestFlag.lean)
- [`BGG.CategoryO.TranslationNaturalTransitivity`](../BGG/CategoryO/TranslationNaturalTransitivity.lean)
- [`BGG.CategoryO.TranslationNestedFaces`](../BGG/CategoryO/TranslationNestedFaces.lean)
- [`BGG.CategoryO.TranslationOnCategory`](../BGG/CategoryO/TranslationOnCategory.lean)
- [`BGG.CategoryO.TranslationProjectiveNonzero`](../BGG/CategoryO/TranslationProjectiveNonzero.lean)
- [`BGG.CategoryO.TranslationReturnCharacter`](../BGG/CategoryO/TranslationReturnCharacter.lean)
- [`BGG.CategoryO.TranslationRootCosetAntidominantFlag`](../BGG/CategoryO/TranslationRootCosetAntidominantFlag.lean)
- [`BGG.CategoryO.TranslationRootCosetAntidominantMultiplicity`](../BGG/CategoryO/TranslationRootCosetAntidominantMultiplicity.lean)
- [`BGG.CategoryO.TranslationRootCosetBlock`](../BGG/CategoryO/TranslationRootCosetBlock.lean)
- [`BGG.CategoryO.TranslationRootCosetCharacters`](../BGG/CategoryO/TranslationRootCosetCharacters.lean)
- [`BGG.CategoryO.TranslationRootCosetCompatibleWall`](../BGG/CategoryO/TranslationRootCosetCompatibleWall.lean)
- [`BGG.CategoryO.TranslationRootCosetDominant`](../BGG/CategoryO/TranslationRootCosetDominant.lean)
- [`BGG.CategoryO.TranslationRootCosetEquivalence`](../BGG/CategoryO/TranslationRootCosetEquivalence.lean)
- [`BGG.CategoryO.TranslationRootCosetFacet`](../BGG/CategoryO/TranslationRootCosetFacet.lean)
- [`BGG.CategoryO.TranslationRootCosetFiberUniqueness`](../BGG/CategoryO/TranslationRootCosetFiberUniqueness.lean)
- [`BGG.CategoryO.TranslationRootCosetFlag`](../BGG/CategoryO/TranslationRootCosetFlag.lean)
- [`BGG.CategoryO.TranslationRootCosetHeadSocle`](../BGG/CategoryO/TranslationRootCosetHeadSocle.lean)
- [`BGG.CategoryO.TranslationRootCosetLongest`](../BGG/CategoryO/TranslationRootCosetLongest.lean)
- [`BGG.CategoryO.TranslationRootCosetProjective`](../BGG/CategoryO/TranslationRootCosetProjective.lean)
- [`BGG.CategoryO.TranslationRootCosetRadicalExt`](../BGG/CategoryO/TranslationRootCosetRadicalExt.lean)
- [`BGG.CategoryO.TranslationRootCosetSelfDual`](../BGG/CategoryO/TranslationRootCosetSelfDual.lean)
- [`BGG.CategoryO.TranslationRootCosetSingleWall`](../BGG/CategoryO/TranslationRootCosetSingleWall.lean)
- [`BGG.CategoryO.TranslationRootCosetSurvival`](../BGG/CategoryO/TranslationRootCosetSurvival.lean)
- [`BGG.CategoryO.TranslationRootCosetUpperClosure`](../BGG/CategoryO/TranslationRootCosetUpperClosure.lean)
- [`BGG.CategoryO.TranslationRootCosetVerma`](../BGG/CategoryO/TranslationRootCosetVerma.lean)
- [`BGG.CategoryO.TranslationRootCosetWallAction`](../BGG/CategoryO/TranslationRootCosetWallAction.lean)
- [`BGG.CategoryO.TranslationRootCosetWallChain`](../BGG/CategoryO/TranslationRootCosetWallChain.lean)
- [`BGG.CategoryO.TranslationRootCosetWallChainSplit`](../BGG/CategoryO/TranslationRootCosetWallChainSplit.lean)
- [`BGG.CategoryO.TranslationRootCosetWallChainStart`](../BGG/CategoryO/TranslationRootCosetWallChainStart.lean)
- [`BGG.CategoryO.TranslationRootCosetWallInvariance`](../BGG/CategoryO/TranslationRootCosetWallInvariance.lean)
- [`BGG.CategoryO.TranslationRootCosetWallMultiplicity`](../BGG/CategoryO/TranslationRootCosetWallMultiplicity.lean)
- [`BGG.CategoryO.TranslationRootCosetWallVerma`](../BGG/CategoryO/TranslationRootCosetWallVerma.lean)
- [`BGG.CategoryO.TranslationShuffling`](../BGG/CategoryO/TranslationShuffling.lean)
- [`BGG.CategoryO.TranslationSimple`](../BGG/CategoryO/TranslationSimple.lean)
- [`BGG.CategoryO.TranslationSimpleWallCrossing`](../BGG/CategoryO/TranslationSimpleWallCrossing.lean)
- [`BGG.CategoryO.TranslationSingleWall`](../BGG/CategoryO/TranslationSingleWall.lean)
- [`BGG.CategoryO.TranslationSurvivingMultiplicity`](../BGG/CategoryO/TranslationSurvivingMultiplicity.lean)
- [`BGG.CategoryO.TranslationTransitivity`](../BGG/CategoryO/TranslationTransitivity.lean)
- [`BGG.CategoryO.TranslationVermaDetection`](../BGG/CategoryO/TranslationVermaDetection.lean)
- [`BGG.CategoryO.TranslationWallBound`](../BGG/CategoryO/TranslationWallBound.lean)
- [`BGG.CategoryO.TranslationWallExt`](../BGG/CategoryO/TranslationWallExt.lean)
- [`BGG.CategoryO.TranslationWallIndependence`](../BGG/CategoryO/TranslationWallIndependence.lean)
- [`BGG.CategoryO.TranslationWallVanish`](../BGG/CategoryO/TranslationWallVanish.lean)
- [`BGG.CategoryO.TranslationWallWord`](../BGG/CategoryO/TranslationWallWord.lean)
- [`BGG.CategoryO.WallCrossingSimpleSupport`](../BGG/CategoryO/WallCrossingSimpleSupport.lean)
- [`BGG.Examples.Sl2.IntegralPartSum`](../BGG/Examples/Sl2/IntegralPartSum.lean)
- [`BGG.Examples.Sl2.ShufflingTable`](../BGG/Examples/Sl2/ShufflingTable.lean)
- [`BGG.Examples.Sl2.TranslationFromWall`](../BGG/Examples/Sl2/TranslationFromWall.lean)
- [`BGG.Examples.Sl2.TranslationKillsUpper`](../BGG/Examples/Sl2/TranslationKillsUpper.lean)
- [`BGG.Examples.Sl2.TranslationToWall`](../BGG/Examples/Sl2/TranslationToWall.lean)
- [`BGG.Examples.Sl3.DominantWallWord`](../BGG/Examples/Sl3/DominantWallWord.lean)
- [`BGG.Examples.Sl3.PrincipalCharacters`](../BGG/Examples/Sl3/PrincipalCharacters.lean)
- [`BGG.Examples.Sl3.SingularBetaCharacters`](../BGG/Examples/Sl3/SingularBetaCharacters.lean)
- [`BGG.Examples.Sl3.SingularVermaChain`](../BGG/Examples/Sl3/SingularVermaChain.lean)
- [`BGG.Examples.Sl3.WallWordProjectives`](../BGG/Examples/Sl3/WallWordProjectives.lean)
- [`BGG.Examples.Sl4.FacetOrder`](../BGG/Examples/Sl4/FacetOrder.lean)
- [`BGG.Verma.FiniteSimpleRationalNorm`](../BGG/Verma/FiniteSimpleRationalNorm.lean)
- [`BGG.Weight.FacetChambers`](../BGG/Weight/FacetChambers.lean)
- [`BGG.Weight.FacetSigns`](../BGG/Weight/FacetSigns.lean)
- [`BGG.Weight.FacetTopology`](../BGG/Weight/FacetTopology.lean)
- [`BGG.Weight.IntegralFacetFixed`](../BGG/Weight/IntegralFacetFixed.lean)
- [`BGG.Weight.IntegralPartAddition`](../BGG/Weight/IntegralPartAddition.lean)
- [`BGG.Weight.IntegralPartDot`](../BGG/Weight/IntegralPartDot.lean)
- [`BGG.Weight.RootCosetIntegralPart`](../BGG/Weight/RootCosetIntegralPart.lean)
- [`BGG.Weight.RootCosetRationalPart`](../BGG/Weight/RootCosetRationalPart.lean)
- [`BGG.Weight.RootCosetSubsystemDistance`](../BGG/Weight/RootCosetSubsystemDistance.lean)
- [`BGG.Weight.WeylChamberAction`](../BGG/Weight/WeylChamberAction.lean)

</details>

<a id="guide-a"></a>

## [Appendix A. Ordered words and the PBW theorem](appendix-a.md)

Follow the exchange rules, the Jacobi ambiguity and the representation on ordered words.

| Section | Mathematical step | Lean entry point |
| --- | --- | --- |
| A.1 | [Ordering an exchange](appendix-a.md#stmt-exchange_order) | [`BGG.PBW.wordOrder_wf`](../BGG/Enveloping/PBW/NormalForm.lean#L42) |
| A.2 | [Resolving overlapping reductions](appendix-a.md#stmt-critical_pairs) | [`BGG.PBW.overlap_diamond`](../BGG/Enveloping/PBW/Confluence.lean#L58) |
| A.3 | [The inverse on ordered words](appendix-a.md#stmt-normal_form_inverse) | [`BGG.PBW.normalFormFromEnveloping_leftInverse`](../BGG/Enveloping/PBW/Basis.lean#L49) |
| A.4 | [Leading terms of products](appendix-a.md#stmt-leading_product) | [`BGG.PBW.polynomialCoordinates_mul_top_coefficient`](../BGG/Enveloping/FiltrationMultiplication.lean#L39) |

<details>
<summary>All 13 modules cited by Appendix A</summary>

- [`BGG.Enveloping.FiltrationMultiplication`](../BGG/Enveloping/FiltrationMultiplication.lean)
- [`BGG.Enveloping.LeadingNoetherian`](../BGG/Enveloping/LeadingNoetherian.lean)
- [`BGG.Enveloping.NoetherianIntersection`](../BGG/Enveloping/NoetherianIntersection.lean)
- [`BGG.Enveloping.PBW.Basis`](../BGG/Enveloping/PBW/Basis.lean)
- [`BGG.Enveloping.PBW.BasisConstruction`](../BGG/Enveloping/PBW/BasisConstruction.lean)
- [`BGG.Enveloping.PBW.Blocks`](../BGG/Enveloping/PBW/Blocks.lean)
- [`BGG.Enveloping.PBW.Confluence`](../BGG/Enveloping/PBW/Confluence.lean)
- [`BGG.Enveloping.PBW.Context`](../BGG/Enveloping/PBW/Context.lean)
- [`BGG.Enveloping.PBW.Disjoint`](../BGG/Enveloping/PBW/Disjoint.lean)
- [`BGG.Enveloping.PBW.LeadingMultiplication`](../BGG/Enveloping/PBW/LeadingMultiplication.lean)
- [`BGG.Enveloping.PBW.NormalForm`](../BGG/Enveloping/PBW/NormalForm.lean)
- [`BGG.Enveloping.PBW.RedexCompare`](../BGG/Enveloping/PBW/RedexCompare.lean)
- [`BGG.Enveloping.Triangular`](../BGG/Enveloping/Triangular.lean)

</details>

<a id="guide-b"></a>

## [Appendix B. Finite representations and invariant polynomials](appendix-b.md)

From coroot diagonalization and trace lifts to divided differences and free invariants.

| Section | Mathematical step | Lean entry point |
| --- | --- | --- |
| B.1 | [Diagonalizing the coroot in rank one](appendix-b.md#stmt-coroot_operator) | [`BGG.FiniteRepresentationSl2.isSemisimple_h`](../BGG/Lie/FiniteRepresentationSl2.lean#L561) |
| B.3 | [Every invariant top component lifts](appendix-b.md#stmt-center_trace_generation) | [`BGG.Center.homogeneous_invariant_mem_harishChandraTopImage`](../BGG/Center/Surjective.lean#L18) |
| B.4 | [The nil-Coxeter relations](appendix-b.md#stmt-nil_coxeter) | [`BGG.Center.WeylReflectionPolynomial.weylDividedDifference_comp`](../BGG/Weight/WeylDividedDifferenceReduced.lean#L109) |
| B.5 | [A homogeneous basis over the invariants](appendix-b.md#stmt-invariant_free_basis) | [`BGG.Center.WeylReflectionPolynomial.Chevalley.homogeneousBasis`](../BGG/Weight/WeylHomogeneousFreeBasis.lean#L125) |
| B.7 | [The degrees of basic invariants](appendix-b.md#stmt-invariant_generator_degrees) | [`BGG.Center.WeylReflectionPolynomial.Chevalley.degrees_length_identity`](../BGG/Weight/WeylPolynomialGenerators.lean#L93) |

<details>
<summary>All 32 modules cited by Appendix B</summary>

- [`BGG.Center.FiniteSimpleTrace`](../BGG/Center/FiniteSimpleTrace.lean)
- [`BGG.Center.PowerSpanCoordinates`](../BGG/Center/PowerSpanCoordinates.lean)
- [`BGG.Center.QuantumTrace`](../BGG/Center/QuantumTrace.lean)
- [`BGG.Center.RootRestriction`](../BGG/Center/RootRestriction.lean)
- [`BGG.Center.Surjective`](../BGG/Center/Surjective.lean)
- [`BGG.Center.SymmetricRestriction`](../BGG/Center/SymmetricRestriction.lean)
- [`BGG.Center.TraceGeneration`](../BGG/Center/TraceGeneration.lean)
- [`BGG.Center.TraceHarishChandra`](../BGG/Center/TraceHarishChandra.lean)
- [`BGG.Center.TraceLift`](../BGG/Center/TraceLift.lean)
- [`BGG.Center.TracePolynomial`](../BGG/Center/TracePolynomial.lean)
- [`BGG.Center.TracePolynomialKilling`](../BGG/Center/TracePolynomialKilling.lean)
- [`BGG.Lie.FiniteRepresentationSemisimple`](../BGG/Lie/FiniteRepresentationSemisimple.lean)
- [`BGG.Lie.FiniteRepresentationSl2`](../BGG/Lie/FiniteRepresentationSl2.lean)
- [`BGG.Lie.FiniteRepresentationSplitting`](../BGG/Lie/FiniteRepresentationSplitting.lean)
- [`BGG.Weight.GradedPolynomialDegrees`](../BGG/Weight/GradedPolynomialDegrees.lean)
- [`BGG.Weight.GradedPolynomialEquivalence`](../BGG/Weight/GradedPolynomialEquivalence.lean)
- [`BGG.Weight.GradedPolynomialEuler`](../BGG/Weight/GradedPolynomialEuler.lean)
- [`BGG.Weight.GradedPolynomialGeneration`](../BGG/Weight/GradedPolynomialGeneration.lean)
- [`BGG.Weight.GradedPolynomialGradient`](../BGG/Weight/GradedPolynomialGradient.lean)
- [`BGG.Weight.GradedPolynomialHilbert`](../BGG/Weight/GradedPolynomialHilbert.lean)
- [`BGG.Weight.GradedPolynomialIndependence`](../BGG/Weight/GradedPolynomialIndependence.lean)
- [`BGG.Weight.GradedPolynomialSelection`](../BGG/Weight/GradedPolynomialSelection.lean)
- [`BGG.Weight.WeylCoinvariantBasis`](../BGG/Weight/WeylCoinvariantBasis.lean)
- [`BGG.Weight.WeylDividedDifference`](../BGG/Weight/WeylDividedDifference.lean)
- [`BGG.Weight.WeylDividedDifferenceBraid`](../BGG/Weight/WeylDividedDifferenceBraid.lean)
- [`BGG.Weight.WeylDividedDifferenceEvaluation`](../BGG/Weight/WeylDividedDifferenceEvaluation.lean)
- [`BGG.Weight.WeylDividedDifferenceReduced`](../BGG/Weight/WeylDividedDifferenceReduced.lean)
- [`BGG.Weight.WeylDividedDifferenceTop`](../BGG/Weight/WeylDividedDifferenceTop.lean)
- [`BGG.Weight.WeylHomogeneousFreeBasis`](../BGG/Weight/WeylHomogeneousFreeBasis.lean)
- [`BGG.Weight.WeylLowDegreeInvariants`](../BGG/Weight/WeylLowDegreeInvariants.lean)
- [`BGG.Weight.WeylPolynomialGenerators`](../BGG/Weight/WeylPolynomialGenerators.lean)
- [`BGG.Weight.WeylPolynomialRootCongruence`](../BGG/Weight/WeylPolynomialRootCongruence.lean)

</details>

<a id="guide-c"></a>

## [Appendix C. The integral reflection group](appendix-c.md)

Use integer affine walls and carry a fixing word back across fields.

| Section | Mathematical step | Lean entry point |
| --- | --- | --- |
| C.1 | [Lifting a coset stabilizer element](appendix-c.md#stmt-fixed_affine_lift) | [`BGG.Weight.rootCosetStabilizer_affine_fixed_lift`](../BGG/Weight/AffineRootReflections.lean#L129) |
| C.3 | [Generating the point stabilizer](appendix-c.md#stmt-affine_stabilizer) | [`BGG.RootAffine.mem_pointWallGroup_iff`](../BGG/Weight/AffinePointStabilizer.lean#L111) |
| C.4 | [Transport of a fixing word](appendix-c.md#stmt-rational_transport) | [`BGG.Weight.RationalRootBasis.exists_fixed_reflectionWord_of_fixed`](../BGG/Weight/RationalAffineFixedWords.lean#L125) |

<details>
<summary>All 14 modules cited by Appendix C</summary>

- [`BGG.Weight.AffineBaseWallGroup`](../BGG/Weight/AffineBaseWallGroup.lean)
- [`BGG.Weight.AffineChamberCrossing`](../BGG/Weight/AffineChamberCrossing.lean)
- [`BGG.Weight.AffineChamberFreeness`](../BGG/Weight/AffineChamberFreeness.lean)
- [`BGG.Weight.AffineChamberGallery`](../BGG/Weight/AffineChamberGallery.lean)
- [`BGG.Weight.AffineGlobalGenericEndpoint`](../BGG/Weight/AffineGlobalGenericEndpoint.lean)
- [`BGG.Weight.AffineHyperplaneNeighborhood`](../BGG/Weight/AffineHyperplaneNeighborhood.lean)
- [`BGG.Weight.AffinePointStabilizer`](../BGG/Weight/AffinePointStabilizer.lean)
- [`BGG.Weight.AffineRegularDensity`](../BGG/Weight/AffineRegularDensity.lean)
- [`BGG.Weight.AffineRootReflections`](../BGG/Weight/AffineRootReflections.lean)
- [`BGG.Weight.RationalAffineCoordinates`](../BGG/Weight/RationalAffineCoordinates.lean)
- [`BGG.Weight.RationalAffineFixedWords`](../BGG/Weight/RationalAffineFixedWords.lean)
- [`BGG.Weight.RationalAffineRootWords`](../BGG/Weight/RationalAffineRootWords.lean)
- [`BGG.Weight.RationalParameterRealization`](../BGG/Weight/RationalParameterRealization.lean)
- [`BGG.Weight.ReflectionGallery`](../BGG/Weight/ReflectionGallery.lean)

</details>

<a id="guide-d"></a>

## [Appendix D. Length in the ambient and integral Weyl groups](appendix-d.md)

Compare minimal reflection words, inversions and the shifted integral subsystem.

| Section | Mathematical step | Lean entry point |
| --- | --- | --- |
| D.1 | [One letter and its inversion](appendix-d.md#stmt-length_step) | [`BGG.RootWords.root_exchange`](../BGG/Weight/RootPairingWords.lean#L126) |
| D.2 | [Equality of the two minima](appendix-d.md#stmt-subsystem_minimum) | [`BGG.Jantzen.Deformation.exists_minimal_integralSimpleWord`](../BGG/Jantzen/IntegralSubsystemLength.lean#L117) |
| D.3 | [Bijection of walls and inverse inversions](appendix-d.md#stmt-positive_wall_bijection) | [`BGG.Jantzen.Deformation.positiveWallIntegralInversionEquiv`](../BGG/Jantzen/IntegralSubsystemLength.lean#L151) |

<details>
<summary>All 3 modules cited by Appendix D</summary>

- [`BGG.Jantzen.IntegralSubsystemLength`](../BGG/Jantzen/IntegralSubsystemLength.lean)
- [`BGG.Weight.RootPairingLength`](../BGG/Weight/RootPairingLength.lean)
- [`BGG.Weight.RootPairingWords`](../BGG/Weight/RootPairingWords.lean)

</details>

<a id="guide-e"></a>

## [Appendix E. Finite length and exchange](appendix-e.md)

Prove Krull–Schmidt exchange and the integral socle multiplicity refinement.

| Section | Mathematical step | Lean entry point |
| --- | --- | --- |
| E.1 | [Local endomorphism rings](appendix-e.md#stmt-fitting_local) | [`BGG.KrullSchmidt.local_end`](../BGG/CategoryO/KrullSchmidtCorner.lean#L21) |
| E.3 | [Matching the remaining summands](appendix-e.md#stmt-matching_families) | [`BGG.KrullSchmidt.unique`](../BGG/CategoryO/KrullSchmidtUnique.lean#L54) |
| E.5 | [Restriction into an integral projective](appendix-e.md#stmt-socle_restriction) | [`BGG.SocleCount.integral_restriction`](../BGG/CategoryO/StroppelSocle.lean#L41) |

<details>
<summary>All 10 modules cited by Appendix E</summary>

- [`BGG.CategoryO.DominantTensorExtension`](../BGG/CategoryO/DominantTensorExtension.lean)
- [`BGG.CategoryO.DominantVermaEnvelope`](../BGG/CategoryO/DominantVermaEnvelope.lean)
- [`BGG.CategoryO.IntegralTensorRetract`](../BGG/CategoryO/IntegralTensorRetract.lean)
- [`BGG.CategoryO.KrullSchmidtCorner`](../BGG/CategoryO/KrullSchmidtCorner.lean)
- [`BGG.CategoryO.KrullSchmidtExchange`](../BGG/CategoryO/KrullSchmidtExchange.lean)
- [`BGG.CategoryO.KrullSchmidtExistence`](../BGG/CategoryO/KrullSchmidtExistence.lean)
- [`BGG.CategoryO.KrullSchmidtUnique`](../BGG/CategoryO/KrullSchmidtUnique.lean)
- [`BGG.CategoryO.StroppelSocle`](../BGG/CategoryO/StroppelSocle.lean)
- [`BGG.CategoryO.VermaExtensionIntoTensor`](../BGG/CategoryO/VermaExtensionIntoTensor.lean)
- [`BGG.CategoryO.VermaRestriction`](../BGG/CategoryO/VermaRestriction.lean)

</details>

<a id="guide-f"></a>

## [Appendix F. A parabolic BGG resolution](appendix-f.md)

Build a signed Bruhat differential and use translation to contract its matched edges.

| Section | Mathematical step | Lean entry point |
| --- | --- | --- |
| F.1 | [A matching for each simple reflection](appendix-f.md#stmt-parabolic_match) | [`BGG.RootWords.Parabolic.matching`](../BGG/Weight/ParabolicMatching.lean#L110) |
| F.2 | [Signing all the covers](appendix-f.md#stmt-incidence_signs) | [`BGG.BruhatMatching.exists_signs`](../BGG/Weight/BruhatMatchingSigns.lean#L54) |
| F.3 | [Translation contracts the complex](appendix-f.md#stmt-parabolic_wall) | [`BGG.GabberJoseph.translated_contractible`](../BGG/CategoryO/ParabolicDifferential.lean#L111) |
| F.4 | [Detecting homology by wall translations](appendix-f.md#stmt-parabolic_homology) | [`BGG.GabberJoseph.total_exact`](../BGG/CategoryO/ParabolicTotalExact.lean#L121) |
| F.5 | [Exactness at each rank](appendix-f.md#stmt-parabolic_degrees) | [`BGG.GabberJoseph.exact_interior`](../BGG/CategoryO/ParabolicExactDegrees.lean#L135) |

<details>
<summary>All 21 modules cited by Appendix F</summary>

- [`BGG.CategoryO.BruhatContraction`](../BGG/CategoryO/BruhatContraction.lean)
- [`BGG.CategoryO.BruhatDifferential`](../BGG/CategoryO/BruhatDifferential.lean)
- [`BGG.CategoryO.ParabolicArrows`](../BGG/CategoryO/ParabolicArrows.lean)
- [`BGG.CategoryO.ParabolicAugmentation`](../BGG/CategoryO/ParabolicAugmentation.lean)
- [`BGG.CategoryO.ParabolicDifferential`](../BGG/CategoryO/ParabolicDifferential.lean)
- [`BGG.CategoryO.ParabolicExactDegrees`](../BGG/CategoryO/ParabolicExactDegrees.lean)
- [`BGG.CategoryO.ParabolicHomology`](../BGG/CategoryO/ParabolicHomology.lean)
- [`BGG.CategoryO.ParabolicSupport`](../BGG/CategoryO/ParabolicSupport.lean)
- [`BGG.CategoryO.ParabolicTerms`](../BGG/CategoryO/ParabolicTerms.lean)
- [`BGG.CategoryO.ParabolicTotalExact`](../BGG/CategoryO/ParabolicTotalExact.lean)
- [`BGG.CategoryO.ParabolicWall`](../BGG/CategoryO/ParabolicWall.lean)
- [`BGG.CategoryO.ParabolicWallSurvival`](../BGG/CategoryO/ParabolicWallSurvival.lean)
- [`BGG.Verma.GabberJoseph`](../BGG/Verma/GabberJoseph.lean)
- [`BGG.Verma.ParabolicLinkage`](../BGG/Verma/ParabolicLinkage.lean)
- [`BGG.Weight.BruhatMatching`](../BGG/Weight/BruhatMatching.lean)
- [`BGG.Weight.BruhatMatchingBoundary`](../BGG/Weight/BruhatMatchingBoundary.lean)
- [`BGG.Weight.BruhatMatchingSigns`](../BGG/Weight/BruhatMatchingSigns.lean)
- [`BGG.Weight.ParabolicDescent`](../BGG/Weight/ParabolicDescent.lean)
- [`BGG.Weight.ParabolicLongest`](../BGG/Weight/ParabolicLongest.lean)
- [`BGG.Weight.ParabolicMatching`](../BGG/Weight/ParabolicMatching.lean)
- [`BGG.Weight.ParabolicReflections`](../BGG/Weight/ParabolicReflections.lean)

</details>

<a id="guide-g"></a>

## [Appendix G. Guide to the formal statements](appendix-g.md)

Check conventions, counterexamples and the boundary of the formal verification.
