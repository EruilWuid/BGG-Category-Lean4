# Lean modules · Jantzen filtration

[Book](README.md) · [Lean guide](lean-guide.md) · [Import conventions](../VERIFICATION.md)

The 47 modules below are grouped by directory. Each row points to a source file and one place to read about the mathematics. A **citation** names a declaration in that file. An **import** follows a shortest path from a cited file to a supporting module. A **related** section is an editorial suggestion for an additional example or lemma. The API lists the import path and the other citations.

| Lean source | Role | Book entry |
| --- | --- | --- |
| [`ActualCharacterSum`](../BGG/Jantzen/ActualCharacterSum.lean) | The Jantzen character sum with one positive global termination bound. | [Citation §5.3](chapter-5.md#stmt-jantzen_sum) |
| [`ActualFiltration`](../BGG/Jantzen/ActualFiltration.lean) | The Jantzen filtration and its first layer, without generic nondegeneracy assumptions. | [Citation §5.3](chapter-5.md#stmt-jantzen_reduced) |
| [`ActualSum`](../BGG/Jantzen/ActualSum.lean) | The weightwise Jantzen sum and global finite termination. | [Import §5.3](chapter-5.md#stmt-jantzen_sum) |
| [`ArbitraryLength`](../BGG/Jantzen/ArbitraryLength.lean) | Exact Jantzen lengths for all highest weights and the nonintegral regular case of §5.3. | [Citation §5.3](chapter-5.md#stmt-jantzen_length) |
| [`ArbitrarySocleMultiplicity`](../BGG/Jantzen/ArbitrarySocleMultiplicity.lean) | The multiplicity-one input for the last Jantzen index in arbitrary blocks (§§5.3, 7.16). | [Citation §5.3](chapter-5.md#stmt-jantzen_length) |
| [`BalancedForm`](../BGG/Jantzen/BalancedForm.lean) | Constructive descent of a balanced coefficient-valued pairing to induction. | [Import §5.7](chapter-5.md#stmt-jantzen_lattice) |
| [`CentralCharacterMod`](../BGG/Jantzen/CentralCharacterMod.lean) | A proved HC-character equation for highest vectors modulo a stable coefficient submodule. This is later applied to the parameter-square submodule. | [Import §5.7](chapter-5.md#stmt-plateau_obstruction) |
| [`CentralSelfAdjoint`](../BGG/Jantzen/CentralSelfAdjoint.lean) | Central projections preserve the contravariant tensor pairings. | [Citation §1.10](chapter-1.md#stmt-center_transpose) |
| [`CoefficientCentralPolynomial`](../BGG/Jantzen/CoefficientCentralPolynomial.lean) | Central polynomial operators and their actions on coefficient Verma factors. | [Import §1.10](chapter-1.md#stmt-center_transpose) |
| [`CoefficientInduction`](../BGG/Jantzen/CoefficientInduction.lean) | Induction with a commutative coefficient algebra, with its commuting action. | [Import §5.7](chapter-5.md#stmt-jantzen_lattice) |
| [`CoefficientSpecialization`](../BGG/Jantzen/CoefficientSpecialization.lean) | Specialization maps of coefficient induction, including exactness. | [Import §5.7](chapter-5.md#stmt-jantzen_lattice) |
| [`CoefficientVerma`](../BGG/Jantzen/CoefficientVerma.lean) | Verma induction for a Cartan character valued in an arbitrary coefficient algebra. | [Import §1.10](chapter-1.md#stmt-center_transpose) |
| [`CoefficientVermaCenter`](../BGG/Jantzen/CoefficientVermaCenter.lean) | The Harish-Chandra scalar on arbitrary coefficient-valued Verma modules. | [Import §1.10](chapter-1.md#stmt-center_transpose) |
| [`CoefficientVermaEndomorphism`](../BGG/Jantzen/CoefficientVermaEndomorphism.lean) | The coefficient-linear enveloping endomorphisms of a coefficient Verma module are scalars. | [Import §1.10](chapter-1.md#stmt-center_transpose) |
| [`CoefficientVermaHighest`](../BGG/Jantzen/CoefficientVermaHighest.lean) | The highest-weight line in coefficient-valued Verma induction, including coefficients with zero divisors. | [Import §1.10](chapter-1.md#stmt-center_transpose) |
| [`CoefficientVermaModule`](../BGG/Jantzen/CoefficientVermaModule.lean) | Coefficient Verma modules over the scalar-extended enveloping algebra. | [Import §1.10](chapter-1.md#stmt-center_transpose) |
| [`Deformation`](../BGG/Jantzen/Deformation.lean) | One-parameter Borel induction and its coefficient-linear PBW basis. | [Import §5.7](chapter-5.md#stmt-jantzen_lattice) |
| [`DeformationCentralCharacter`](../BGG/Jantzen/DeformationCentralCharacter.lean) | The Harish-Chandra character on the coefficient-valued deformation. The coefficient ring is arbitrary, so this also applies modulo the parameter square. | [Import §5.3](chapter-5.md#stmt-jantzen_no_gap) |
| [`DeformationForm`](../BGG/Jantzen/DeformationForm.lean) | The coefficient-valued Shapovalov form on the deformed induced module. | [Import §5.7](chapter-5.md#stmt-jantzen_lattice) |
| [`DeformationFormReduction`](../BGG/Jantzen/DeformationFormReduction.lean) | Reduction of the local deformation form to the existing Verma form. | [Citation §5.7](chapter-5.md#stmt-jantzen_lattice) |
| [`DeformationNondegeneracy`](../BGG/Jantzen/DeformationNondegeneracy.lean) | Nonvanishing along the rho deformation, deduced from the proved root-factor formula. | [Import §5.1](chapter-5.md#stmt-multiplicity_converse) |
| [`DeformationOrthogonality`](../BGG/Jantzen/DeformationOrthogonality.lean) | Orthogonality and the finite-weight divisibility lattice. | [Import §5.1](chapter-5.md#stmt-multiplicity_converse) |
| [`DeformationWeights`](../BGG/Jantzen/DeformationWeights.lean) | Cartan eigenspaces of the deformation are finite free over the coefficients. | [Import §5.7](chapter-5.md#stmt-jantzen_lattice) |
| [`GlobalLayerForms`](../BGG/Jantzen/GlobalLayerForms.lean) | Symmetric nondegenerate contravariant forms on every global Jantzen subquotient. | [Citation §5.3](chapter-5.md#stmt-jantzen_reduced) |
| [`GlobalRadical`](../BGG/Jantzen/GlobalRadical.lean) | The exact global radical criterion for divided Jantzen forms. | [Import §5.3](chapter-5.md#stmt-jantzen_reduced) |
| [`IntegralSubsystemLength`](../BGG/Jantzen/IntegralSubsystemLength.lean) | The genuine integral-subsystem length and its positive-wall count at arbitrary regular antidominant weights. | [Citation §3.5](chapter-3.md#stmt-integral_antidominance) |
| [`LastIndexCount`](../BGG/Jantzen/LastIndexCount.lean) | The conditional last-index statement in Humphreys 5.3, for arbitrary highest weights. | [Import §5.3](chapter-5.md#stmt-jantzen_length) |
| [`LayerForms`](../BGG/Jantzen/LayerForms.lean) | Divided integral forms and their residue layers over a DVR. | [Import §5.6](chapter-5.md#stmt-pid_sum) |
| [`Length`](../BGG/Jantzen/Length.lean) | The exact Jantzen filtration length on any regular integral antidominant Weyl orbit. | [Import §5.3](chapter-5.md#stmt-jantzen_regular) |
| [`LengthLayers`](../BGG/Jantzen/LengthLayers.lean) | Exact criteria for the consecutive Jantzen quotient layers. | [Citation §5.3](chapter-5.md#stmt-jantzen_regular) |
| [`LocalDeformation`](../BGG/Jantzen/LocalDeformation.lean) | The local coefficient DVR for the one-parameter deformation. | [Import §5.7](chapter-5.md#stmt-jantzen_lattice) |
| [`LocalReduction`](../BGG/Jantzen/LocalReduction.lean) | Reduction of the local DVR deformation to the original Verma module. | [Import §5.7](chapter-5.md#stmt-jantzen_lattice) |
| [`NoGap`](../BGG/Jantzen/NoGap.lean) | Combine the lift of a maximal-weight vector with a first-order central obstruction to rule out equal nonzero terms. | [Citation §5.3](chapter-5.md#stmt-jantzen_no_gap) |
| [`PIDFiltration`](../BGG/Jantzen/PIDFiltration.lean) | Divisibility filtrations at a prime element of a general PID. | [Citation §5.6](chapter-5.md#stmt-pid_sum) |
| [`PIDLayerForms`](../BGG/Jantzen/PIDLayerForms.lean) | Divided forms and nondegenerate successive layers over a general PID. | [Citation §5.6](chapter-5.md#stmt-pid_forms) |
| [`ParameterSquareCentral`](../BGG/Jantzen/ParameterSquareCentral.lean) | Applying the proved modular HC identity to parameter-square multiples. | [Citation §5.7](chapter-5.md#stmt-plateau_obstruction) |
| [`PlateauLift`](../BGG/Jantzen/PlateauLift.lean) | Construct lifts in the deformed lattice under the hypothesis that two consecutive reductions agree. | [Citation §5.7](chapter-5.md#stmt-plateau_obstruction) |
| [`PolynomialDeformation`](../BGG/Jantzen/PolynomialDeformation.lean) | Polynomial deformation specializes, with kernel exactly T times the module. | [Import §5.7](chapter-5.md#stmt-jantzen_lattice) |
| [`PositiveWalls`](../BGG/Jantzen/PositiveWalls.lean) | The finite positive walls of a highest weight and their reflected Verma contributions. | [Import §3.5](chapter-3.md#stmt-integral_antidominance) |
| [`ResidueComparison`](../BGG/Jantzen/ResidueComparison.lean) | The residue field and tensor reduction of the local deformation. | [Import §5.7](chapter-5.md#stmt-wall_valuation) |
| [`RootValuation`](../BGG/Jantzen/RootValuation.lean) | Exact local valuations of the true Shapovalov root factors. | [Citation §5.7](chapter-5.md#stmt-wall_valuation) |
| [`SmithFiltration`](../BGG/Jantzen/SmithFiltration.lean) | The reduction of divisibility lattices over a DVR, computed in Smith coordinates. | [Citation §5.6](chapter-5.md#stmt-pid_sum) |
| [`TerminalSocle`](../BGG/Jantzen/TerminalSocle.lean) | The last Jantzen term is the simple socle, at arbitrary highest weight. | [Citation §5.3](chapter-5.md#stmt-jantzen_length) |
| [`Theorem`](../BGG/Jantzen/Theorem.lean) | The complete Jantzen filtration theorem in one public statement. | [Citation §5.3](chapter-5.md#stmt-layer_pairings) |
| [`UniversalCentralGraph`](../BGG/Jantzen/UniversalCentralGraph.lean) | The central characters of a universally displaced dot orbit give Weyl graph tuples. | [Import §B.5](appendix-b.md#stmt-invariant_free_basis) |
| [`UniversalVerma`](../BGG/Jantzen/UniversalVerma.lean) | Universal polynomial highest-weight displacement and generic central separation. | [Import §B.5](appendix-b.md#stmt-invariant_free_basis) |
| [`WeightFiltration`](../BGG/Jantzen/WeightFiltration.lean) | The weight part of the reduced Jantzen filtration equals the intrinsic finite free filtration. | [Import §5.7](chapter-5.md#stmt-plateau_obstruction) |
