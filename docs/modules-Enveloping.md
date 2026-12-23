# Lean modules · Enveloping algebras

[Book](README.md) · [Lean guide](lean-guide.md) · [Import conventions](../VERIFICATION.md)

The 60 modules below are grouped by directory. Each row points to a source file and one place to read about the mathematics. A **citation** names a declaration in that file. An **import** follows a shortest path from a cited file to a supporting module. A **related** section is an editorial suggestion for an additional example or lemma. The API lists the import path and the other citations.

| Lean source | Role | Book entry |
| --- | --- | --- |
| [`Action`](../BGG/Enveloping/Action.lean) | Extend a Lie action to the universal enveloping algebra and prove the induction and scalar rules used throughout. | [Citation §0.7](chapter-0.md#stmt-lie_and_uea) |
| [`Anti`](../BGG/Enveloping/Anti.lean) | Extend a given Lie anti-involution to the universal enveloping algebra. | [Import §1.10](chapter-1.md#stmt-center_transpose) |
| [`Associated`](../BGG/Enveloping/Associated.lean) | Coordinate description of the word filtration and its leading homogeneous symbols. | [Import §5.8](chapter-5.md#stmt-shap_product) |
| [`AssociatedPolynomial`](../BGG/Enveloping/AssociatedPolynomial.lean) | Identify the underlying PBW vector space with polynomial coordinates by a linear equivalence. | [Import §5.8](chapter-5.md#stmt-shap_product) |
| [`BundledCoefficientRestriction`](../BGG/Enveloping/BundledCoefficientRestriction.lean) | The two commuting actions on a bundled scalar-extended enveloping module. | [Related §5.7](chapter-5.md#book-5-7) |
| [`BundledCoefficientTensor`](../BGG/Enveloping/BundledCoefficientTensor.lean) | Tensoring a bundled coefficient representation with an ordinary representation is exact. | [Related §5.7](chapter-5.md#book-5-7) |
| [`CoefficientEnvelopingAction`](../BGG/Enveloping/CoefficientEnvelopingAction.lean) | Modules over the coefficient-extended enveloping algebra from commuting actions. | [Import §1.10](chapter-1.md#stmt-center_transpose) |
| [`CoefficientEnvelopingMaps`](../BGG/Enveloping/CoefficientEnvelopingMaps.lean) | Intertwiners for the scalar-extended enveloping algebra. | [Related §5.7](chapter-5.md#book-5-7) |
| [`CoefficientTensorAction`](../BGG/Enveloping/CoefficientTensorAction.lean) | The diagonal tensor of a coefficient representation and an ordinary enveloping representation. | [Related §5.7](chapter-5.md#book-5-7) |
| [`ContravariantForm`](../BGG/Enveloping/ContravariantForm.lean) | Prove weight orthogonality and stability of orthogonal complements for a contravariant bilinear form. | [Citation §3.14](chapter-3.md#stmt-contravariant_form) |
| [`ContravariantQuotient`](../BGG/Enveloping/ContravariantQuotient.lean) | Descent of symmetric contravariant forms to enveloping-module quotients. | [Import §3.15](chapter-3.md#stmt-highest_form) |
| [`ContravariantTensor`](../BGG/Enveloping/ContravariantTensor.lean) | Tensor products of contravariant forms in arbitrary dimension (§3.14(c)). | [Citation §3.14](chapter-3.md#stmt-tensor_form) |
| [`Domain`](../BGG/Enveloping/Domain.lean) | The domain consequence of PBW leading-term multiplication. | [Citation §0.5](chapter-0.md#stmt-pbw_domain) |
| [`EquivariantContraction`](../BGG/Enveloping/EquivariantContraction.lean) | Contraction of the first two factors with an equivariant bilinear map. The intermediate input may be any submodule or any module with a given map to the second tensor product. | [Import §7.8](chapter-7.md#stmt-translation_comparison) |
| [`EquivariantPair`](../BGG/Enveloping/EquivariantPair.lean) | Bilinear equivariant maps of enveloping modules and nonvanishing on a cyclic generator of the second argument. | [Import §7.8](chapter-7.md#stmt-translation_comparison) |
| [`EssentialPrincipalIdeal`](../BGG/Enveloping/EssentialPrincipalIdeal.lean) | Humphreys §4.1 for a right regular element of a left noetherian ring. The ring may have other zero divisors. | [Citation §4.1](chapter-4.md#stmt-essential_principal) |
| [`Faithful`](../BGG/Enveloping/Faithful.lean) | Detect injectivity of the canonical Lie map using a faithful representation, in particular the adjoint representation. | [Related §0.5](chapter-0.md#book-0-5) |
| [`Filtration`](../BGG/Enveloping/Filtration.lean) | The word-length filtration of the enveloping algebra. | [Import §1.3](chapter-1.md#stmt-finite_borel_induction) |
| [`FiltrationFinite`](../BGG/Enveloping/FiltrationFinite.lean) | Finiteness and adjoint stability of the word filtration. | [Import §1.3](chapter-1.md#stmt-finite_borel_induction) |
| [`FiltrationMultiplication`](../BGG/Enveloping/FiltrationMultiplication.lean) | The leading homogeneous product in PBW coordinates is commutative multiplication. | [Citation §A.4](appendix-a.md#stmt-leading_product) |
| [`HomogeneousMaps`](../BGG/Enveloping/HomogeneousMaps.lean) | Weight projection of an enveloping-linear map is enveloping-linear for homogeneous generators. | [Import §6.6](chapter-6.md#stmt-bott_coordinates) |
| [`LeadingNoetherian`](../BGG/Enveloping/LeadingNoetherian.lean) | A leading-monomial proof of left Noetherianity for PBW-type algebras. | [Citation §A.4](appendix-a.md#stmt-initial_ideal) |
| [`NegativeCartan`](../BGG/Enveloping/NegativeCartan.lean) | The Cartan derivations on the negative enveloping algebra, diagonal in PBW coordinates. | [Import §3.15](chapter-3.md#stmt-universal_nondegeneracy) |
| [`NegativeRestrictionWeights`](../BGG/Enveloping/NegativeRestrictionWeights.lean) | Compatible Cartan weights after restriction from the full enveloping algebra to the negative part. | [Import §6.6](chapter-6.md#stmt-bott_coordinates) |
| [`NilpotentOre`](../BGG/Enveloping/NilpotentOre.lean) | Local nilpotence of inner adjoints and Ore divisibility in nilpotent enveloping algebras. | [Citation §4.5](chapter-4.md#stmt-nilpotent_ore) |
| [`Noetherian`](../BGG/Enveloping/Noetherian.lean) | Finite-dimensional universal enveloping algebras are left Noetherian. | [Citation §0.5](chapter-0.md#stmt-pbw_noetherian) |
| [`NoetherianIntersection`](../BGG/Enveloping/NoetherianIntersection.lean) | Nonzero left ideals in a left Noetherian domain have nonzero intersection. | [Citation §4.1](chapter-4.md#stmt-essential_principal) |
| [`PBW.Basis`](../BGG/Enveloping/PBW/Basis.lean) | PBW for a finite free Lie algebra. | [Citation §0.5](chapter-0.md#stmt-pbw_basis) |
| [`PBW.BasisConstruction`](../BGG/Enveloping/PBW/BasisConstruction.lean) | From a compatible normal form to the PBW equivalence. | [Citation §A.3](appendix-a.md#stmt-normal_form_inverse) |
| [`PBW.Blocks`](../BGG/Enveloping/PBW/Blocks.lean) | Split ordered words and bases across two or three blocks of generators for the triangular factorization. | [Citation §A.3](appendix-a.md#stmt-pbw_blocks) |
| [`PBW.Confluence`](../BGG/Enveloping/PBW/Confluence.lean) | Resolve the overlapping three-letter exchange by the Jacobi identity. | [Citation §A.2](appendix-a.md#stmt-critical_pairs) |
| [`PBW.Context`](../BGG/Enveloping/PBW/Context.lean) | Move the exchange relation into an arbitrary word and prove independence of the chosen inversion. | [Citation §A.2](appendix-a.md#stmt-pbw_normalization) |
| [`PBW.Disjoint`](../BGG/Enveloping/PBW/Disjoint.lean) | Compare the two orders of exchanging disjoint adjacent pairs. | [Citation §A.2](appendix-a.md#stmt-critical_pairs) |
| [`PBW.LastGeneratorCoordinates`](../BGG/Enveloping/PBW/LastGeneratorCoordinates.lean) | PBW coordinates for quotienting by right multiplication by the last generator. | [Import §4.14](chapter-4.md#stmt-d4_counterexample) |
| [`PBW.Leading`](../BGG/Enveloping/PBW/Leading.lean) | The highest-degree part of PBW normalization is ordinary sorting. | [Import §5.8](chapter-5.md#stmt-shap_product) |
| [`PBW.LeadingMultiplication`](../BGG/Enveloping/PBW/LeadingMultiplication.lean) | Multiplicativity of PBW leading terms. | [Citation §A.4](appendix-a.md#stmt-leading_product) |
| [`PBW.NormalForm`](../BGG/Enveloping/PBW/NormalForm.lean) | Choose a reducible adjacent pair and define normalization by a terminating recursion on words. | [Citation §0.5](chapter-0.md#stmt-pbw_words) |
| [`PBW.Ordered`](../BGG/Enveloping/PBW/Ordered.lean) | Show that ordered words span by permuting the letters modulo shorter words. | [Import §0.5](chapter-0.md#stmt-pbw_words) |
| [`PBW.RedexCompare`](../BGG/Enveloping/PBW/RedexCompare.lean) | Relative positions of two adjacent-letter occurrences. | [Citation §A.2](appendix-a.md#stmt-critical_pairs) |
| [`PBW.Relations`](../BGG/Enveloping/PBW/Relations.lean) | Verify the two-letter enveloping relation for the normal-form map. | [Import §A.2](appendix-a.md#stmt-critical_pairs) |
| [`PBW.Spanning`](../BGG/Enveloping/PBW/Spanning.lean) | Unconditional ingredients for PBW. No linear independence in the quotient is asserted. | [Import §0.5](chapter-0.md#stmt-pbw_words) |
| [`PBW.Weights`](../BGG/Enveloping/PBW/Weights.lean) | Cartan weights of negative PBW words and their highest-weight quotient vectors. | [Import §1.3](chapter-1.md#stmt-verma_module) |
| [`Restriction`](../BGG/Enveloping/Restriction.lean) | Restrict scalars along the enveloping map induced by a Lie inclusion. | [Citation §0.7](chapter-0.md#stmt-lie_and_uea) |
| [`SimplePowerCommutators`](../BGG/Enveloping/SimplePowerCommutators.lean) | Prove the three simple-root power commutator identities directly in the enveloping algebra. | [Citation §1.4](chapter-1.md#stmt-simple_powers) |
| [`Span`](../BGG/Enveloping/Span.lean) | Lie spans and enveloping-algebra spans. | [Related §0.7](chapter-0.md#book-0-7) |
| [`Submodules`](../BGG/Enveloping/Submodules.lean) | Identify Lie submodules with submodules for the corresponding enveloping action. | [Citation §0.7](chapter-0.md#stmt-lie_and_uea) |
| [`TensorAction`](../BGG/Enveloping/TensorAction.lean) | Extend the diagonal Lie action on a tensor product and compute the action of generators. | [Import §3.14](chapter-3.md#stmt-tensor_form) |
| [`TensorCECochains`](../BGG/Enveloping/TensorCECochains.lean) | Cochains on the tensored free CE complex and ordinary cochains with dual coefficients. | [Import §6.6](chapter-6.md#stmt-bott_coordinates) |
| [`TensorCohomology`](../BGG/Enveloping/TensorCohomology.lean) | Move the first argument of enveloping Ext into the coefficients of Lie algebra cohomology. | [Import §6.6](chapter-6.md#stmt-bott_coordinates) |
| [`TensorCommutor`](../BGG/Enveloping/TensorCommutor.lean) | The ordinary tensor flip for the diagonal enveloping actions. | [Import §3.6](chapter-3.md#stmt-direct_tensor_flag) |
| [`TensorEquiv`](../BGG/Enveloping/TensorEquiv.lean) | Diagonal enveloping-linear transport of tensor products. | [Import §1.1](chapter-1.md#stmt-finite_tensor_o) |
| [`TensorExact`](../BGG/Enveloping/TensorExact.lean) | Left tensoring with a diagonal enveloping action preserves exactness over a field. | [Citation §1.1](chapter-1.md#stmt-finite_tensor_o) |
| [`TensorFinite`](../BGG/Enveloping/TensorFinite.lean) | Finite generation of the tensor action with a finite-dimensional factor. | [Import §1.1](chapter-1.md#stmt-finite_tensor_o) |
| [`TensorHomAdjunction`](../BGG/Enveloping/TensorHomAdjunction.lean) | Diagonal tensor and internal Hom on the full enveloping module category. | [Import §2.7](chapter-2.md#stmt-fundamental_generation) |
| [`TensorProjectiveResolution`](../BGG/Enveloping/TensorProjectiveResolution.lean) | Diagonal tensoring carries enveloping projective resolutions to projective resolutions. | [Import §6.6](chapter-6.md#stmt-bott_coordinates) |
| [`TensorWeights`](../BGG/Enveloping/TensorWeights.lean) | The diagonal tensor functor carries the compatible weights on terms and complexes. | [Import §6.6](chapter-6.md#stmt-bott_coordinates) |
| [`Triangular`](../BGG/Enveloping/Triangular.lean) | PBW multiplication factorizations for a split semisimple root datum. | [Citation §0.5](chapter-0.md#stmt-verma_triangular_factorization) |
| [`TrivialHomCartan`](../BGG/Enveloping/TrivialHomCartan.lean) | The usual Cartan operator on enveloping morphisms into the trivial module. | [Import §6.6](chapter-6.md#stmt-bott_coordinates) |
| [`WeightTensor`](../BGG/Enveloping/WeightTensor.lean) | Common Lie-generator weight shifts are preserved by the diagonal tensor action. | [Import §6.6](chapter-6.md#stmt-bott_coordinates) |
| [`WeightedComplex`](../BGG/Enveloping/WeightedComplex.lean) | Taking the weight-preserving part of an enveloping chain map. | [Import §6.6](chapter-6.md#stmt-bott_coordinates) |
