# BGG Category O · Reading guide

[Project](../README.md) · [Lean guide](lean-guide.md) · [Seven examples](examples.md) · [Verification](../VERIFICATION.md)

This companion follows the chapter and section numbers of James E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category O* (AMS, 2008). It contains original exposition, proofs and links to the Lean sources. The page numbers below refer to the printed book.

For a first pass, read the [construction of a Verma module](chapter-1.md#book-1-3), the [rank-one sequence](chapter-1.md#book-1-5) and the [projective cover in rank one](chapter-3.md#book-3-12). The [guide to formal statements](appendix-g.md) explains the correspondence, including corrections and excluded survey material.

### [Chapter 0. Review of Semisimple Lie Algebras](chapter-0.md)

A root decomposition, the two orders and ordered monomials fix the language of the book.

- [0.1. Cartan Decomposition](chapter-0.md#book-0-1) · p. 1
- [0.2. Root Systems](chapter-0.md#book-0-2) · p. 3
- [0.3. Weyl Groups](chapter-0.md#book-0-3) · p. 4
- [0.4. Chevalley–Bruhat Ordering of $W$](chapter-0.md#book-0-4) · p. 5
- [0.5. Universal Enveloping Algebras](chapter-0.md#book-0-5) · p. 6
- [0.6. Integral Weights](chapter-0.md#book-0-6) · p. 7
- [0.7. Representations](chapter-0.md#book-0-7) · p. 8
- [0.8. Finite Dimensional Modules](chapter-0.md#book-0-8) · p. 9
- [0.9. Simple Modules for $\mathfrak{sl}_2(\mathbb C)$](chapter-0.md#book-0-9) · p. 9

## Part I. Highest Weight Modules

### [Chapter 1. Category O: Basics](chapter-1.md)

Construct Verma modules, identify their heads and organize all objects by characters and blocks.

- [1.1. Axioms and Consequences](chapter-1.md#book-1-1) · p. 13
- [1.2. Highest Weight Modules](chapter-1.md#book-1-2) · p. 15
- [1.3. Verma Modules and Simple Modules](chapter-1.md#book-1-3) · p. 17
- [1.4. Maximal Vectors in Verma Modules](chapter-1.md#book-1-4) · p. 18
- [1.5. Example: $\mathfrak{sl}_2(\mathbb C)$](chapter-1.md#book-1-5) · p. 20
- [1.6. Finite Dimensional Modules](chapter-1.md#book-1-6) · p. 20
- [1.7. Action of the Center](chapter-1.md#book-1-7) · p. 22
- [1.8. Central Characters and Linked Weights](chapter-1.md#book-1-8) · p. 24
- [1.9. Harish-Chandra Homomorphism](chapter-1.md#book-1-9) · p. 25
- [1.10. Harish-Chandra’s Theorem](chapter-1.md#book-1-10) · p. 26
- [1.11. Category O is Artinian](chapter-1.md#book-1-11) · p. 28
- [1.12. Subcategories $\mathcal O_\chi$](chapter-1.md#book-1-12) · p. 30
- [1.13. Blocks](chapter-1.md#book-1-13) · p. 30
- [1.14. Formal Characters of Finite Dimensional Modules](chapter-1.md#book-1-14) · p. 32
- [1.15. Formal Characters of Modules in O](chapter-1.md#book-1-15) · p. 33
- [1.16. Formal Characters of Verma Modules](chapter-1.md#book-1-16) · p. 34

### [Chapter 2. Characters of Finite Dimensional Modules](chapter-2.md)

Pass from a signed Verma expansion to multiplicities, dimensions and a presentation by relations.

- [2.1. Summary of Prerequisites](chapter-2.md#book-2-1) · p. 37
- [2.2. Formal Characters Revisited](chapter-2.md#book-2-2) · p. 38
- [2.3. The Functions $p$ and $q$](chapter-2.md#book-2-3) · p. 38
- [2.4. Formulas of Weyl and Kostant](chapter-2.md#book-2-4) · p. 40
- [2.5. Dimension Formula](chapter-2.md#book-2-5) · p. 41
- [2.6. Maximal Submodule of $M(\lambda)$, $\lambda\in\Lambda^+$](chapter-2.md#book-2-6) · p. 43
- [2.7. Related Topics](chapter-2.md#book-2-7) · p. 45

### [Chapter 3. Category O: Methods](chapter-3.md)

Develop restricted duality, tensor flags, projective covers and BGG reciprocity.

- [3.1. Hom and Ext](chapter-3.md#book-3-1) · p. 47
- [3.2. Duality in O](chapter-3.md#book-3-2) · p. 49
- [3.3. Duals of Highest Weight Modules](chapter-3.md#book-3-3) · p. 51
- [3.4. The Reflection Group $W_{[\lambda]}$](chapter-3.md#book-3-4) · p. 52
- [3.5. Dominant and Antidominant Weights](chapter-3.md#book-3-5) · p. 54
- [3.6. Tensoring Verma Modules with Finite Dimensional Modules](chapter-3.md#book-3-6) · p. 56
- [3.7. Standard Filtrations](chapter-3.md#book-3-7) · p. 58
- [3.8. Projectives in O](chapter-3.md#book-3-8) · p. 60
- [3.9. Indecomposable Projectives](chapter-3.md#book-3-9) · p. 62
- [3.10. Standard Filtrations of Projectives](chapter-3.md#book-3-10) · p. 64
- [3.11. BGG Reciprocity](chapter-3.md#book-3-11) · p. 65
- [3.12. Example: $\mathfrak{sl}_2(\mathbb C)$](chapter-3.md#book-3-12) · p. 66
- [3.13. Projective Generators and Finite Dimensional Algebras](chapter-3.md#book-3-13) · p. 68
- [3.14. Contravariant Forms](chapter-3.md#book-3-14) · p. 68
- [3.15. Universal Construction](chapter-3.md#book-3-15) · p. 70

### [Chapter 4. Highest Weight Modules I](chapter-4.md)

Study injectivity, the one-dimensional Hom bound and embeddings across root hyperplanes.

- [4.1. Simple Submodules of Verma Modules](chapter-4.md#book-4-1) · p. 74
- [4.2. Homomorphisms Between Verma Modules](chapter-4.md#book-4-2) · p. 75
- [4.3. Special Case: Dominant Integral Weights](chapter-4.md#book-4-3) · p. 76
- [4.4. Simplicity Criterion: Integral Case](chapter-4.md#book-4-4) · p. 77
- [4.5. Existence of Embeddings: Preliminaries](chapter-4.md#book-4-5) · p. 78
- [4.6. Existence of Embeddings: Integral Case](chapter-4.md#book-4-6) · p. 79
- [4.7. Existence of Embeddings: General Case](chapter-4.md#book-4-7) · p. 81
- [4.8. Simplicity Criterion: General Case](chapter-4.md#book-4-8) · p. 82
- [4.9. Blocks of O Revisited](chapter-4.md#book-4-9) · p. 83
- [4.10. Example: Antidominant Projectives](chapter-4.md#book-4-10) · p. 84
- [4.11. Application to $\mathfrak{sl}_3(\mathbb C)$](chapter-4.md#book-4-11) · p. 85
- [4.12. Shapovalov Elements](chapter-4.md#book-4-12) · p. 86
- [4.13. Proof of Shapovalov’s Theorem](chapter-4.md#book-4-13) · p. 88
- [4.14. A Look Back at Verma’s Thesis](chapter-4.md#book-4-14) · p. 90

### [Chapter 5. Highest Weight Modules II](chapter-5.md)

Relate strong linkage, the Jantzen filtration and the Shapovalov determinant.

- [5.1. BGG Theorem](chapter-5.md#book-5-1) · p. 93
- [5.2. Bruhat Ordering](chapter-5.md#book-5-2) · p. 94
- [5.3. Jantzen Filtration](chapter-5.md#book-5-3) · p. 95
- [5.4. Example: $\mathfrak{sl}_3(\mathbb C)$](chapter-5.md#book-5-4) · p. 97
- [5.5. Application to BGG Theorem](chapter-5.md#book-5-5) · p. 98
- [5.6. Key Lemma](chapter-5.md#book-5-6) · p. 98
- [5.7. Proof of Jantzen’s Theorem](chapter-5.md#book-5-7) · p. 100
- [5.8. Determinant Formula](chapter-5.md#book-5-8) · p. 102
- [5.9. Details of Shapovalov’s Proof](chapter-5.md#book-5-9) · p. 103

### [Chapter 6. Extensions and Resolutions](chapter-6.md)

Construct the BGG resolution, analyze its maps and compute Ext and cohomology.

- [6.1. BGG Resolution of a Finite Dimensional Module](chapter-6.md#book-6-1) · p. 108
- [6.2. Weak BGG Resolution](chapter-6.md#book-6-2) · p. 109
- [6.3. Exactness of the Sequence](chapter-6.md#book-6-3) · p. 110
- [6.4. Weights of the Exterior Powers](chapter-6.md#book-6-4) · p. 111
- [6.5. Extensions of Verma Modules](chapter-6.md#book-6-5) · p. 113
- [6.6. Application: Bott’s Theorem](chapter-6.md#book-6-6) · p. 115
- [6.7. Squares](chapter-6.md#book-6-7) · p. 116
- [6.8. Maps in a BGG Resolution](chapter-6.md#book-6-8) · p. 118
- [6.9. Homological Dimension](chapter-6.md#book-6-9) · p. 120
- [6.10. Higher Ext Groups](chapter-6.md#book-6-10) · p. 122
- [6.11. Vanishing Criteria for $\operatorname{Ext}^n$](chapter-6.md#book-6-11) · p. 123
- [6.12. Computation of $\operatorname{Ext}^n_{\mathcal O}(M(\mu),M(\lambda)^\vee)$](chapter-6.md#book-6-12) · p. 124
- [6.13. Ext Criterion for Standard Filtrations](chapter-6.md#book-6-13) · p. 125
- [6.14. Characters in Terms of $\operatorname{Ext}^\bullet_{\mathcal O}$](chapter-6.md#book-6-14) · p. 126
- [6.15. Comparison of $\operatorname{Ext}^\bullet_{\mathcal O}$ and Lie Algebra Cohomology](chapter-6.md#book-6-15) · p. 127

### [Chapter 7. Translation Functors](chapter-7.md)

Translate between blocks, compute reverse flags and characterize self-dual projectives.

- [7.1. Translation Functors](chapter-7.md#book-7-1) · p. 130
- [7.2. Adjoint Functor Property](chapter-7.md#book-7-2) · p. 131
- [7.3. Weyl Group Geometry](chapter-7.md#book-7-3) · p. 132
- [7.4. Nonintegral Weights](chapter-7.md#book-7-4) · p. 134
- [7.5. Key Lemma](chapter-7.md#book-7-5) · p. 135
- [7.6. Translation Functors and Verma Modules](chapter-7.md#book-7-6) · p. 137
- [7.7. Translation Functors and Simple Modules](chapter-7.md#book-7-7) · p. 138
- [7.8. Application: Category Equivalences](chapter-7.md#book-7-8) · p. 138
- [7.9. Translation to Upper Closures](chapter-7.md#book-7-9) · p. 140
- [7.10. Character Formulas](chapter-7.md#book-7-10) · p. 142
- [7.11. Translation Functors and Projective Modules](chapter-7.md#book-7-11) · p. 143
- [7.12. Translation From a Facet Closure](chapter-7.md#book-7-12) · p. 144
- [7.13. Example](chapter-7.md#book-7-13) · p. 145
- [7.14. Translation From a Wall](chapter-7.md#book-7-14) · p. 146
- [7.15. Wall-Crossing Functors](chapter-7.md#book-7-15) · p. 148
- [7.16. Self-Dual Projectives](chapter-7.md#book-7-16) · p. 149

## Supporting proofs and conventions

### [Appendix A. Ordered words and the PBW theorem](appendix-a.md)

Follow the exchange rules, the Jacobi ambiguity and the representation on ordered words.

- [A.1. Terminating exchanges](appendix-a.md#book-a-1)
- [A.2. Two reductions of one word](appendix-a.md#book-a-2)
- [A.3. Independence and triangular factors](appendix-a.md#book-a-3)
- [A.4. Leading terms and left ideals](appendix-a.md#book-a-4)

### [Appendix B. Finite representations and invariant polynomials](appendix-b.md)

From coroot diagonalization and trace lifts to divided differences and free invariants.

- [B.1. Splitting finite modules](appendix-b.md#book-b-1)
- [B.2. Cartan restriction and trace lifts](appendix-b.md#book-b-2)
- [B.3. Spanning invariants by traces](appendix-b.md#book-b-3)
- [B.4. Divided differences](appendix-b.md#book-b-4)
- [B.5. Freeness over the invariant algebra](appendix-b.md#book-b-5)
- [B.6. From a free basis to polynomial generators](appendix-b.md#book-b-6)
- [B.7. The degrees of basic invariants](appendix-b.md#book-b-7)

### [Appendix C. The integral reflection group](appendix-c.md)

Use integer affine walls and carry a fixing word back across fields.

- [C.1. From a lattice coset to a fixed point](appendix-c.md#book-c-1)
- [C.2. Chambers in the real affine arrangement](appendix-c.md#book-c-2)
- [C.3. Point stabilizers](appendix-c.md#book-c-3)
- [C.4. Returning to the given field](appendix-c.md#book-c-4)

### [Appendix D. Length in the ambient and integral Weyl groups](appendix-d.md)

Compare minimal reflection words, inversions and the shifted integral subsystem.

- [D.1. A minimal word and its inversions](appendix-d.md#book-d-1)
- [D.2. Realizing subsystem words](appendix-d.md#book-d-2)
- [D.3. Counting the Jantzen walls](appendix-d.md#book-d-3)

### [Appendix E. Finite length and exchange](appendix-e.md)

Prove Krull–Schmidt exchange and the integral socle multiplicity refinement.

- [E.1. Fitting decomposition](appendix-e.md#book-e-1)
- [E.2. Exchanging one factor](appendix-e.md#book-e-2)
- [E.3. Cancelling a corner](appendix-e.md#book-e-3)
- [E.4. Passage to category O](appendix-e.md#book-e-4)
- [E.5. Counting the socle of an integral projective](appendix-e.md#book-e-5)

### [Appendix F. A parabolic BGG resolution](appendix-f.md)

Build a signed Bruhat differential and use translation to contract its matched edges.

- [F.1. Labels in a parabolic subgroup](appendix-f.md#book-f-1)
- [F.2. Building the signed differential](appendix-f.md#book-f-2)
- [F.3. Contracting a matching](appendix-f.md#book-f-3)
- [F.4. Detecting homology by translation](appendix-f.md#book-f-4)
- [F.5. Recovering the degreewise sequence](appendix-f.md#book-f-5)

### [Appendix G. Guide to the formal statements](appendix-g.md)

Check conventions, counterexamples and the boundary of the formal verification.

- [G.1. How to read the correspondence](appendix-g.md#book-g-1)
- [G.2. Conventions that affect a formula](appendix-g.md#book-g-2)
- [G.3. Corrections tested by examples](appendix-g.md#book-g-3)
- [G.4. What the verification covers](appendix-g.md#book-g-4)

## Editing

These reading copies and their declaration links are generated from the [Verso modules](../blueprint/BGGBlueprint) and the compiler export. See [Contributing](../CONTRIBUTING.md) to regenerate them after a change.
