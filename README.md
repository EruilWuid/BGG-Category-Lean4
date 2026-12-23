# BGG Category O

**A Lean 4 library and an English Verso Blueprint for Chapters 1–7 of Humphreys.**

[Read the book](docs/README.md) · [Lean guide](docs/lean-guide.md) · [Seven small Lean proofs](docs/examples.md) · [Verification](VERIFICATION.md) · [Contributing](CONTRIBUTING.md)

A map of Verma modules is determined by one vector. When does such a map exist? One central result of this project is the equivalence

$$
M(\mu)\hookrightarrow M(\lambda)
   \quad\Longleftrightarrow\quad \mu\uparrow\lambda
   \quad\Longleftrightarrow\quad [M(\lambda):L(\mu)]>0 .
$$

Follow the [construction of a Verma module](docs/chapter-1.md#book-1-3), the [embedding theorem](docs/chapter-4.md#book-4-7), and the [BGG criterion](docs/chapter-5.md#book-5-1). The corresponding Lean declarations are in [BGGNecessity.lean](BGG/Verma/BGGNecessity.lean). For a first concrete example, try [the two simple weights of a regular rank-one block](docs/chapter-3.md#book-3-12).

## Read by chapter

| Chapter | Mathematical question | Lean entry point |
| --- | --- | --- |
| [0. Review](docs/chapter-0.md) | How do ordered words give a basis? | [PBW](BGG/Enveloping/PBW/Basis.lean) |
| [1. Category O](docs/chapter-1.md) | What does one highest vector determine? | [Verma modules](BGG/Verma/Relations.lean) |
| [2. Finite-dimensional characters](docs/chapter-2.md) | What can we recover from a formal character? | [Weyl dimension formula](BGG/Verma/WeylDimensionFormula.lean) |
| [3. Methods](docs/chapter-3.md) | How are standard multiplicities counted? | [Reciprocity](BGG/CategoryO/BGGReciprocity.lean) |
| [4. Highest weights I](docs/chapter-4.md) | How rigid are maps between standards? | [Verma homomorphisms](BGG/Verma/Hom.lean) |
| [5. Highest weights II](docs/chapter-5.md) | How do root walls control composition factors? | [The sum formula](BGG/Jantzen/ActualCharacterSum.lean) |
| [6. Extensions and resolutions](docs/chapter-6.md) | Where do the alternating signs come from? | [The signed resolution](BGG/Verma/SignedResolution.lean) |
| [7. Translation functors](docs/chapter-7.md) | What survives on a wall? | [Self-dual projectives](BGG/CategoryO/TranslationRootCosetSelfDual.lean) |

For a file-by-file view, the [Lean guide](docs/lean-guide.md) indexes every module by subject. It also suggests 76 entry points for a shorter review. Start with the [Verma files](docs/modules-Verma.md) or the [category O files](docs/modules-CategoryO.md).

The [contents](docs/README.md) follow all 92 sections from §1.1 through §7.16. Chapter 0 supplies the prerequisites. Appendices A–F expand supporting arguments, and [Appendix G](docs/appendix-g.md) records conventions, counterexamples and scope. Chapter numbers follow the book. Statement numbers belong to this edition. The graph preserves cross-chapter dependencies.

This edition covers the linked mathematical statements with their stated assumptions. It includes corrected readings where a literal claim fails. The formal scope excludes Chapter 8, general survey references, and the geometric identification of the self-Ext algebra with flag-variety cohomology. The [machine-readable report](verification/summary.json) separates the verified library, the public API and the mathematical statements in the text.

## Use the Lean library

Install [elan](https://github.com/leanprover/elan) and Git. Run these commands from the checkout. The root toolchain file selects the required Lean release. The optional cache request below is handled automatically by the verification script with Python 3.10 or later.

~~~sh
python tools/verify.py --cache
~~~

For an existing mathlib cache, `lake build BGG` builds just the formal library. The two Lake manifests use Git revisions. The Verso packages are separate, so importing the formal library does not import the documentation tools.

Here is a short file to try after building. Over a nonnegative integral highest weight $m$, the next vector $f^{m+1}v$ is killed by the raising operator.

~~~lean
import BGG

open BGG

example (m : ℕ) :
    Sl2.Verma.raise (m : ℂ) (Sl2.Verma.v (m + 1)) = 0 := by
  rw [Sl2.Verma.raise_v_succ]
  simp

#check Verma.Space
#check Verma.WeylDimensionFormula.weyl_dimension_formula
#check Reciprocity.bgg_reciprocity
#check Verma.hom_injective
#check Verma.embeds_iff_strongLinkage
#check GabberJoseph.resolution
#check TranslationRootCosetSingleWall.projective_self_dual_iff
#print axioms BGG.Verma.embeds_iff_strongLinkage
~~~

The website build compiles this example directly from this file. Continue with [one short proof per chapter](docs/examples.md), from recovering dominant integrality to identifying a self-dual projective. For a smaller import in the rank-one calculation, use `import BGG.Examples.Sl2.Model` and omit the checks of later chapters.

### Use BGG from a separate Lake project

Give the client the same [Lean toolchain](lean-toolchain). If the two checkouts are siblings and this checkout is named `BGG-Book-source`, add the following dependency to the client's `lakefile.toml`.

~~~toml
[[require]]
name = "bgg"
path = "../BGG-Book-source"
~~~

Adjust the relative path to match the folder name. Run `lake update bgg` in the client to resolve the dependency. Then build the particular module you want, for example `lake build BGG.Verma.BGGNecessity`. A file importing `BGG.Verma.BGGNecessity` can now use both implications of the BGG theorem. After publishing a fork, you can replace the local path with `git` and `rev` fields pointing to that repository and a fixed commit. The Blueprint package is independent and is unnecessary in a client.

## Build and open the website

The website has separate entrances for the book, dependency graph, Lean API and verification report. The mathematical text is authored in [Verso Blueprint](blueprint/BGGBlueprint/Blueprint.lean). The static reader, GitHub pages of text and searchable graph share those sources.

Install Python 3.10 or later and Node.js. The Python scripts use only the standard library. The math renderer is bundled with the pinned Verso dependency. For a fresh checkout run

~~~sh
python tools/publish.py --cache
~~~

If `tools/verify.py` has already completed in this checkout, use `python tools/publish.py --reuse-lean`. The command stops on failed Lean checks, unresolved Blueprint statements, malformed math or broken links. Re-running after interruption reuses the Lake cache and successfully elaborated chapters whose inputs still match.

Open `site/index.html` directly, or serve the finished site with

~~~sh
python -m http.server 8000 --bind 127.0.0.1 --directory site
~~~

Open [the local homepage](http://127.0.0.1:8000/index.html) for the full interactive native Verso previews. The ordinary reader, formula rendering, API, source navigation, search and dependency explorer also work from local files. Keep the entire site directory together. The Lean API and verification pages include a downloadable copy of the complete source checkout. The build produces HTML only.

For GitHub Pages, see the [publishing instructions](CONTRIBUTING.md#publishing). No repository owner or base URL is hard-coded.

## Reference and acknowledgments

James E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category O*, Graduate Studies in Mathematics 94, American Mathematical Society, 2008. The exposition is an independent companion. No copy of the book is distributed.

The website organization draws on [Kalle Kytölä’s VirasoroProject](https://kkytola.github.io/VirasoroProject/). Two foundational files adapt code from that project. See the [notice](NOTICE) and [Apache 2.0 license](LICENSE). The formalization uses [mathlib](https://github.com/leanprover-community/mathlib4) and [Verso Blueprint](https://github.com/leanprover/verso-blueprint).
