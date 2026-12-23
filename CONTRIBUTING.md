# Working on the project

## Start with the mathematics

Pick a section in the [book index](docs/README.md). Open the statement, inspect the cited declaration, and check its actual assumptions. For a proof change, build the affected module first. For example, `lake build BGG.Verma.Hom` checks the Verma homomorphism file and its imports. Keep the two toolchain files in agreement and both Lake manifests locked.

Each new formal module must be reachable from [BGG.lean](BGG.lean). State any extra hypothesis needed for a result. A conditional implication is useful on its own and should be described as such. Avoid placeholder proofs or additional axioms in the library.

## Change a chapter

The editable chapters live in [blueprint/BGGBlueprint](blueprint/BGGBlueprint). Use the existing Verso theorem, definition and proof blocks. A statement has a stable label, the names of its Lean declarations and any statement prerequisites. Its proof can declare different dependencies or live in an appendix importing the statement's chapter. Cross-chapter prerequisites need no change to the reading order. Keep the dependency graph acyclic.

Update [the title index](blueprint/titles.json) for new labels. The [contents map](blueprint/contents.json) supplies book section names and page numbers. The [reading routes](blueprint/guide.json) introduce the Lean structure of each chapter. The [module notes](blueprint/module-notes.json) give an English synopsis for each formal file. Add a note whenever you add a module. The catalogue finds the shortest import route from a cited file. If no such route exists, supply an editorial reading suggestion in [catalogue.py](tools/catalogue.py).

The compact reader accepts the subset of Verso used in this edition, including math, emphasis, inline code and internal references. [The projection parser](tools/book.py) rejects unrecognized directives. Extend it together with its tests before using new syntax.

## Check a change

Run commands from the repository root. Start with a current toolchain installed by elan. Use Git, Python 3.10 or later and Node.js. The first compilation needs network access for the locked packages and the selected mathlib cache. It also needs room for two independent Lean builds. To limit concurrent Lake workers, set the environment variable `LEAN_NUM_THREADS` to a suitable positive integer.

~~~sh
python tools/verify.py --cache
python tools/publish.py --reuse-lean
python tools/check_site.py
~~~

The first command audits every imported library constant. The second checks the README example and all seven proofs in [the walkthrough](docs/examples.md), writes the Markdown reading copies, elaborates the chapters with Verso Blueprint, checks its manifest, renders math locally, builds the API and validates navigation. The third command repeats the final link checks. Inspect the changes to `docs/` and `verification/summary.json` alongside the source edits. A single `python tools/publish.py --cache --check` runs all stages and fails if those tracked outputs would change.

For fast feedback without downloading packages, run `python tools/test_book.py`. It checks chapter order, math projection, dependency orientation, link rewriting, source display and deliberate failure cases.

If only presentation assets or the reading guide changed, use `python tools/publish.py --reuse-verso`. The command first checks the previously rendered native files and their inputs. For a fresh elaboration of every chapter, use `python tools/publish.py --force-docs`. The scripts never need a TeX installation. On Windows the documentation build creates a private copy of the pinned MD4Lean wrapper under `blueprint/.lake` with the C compilation defines used by this Lean distribution.

## Build structure

- The root Lake package depends on mathlib. The Blueprint uses a separate Lake package. [The build script](tools/verso.py) combines their Lean search paths only when compiling the documentation.
- The document generator uses the native plugins built by Lake for `vbp` when the setup file is available. The final metadata collection visits the dependencies of every statement and its proof. Its local heartbeat limit is disabled in `BGGBlueprintMain.lean`. This applies only to the whole-book document generator. Library compilation and the axiom audit use their own settings.
- The two package locks use Git sources. Local cache overrides, if needed on an offline host, can be passed via `BGG_PACKAGES` and `BGG_VERSO_PACKAGES` as Lake package override files. They must match the pinned revisions. These files are local inputs and are never distributed.
- The original native output remains in `_build/verso`. The website copy adds explicit filenames, removes machine-specific locations and links the graph to a local renderer. Native mouseover previews and its module-based search are best used via localhost. The independent reader, API and graph need no HTTP server.
- [The verifier](tools/check_site.py) checks relative file links and anchors, local assets, code example ranges, Markdown math delimiters and package hygiene. Use the same entry point when serving the site under a repository subpath.

<a id="publishing"></a>

## Publishing

The source checkout is the GitHub project. Keep the manifests, Lean files, book, tools, reading copies, workflow, verification summary and attribution files. The generated site and Lake build directories are ignored. The source and offline website archives can also be created locally with `python tools/package.py` after a successful publication build.

The [workflow](.github/workflows/verify.yml) runs a check on pull requests and pushes to `main`. It can also be started manually. To publish, first select **GitHub Actions** as the Pages source in the repository settings. Run **Check Lean and Blueprint** from the default branch and enable the `deploy` input. Ordinary check runs have read-only repository access. Only the separate deployment job requests Pages and identity-token permissions, and it consumes the checked artifact.

The templates follow the [GitHub Pages workflow guide](https://docs.github.com/en/pages/getting-started-with-github-pages/using-custom-workflows-with-github-pages) and [lean-action](https://github.com/leanprover/lean-action). No deploy key, personal access token or fixed repository URL is required by the source files.
