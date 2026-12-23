# Verification

[Home](README.md) · [Statement guide](docs/appendix-g.md) · [Latest source report](verification/summary.json)

## Three different counts

- A **constant entry** belongs to a BGG module imported into the Lean environment. These include compiler-generated helpers and private declarations. The axiom pass examines all such entries.
- An **indexed declaration** is a distinct, non-internal BGG name with source coordinates. Definitions, abbreviations, instances and constructors can appear here alongside theorems.
- A **Blueprint statement** is a mathematical entry in the text. It may cite several declarations and use an argument proved in another chapter.

The counts measure different things. No percentage of an entire textbook is inferred from them.

## Reproduce the checks

1. Run `python tools/verify.py --cache` on a clean checkout. For an existing cache omit `--cache`. This compiles [the entry point](BGG.lean) against the pinned mathlib revision and runs [the exporter](tools/Export.lean) in the resulting environment.
2. Run `python tools/publish.py --reuse-lean --check` to elaborate the [book](blueprint/BGGBlueprint/Blueprint.lean), check the native manifest and compare generated reading copies and the verification report to the checked-in edition.
3. Run `python tools/check_site.py` to repeat the relative-link, source-range, markup and static-asset checks after copying the website.

The checks fail on an exception or a nonzero process exit. The ordinary library build can print linter or deprecation warnings. A successful build does not assert that the warning log is empty.

## Executable examples

The build extracts the Lean blocks from the [README](README.md) and [seven short proofs](docs/examples.md), joins them under a single import and runs Lean in the library environment. The website offers the chapter examples together as a downloadable Lean file. They are client code and do not enter the library declaration counts.

## Formal audit

The supplementary scanner in [verify.py](tools/verify.py) masks nested comments and strings and rejects proof placeholders or axiom commands in library sources. The separate Lean pass runs `Lean.collectAxioms` on every project constant and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. This detects a proof depending on `sorryAx` even when that dependency is indirect. The build also compares the transitive imports of `BGG` with every Lean file in the library and checks declaration ranges against the actual source files.

The public type is printed by Lean, which may suppress instance and proof arguments. Source links point at the actual definitions. The API's “uses” and “used by” lists show direct dependencies between indexed project declarations. A path through an unindexed helper can therefore appear only indirectly in the source.

## Mathematical correspondence

The statement and proof dependencies are authored in the Verso text. Each declaration named by the book must occur in the compiler export. Each Blueprint node must have a formalized statement and a proof marked `formalizedWithAncestors`. The code also checks each associated external declaration in the native preview, matches edge directions and roles with the authored graph, and rejects unresolved references or cycles.

To keep the browser download small, the distributed manifest points duplicate rendered-code fields to the API. The native HTML cache contains the actual hover previews. The full portable manifest is also available as a gzip download. All declaration statuses, ranges, names and dependency relations are preserved.

The [coverage guide](docs/appendix-g.md) identifies interpretation choices and exclusions. These checks do not prove that the prose is equivalent to the linked Lean types, that every citation in the literature is formalized, or that different mathematical conventions agree automatically. Read the hypotheses in the API to resolve any ambiguity.

## Reusable files

| Output | Contents |
| --- | --- |
| `_build/lean/proof-check.json` | Toolchain, mathlib commit, counts and normalized source digests |
| `_build/lean/modules.jsonl` | Module names, imports, constant counts and public declaration counts |
| `_build/lean/api.jsonl` | Names, source ranges, signatures, docstrings, direct uses and axioms |
| `_build/docs/rendered.json` | Inputs and hashes for the successful native Verso build |
| `site/data/module-map.json` | Module synopses, shortest import paths from cited files and supplementary reading links |
| `site/verso/-verso-data/blueprint-manifest.full.json.gz` | Full native manifest with portable paths, including the original rendered code |
| `site/data/dependencies.json` | Named statement and proof edges with links to the book and native views |
| `site/data/inputs.json` | Formal and documentation input digests corresponding to the website |
| [verification/summary.json](verification/summary.json) | Commit-ready aggregate report with package pins and chapter counts |

`--reuse-lean` checks the formal receipt against the current source inputs. `--reuse-verso` also requires a matching native build and unmodified rendered files. Reuse options assume a trusted local build directory. Use a fresh checkout for independent verification. The two package manifests are portable. Local cache overrides, compiler products and machine-specific paths stay outside the source distribution.
