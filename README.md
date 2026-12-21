# Null Cone QG

Lean formalizations accompanying Venkatesa Chandrasekaran’s *An algebraic quantization of gravity from the null cone* ([arXiv:2611.34924](https://arxiv.org/abs/2611.34924)).

Imported from [Sabrina Pasterski’s original gist](https://gist.github.com/SabrinaPasterski/a8ec631003ee162f1c3abc2854af1662). See the individual files for hypotheses and scope.

## How many states fit in a causal diamond?

[Four-page chalk talk](docs/diamond/diamond.pdf) · [TeX](docs/diamond/diamond.tex) · [Lean](docs/diamond/Diamond.lean)

The note derives the clock-window area bound on the natural domain of the ordered clock. For finite dimensionality, it suffices to bound one shifted cut amplitude from below along the specified groupings. The last page shows why sewing between fixed external states alone leaves this physical input open.

Check the standalone file with `lean -DwarningAsError=true docs/diamond/Diamond.lean` using Lean 4.36.0. It uses only Lean core. The six axiom checks cover the scalar area estimate, finite-set concentration and the implications of the stated sewing hypotheses. The operator construction and the gravitational sewing estimate lie outside those checks.

## Interactive claim graph

Open [docs/claim-circuit.html](docs/claim-circuit.html) locally. The reader works offline. **All** shows one map of Venkatesa Chandrasekaran’s paper (v1–v5), the Lean library and three notes contributed by Rodolfo R. Soldati. The notes are Claude-assisted drafts under review.

Choose **Paper**, **Lean**, **Notes** or a file under **Files** to highlight its claims and arrows. Other claims turn gray and stay in place. A shared claim appears once and can light up for several sources. To hide everything else, choose **Paper only**, **Lean only** or **Notes only** in the **Files** menu. Select **All** to restore the complete map. **Blocks** groups the claims into eleven physics sections. **Circuit** shows individual dependencies. The timeline follows changes to the physics sources.

Blocks keeps each section near its position in Circuit. Arrows point from an input to the claim that uses it. Two sections can depend on one another through different claims.

Select a claim to see all its inputs. Click the inset to switch between their original positions and a compact circuit grouped by section. Close the claim to restore the previous view.

Rose pink outlines mark six principal results, starting with finite dimensionality of the causal diamond (C034). Three further arguments remain available under **Other arguments**. Under **Files**, highlight a result’s argument on the map or show the argument alone. The argument includes all the paper inputs recorded for that result in the selected edition. There may be shorter derivations outside the graph.

The fill colors have the same meaning across sources.

- **Open** (gray) marks an unresolved question.
- **Proposed** (yellow) marks a suggested construction or interpretation.
- **Conditional** (blue) marks a result that depends on an outstanding assumption or an incomplete proof, including direct and indirect uses of `sorry`.
- **Reported** (light purple) marks a definition or result stated in a source.
- **Solved** (dark purple) marks a statement checked by Lean with only standard axioms.

The Lean audit covered 151 distinct theorem and lemma statements. Of these, 135 passed the axiom check. Twelve proofs contain `sorry` and four more depend on them. Definitions and instances are counted separately.

At the latest step, 128 cards are Solved. Seven more checked statements establish parts of four broader paper claims. Search for **L077** to see one on **C027**. The broader claim retains its paper status.

Each card shows the claim, credit, source and status. **Inputs** lists its immediate premises. **Used by** lists the results that cite it as an input. The combined map covers selected claims and can combine steps from different documents. For the audited Lean revision, the graph uses references to local declarations in compiled types and proof terms. Grouping declarations into claims and relating them to the paper require judgment.

## Approach

Distill mathematical arguments into what's formalizable and what are strict assumptions.

I am focusing on the von Neumann algebra layer of the arguments, skipping more concrete constructions from the paper for the moment.

Summaries of the arguments of the paper are found in `docs/`:

- `main-defs.tex`: summary of central definitions from the paper (informal).
- `lean-formalizability-notes.tex`: table mapping central concepts from the paper to the library `.lean` files.
- `lean-index.md`: index of Lean constructions, with links to the relevant files, and mentions of the correpsonding concept in the paper.
- `factor-algebras-review.tex`: guide for my approach to formalizing the von Neumann algebraic layer of the paper.

## Process description

1. `docs/` files were created to guide choices of what to formalize and the formalization strategy.
2. My (Rodolfo) files were added in parallel to Sabrina's, and focus on Mathlib and Physlib (not Alpha) calls.
3. Lean files are currently Claude written. File tree and strategy were human choices (you may ask for prompt files).
4. Goal for now: AI-assisted design of the library, followed by human-led review of statements and definitions.
  - Comparator tool is tentative to reproduce arguments and proofs to non-Lean experts.

Tools used: `oOo0oOo/lean-lsp-mcp`, `cameronfreer/lean4-skills`.

## Build

Use the toolchain in `lean-toolchain` and the pinned dependencies in `lake-manifest.json`.

```sh
lake build Chandrasekaran2026 Solution
lake env lean AxiomCheck.lean
```

A successful build can include `sorryAx`. The reader records a separate Lean 4.36.0 audit using `#print axioms` on the [audited sources](https://github.com/OpenPhysicsForum/null-cone-QG/tree/d784a7eedb4d29ef51a8db814e48196ac3c98e5d). The accepted axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit checks each formal statement as written. Agreement with the physics claim still requires review.

## Contributing

Suggestions and pull requests are welcome.

## License

Apache 2.0; see [LICENSE](LICENSE) and the source-file notices.
