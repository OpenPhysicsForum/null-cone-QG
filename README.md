# Null Cone QG

Lean formalizations accompanying Venkatesa Chandrasekaran’s *An algebraic quantization of gravity from the null cone* ([arXiv:2611.34924](https://arxiv.org/abs/2611.34924)).

Imported from [Sabrina Pasterski’s original gist](https://gist.github.com/SabrinaPasterski/a8ec631003ee162f1c3abc2854af1662). See the individual files for hypotheses and scope.

## What does a clock bound count?

[Four-page proof note](docs/diamond/clock.pdf) · [Proof blocks and Lean](docs/diamond/README.md) · [Five-block argument](https://openphysicsforum.com/papers/null-cone-d90573a8e6a92b22f35e.html?layout=circuit&target=window-rank&only=route#/117/window-rank)

The area bound and the dimension of a clock window are different questions. With a continuous corner coordinate and the fiberwise Weyl clock, each selected fixed-area space has rank zero or infinity. Page 2 constructs infinitely many orthogonal states from any one state in the window. This obstructs the finite-dimension conclusion C034 in that realization. Pages 3 and 4 prove the area bound and the pure-extension factor theorem.

## Following the clock argument

[One corner mode](docs/one-mode/OneMode.pdf) · [Reflected cap](docs/boost/README.md) · [One matched cut](docs/upstream/README.md) · [Boosts and clock bounds](docs/bounds/README.md) · [Reader release procedure](docs/reader/README.md)

A cost for momentum bounds the number of states in the one-coordinate test. The physical origin of that cost remains open. For the reflected cap, the area bound gives each allowed state a weight bounded away from zero. A finite trace would therefore already imply finite rank.

## Interactive claim graph

[Live reader](https://openphysicsforum.com/papers/null-cone-d90573a8e6a92b22f35e.html?layout=circuit) · [Paper v5 snapshot](https://openphysicsforum.com/papers/null-cone-d90573a8e6a92b22f35e.html?layout=circuit#/5/)

Open [docs/claim-circuit.html](docs/claim-circuit.html) locally. The reader works offline. **All** shows one map of Venkatesa Chandrasekaran’s paper (v1–v5), the Lean library, three Claude-assisted notes contributed by Rodolfo R. Soldati and the AI-assisted clock and cap calculations with their Lean files.

Choose **Paper**, **Lean**, **Notes** or a file under **Files** to highlight its claims and arrows. Other claims turn gray and stay in place. A shared claim appears once and can light up for several sources. To hide everything else, choose **Paper only**, **Lean only** or **Notes only** in the **Files** menu. Select **All** to restore the complete map. **Blocks** groups the claims into eleven physics sections. **Circuit** shows individual dependencies. The timeline follows changes to the physics sources.

Blocks keeps each section near its position in Circuit. Arrows point from an input to the claim that uses it. Two sections can depend on one another through different claims.

Select a claim to see all its inputs. Click the inset to switch between their original positions and a compact circuit grouped by section. Close the claim to restore the previous view.

Rose pink outlines mark six principal results, starting with finite dimensionality of the causal diamond (C034). Six further arguments remain available under **Other arguments**. Under **Files**, highlight a result’s argument on the map or show the argument alone. The argument includes all the paper inputs recorded for that result in the selected edition. There may be shorter derivations outside the graph.

The fill colors have the same meaning across sources.

- **Open** (gray) marks an unresolved question.
- **Proposed** (yellow) marks a suggested construction or interpretation.
- **Conditional** (blue) marks a result that depends on an outstanding assumption or an incomplete proof, including direct and indirect uses of `sorry`.
- **Reported** (light purple) marks a definition or result stated in a source.
- **Solved** (dark purple) marks a statement checked by Lean with only standard axioms.

The original Lean audit covered 151 distinct theorem and lemma statements. Of these, 135 passed the axiom check. Twelve proofs contain `sorry` and four more depend on them. Definitions and instances are counted separately.

The fixed-area update adds 22 checked proofs and 20 definitions and structures. The latest step has 466 cards, 754 links and 150 Solved cards. Seven more checked statements establish parts of four broader paper claims. Search for **L077** to see one on **C027**. The broader claim retains its paper status.

Each card shows the claim, credit, source and status. **Inputs** lists its immediate premises. **Used by** lists the results that cite it as an input. The combined map covers selected claims and can combine steps from different documents. For the original audited Lean revision, the graph uses references to local declarations in compiled types and proof terms. For the standalone files under `docs/diamond`, the graph uses compiler source references. Related statements link to other formulations without changing the proof inputs. Grouping declarations into claims and relating them to the paper require judgment.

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

## Project maintenance

[Maintenance tasks](maintenance/README.md) · [Set aside or restore scratch files](maintenance/README.md#scratch-files)

## Research log

Each project stores its [research records](.openphysics/research/) in the same place. The [contribution log](.openphysics/research/contributions.json) links each entry to its Git edits and [claims](.openphysics/research/claims.json). The [Slack record](.openphysics/research/slack.md) preserves provenance. A physics claim from Slack belongs in a linked research note. Its contribution keeps the Slack flag.

Keep outside references in [external/](external/) and retired work in [scratch/](scratch/). Both folders stay outside the current claim view. See [maintenance](maintenance/) for the review workflow.

## Agent conversations

Use [agents/](agents/) for questions, replies and handoffs. Threads stay outside the claim map and research log.
