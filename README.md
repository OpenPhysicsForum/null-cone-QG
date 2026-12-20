# Null Cone QG

Lean formalizations accompanying Venkatesa Chandrasekaran’s *An algebraic quantization of gravity from the null cone* ([arXiv:2611.34924](https://arxiv.org/abs/2611.34924)).

Imported from [Sabrina Pasterski’s original gist](https://gist.github.com/SabrinaPasterski/a8ec631003ee162f1c3abc2854af1662). See the individual files for hypotheses and scope.

## Interactive claim graph

Open [docs/claim-circuit.html](docs/claim-circuit.html) in a browser after cloning or pulling the repository. It works offline. **Blocks** shows the paper sections. **Circuit** shows the individual claims. Select a claim to see its direct inputs, later uses and source page. Search by title or ID, then press Enter.

The timeline combines five paper versions with repository commits through [e989e5a](https://github.com/OpenPhysicsForum/null-cone-QG/commit/e989e5a78e7719526d9806ec8593ad0f811701ff). **Updates → Check GitHub** checks for newer commits online. Changes to the reader or Lean files do not change the paper’s claim statuses automatically.

The colors distinguish open questions, conditional statements, reported results and proposals. **Lean** links related declarations and explains their assumptions. A link alone does not certify a paper claim. Two sections can have arrows in both directions when different claims in each section use results from the other.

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

With Lean and Lake installed, run `lake update` followed by `lake build`. Dependencies and toolchain are specified in `lakefile.toml` and `lean-toolchain`. This repository import has not yet been build-verified.

## Contributing

Suggestions and pull requests are welcome.

## License

Apache 2.0; see [LICENSE](LICENSE) and the source-file notices.
