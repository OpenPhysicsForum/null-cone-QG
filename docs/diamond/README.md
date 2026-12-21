# What does a clock bound count?

[Read the four-page note](clock.pdf) · [TeX](clock.tex) · [Proof blocks](blocks.json) · [Lean dependencies](lean-blocks.json)

Read each figure from the bottom up. The numbers below the titles identify the same statements in the reader. Each of the three diagrams is generated from the direct inputs recorded in `blocks.json`.

| Proof | Where it applies | Lean |
| --- | --- | --- |
| [N79 · Clock window](<https://openphysicsforum.com/papers/null-cone-d90573a8e6a92b22f35e.html?layout=circuit&target=window-rank&only=route#/117/window-rank>) | A retained continuous corner coordinate with the fiberwise Weyl clock. Each window at fixed area has zero or infinite rank. | [Window.lean](Window.lean) proves infinite rank in an abstract multiplication model from nonzero range, diffuseness and commutation. |
| [N84 · Area bound](<https://openphysicsforum.com/papers/null-cone-d90573a8e6a92b22f35e.html?layout=circuit&target=supported-window&only=route#/117/supported-window>) | The ordered clock form on its support. An upper clock cutoff bounds the area. | [Area.lean](Area.lean) checks the scalar inequality after the operator estimates. |
| [N89 · Type I factor](<https://openphysicsforum.com/papers/null-cone-d90573a8e6a92b22f35e.html?layout=circuit&target=factor-theorem&only=route#/117/factor-theorem>) | A unital inclusion with the stated incoming representation. Every pure extension generates a type I factor before the clock restriction. | [Factor.lean](Factor.lean) checks the algebraic argument using a cyclic representation with explicit analytic hypotheses. |

## Relation to v5

The paper's finite-dimensional conclusion C034 and its nonzero fixed-area window cannot both hold in the realization on pages 1–2. The Weyl symbol fixes the action on test functions. A choice of self-adjoint domain can matter for commutation. The note spells out the domain it uses. It makes no claim that every possible realization has this property.

The area estimate applies even when the clock form is densely defined only on its support. The pure extension on page 4 prescribes the incoming restriction. Additional gravitational source overlaps are a separate requirement.

## Reproduce

Run from this directory using Python 3.11, pdfLaTeX with TikZ and the repository's Lean 4.36.0.

```sh
python3 -B draw.py
pdflatex -halt-on-error clock.tex
python3 -B audit.py
```

The three standalone Lean files use Init. The audit checks every theorem, including private helpers, with warnings treated as errors. It records dependencies from the compiler's source references in the generated `.ilean` files, grouping projections with their structures. These references can differ from dependencies in fully elaborated proof terms. Definitions have no proof status. The analytic construction and its physical interpretation are in the note.

This AI-assisted research note and its proof blocks are separate from the paper. The reader's comparison links help locate the corresponding paper claims. They add no proof dependencies.
