# Challenge and solution

[Challenge.lean](Challenge.lean) states, in five theorems, the operator-algebraic chain by which
[arXiv:2611.34924v3](http://arxiv.org/abs/2611.34924) obtains a type I algebra, steps S3 to S5 of
[docs/factor-algebras-review.tex](docs/factor-algebras-review.tex): a pure state has an irreducible GNS
representation, so the von Neumann algebra it generates is all bounded operators, a type I factor,
and its corner on a closed subspace is again all bounded operators on that subspace. It is the
only Lean file in this repository besides [Solution.lean](Solution.lean) that refers to the
paper. The library under `Chandrasekaran2026/ForMathlib/` names only the mathematics, because it
constructs no spacetime region, null cone or causal diamond; the physical reading lives in the
challenge's comments, where each hypothesis is labelled with the assumption it encodes. The
finiteness of the diamond's Hilbert space (step S5) is such a hypothesis, not a theorem.

[Solution.lean](Solution.lean) restates the five theorems verbatim and proves each in one line
from the library. `lake comparator`, configured by [comparator.json](comparator.json), checks
that every theorem named there has the same statement in both files, including every definition
the statements use, and that its proof uses no axiom beyond `propext`, `Quot.sound` and
`Classical.choice`. A proof that rests on a `sorry` uses the axiom `sorryAx` and is rejected.

The trusted base is everything the challenge imports: Mathlib, Physlib, and the two
definitions-only files
[Chandrasekaran2026/ForMathlib/VonNeumannAlgebra/Basic.lean](Chandrasekaran2026/ForMathlib/VonNeumannAlgebra/Basic.lean)
and
[Chandrasekaran2026/ForMathlib/CStarAlgebra/GNS/Basic.lean](Chandrasekaran2026/ForMathlib/CStarAlgebra/GNS/Basic.lean).
Reviewing these two files, together with the statements of the challenge, is enough to know what
an accepted solution proves.

The comparator has not been run yet. It builds both files in a `bwrap` sandbox, which exists only
on Linux; on macOS it runs only with `lake comparator --inadvisably-no-sandbox`, acceptable here
since all the code involved is ours. Until the `sorry`s of the library are proved, it is expected
to reject the solution for `sorryAx`; a statement mismatch would instead mean that the challenge
and the solution have drifted apart.
