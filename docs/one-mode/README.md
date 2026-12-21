# One corner coordinate

[Three-page calculation](OneMode.pdf) · [Lean source](ModeWindow.lean) · [Proof diagrams](blocks.json) · [Lean dependency and axiom checks](lean-blocks.json)

For a single channel with excess costs δn², n ≥ 1, Lean proves the exact rank of the cutoff projection for integer units, including all rational ratios by rescaling. The projection keeps the threshold mode. At zero cost there is no finite rank bound. The example with an additional free channel makes the combined rank infinite even at positive cost.

The real-line calculation on pages 2 and 3 is an analytic proof. One shear-free sheet with h=q cos θ gives a confining multiplication operator, whose nonzero windows have infinite rank. Adding a positive derivative cost makes the rank finite and gives two-sided bounds proportional to δ⁻¹ᐟ² at fixed cutoff above the minimum. The extra term changes the clock. The calculation makes no assertion that the physical theory includes it or that a one-mode truncation is an invariant sector.

See V. Chandrasekaran, [v5](https://arxiv.org/abs/2611.34924v5), main.tex lines 993–1005, 1146–1165, 2071–2125, 3951–3962. The related [N79 proof](https://openphysicsforum.com/papers/null-cone-d90573a8e6a92b22f35e.html?layout=circuit#/117/window-rank) gives the general obstruction under the fiberwise realization.

## Reproduce

With Lean 4.36.0 on the path, run the following in this directory. The Lean proof needs only Init. The audit uses the compiler's local source references, checks all 13 named theorems and records seven definitions. The four examples test the threshold and degenerate cases.

```sh
lean -DwarningAsError=true ModeWindow.lean
python3 -B ../../scripts/audit_reader.py .
pdflatex -halt-on-error OneMode.tex
```

The first diagram shows the main proof steps, suppressing definitions and auxiliary identities. The second diagram shows the analytic comparison. The two JSON files keep the handwritten diagram and the compiler references separate. This local research example has no assigned paper status.
