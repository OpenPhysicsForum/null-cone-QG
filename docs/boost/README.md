# What does the reflected cap weigh?

Fix $0<\epsilon<1$, a finite clock cutoff $\ell$, and $G_N,\hbar>0$.
Write $A\ge0$ for the self-adjoint area operator and $P$ for the orthogonal clock projection.
We ask what follows **if** the window uses the ordered clock on each area sector and the future cap is prepared by an imaginary half turn followed by an isometry.

The arrows run from the premises to the conclusion. The labels match the [reader](../claim-circuit.html?layout=circuit#/119/ent-boost).

~~~mermaid
flowchart BT
  A["Ordered clock on every area sector · C028"] --> B["Area bound · C030"]
  R["Sector estimates · N83 and N84"] --> B
  B --> W["Continue the boost on the window · N97"]
  W --> C["Reflected weight · C031"]
  U["Isometric cap evolution and half-turn prescription · N98"] --> C
  L["Adjoint, product and diagonal weight · L187, L188, L192"] --> C
  C --> T["Finite trace iff finite rank · N99"]
  B --> T
~~~

## C030

Suppose $P$ is the measurable sum or direct integral of the ordered spectral windows **on every multiplicity** of $A$. The [sector estimates N83 and N84](../diamond/clock.pdf#page=3) give, at area $a>0$,

$$Q_a[x]\ \ge\ (1-\epsilon)\sqrt{a/(4\pi)}\,\|x\|^2.$$

Indeed the integrated radius is bounded by $\sqrt{4\pi a}$ by Cauchy–Schwarz, while positive focusing bounds its exponential from below by the identity. The ordering places the inverse square root of the integrated radius on both sides. On a spectral window $Q_a[x]\le\ell\|x\|^2$. Thus the projection is zero above $a_*=4\pi\ell^2/(1-\epsilon)^2$. The zero-area sector obeys the bound automatically. Integrating gives $0\le PAP\le a_*P$, and $P$ reduces $A$. The argument uses no discrete area spectrum. Embedding a single incoming space in a larger representation would leave its orthogonal complement uncontrolled.

## N97

The generator $K=A/(8\pi G_N\hbar)$ is bounded on $P\mathcal H$ by the preceding estimate. On this subspace the series for $e^{izK}$ converges in norm on each compact set, by comparison with $e^{|z|a_* /(8\pi G_N\hbar)}$. It gives the unique entire continuation of the real boosts. At $z=i\pi$ it equals $W=e^{-A/(8G_N\hbar)}$ restricted to the window.

## N98

Assume that the physical preparation is this half turn followed by cap evolution $U$, with $U^\dagger U=I$. The spectral argument alone cannot identify the gravitational path integral with this prescription.

## C031

The map is $C=UWP$. The adjoint reverses the order. Since $P,W$ are self-adjoint,

$$C^\dagger C=PWU^\dagger UWP=PW^2P=P e^{-A/(4G_N\hbar)}P.$$

This multiplication needs no interchange of $P$ and $W$. At fixed area $a$, each allowed unit vector has squared preparation norm $e^{-a/(4G_N\hbar)}$. For continuous spectrum the weight is understood fiberwise. The abstract adjoint, product and fixed-weight steps are [checked in Lean](Cap.lean). Lean takes the maps and their adjoint relations as inputs. It does not construct the spectral continuation.

## N99

On the window,

$$e^{-a_* /(4G_N\hbar)}P\ \le\ C^\dagger C\ \le\ P.$$

Sum over any finite orthonormal set in the window. If its size is $n$, the sum lies between $n e^{-a_*/(4G_N\hbar)}$ and $n$. Taking the supremum proves that the positive trace is finite exactly when the window has finite rank. This is why assuming a finite closed amplitude identified with that trace would already assume the missing step in C034.

The corresponding paper argument is in [V. Chandrasekaran, v5, p. 49](https://arxiv.org/pdf/2611.34924v5#page=49), lines 2383–2409 of the TeX source. This is an AI-assisted calculation. [Proof blocks](blocks.json) · [Audited declarations](lean-blocks.json)
