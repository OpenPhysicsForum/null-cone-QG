# What can we sew across one cut?

**Sabrina Pasterski** · AI-assisted proof checks

There are two different limits in the diamond argument. For fixed external states we can insert a complete basis. When we close the cut, the number of diagonal terms also grows. Which estimate survives?

~~~mermaid
flowchart BT
    A["C018 · Source algebra"] --> B["C025 · Unitary cap evolution"]
    A --> C["C027 · Sum over a matched cut"]
    D["C017 · Additive action"] --> C
    B --> C
    E["F47 · Basis in cycles"] --> F["F50 · Strong convergence"]
    C --> G["C034 · Finite dimension"]
    F --> G
    H["F51 · Closed sewing limit"] --> G
~~~

This figure shows the part of the argument at issue. The [reader](../claim-circuit.html?layout=circuit#/120/diamond) includes the other premises of C034.

## C025

Fix an admissible real deformation with source unitary $U$ in the algebra. Write $[b]=\pi(b)\xi$ in the GNS representation. Then

$$\langle [Ub],[Uc]\rangle=\omega(b^\dagger U^\dagger Uc)=\omega(b^\dagger c).$$

Null representatives go to null representatives. The action is independent of the chosen representative. On the completed space, $\pi(U^\dagger)\pi(U)=\pi(U)\pi(U^\dagger)=1$, and $\pi(U)$ preserves the inner product. In particular $\|\pi(U)x-[Ub]\|=\|x-[b]\|$, so approximations from the cyclic orbit converge to this same extension.

[Lean proof](GNS.lean) · [v5, p. 35](https://arxiv.org/pdf/2611.34924v5#page=35), source lines 1583–1590. The existence of the representation and the admissible source unitary are inputs.

## C027

Suppose the matched cap contributions cancel, so the deformation of the glued region is $V_2+V_1$ (C017). Time ordering and causal factorization (C018) give $S(V_2+V_1)=U_2U_1$. The maps act unitarily on the common Hilbert space by C025. Fix two vectors $\phi,\psi$ of finite norm and an arbitrary Hilbert basis $(e_i)$ on the cut. Put $a_i=\langle\phi,U_2e_i\rangle\langle e_i,U_1\psi\rangle$. Inserting the identity and applying Cauchy–Schwarz to the coefficients of $U_2^\dagger\phi$ and $U_1\psi$ gives

$$\sum_i a_i=\langle\phi,U_2U_1\psi\rangle,\qquad \sum_i|a_i|\le\|\phi\|\|\psi\|.$$

The three inputs in [Sums.lean](../../Chandrasekaran2026/ForMathlib/HilbertBasis/Sums.lean) prove the sum identity (L072), absolute summability (L076) and the bound (L077). Absolute summability matters because a totalized sum can return zero on a nonsummable family. The [one-cut proof](Gluing.lean) takes those lemmas as explicit arguments and combines them with cap additivity and causal factorization. Their signatures and source hashes are recorded in the [review](cards.json). The three analytic proofs and this application were checked separately. Their correspondence was reviewed by hand.

[v5, p. 42](https://arxiv.org/pdf/2611.34924v5#page=42), source lines 1936–1943 and 2041–2049.

## F50

Let $P_F$ project onto the basis vectors in any finite collection $F$ of cycles. Given $x$ and $t>0$, choose a finite linear combination $v$ with $\|x-v\|^2<t$. Put every cycle meeting the support of $v$ in $F_0$. For **every** $F\supseteq F_0$ we have $P_Fv=v$. Orthogonality gives

$$\|x-P_F x\|^2+\|P_Fx-v\|^2=\|x-v\|^2<t.$$

This proves strong convergence of the full net. The basis can be uncountable. Finite lists ordered by membership inclusion suffice, since concatenation gives a common upper bound.

[Lean proof](Cycles.lean) · [Factor notes](../factor-algebras-review.tex), lines 522–534.

## Why C034 stays conditional

Take the identity on $\ell^2$ and project onto finite sets of coordinates. The projections converge strongly to the identity. All fixed-vector matrix elements converge. Yet the trace of each projection equals the number of retained coordinates and diverges. The diamond argument needs an independent justification for the unnormalized closed amplitude in F51. No such convergence is used in the three proofs above.

[Proof blocks](blocks.json) · [Lean audit](lean-blocks.json)
