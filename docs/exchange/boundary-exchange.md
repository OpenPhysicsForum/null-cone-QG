# What does boundary exchange count?

Can the number of states in a finite area window be bounded by closing a cylinder? The answer depends on which states the closing amplitude sees. A single matrix block with a spectator already makes the distinction.

## The missing sewing test

Write $τ$ for the positive functional obtained by closing a boundary. For operators $a,b$ put

$$
P=τ(a^*a)τ(b^*b),\qquad Q=τ(a^*bb^*a).
$$

Exchange means $Q≤P$. Gluing open cylinders by composition and reflecting them by adjoint does not suffice. On two states take $τ=\mathrm{Tr}/2$ and let $a=b$ be a rank-one projection. The empty cylinder has weight one. Every reflected single insertion has nonnegative norm squared. Disconnected closed amplitudes can be multiplied. Yet $P=1/4$ and $Q=1/2$.

What fails is positivity for a **pair of preparations on the same four labeled boundaries**. Suppose the straight and exchanged preparations have squared norms $P$ by factorization, and their mixed overlap is $Q$ by sewing. Their difference has squared norm $2(P-Q)$. The example gives $-1/2$. This test uses the identifications in [Colafranceschi et al., Fig. 8 and (3.10)–(3.13)](https://arxiv.org/abs/2310.02189). If the swap changes the sector, one must justify the common inner product and the two norm identities. Unequal squared norms give only the geometric-mean bound. The example does not satisfy a prescription that already closes with the ordinary unnormalized Hilbert trace.

## A single insertion suffices

Let $A$ be a unital complex C*-algebra with a finite positive functional $τ$ and $m=τ(1)$. To obtain exchange for every pair it suffices to establish

$$
τ(x^4)≤τ(x^2)^2 \qquad\text{for every positive }x\in A.
$$

This is necessary by taking $a=b=x$. Here is the converse. The zero functional is immediate. Otherwise use the cyclic representation $(π,H,ξ)$ of $τ$ and set $M=π(A)''$. The test passes to positive contractions of $M$ by bounded strong approximation (Kaplansky density applied to square roots, then squaring). Bounded strong convergence preserves these powers and their vector expectations.

For every projection $p$ in $M$, its weight $w=\|pξ\|^2$ obeys $w≤w^2$. Thus $w$ is zero or at least one. If $w=0$, then for every self-adjoint $h$ in $M$, the weight of $e^{-ith}pe^{ith}$ varies continuously with $t$. It stays zero. Differentiating $pe^{ith}ξ=0$ at zero gives $phξ=0$. Linearity and cyclicity give $p=0$. This step removes the need to assume that every visible rank-one projection has positive weight.

At most $N=\lfloor m\rfloor$ nonzero orthogonal projections fit. Choose a family of maximal cardinality. It sums to one and each projection is minimal, since otherwise we could add or split a projection. Each diagonal corner is scalar by the spectral theorem. Each off-diagonal corner is at most one dimensional by polar decomposition. Consequently $M=π(A)$ is a finite direct sum of matrix blocks of sizes $n_j$. In each block the functional has density $D_j$ relative to ordinary trace. Every rank-one projection weighs at least one, so $D_j≥I$.

Conversely $τ(b^*b)≥\|π(b)\|^2$ follows by summing the block traces. The operator bound $π(bb^*)≤\|π(b)\|^2 I$ gives exchange. No trace condition or normality on the original algebra was used.

## Which dimension?

The block count and the cyclic state count obey different sharp bounds,

$$
\sum_j n_j≤N,\qquad \dim H=\sum_j n_j^2≤N^2.
$$

Indeed $x\mapsto xξ$ is injective on $M$ by the positive definite block densities and has dense, hence full, range. A single $N$ by $N$ matrix algebra with ordinary trace attains both bounds. Acting instead as $a\otimes I_K$ leaves every amplitude unchanged for an arbitrary spectator $K$. Exchange cannot bound that extra multiplicity.

For the full algebra $B(\mathcal H)$ and $m>0$ there is a direct check. In infinite dimension choose arbitrarily many isometries $v_i$ with orthogonal ranges $p_i$. Exchange with $a=v_i,b=p_i$ gives $m≤mτ(p_i)$, impossible after summing. In finite dimension any unit rank-one projection $p$ is the range of a partial isometry from a rank-one projection of positive weight. The same cancellation gives $τ(p)≥1$. Hence $\dim\mathcal H≤N$. This removes the separate rank-one faithfulness hypothesis used in [ExchangeTrace.lean](../../Chandrasekaran2026/CausalDiamond/FiniteDimension/ExchangeTrace.lean) at the level of an informal proof.

## What the diamond argument uses

[Chandrasekaran, v5, §§4.8 and 5.4](https://arxiv.org/abs/2611.34924v5) uses a different test. Suppose the diamond Hilbert space were infinite dimensional. Group an orthonormal basis into cycles so that at most one vector per cycle lies outside a narrow area interval. The paper constructs an insertion $X$ with positive uncut amplitude. Equation (5.54) gives a nonpositive amplitude for every nonempty finite union of complete cycles.

Why can the terms be grouped this way? If the two sides of the cut prepare finite-norm vectors $u,v$ in the same space, then
$$
\sum_i |\langle u,e_i\rangle\langle e_i,v\rangle| \leq \|u\|\,\|v\|.
$$
By (4.57)–(4.58), summing over all the cycles must recover the uncut amplitude. A limit of nonpositive numbers cannot be positive. The physical inputs to check are the applicability of that gluing law with $X$ inserted and the uniform sign estimate over finite unions. This step does not require the four-boundary exchange inequality. The two-state example above tests C452 separately and gives no counterexample to the v5 argument.
