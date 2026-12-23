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

## Which limit closes the diamond?

Boundary exchange and the finite-dimension argument are separate questions. The two-state test above addresses only the first. In [Chandrasekaran v5](https://arxiv.org/abs/2611.34924v5), the two sides of Figure 32 describe the same experiment. On the left a bounded insertion has a positive amplitude. On the right every finite sum over complete cycles has a nonpositive amplitude. If these sums recover the experiment, an infinite-dimensional diamond is impossible.

The word **every** matters. We can weaken the numerical estimate on the states and still get a contradiction. But knowing the answer along a single sequence of cutoffs can give the wrong sign.

## The two sums

Write $C=C_b$, $W=C^\dagger C$. For a finite set $F$ of basis labels put

$$
v_F=\sum_{i\in F} C e_i\otimes\bar e_i,\qquad
w_F=\|v_F\|^2=\sum_{i\in F}\langle e_i,W e_i\rangle,\qquad
q_X(F)=\langle v_F,Xv_F\rangle .
$$

These are the unnormalized quantities in (5.47), (5.54) and (D.22). For self-adjoint $X$ and disjoint sets $F,G$,

$$
q_X(F\cup G)-q_X(F)-q_X(G)=2\operatorname{Re}\langle v_F,Xv_G\rangle.
$$

A single sum of the form $\langle u,P_F v\rangle$ in (4.57) is additive. The paired sum can have interference. Two cuts **can** handle interference. For fixed finite-norm end vectors and bounded $B$, the estimate behind (4.59) gives

$$
|\langle u,(B-QBP)v\rangle|
\le \|u\|\big(\|(1-Q)Bv\|+\|B\|\|(1-P)v\|\big).
$$

Thus the two projections can approach the identity independently. The issue is identifying those fixed vectors and maps for the physical closure. Simply taking $v_F$ as an end vector fails when $w_F$ grows without bound.

## A trace criterion

Let the area variable $s$ be bounded and self-adjoint. Let $C$ be bounded, $O$ bounded and self-adjoint, and $U$ the boost on the conjugate factor with phase $\eta s/(2\pi)$. Fix $t>0$ and put $X=U^\dagger O U-O-tI$. In (5.53) one takes $t=\delta_\eta/2$.

**Claim.** If $W$ has finite trace, $q_X(F)$ converges to a finite, basis-independent limit as all finite subsets are included. Conversely, if $W$ has infinite trace, there is a basis in which, beyond *any* prescribed finite set, $q_X$ is unbounded below. It suffices to require an eventual lower bound for the full directed sum in each basis to force finite trace.

For the forward direction, $C$ is Hilbert–Schmidt. Its vectorization is independent of basis with the conjugate pairing, and the squared norm of the omitted tail is the omitted weight. Boundedness of $X$ gives the limit.

For the converse, partition the spectrum into finitely many intervals of radius at most $h$, with $K h<t$ and $K=|\eta|\|O\|/\pi$. Take a basis adapted to the spectral subspaces. Some interval carries infinite diagonal weight. For any finite set $G$ in that interval the boost, after removing the central phase, moves $v_G$ by at most $|\eta|h\|v_G\|/(2\pi)$. Hence

$$
q_X(G)\le -(t-Kh)w_G .
$$

Fix any finite seed $F$. Add disjoint finite sets $G$ from this interval with arbitrarily large weight. The cross term costs at most $2\|X\|\sqrt{w_F w_G}$, so

$$
q_X(F\cup G)\le q_X(F)+2\|X\|\sqrt{w_F w_G}-(t-Kh)w_G\longrightarrow-\infty .
$$

This needs neither a common eigenbasis of $s$ and $W$ nor a positive lower bound on $W$. The latter enters when turning finite trace into finite **dimension**. With $W\ge aI$, $a=e^{-s_*}m_{b,D}>0$ from (5.46c), one gets $\dim H_D\le\operatorname{Tr}(W)/a$. Without the floor, weights $2^{-j}$ for $j\ge1$ give finite trace in infinite dimension.

## A quantitative bound from the boost phases

The phase of a boost lies on a circle even if its generator is unbounded. This gives an explicit trace bound, and also reveals which choice of basis matters. This extension uses the centered observable above. It is a separate mathematical test of the gluing assumption.

Partition the circle into $N$ disjoint arcs of width at most $2\pi/N$, taking $N$ large enough that $d=t-4\|O\|\sin(\pi/(2N))>0$. Choose the conjugate basis within their spectral subspaces. Suppose a finite seed $F_0$ satisfies $q_X(F)\ge-L$ for every finite extension $F\supseteq F_0$, including the seed. Set $A=q_X(F_0)+L$ and $B=\|Xv_{F_0}\|$. Then

$$
\operatorname{Tr} W\le w_{F_0}+\left(\frac{B+\sqrt{B^2+dNA}}{d}\right)^2.
$$

Take any finite set outside the seed and split it into arc sets $G_j$. On each arc, the boost differs from the central phase by at most $2\sin(\pi/(2N))$ in operator norm. Comparing the two expectations of $O$ gives $q_X(G_j)\le-dw_{G_j}$. Apply the lower bound separately to $F_0\cup G_j$. With $w=\sum_jw_{G_j}$, summing yields

$$
d w\le NA+2\operatorname{Re}\left\langle Xv_{F_0},\sum_j v_{G_j}\right\rangle\le NA+2B\sqrt{w}.
$$

The seed interferes with a single sum of orthogonal vectors. Bounding each cross term separately would lose a factor of $\sqrt N$. Solve the quadratic in $\sqrt w$ and take the supremum over finite sets.

**Why the basis matters.** Take $C=I$, let the boost swap each consecutive pair on the conjugate factor, and let $O$ project onto the span of $e_i\otimes\bar e_{i\mathbin{\mathrm{xor}}1}$. With $t=1$, every finite subset of the original basis gives zero. In the swap eigenbasis, every finite subset of the positive eigenspace gives minus its size. The trace is infinite. A bound in one arbitrary basis misses the obstruction. The unresolved physical step is to justify a bound in an adapted basis, or a suitable alternative such as the complete cycles below.

## How much error can the cycle argument tolerate?

For the cycles in (D.25), at most one weight per cycle lies outside the chosen interval, with weight at most one. The other $r-1$ weights are at least $a$. The outside fraction is therefore at most $f=1/(1+a(r-1))$. In an interval of radius $h\le s_*$, equation (5.48) gives the margin

$$
b=t-K\sqrt{h^2+(s_*^2-h^2)f}.
$$

Choose $h$ small and then $r$ large so $b>0$. Every finite union of cycles of rank $n$ satisfies $q_X\le -b w_F\le-abn$. A fixed positive uncut value $Z$ would require an absolute discrepancy of at least $Z+abn$. Even an error $o(n)$ along these unions gives a contradiction. This last estimate concerns **unnormalized** amplitudes with all physical parameters held fixed.

## A cutoff that hides the problem

Pair the basis labels as $(0,1),(2,3),\ldots$. Take $C=I$ and a boost acting by $+1,-1$ on each conjugate pair. These phases come from a bounded two-valued area operator. Write $S$ for the swap in a pair. Use the product observable

$$
O=\left(\bigoplus_j -\tfrac{\gamma_j}{2}S\right)\otimes
\left(\bigoplus_j S\right),\qquad
\gamma_0=1,\quad\gamma_{j>0}=\tfrac12,\quad t=\tfrac12 .
$$

The boost flips the sign of $O$. Each complete pair contributes $2\gamma_j-1$ to $q_X$ and each singleton contributes $-1/2$. The first $n$ complete pairs give **1**. Add the even label from each of the next $n$ pairs and the answer becomes **$1-n/2$**. Both families are nested and exhaust the same basis. The [exact arithmetic test](../../scripts/test_sewing_limits.py) checks the contractions directly.

This example separates cutoff prescriptions. It does not realize the gravitational preparation or disprove the paper. The physical question is whether the geometry with the specified insertion enforces convergence for the cycle sums of Figure 32, or the stronger unrestricted gluing used in the trace criterion. A proof that identity closure already has finite weight would also settle the dimension bound directly. Invoking (5.55) for that purpose would assume the conclusion.

## Commuting cutoffs can reverse the sign

Does using the same cutoff on both copies of the cut settle the sign in the argument around (5.48) of v5? Even a cutoff that commutes with the boost can select the wrong proportions of states.

Take infinitely many cycles of 64 orthonormal states each. On each cycle the generator $s$ has eigenvalue $\pi$ on state 0 and zero elsewhere. At $\eta=2\pi$ the boost $U=e^{is}$ flips the sign of state 0. Let $S$ interchange states 0 and 1 and annihilate the other 62. With identity preparation $C=I$ and $O=-S\otimes\bar S/2$, conjugation on the second copy reverses the sign of $O$. The centered observable is

$$
X=\Delta_\eta O-\tfrac12 I=S\otimes\bar S-\tfrac12 I.
$$

For the unnormalized paired vector $\sum_a |a\rangle\otimes|\bar a\rangle$ over retained labels, the swap contributes 2 per intact pair. Each label costs $1/2$. A full cycle gives $2-32=-30$, while the pair alone gives $2-1=1$. The rms generator about zero on a full cycle is $\pi/8<1/2$.

Use the same projection $R_m$ on both output copies. Keep the first $m$ cycles in full and only the pairs in cycles $m+1$ through $31m+1$. These finite-rank projections increase strongly to the identity and commute with the boost. With a further cutoff at cycle $J$, the sum is

$$
q_{m,J}=-30\min(m,J)+\min(\max(J-m,0),30m+1).
$$

Removing the projection first gives $-30J$. Exhausting the cycles first gives **exactly +1** for every $m$. The incomplete cycles supply just enough extra pairs to reverse the sign. Dividing by the retained dimension gives $1/(124m+2)$, which tends to zero.

This bounded model isolates a missing control on how the regulator weights sectors. Whether the physical gluing prescription enforces that control remains open. See the [exact tests](../../scripts/test_regulated_cycles.py).

## How accurately can fixed endpoints reproduce the cut?

Take a finite family of complete cycles. Let $P_j$ project onto cycle $j$ and $P_F=\sum_{j\in F}P_j$. Write $q_F$ for the real, unnormalized amplitude on a subunion $F$. Suppose the endpoints in a single application of (4.57) have $\|u\|\|v\|\le B$. How small can the largest error be over **all** subunions?

Each cycle gets one number $c_j=\operatorname{Re}\langle u,P_jv\rangle$. Orthogonality and Cauchy–Schwarz give $\sum_j|c_j|\le B$. Conversely, choose a unit vector in each nonempty cycle and give the two endpoints coefficients $\sqrt{|c_j|}$ and $\operatorname{sgn}(c_j)\sqrt{|c_j|}$. This realizes every such list, with real amplitudes. Taking a real part cannot increase the error against a real target.

Let $A_{Fj}=1_{j\in F}$. The exact least uniform error is

$$
E_B=\min_{\|c\|_1\le B}\|q-Ac\|_\infty
=\max_{\|y\|_1\le1}\bigl(y\cdot q-B\|A^Ty\|_\infty\bigr).
$$

Indeed the maximum of $y\cdot(q-Ac)$ over the unit ball gives the largest absolute error. Both balls are compact and convex in finite dimensions and the pairing is bilinear, so minimax interchanges the two optimizations. Minimizing over $c$ gives the stated penalty. A single choice of $y$ therefore tests every possible pair of endpoints at once.

For two cycles let the singleton amplitudes be $-1,-1$ and the joint amplitude $-4$. These are the values of $-|z_1+z_2|^2$ on indicator vectors. The joint value alone forces error at least $4-B$. Weighting the singletons by $1/3$ each and the union by $-1/3$ cancels every additive prediction and forces error at least $2/3$. Taking both coefficients equal to $-\min(B/2,5/3)$ attains the larger bound. Even arbitrarily large endpoints cannot remove interference.

For the commuting-cutoff model above, $n$ complete cycles have $q_F=-30|F|$. Here $E_B=\max(30n-B,0)$ by the full union and equal coefficients. More generally a strict margin $q_F\le-bw_F$ gives $E_B\ge bw_F-B$ for each $F$. If the weights grow without bound, no fixed finite budget permits a bounded absolute error.

The finite tests also suffice globally for a **scalar** representation. Suppose every finite family admits error at most $\epsilon$ with the same $B$. In the compact product $[-B,B]^J$ impose the error inequalities and $\sum_{j\in F}|c_j|\le B$ for every finite $F$. Any finite collection involves only finitely many cycles, so these closed constraints have a common solution by compactness. The square-root construction then gives fixed finite-norm endpoints for all finite subunions. The test does not identify those endpoints with physical states of the cobordisms or justify replacing a paired cut by a single composition.

[Exact finite certificates](../../scripts/test_cycle_budget.py)

## How much sewing error can a dimension bound tolerate?

Let $τ$ be a finite positive functional on **all** bounded operators of a nonzero complex Hilbert space. Write $m=τ(I)>0$. For contractions $a,b$ define the worst violation of exchange by

$$
D(τ)=\sup_{a,b}\bigl[τ(a^*bb^*a)-τ(a^*a)τ(b^*b)\bigr].
$$

The scale of $τ$ matters. If $m\ge 1/2$ and $D(τ)\le ε<1/4$, then

$$
\dim H\le \left\lfloor\frac{m}{\sqrt{1-4ε}}\right\rfloor .
$$

Thus a uniform absolute error below a quarter still bounds dimension in this normalization. At a quarter the normalized matrix trace allows arbitrarily large dimension. The argument does not show that a gravitational preparation achieves such uniform accuracy.

**Exact finite test.** In dimension $n$, write $τ(x)=\operatorname{Tr}(ρx)$. Let $U_r$ and $L_r$ sum the largest and smallest $r$ eigenvalues of $ρ$, with both sums zero for $r=0$. Then

$$
D(τ)=\max_{0\le r\le n} U_r(1-L_r).
$$

Fix $a$ and the two singular bases of $b$. The defect is linear in the squared singular values of $b$, individually ranging from zero to one. A maximum therefore occurs for a partial isometry with initial and final projections $e,f$ of equal rank $r$. Write $x=τ(a^*fa)$. We have $x\le τ(a^*a)$ and $x\le U_r$, since $a^*fa$ is a positive contraction of rank at most $r$. Also $τ(e)\ge L_r$. The defect is at most $x(1-L_r)$. When $L_r>1$ it cannot beat zero. Otherwise the bound is attained by taking $b$ to be the projection onto the bottom $r$ eigenvectors and $a$ an isometry from the top $r$ onto that subspace, zero on its complement.

**Dimension.** At fixed mass, $U_r\ge mr/n\ge L_r$. The scalar density $ρ=(m/n)I$ minimizes the defect, with value $\max_r (mr/n)(1-mr/n)$. For $m\ge 1/2$, take $r$ nearest to $n/(2m)$. The distance from $mr/n$ to $1/2$ is at most $m/(2n)$, giving the bound above. For $0<m<1/2$, the maximum for a scalar density occurs at $r=n$ and equals $m(1-m)$ in **every** dimension. The same lower bound follows by setting $a=b=I$.

In infinite dimension choose $N$ isometries onto mutually orthogonal subspaces. At least one range projection $p$ has $τ(p)\le m/N$. Taking its isometry as $a$ and $b=p$ gives a defect at least $m(1-m/N)$. Since the positive term is at most $m$, the supremum is exactly $m$. This step needs no assumption of normality.

**What the physics would have to supply.** If both squared norms differ from $P=τ(a^*a)τ(b^*b)$ by at most $δ$ and the real mixed overlap differs from $Q=τ(a^*bb^*a)$ by at most $δ$, positivity gives $Q-δ\le P+δ$. The dimension estimate then applies with $ε=2δ$ if the errors are uniform over contractions and the preparations share one positive inner product. Checking a few insertions cannot establish this uniform statement.

[Exact finite tests](../../scripts/test_exchange_defect.py)

## An error in the inequality or an error in the equality?

Exchange asks for $Q\le P$. Requiring $|Q-P|\le ε$ is a different physical assumption. For example, with the ordinary trace on two states and $a=b=I$ we get $P=4$ and $Q=2$. The inequality holds, but the difference has magnitude two. Accuracy of the three entries in the proposed Gram matrix would bound the violation of the inequality. It would not force the two preparations to be almost identical.

For finite matrices keep the preceding notation. The opposite signed maximum over contractions is
$$
\sup(P-Q)=\max_{0\le r\le n}
\left[U_r U_{n-r}+(U_r-1)_+ L_r\right].
$$

To see this, fix $a$ and again take $b$ to be a partial isometry. Its initial space can maximize $τ(e)$ independently of its final space, so take $τ(e)=U_r$. The expression to maximize is $τ(a^*(U_r I-f)a)$. If $U_r\le1$, discard the nonpositive part on the range of $f$ and send the highest-weight $n-r$ directions isometrically into its complement, killing the rest. If $U_r>1$, write the operator as $(U_r-1)I+(I-f)$. The upper bound $(U_r-1)m+U_{n-r}$ is attained by extending the same isometry to a unitary.

At fixed $m$ both signed maxima are minimized by the flat spectrum. For the second one use that $p u+(p-1)_+(m-u)$ is increasing in $p,u$ on $0\le p,u\le m$, with $p=U_r$ and $u=U_{n-r}$. In the flat case put $z=mr/n$. The two expressions to maximize over that grid are $z(1-z)$ and $z(m-z)+(z-1)_+z$. The grids become dense in $[0,m]$. Their continuous maxima give the threshold

$$
E(m)=
\begin{cases}
m(1-m),&0<m<1/2,\\
1/4,&1/2\le m\le1,\\
m^2/4,&1<m\le4/3,\\
m(m-1),&m>4/3.
\end{cases}
$$

For the second expression the branch below $z=1$ is a parabola with vertex at $m/2$. Above one the maximum is at $z=m$. Comparing these two values gives the break at $4/3$. The first expression controls the threshold up to $m=1$.

Consequently, arbitrarily large **finite** matrix dimensions are compatible with the absolute bound exactly when $ε\ge E(m)$. At equality the flat spectrum works in every dimension. Below the threshold, a nearest grid point loses at most $m^2/(4n^2)$ at an interior maximum, and the endpoints are exact. This yields $n\le m/(2\sqrt{E(m)-ε})$ whenever the bound is feasible. This statement concerns the matrix model. It does not supply a gravitational sewing rule.

[Exact tests for both signs](../../scripts/test_absolute_exchange.py)

## How finely must we resolve the area?

Figure 35 closes two copies either separately or in a single cycle. If the normalized two-copy trace is a purity, it cannot exceed one. Could that fact alone tell us that the area spectrum is discrete?

Equation (5.87) of arXiv:2611.34924v5 already writes a counting measure. To test the converse, replace it by an arbitrary nonzero finite positive measure $N$ on $[0,S]$. Keep the weights in (5.88) and put
$$
g(s)=e^{-s}e^{-(s-b)^2/(2σ^2)},\qquad
R=\frac{\int g^2\,dN}{(\int g\,dN)^2}.
$$
For a genuine counting measure the denominator contains all pairs of states, including the equal pairs that contribute to the numerator.

Suppose that at each point $b$ in the support we can take a sequence of widths tending to zero with $R≤1$, keeping the same measure. Then **every support point has mass at least one**. This includes singular measures and endpoints.

Indeed, set $dP=g\,dN/\int g\,dN$ and let $B_r$ be the interval of radius $r$ about $b$, clipped to the window. Comparing the tail with the inner half of the interval gives
$$
P(B_r^c)≤e^S\frac{N([0,S])}{N(B_{r/2})}e^{-3r^2/(8σ^2)}.
$$
Cauchy–Schwarz gives $P(B_r)^2≤R N(B_r)$. First shrink the width at fixed $r$, then shrink $r$. The remaining point has mass at least one. Finiteness bounds the number of points by the total mass. Conversely, masses at least one suffice by expanding the square in the denominator. Even a single atom of mass $3/2$ passes. Integrality requires more input.

## A continuous component that passes broad tests

In (5.86) the variance is $σ^2=λb$. Scanning all positive centers need not resolve every part of the spectrum. Fix any $λ_0>0$ and test all $λ≥λ_0$. On $[0,3]$ take
$$
N=Mδ_1+\mathbf{1}_{[2,3]}\,ds,\qquad M=\exp(2\max(0,1/λ_0-1)).
$$
For $2≤s≤3$,
$$
\log\frac{g(s)}{g(1)}
=(s-1)(1/λ-1)-\frac{s^2-1}{2λb}≤\log M.
$$
Thus $g≤M g(1)≤\int g\,dN$ on the full support. Multiplication by $g$ and integration give $R≤1$ for every tested center, despite the continuous interval. Near $b=0$ the width even tends to zero, but the center moves away from that interval.

The restriction $λ≥λ_0$ belongs to this example. If the exact ratio bound is available for every positive $λ$ at fixed positive $b$, the first argument applies there. For the endpoint zero choose $λ=1$ and let $b$ decrease to zero. Then $g(s)=e^{-b/2}e^{-s^2/(2b)}$, exactly the endpoint Gaussian up to a constant that cancels. A semiclassical estimate at fixed $λ$ as the window grows does not by itself justify shrinking $λ$ in a fixed window. The four-boundary overlap remains a separate question.

## Can a change of normalization save exchange?

Take two states with areas $s_0<s_1$ and center the Gaussian at $s_0$. With the boost weight and preparation in (5.36)–(5.38) of arXiv:2611.34924v5, the ratio of the larger to the smaller weight is
$$
R=\exp\left(s_1-s_0+\frac{(s_1-s_0)^2}{2σ^2}\right).
$$
Assume the closing functional is a common positive scalar times this weighted trace, and allow all matrix contractions. The scalar may depend on the width. It changes the empty weight $m$, but leaves $R$ unchanged.

For a density $ρ≥0$ let $τ(x)=\operatorname{Tr}(ρx)$, $m=τ(I)$ and
$$
D=\sup_{\|a\|,\|b\|≤1}\left[τ(a^*bb^*a)-τ(a^*a)τ(b^*b)\right].
$$
Let $U_r,L_r$ be the sums of the largest and smallest $r$ eigenvalues. We have $D=\max_r U_r(1-L_r)$, including rank zero. For the lower bound take $a$ to be the projection onto the heaviest $r$ states and $b$ a partial isometry from the lightest $r$ states onto them. For the upper bound fix $a$ and both singular bases of $b$. The expression is linear in each squared singular value of $b$, so its maximum occurs at zeros and ones. Now $b^*b$ and $bb^*$ are rank-$r$ projections. Thus $τ(b^*b)≥L_r$, and $0≤τ(a^*bb^*a)≤U_r$ because $a^*bb^*a$ is a positive contraction of rank at most $r$. Replacing $τ(a^*a)$ by the smaller $τ(a^*bb^*a)$ bounds the difference by $U_r(1-L_r)$ when $L_r≤1$, and by zero otherwise. For the normalized trace this reduces to maximizing $(r/n)(1-r/n)$ over integer ranks.

Exact exchange requires each state to weigh at least one. The least possible empty weight is therefore $1+R$, attained by giving the lighter state weight one. Fixing $m=1$ instead gives a worst violation $(R/(1+R))^2$, which approaches one.

## Even approximate exchange puts a floor under every weight

For any finite spectrum with $m≥1/2$ and one-sided defect $D≤ε<1/4$, **each eigenvalue is at least $\sqrt{1-4ε}$**. This strengthens the dimension bound by detecting even one state of small weight.

Write $u=(1-\sqrt{1-4ε})/2$ and $v=1-u$. A projection of weight $t$ used for both insertions gives $t(1-t)≤ε$, so no projection weighs strictly between $u$ and $v$.

Take the first rank $r$ at which the sum $U_r$ of the largest weights reaches $1/2$. Then $U_{r-1}≤u$ and $U_r≥v$. The exchange test between the largest and smallest rank-$r$ spaces gives
$$
U_r(1-L_r)≤ε=uv,\qquad L_r≥v.
$$
One candidate for the lightest rank-$r$ space uses the top $r-1$ eigenvectors and a lightest eigenvector chosen orthogonal to them. Hence $L_r≤U_{r-1}+w_{\min}$. Subtraction gives the claimed floor. The normalized trace in odd dimension $n$ attains equality at $ε=(1-1/n^2)/4$.

For the two areas above this forces $m≥(1+R)\sqrt{1-4ε}$. Thus even a width-dependent normalization cannot keep the empty weight bounded above and at least one half at fixed accuracy as $σ$ tends to zero. Letting the whole functional tend to zero would evade this test.

This obstruction concerns the proposed weighted closure. It neither identifies the physical four-boundary functional nor assumes that the semiclassical preparation can reach arbitrarily small widths. At any one accessible width it gives a finite test of the normalization.

## What do four copies tell us that two cannot?

Suppose a common finite regulator gives calibrated moments $Z_j=\operatorname{Tr}(W^j)$ of the same nonzero positive matrix $W$. In the weighted closure model $τ(x)=\operatorname{Tr}(Wx)$, let $D$ be the largest one-sided violation of exchange over matrix contractions. How large a violation do the moments alone force if we do not know the number of states?

Consider two spectra
$$
A=(1/2,1/2),\qquad B=(2/3,1/6,1/6).
$$
They have the same first two moments, $1$ and $1/2$. These data force a violation of at least $1/4$. Indeed, $Z_2/Z_1$ is a weighted average of eigenvalues. The rank-one test gives $D≥w_{\max}(1-w_{\min})≥1/4$. Spectrum $A$ attains the bound.

For $B$ the next two moments are $11/36$ and $43/216$. To see why this matters, use the ratio
$$
R(c)=\frac{Z_4-2cZ_3+c^2Z_2}{Z_3-2cZ_2+c^2Z_1}.
$$
Whenever the denominator is positive, this is an average of the eigenvalues with nonnegative weights $w_i(w_i-c)^2$. Choosing $c=1/6$ suppresses the light states of $B$ and gives $2/3$. Choosing $c=2/3$ gives $1/6$. Every spectrum matching these four numbers therefore has maximum at least $2/3$ and minimum at most $1/6$. Its violation is at least $5/9$. The spectral formula gives $5/9$ at both ranks one and two for $B$, and zero at full rank. Thus the least possible violation rises **from $1/4$ to $5/9$**, even allowing arbitrarily many states.

The separation survives measurement error. Give each moment of $B$ absolute uncertainty $δ=1/1000$. For either ratio the numerator and denominator each move by at most $(1+|c|)^2δ$. Lower the numerator and raise the denominator at $c=1/6$. Reverse these changes at $c=2/3$. Both denominator intervals stay positive. Substitution into the rank-one test certifies
$$
D≥3951/7627>1/2.
$$
With just the first two intervals, $A$ is still possible. The four-interval bound is a certificate, without a claim of optimality.

The numbers here are a constructed test. Applying it to (5.88) in arXiv:2611.34924v5 requires a common normalization, controlled errors for all four traces, and the identification of the exchange functional with the weighted closure. The cyclic traces alone do not supply that last identification.

## Which two boundaries do we exchange?

Take two copies of a finite matrix block. Write the preparation on one copy as a matrix $a$ with the output on the left and the reflected input on the right. For the other copy use $b$. Exchanging the outputs gives
$$
 S_{ij;kl}=a_{ij}b_{kl},\qquad X_{ij;kl}=a_{kj}b_{il}.
$$
With the product Hilbert–Schmidt pairing, summing over the four indices gives
$$
 \|S\|^2=\|X\|^2=\mathrm{Tr}(a^\dagger a)\mathrm{Tr}(b^\dagger b),
 \qquad \langle S,X\rangle=\mathrm{Tr}(a^\dagger b b^\dagger a).
$$
The exchange inequality follows from $\|S-X\|^2\geq 0$. We can tell which legs were exchanged with just two states. For $a=E_{11}$ and $b=E_{12}$ the outputs agree, so the overlap is one. Swapping the reflected inputs gives zero.

The normalization matters even for one state. A rank-one projection $p$ has trace one. A fixed-area cap with $C_A^\dagger C_A=w_A I$ gives it weight $w_A$. Using this weighted functional in the exchange inequality with $a=b=p$ would require $w_A\leq w_A^2$, which fails for $0<w_A<1$. Preparing two copies with that cap gives two factors of $w_A$ in the mixed overlap as well as in the squared norm.

The two-boundary construction in [§5.7, equations (5.118)–(5.121)](https://arxiv.org/abs/2611.34924v5) motivates the choice of pairing. To apply the calculation across an area window we still need to check which area-changing matrix units can be prepared and whether the regulated four-boundary gluing gives these same contractions for them.

## A Phase Sensitive Test of Area Coherence

Choose normalized area eigenstates $u$ and $v$ with distinct dimensionless eigenvalues $s_u$ and $s_v$, both in the range of the same clock projection $P_D$. Assume that $P_D$ commutes with the area spectral projections and that both states can be selected by the boundary sources. These are hypotheses of the test; the supplied evidence does not establish two such states for a particular cutoff.

Equation (5.36) gives the cap operator, and equation (5.38) adds the positive Gaussian window. Write $w_i=e^{-s_i}f_b(s_i)$ for $i=u,v$. Restrict the paired cap state of equation (5.47) to these two states on both boundaries and normalize it. With $|i_L\rangle=U|i\rangle$ and $|i_R\rangle=|i^*\rangle$, the resulting state is $|\Psi\rangle=(\sqrt{w_u}|u_Lu_R\rangle+\sqrt{w_v}|v_Lv_R\rangle)/\sqrt{w_u+w_v}$.

Measure the bounded observable $Q=|u_Lu_R\rangle\langle v_Lv_R|+|v_Lv_R\rangle\langle u_Lu_R|$. Direct substitution gives $\langle Q\rangle=2\sqrt{w_uw_v}/(w_u+w_v)>0$. Apply a relative boost to the intermediate states as in section 5.4. Since its phase is $e^{i\eta s/(2\pi)}$, the measurement becomes $\langle Q\rangle_\eta=2\sqrt{w_uw_v}\cos[\eta(s_u-s_v)/(2\pi)]/(w_u+w_v)$.

For comparison, replace the coherent state by the sectorwise mixture $(w_u|u_Lu_R\rangle\langle u_Lu_R|+w_v|v_Lv_R\rangle\langle v_Lv_R|)/(w_u+w_v)$. It gives zero for $Q$ at every boost. Thus a nonzero value distinguishes these two specified preparations, while a boost scan also tests the predicted phase gap.

Section 5.7 asserts that boundary sources generate the full operator algebra and permit superpositions of different areas. Under that assertion, the rank-one factors needed for $Q$ are available; an area-preserving source algebra would not supply them. The calculation does not identify a particular radiative source, prove the existence of the two eigenstates, or establish a regulated four-boundary sewing rule. It is conditional on the stated paired-state and source-algebra assumptions.
