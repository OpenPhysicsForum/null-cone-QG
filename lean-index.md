<!-- unreviewed:claude-code-claude-opus-5-5 (2026-12-08) -->

# The Lean declarations and the paper

This index lists the definitions and the main lemmas of the Lean files in this
repository and links each to the concept of the paper that it formalizes,
assumes or imitates. The paper is version 3 of V. Chandrasekaran, *An algebraic
quantization of gravity from the null cone*, arXiv:2611.34924v3. Its central
definitions and concepts are typeset in
[lean-formalizability-notes.tex](lean-formalizability-notes.tex), one entry per
concept, and [main-defs.tex](main-defs.tex) maps them to the Lean files in the
opposite direction.

**Links.** A link on a declaration name opens the Lean file at the line of its
keyword `def` or `lemma`. A link on an equation number, such as (2.4c), opens
the notes at the entry for that equation of version 3. Both kinds of link carry
line numbers, which `python3 scripts/check_links.py` checks and
`python3 scripts/check_links.py --fix` updates after the files change.

**Status.** The sections follow the order of the paper, not the imports of
[NullCone.lean](NullCone.lean). Where the docstring of a `def` cites the paper,
it cites version 3; three of them also cite version 1, as do the module
docstrings of `NullCone.lean` and `ExchangeTrace.lean`. I did not
build the Lean files, so the statements below are described as written, not as
checked. Text marked *(Claude's reading)* is my interpretation and is not stated
in the Lean files or the paper.

## JT gravity prologue (Section 2)

### [CausalDiamondClock.lean](CausalDiamondClock.lean)

The clock and the phase states of JT gravity, and the divergence of the trace.

- [`clockReading`](CausalDiamondClock.lean#L24) (def) is the clock reading
  $u_*(w)$ at width $w$, with arguments `L`, `ε` and `w` for $L_{\mathrm{AdS}}$,
  $\epsilon$ and $w$. Paper: [(2.4c)](lean-formalizability-notes.tex#L89 "eq:jt-clock").
- [`unitClockReading`](CausalDiamondClock.lean#L31) (def) is the same reading
  divided by $L$, as a function of $x = w/(2L)$; `clockReading_eq` relates the
  two. Paper: [(2.4c)](lean-formalizability-notes.tex#L89 "eq:jt-clock").
- [`clockReading_strictMonoOn`](CausalDiamondClock.lean#L68) (lemma): for $L > 0$
  and $0 < \epsilon < 1$, the reading is strictly increasing in $w \ge 0$, so it
  measures the size of the diamond. Paper:
  [(2.4c)](lean-formalizability-notes.tex#L89 "eq:jt-clock").
- [`cumulativeProbability`](CausalDiamondClock.lean#L79) (def) is
  $F(u) = \int_0^u |h(v)|^2 \, dv$ for a clock wavefunction $h$. Paper:
  [(2.14b)](lean-formalizability-notes.tex#L109 "eq:jt-phase-states").
- [`phaseState`](CausalDiamondClock.lean#L82) (def) is the wavefunction
  $h(u) e^{2\pi i n F(u)}$ of $\Psi_n$, without the matter factor $|\xi\rangle$.
  Paper: [(2.14a)](lean-formalizability-notes.tex#L109 "eq:jt-phase-states").
- [`integral_phaseState_overlap`](CausalDiamondClock.lean#L102) (lemma): for
  continuous $h$ with $F(\ell) = 1$, the overlap of $\Psi_m$ and $\Psi_n$ on
  $[0, \ell]$ is $\delta_{mn}$. Paper:
  [(2.14c)](lean-formalizability-notes.tex#L109 "eq:jt-phase-states").
- [`not_isTraceClass`](CausalDiamondClock.lean#L141) (lemma): a positive operator
  $W$ whose diagonal elements equal the same $c > 0$ on infinitely many vectors
  of a Hilbert basis is not trace class. Paper:
  [(2.17)](lean-formalizability-notes.tex#L130 "eq:jt-trace"), with the phase
  states as the basis vectors.

## Quantization and gluing (Section 4)

### [HilbertBasisSums.lean](HilbertBasisSums.lean)

Sums over a Hilbert basis: the composition law, its absolute convergence, and a
dimension bound from a cost function.

- [`hasSum_inner_comp`](HilbertBasisSums.lean#L21) (lemma): for a Hilbert basis
  $b_i$ and bounded $U_1$, $U_2$, the sum over $i$ of
  $\langle \phi | U_2 b_i \rangle \langle b_i | U_1 \psi \rangle$ is
  $\langle \phi | U_2 U_1 \psi \rangle$. Paper:
  [(4.52)](lean-formalizability-notes.tex#L366 "eq:sewing").
- [`tsum_norm_inner_unitary_comp_le`](HilbertBasisSums.lean#L52) (lemma): for
  unitary $U_1$, $U_2$, the sum of the moduli of these terms is at most
  $\|\phi\| \|\psi\|$. Paper: [(4.53)](lean-formalizability-notes.tex#L366 "eq:sewing").
- [`finrank_le_card_cheap`](HilbertBasisSums.lean#L84) (lemma): if only finitely
  many basis vectors have cost at most $B$, every finite-dimensional subspace on
  which the weighted sum $\sum_i \mathrm{cost}_i |\langle b_i | x \rangle|^2$ is
  at most $B \|x\|^2$ has dimension at most their number.
- [`finiteDimensional_of_cost_bound`](HilbertBasisSums.lean#L109) (lemma): under the
  same hypotheses every such subspace is finite-dimensional. It is used by
  `FiniteDimension.lean`.

### [Composition.lean](Composition.lean)

Transition amplitudes through several cuts on which only some states are kept.

- [`fullEvolution`](Composition.lean#L22) (def) is the state
  $U_{j-1} \cdots U_0 \psi$ after $j$ steps. Paper:
  [(4.54)](lean-formalizability-notes.tex#L382 "eq:intermediate-states").
- [`projectedEvolution`](Composition.lean#L27) (def) is the state
  $U_{j-1} P_{j-1} \cdots U_0 P_0 \psi$, which keeps only the range of each
  $P_i$. *(Claude's reading)* The steps are indexed from 0 and the recursion
  also projects before the first step, so it agrees with (4.54) when $P_0$ is
  the identity. Paper:
  [(4.54)](lean-formalizability-notes.tex#L382 "eq:intermediate-states").
- [`norm_fullEvolution_sub_projectedEvolution_le`](Composition.lean#L31) (lemma):
  for contractions $U_j$ and $P_j$, the two states differ in norm by at most the
  sum over $j < m$ of $\|(1 - P_j) U_{j-1} \cdots U_0 \psi\|$.
- [`norm_inner_projected_evolution_sub_le`](Composition.lean#L49) (lemma): for
  unitary $U_j$ and orthogonal projections $P_j$, the error in the amplitude with
  $\phi$ is at most $\|\phi\|$ times that sum. Paper:
  [(4.54)](lean-formalizability-notes.tex#L382 "eq:intermediate-states").
- [`tendsto_projected_evolution_inner`](Composition.lean#L61) (lemma): if the
  projections on each cut converge strongly to the identity, the projected
  amplitudes converge to the full one, as stated after
  [(4.54)](lean-formalizability-notes.tex#L382 "eq:intermediate-states").

### [GravitonPairAmplitude.lean](GravitonPairAmplitude.lean)

The translated graviton pair: its norm, bounded by focusing, and its expansion
in $G_N$, which diverges.

- [`modeVariance`](GravitonPairAmplitude.lean#L25) (def) is the variance
  $(\Delta q_n)^2 = 1/(2 s n)$ of mode $n$, with `s` for $s_b$; the paper
  chooses it before [(4.35)](lean-formalizability-notes.tex#L307 "eq:graviton-pair").
- [`pairOverlap`](GravitonPairAmplitude.lean#L28) (def) is the term
  $2 (\Delta q_n)^4 e^{-2in/s}$ of version 1, eq. (4.33). Its modulus
  $2 (\Delta q_n)^4 = c_n^2$ is the summand of $\|\psi_{2,N}\|^2$ in
  [(4.39)](lean-formalizability-notes.tex#L326 "eq:pair-area-bound").
- [`hasSum_pairOverlap_dilog`](GravitonPairAmplitude.lean#L48) (lemma): the
  terms sum to $\mathrm{Li}_2(e^{-2i/s})/(2 s^2)$, the closed form of version 1,
  eq. (4.33), which version 3 no longer contains.
- [`pairOverlap_at_inv_pi`](GravitonPairAmplitude.lean#L54) (lemma): at
  $s = 1/\pi$ all phases equal one and the sum is $\pi^4/12$.
- [`norm_pairAmplitude_le`](GravitonPairAmplitude.lean#L74) (lemma): the modulus
  of the sum is at most $\pi^2/(12 s^2)$ for every $s > 0$. This is
  $\|\psi_{2,N}\|^2 \le \pi^2/(12 s_b^2)$, the focusing bound of
  [(4.39)](lean-formalizability-notes.tex#L326 "eq:pair-area-bound") divided by 4.
- [`truncatedPair`](GravitonPairAmplitude.lean#L83) (def) is the truncated sum
  $(g^2/2) \sum_{n \le N} e^{-2ign}/n^2$ of version 1, eq. (4.34), with $g = 1/s$.
- [`cubicCoeff_truncatedPair`](GravitonPairAmplitude.lean#L121) (lemma): its
  coefficient of $g^3$ is $-i H_N$, with $H_N$ the harmonic number. Paper: cf.
  [(4.40)](lean-formalizability-notes.tex#L343 "eq:pair-harmonic-sum").
  *(Claude's reading)* The sign is opposite to (4.40), which computes a
  commutator rather than the overlap of version 1, so the docstring says only
  "cf.".
- [`cubicCoeff_truncatedPair_le_log`](GravitonPairAmplitude.lean#L139) and
  [`log_le_cubicCoeff_truncatedPair`](GravitonPairAmplitude.lean#L144) (lemmas):
  the modulus of that coefficient lies between $\log(N + 1)$ and $1 + \log N$,
  the $\log N + O(1)$ of
  [(4.40)](lean-formalizability-notes.tex#L343 "eq:pair-harmonic-sum").
- [`tendsto_norm_cubicCoeff_truncatedPair`](GravitonPairAmplitude.lean#L149) and
  [`tendsto_norm_taylorCoeff_truncatedPair`](GravitonPairAmplitude.lean#L164)
  (lemmas): the coefficient of $g^3$, and every coefficient of order at least 3,
  diverges as $N \to \infty$.

### [Dilogarithm.lean](Dilogarithm.lean)

The dilogarithm series and the Basel sum.

- [`dilog`](Dilogarithm.lean#L21) (def) is the series
  $\mathrm{Li}_2(z) = \sum_{k \ge 1} z^k/k^2$ of version 1, eq. (4.33).
- [`Real.hasSum_one_div_succ_sq`](Dilogarithm.lean#L36) (lemma):
  $\sum_{k \ge 1} 1/k^2 = \pi^2/6$, the last step of
  [(4.39)](lean-formalizability-notes.tex#L326 "eq:pair-area-bound"), which is all
  that version 3 keeps of the dilogarithm.
- [`dilog_one`](Dilogarithm.lean#L43) (lemma): $\mathrm{Li}_2(1) = \pi^2/6$.

## The clock operator (Section 5.1)

### [RadialClockBound.lean](RadialClockBound.lean)

A finite-dimensional surrogate of the clock on one null generator.

- [`clockIntegral`](RadialClockBound.lean#L44) (def) is the sum
  $\sum_k \Delta_k \exp(\Xi_k)$ of Hermitian matrices $\Xi_k$ with steps
  $\Delta_k$. *(Claude's reading)* It is a Riemann sum of the inner integral over
  $v$ in [(5.4)](lean-formalizability-notes.tex#L404 "eq:clock-operator"), on one
  generator and without the factors $\hat\varrho_S(y)$.
- [`radialCost`](RadialClockBound.lean#L49) (def) is the average
  $\sum_k p_k \Xi_k$ with weights $p_k$. *(Claude's reading)* It is a convex
  combination of values of the focusing operator
  [(4.16)](lean-formalizability-notes.tex#L272 "eq:focusing-operator") at points
  $v_k$ of one generator, truncated to matrices.
- [`regulated_radial_bound`](RadialClockBound.lean#L23) and
  [`radialCost_le_log_clockIntegral`](RadialClockBound.lean#L52) (lemmas): in a
  unit vector $\psi$, the expectation of the average focusing is at most the
  logarithm of the expectation of the clock integral plus
  $\sum_k p_k \log(p_k/\Delta_k)$. *(Claude's reading)* A bound on the clock
  reading therefore bounds the average focusing.

### [GibbsJensen.lean](GibbsJensen.lean)

The Gibbs inequality and Jensen's inequality for Hermitian matrices, used by
`RadialClockBound.lean`.

- [`gibbs_inequality`](GibbsJensen.lean#L21) (lemma): for a probability vector
  $p$ and positive $q$, $\sum_k p_k x_k$ is at most
  $\log \sum_k q_k e^{x_k} + \sum_k p_k \log(p_k/q_k)$.
- [`map_inner_le_inner_cfc`](GibbsJensen.lean#L102) (lemma): for a convex $f$, a
  Hermitian $X$ and a unit vector $\psi$,
  $f(\langle \psi | X \psi \rangle) \le \langle \psi | f(X) \psi \rangle$.
  *(Claude's reading)* The concave counterpart, for the square root, is the
  bound [(5.59a)](lean-formalizability-notes.tex#L596 "eq:clock-depth").
- [`exp_inner_le_inner_cfc_exp`](GibbsJensen.lean#L115) and
  [`inner_le_log_inner_cfc_exp`](GibbsJensen.lean#L120) (lemmas): the case
  $f = \exp$, and its logarithm.

## Finite dimension of the diamond's Hilbert space (Sections 5.3 and D.3)

The Lean files prove that $\mathcal{H}_\mathscr{D}$ is finite-dimensional along
several routes, from different hypotheses. *(Claude's reading)* The sewing
argument of Section 5.3 is closest to `NormalizedSewing.lean` below;
`FiniteDimension.lean` and `TwoCopyPurity.lean` follow the independent check of
Appendix D.3.

### [TraceClassBounds.lean](TraceClassBounds.lean)

- [`isTraceClass_iff_finiteDimensional_of_le`](TraceClassBounds.lean#L48) (lemma):
  an operator $T \ge c$ with $c > 0$ is trace class if and only if the space is
  finite-dimensional. Paper: the lower bound
  [(5.35c)](lean-formalizability-notes.tex#L491 "eq:weight-bounds") with the finite
  trace [(5.44b)](lean-formalizability-notes.tex#L560 "eq:density").
- [`finrank_le_re_trace_div_of_le`](TraceClassBounds.lean#L52) (lemma): the
  dimension is then at most $\mathrm{Re} \, \mathrm{tr} \, T / c$.

### [FiniteDimension.lean](FiniteDimension.lean)

- [`isTraceClass_closedCut_iff_finiteDimensional`](FiniteDimension.lean#L24) and
  [`finrank_le_re_trace_closedCut_div`](FiniteDimension.lean#L29) (lemmas): the
  two results above for $T = C^\dagger C$, the closed cut of a preparation $C$
  with $C^\dagger C \ge c$. Paper:
  [(5.28)](lean-formalizability-notes.tex#L460 "eq:preparation"),
  [(5.35c)](lean-formalizability-notes.tex#L491 "eq:weight-bounds").
- [`finiteDimensional_of_focusing`](FiniteDimension.lean#L36) (lemma): let the
  Hilbert space have a basis indexed by occupation numbers, finitely supported
  maps from modes to $\mathbb{N}$, let mode $i$ cost $\nu_i > 0$ with finitely
  many modes below the budget $Q_*$, and let the subspace `Hs` satisfy the
  focusing bound $\sum_n (\sum_i n_i \nu_i) |\langle b_n | x \rangle|^2 \le Q_* \|x\|^2$.
  Then `Hs` is finite-dimensional. Paper:
  [(D.45)–(D.46)](lean-formalizability-notes.tex#L743 "eq:occupation"), with `Hs`
  in the role of $\mathcal{H}_\mathscr{D}$ at fixed area.
- [`finrank_le_card_admitted`](FiniteDimension.lean#L46) (lemma): its dimension is
  at most the number of occupations with total cost at most $Q_*$.

### [OccupationNumbers.lean](OccupationNumbers.lean)

Counting occupation numbers below a focusing budget.

- [`finite_admitted`](OccupationNumbers.lean#L34) (lemma): if every $\nu_i > 0$
  and finitely many $\nu_i \le Q$, finitely many occupations $n$ satisfy
  $\sum_i n_i \nu_i \le Q$.
- [`card_admitted_le`](OccupationNumbers.lean#L98) (lemma): for finitely many
  modes and every $\beta > 0$, their number is at most
  $e^{\beta Q} \prod_i (1 - e^{-\beta \nu_i})^{-1}$.
- [`log_card_admitted_le`](OccupationNumbers.lean#L112) (lemma): the logarithm of
  this bound, $\log d \le \beta Q - \sum_i \log(1 - e^{-\beta \nu_i})$. Paper:
  [(D.45b)](lean-formalizability-notes.tex#L743 "eq:occupation").
- [`exists_beta_bound`](OccupationNumbers.lean#L133) (lemma): for $A, Q > 0$ some
  $\beta > 0$ gives $\beta Q + A/\beta^3 = (4/3^{3/4}) (A Q^3)^{1/4}$. With
  $A \propto s^3$ this is the choice
  [(D.46b)](lean-formalizability-notes.tex#L743 "eq:occupation") and the bound
  $(s Q_*)^{3/4}$ of (D.46c).

### [TwoCopyPurity.lean](TwoCopyPurity.lean)

The ratio of the cyclic two-copy trace to the square of the one-copy trace.

- [`purity_le`](TwoCopyPurity.lean#L37) (lemma): for an $N \times N$ Hermitian
  matrix $A$ with eigenvalues in $[c, 1]$, $\mathrm{tr}(A^2)/(\mathrm{tr} A)^2$
  is at most $1/(cN)$. Paper: $R_\mathcal{V}(2)$ in
  [(D.47)](lean-formalizability-notes.tex#L759 "eq:cyclic-trace").
- [`dim_le_of_purity_ge`](TwoCopyPurity.lean#L56) (lemma): if that ratio is at
  least $r > 0$, then $N \le 1/(cr)$.
- [`not_exists_uniform_purity_bound`](TwoCopyPurity.lean#L62) (lemma): along
  unbounded dimensions no positive lower bound on the ratio holds uniformly.
  *(Claude's reading)* A positive limit $R(2)$, as in
  [(D.49)](lean-formalizability-notes.tex#L787 "eq:regular-return"), therefore
  bounds the dimension.

### [ExchangeTrace.lean](ExchangeTrace.lean)

A dimension bound from a positive functional with an exchange inequality.

- [`IsExchange`](ExchangeTrace.lean#L32) (def) is the inequality
  $\tau(a^\dagger b b^\dagger a) \le \tau(a^\dagger a) \tau(b^\dagger b)$ for a
  positive functional $\tau$ on all bounded operators. *(Claude's reading)* The
  functional plays the closing amplitude of Appendix E; neither version of the
  paper uses the word "exchange" in this sense, so I could not match it to an
  axiom.
- [`card_le_of_exchange`](ExchangeTrace.lean#L72) (lemma): if $\tau$ does not
  vanish on unit rank-one projections, every finite orthonormal family has at
  most $\mathrm{Re} \, \tau(1)$ elements.
- [`finrank_le_exp_mul_of_exchange`](ExchangeTrace.lean#L84) (lemma): if moreover
  $C \ge e^{-s_*}$, the space is finite-dimensional with dimension at most
  $e^{s_*} \mathrm{Re} \, \tau(C)$. Paper: the form of
  [(5.44c)](lean-formalizability-notes.tex#L560 "eq:density"), with `sStar` for
  the largest area $s_*$ of
  [(5.35a)](lean-formalizability-notes.tex#L491 "eq:weight-bounds").

### [KMS.lean](KMS.lean)

A trace built from a state and a weight, and the finite dimension it forces.

- [`kmsTrace`](KMS.lean#L27) (def) is the functional
  $X \mapsto \varphi(W^{-1/2} X W^{-1/2})$ of a state $\varphi$ and an
  invertible weight $W \ge 0$. The weight plays
  $\tilde\rho_\mathscr{D} = C_\mathscr{D}^\dagger C_\mathscr{D}$ of
  [(5.35b)](lean-formalizability-notes.tex#L491 "eq:weight-bounds"); the docstring
  also cites [(5.44)](lean-formalizability-notes.tex#L560 "eq:density").
- [`isTracial_kmsTrace`](KMS.lean#L62) (lemma): if
  $\varphi(XY) = \varphi(Y W X W^{-1})$ for all $X$ and $Y$, the functional is
  tracial.
- [`one_le_kmsTrace_one`](KMS.lean#L71) (lemma): if $W \le 1$, its value on the
  identity is at least 1.
- [`not_kms_of_two_isometries`](KMS.lean#L111) (lemma): such $\varphi$ and $W$
  with $W \le 1$ cannot coexist with two isometries whose ranges are orthogonal.
- [`finiteDimensional_of_kms`](KMS.lean#L139) (lemma): hence the space is
  finite-dimensional. Paper: Section 5.3 after
  [(5.43)](lean-formalizability-notes.tex#L542 "eq:sewing-contradiction"), where
  $0 < \tilde\rho_\mathscr{D} \le 1$.

### [HilbertBasisIsometries.lean](HilbertBasisIsometries.lean)

- [`exists_two_isometries`](HilbertBasisIsometries.lean#L118) (lemma): an infinite
  Hilbert basis gives isometries $S_1$, $S_2$ with $S_1^\dagger S_2 = 0$. It is
  used by `KMS.lean`, with all bounded operators as observables, as in the type I
  statement [(4.28)](lean-formalizability-notes.tex#L294 "eq:type-I").

## Boost spread and the sewing contradiction (Sections 5.3 and D)

### [AreaBinning.lean](AreaBinning.lean)

- [`norm_boostPhase_sub_le`](AreaBinning.lean#L20) (lemma): if $|s - m| \le \delta/2$
  and $|\eta| \le L$, the boost phases $e^{i \eta s/(2\pi)}$ and
  $e^{i \eta m/(2\pi)}$ differ by at most $L \delta/(4\pi)$. Paper: the boost acts
  by this phase on intermediate states of area $s$, before
  [(5.35a)](lean-formalizability-notes.tex#L491 "eq:weight-bounds"); see also
  [(5.37)](lean-formalizability-notes.tex#L522 "eq:boost-spread").

### [NormalizedSewing.lean](NormalizedSewing.lean)

The area variance on a cut and the finiteness of the index set of area
eigenstates.

- [`areaVar`](NormalizedSewing.lean#L27) (def) is the weighted variance
  $\sum_{i \in F} t_i (\lambda_i - s_0)^2 / \sum_{i \in F} t_i$, with `lam` for the
  area eigenvalues $\lambda_i$ and `t` for their weights. It is
  $\mathrm{tr}[\rho_P (\hat s - s_0)^2]$ in the eigenbasis of $\hat s$. Paper:
  [(5.37)](lean-formalizability-notes.tex#L522 "eq:boost-spread"),
  [(D.24)](lean-formalizability-notes.tex#L726 "eq:area-spread").
- [`areaVar_le_of_biased`](NormalizedSewing.lean#L51) (lemma): with eigenvalues in
  $[0, S]$, weights in $[c, 1]$, a set $R$ of states and a disjoint set $M$
  within $\varepsilon$ of $s_0$, the variance is at most
  $(|R| S^2 + |M| \varepsilon^2)/(c (|R| + |M|))$. *(Claude's reading)* This is
  [(D.24)](lean-formalizability-notes.tex#L726 "eq:area-spread") with $S = s_*$,
  $c = e^{-s_*} m_{b,\mathscr{D}}$, $|R| = k$ and $|M| = N$, up to the factor
  multiplying $(\Delta s)^2$.
- [`areaVar_le_of_card_le`](NormalizedSewing.lean#L90) (lemma): if
  $k^2 |R| \le |M|$, the variance is at most $(S^2/k^2 + \varepsilon^2)/c$, the
  counterpart of (D.25).
- [`exists_biased_exhaustion`](NormalizedSewing.lean#L153) (lemma): for infinitely
  many states, some $s_0$ and some increasing family of finite sets that
  exhausts them make the variance tend to zero.
- [`exists_exhaustion_tendsto_zero`](NormalizedSewing.lean#L161) (lemma): every
  response $D$ bounded by $K$ times the square root of the variance, as the boost
  change in [(5.37)](lean-formalizability-notes.tex#L522 "eq:boost-spread"), then
  tends to zero along such a family.
- [`finite_of_sewing`](NormalizedSewing.lean#L172) (lemma): if the response tends
  to the same nonzero uncut value along every exhausting family, the set of
  states is finite. Paper:
  [(5.43)](lean-formalizability-notes.tex#L542 "eq:sewing-contradiction"), with
  [(4.52)](lean-formalizability-notes.tex#L366 "eq:sewing") for the convergence of
  partial sums.
- [`twoAreaResponse_balanced`](NormalizedSewing.lean#L201) and
  [`tendsto_twoAreaResponse_biased`](NormalizedSewing.lean#L210) (lemmas): in a toy
  example with two area eigenvalues, the response keeps its value
  $2 \sqrt{t_a t_b} \kappa/(t_a + t_b)$ for equal numbers of states and tends to
  zero for $N^2$ states of one area and $N$ of the other.

## Entropy and the logarithmic correction (Sections 5.4 and 5.5)

### [LogarithmicCorrection.lean](LogarithmicCorrection.lean)

The arithmetic of the one-loop coefficient, the exponent $q$ and the area law.
*(Claude's reading)* The arithmetic agrees with version 3, although it is
organized as in version 1: version 3 writes $c_\mathscr{D} = 167/90 + 1$, whereas
the file computes it as `clockExponent` $+ 1/2 = 106/45 + 1/2$; both give
$257/90$.

- [`heatKernelCoefficient`](LogarithmicCorrection.lean#L23) (def) is the factor
  $53/45$ of the curvature term in the graviton and ghost heat kernels. Paper:
  [(5.93)](lean-formalizability-notes.tex#L667 "eq:one-loop").
- [`clockExponent`](LogarithmicCorrection.lean#L26) (def) and
  [`clockExponent_eq`](LogarithmicCorrection.lean#L28) (lemma): the curvature part
  $106/45$ of the coefficient of $\log s$ in
  [(5.93)](lean-formalizability-notes.tex#L667 "eq:one-loop"). *(Claude's reading)*
  The file multiplies $53/45$ by $64\pi^2/(4\pi)^2$, where $64\pi^2$ is the
  curvature integral over the Euclidean black hole of Fig. 35 of the paper, and
  by $1/2$, which converts $\log(b/\ell_P)$ into $\log s$. The term $n - 1$ of
  (5.93) adds $-1/2$, so that $167/90 = 106/45 - 1/2$.
- [`qOfExponent`](LogarithmicCorrection.lean#L35) (def) is $q = 2p/(2p + 1)$, the
  inverse of $p = q/[2(1 - q)]$. Paper:
  [(5.66)](lean-formalizability-notes.tex#L609 "eq:clock-coefficient"),
  [(5.95)](lean-formalizability-notes.tex#L693 "eq:c-diamond").
- [`fixedMassCoefficient_qOfExponent`](LogarithmicCorrection.lean#L43) (lemma):
  for $\kappa \ge 0$, the coefficient $q/[2(1 - q)]$ at $q$ = `qOfExponent`
  $(\kappa + 1/2)$, minus $1/2$, is $\kappa$.
- [`q_eq`](LogarithmicCorrection.lean#L48) and
  [`entropyCoefficient_eq`](LogarithmicCorrection.lean#L52) (lemmas):
  $q = 257/302$ and $c_\mathscr{D} = q/[2(1 - q)] = 257/90$. Paper:
  [(5.95)](lean-formalizability-notes.tex#L693 "eq:c-diamond").
- [`fixedMassCoefficient_eq`](LogarithmicCorrection.lean#L58) (lemma):
  $c_\mathscr{D} - 1/2 = 106/45$, Sen's coefficient $c_M$. Paper:
  [(5.104)](lean-formalizability-notes.tex#L707 "eq:fixed-mass").
- [`senLocalCoefficient`](LogarithmicCorrection.lean#L64) (def) and
  [`fixedMassCoefficient_eq_sen`](LogarithmicCorrection.lean#L66) (lemma): the
  coefficient $424/90 = 212/45$ of $\log(b/\ell_P)$ shown in Fig. 35 of the paper
  equals $2 c_M$.
- [`areaMoment`](LogarithmicCorrection.lean#L73) (def) is the moment
  $\int_0^1 p \, a^{r + p - 1} \, da$ of $a^r$ under the area law
  $\Pr(s_i \le a s_*) = a^p$, and
  [`areaMoment_eq`](LogarithmicCorrection.lean#L75) (lemma) evaluates it to
  $p/(r + p)$. Paper: [(5.68)](lean-formalizability-notes.tex#L624 "eq:area-law"),
  with $p = q/[2(1 - q)]$.
- [`areaLaw_moments_consistent`](LogarithmicCorrection.lean#L81) (lemma): the
  moment of $a^{1/2}$ equals `qOfExponent` $p$ and equals
  $2 m_1/(1 + m_1)$, where $m_1$ is the moment of $a$. *(Claude's reading)*
  Since the classical clock reading is $\ell \sqrt{s/s_*}$ (Eq. (5.57b)), the
  first identity says that the area law reproduces $q$, and the second is
  [(5.66)](lean-formalizability-notes.tex#L609 "eq:clock-coefficient") with
  $x^2 = m_1$.
- [`areaMoment_one_at_exponent`](LogarithmicCorrection.lean#L88) (lemma): at
  $p = 257/90$ the mean of $a$ is $257/347$.
- [`fixedMassCoefficientOf`](LogarithmicCorrection.lean#L94) (def) is $c_M$ as a
  function of a curvature exponent $\kappa$ and a shift $\mu$, with
  $c_\mathscr{D} = \kappa + 1 - \mu$ and $c_M = c_\mathscr{D} - 1/2$.
  [`fixedMassCoefficientOf_eq`](LogarithmicCorrection.lean#L102) gives
  $\kappa + 1/2 - \mu$, and
  [`fixedMassCoefficientOf_eq_iff`](LogarithmicCorrection.lean#L111) shows that it
  equals $\kappa$ exactly when $\mu = 1/2$. Paper:
  [(5.95)](lean-formalizability-notes.tex#L693 "eq:c-diamond"),
  [(5.104)](lean-formalizability-notes.tex#L707 "eq:fixed-mass").
- [`integral_window`](LogarithmicCorrection.lean#L116) (lemma): the Gaussian
  window $\exp[-(s - c)^2/(2\sigma^2)]$ integrates over $s$ to
  $\sqrt{2\pi\sigma^2}$. *(Claude's reading)* This is the normalization of $f_b$
  in [(5.30)](lean-formalizability-notes.tex#L477 "eq:dimensionless-area") at a
  fixed centre, not the integral over centres in
  [(5.74)](lean-formalizability-notes.tex#L648 "eq:window").
- [`integral_window_areaScaling`](LogarithmicCorrection.lean#L127) (lemma): with
  $\sigma^2 = 2 s_b^{2\mu}$ the integral is $\sqrt{4\pi} \, s_b^\mu$.
  *(Claude's reading)* At $\mu = 1/2$ this is the width $\sigma_s^2 = \lambda s_b$
  of (5.74) with $\lambda = 2$.

## Helpers without a paper equation

- [`eigenCoeff`](GibbsJensen.lean#L62) (def) gives the coefficients of a vector in
  the eigenbasis of a Hermitian matrix.
- [`rangeSubspace`](HilbertBasisIsometries.lean#L25),
  [`rangeBasis`](HilbertBasisIsometries.lean#L45) and
  [`rangeIsometry`](HilbertBasisIsometries.lean#L72) (defs) build an isometry from
  an injective map of the indices of a Hilbert basis, for
  `exists_two_isometries`.
- [`twoAreaLam`](NormalizedSewing.lean#L184),
  [`twoAreaCutoff`](NormalizedSewing.lean#L187) and
  [`twoAreaResponse`](NormalizedSewing.lean#L198) (defs) set up the toy example with
  two area eigenvalues.
