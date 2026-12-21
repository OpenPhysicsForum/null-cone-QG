# How much area fits in a clock window?

**Sabrina Pasterski** · AI-assisted proof checks

Take a cap at fractional radius $0<\epsilon<1$. Select clock readings in $[0,\ell]$ and extend the projection $P_\ell$ by zero off the support of the clock form. For the ordered clock of [page 3](../diamond/clock.pdf#page=3) we get

$$
0\le P_\ell\widehat A P_\ell\le \frac{4\pi\ell^2}{(1-\epsilon)^2}P_\ell.
$$

How many states have the same area? This estimate gives no count. At fixed area the projection can still have [infinite rank](../diamond/clock.pdf#page=2).

~~~mermaid
flowchart BT
  M05["M05 · Capped cone"] --> M06["M06 · Classical delay"]
  M06 --> M13["M13 · Ordered shear"]
  M13 --> N81["N81 · Cutoff bounds"]
  N80["N80 · Radius normalization"] --> N82["N82 · Integrated radius"]
  N81 --> N83["N83 · Uniform clock bound"]
  N82 --> N83
  N83 --> N84["N84 · Area in the window"]
~~~

The arrows follow the [physics inputs](blocks.json). Each Lean file checks a separate implication. When the next file uses an estimate, it takes that estimate as a hypothesis. The [compiler record](lean-blocks.json) lists the declarations and their axioms. The geometric and operator realizations are inputs throughout.

## M06

**Shear delays the affine clock.** Fix one generator and a final radius $\rho$. In the [classical clock formula](../main-defs.tex#L157-L174), write $H=\bar q^{-1}$ and $V=\partial_w\bar q$. In a basis on the cut let the upper triangular entries of these symmetric matrices be $(a,b,d)$ and $(p,r,s)$. Since $H$ is positive definite, $a>0$ and $\Delta=ad-b^2>0$. Completing squares gives

$$
a^2\operatorname{tr}[(HV)^2]=(a^2p+2abr+b^2s)^2+2\Delta(ar+bs)^2+(\Delta s)^2.
$$

Thus $\Xi(v)=\frac18\int_\epsilon^v w\operatorname{tr}[(HV)^2]\,dw\ge0$. Integrating $e^{\Xi(v)}\ge1$ gives $u_*=\rho\int_\epsilon^1 e^{\Xi(v)}\,dv\ge(1-\epsilon)\rho$. [Lean](Focusing.lean)

## M13

**Where to put the exponential.** For the [ordering in (4.16)](../main-defs.tex#L266-L280), take $x$ in the common form domain. The positive square root of $e^{2z_1}$ is $e^{z_1}$. At each generator the ordered form is

$$
q_v[x]=\frac14\int_\epsilon^v s\left(\|z'_1 x\|^2+\|e^{z_1}z'_2x\|^2\right)ds\ge0.
$$

This only requires $z'_2 x$ in the domain of $e^{z_1}$. Applying $e^{2z_1}$ to that vector could require a smaller domain. [Lean](OrderedShear.lean)

## N81

**Keep a cutoff $R\ge0$.** Take a self-adjoint realization $\Xi$ of this form. If $\lambda<0$ belonged to its spectrum, a bounded spectral interval about $\lambda$ below $\lambda/2$ would contain a nonzero spectral vector $x$. Then $q_v[x]\le(\lambda/2)\|x\|^2<0$, contradicting M13. By the spectral theorem,

$$
I\le E_R=\exp\left(\tfrac12\min(\Xi,R)\right)\le e^{R/2}I,\qquad
\|z\|^2\le\|E_R z\|^2\le e^R\|z\|^2.
$$

We will apply both bounds to the same vector. [Lean](PositiveFocusing.lean)

## N82

**Integrate the radius first.** Work at fixed area $A>0$. Assume N80 for the measurable positive radii, so $\mu(S)=4\pi$ and $\int_S\|\rho_y x\|^2d\mu=A\|x\|^2$ for every $x$. Cauchy–Schwarz bounds the vector integral $a x=\int_S\rho_y x\,d\mu$ by

$$
\|a x\|^2\le 4\pi\int_S\|\rho_y x\|^2d\mu=4\pi A\|x\|^2.
$$

The integral preserves symmetry and positivity. If $a x=0$, then $\langle x,\rho_y x\rangle$ vanishes almost everywhere. Positivity gives $\rho_y x=0$ there and N80 gives $x=0$. Hence $\sqrt a$ has zero kernel. Its range has orthogonal complement $\ker\sqrt a$, so the inverse $B=a^{-1/2}$ has dense domain. On this domain we can apply N80 to $Bx$. [Lean](Radius.lean)

## N83

**Keep the factors in order.** Set $z_y=\rho_y Bx$. Integrate the squared bounds from N81 over $v\in[\epsilon,1]$ and $y\in S$. With $b=(1-\epsilon)A$ this gives

$$
b\|Bx\|^2\le Q_R[x]=\int_S\int_\epsilon^1\|E_R(y,v)z_y\|^2\,dv\,d\mu\le e^R b\|Bx\|^2.
$$

Since $x=\sqrt a\, Bx$, we have $\|x\|^2=\langle Bx,a Bx\rangle\le\sqrt{4\pi A}\|Bx\|^2$. The lower estimate therefore reads

$$
Q_R[x]\ge(1-\epsilon)\sqrt{A/(4\pi)}\,\|x\|^2.
$$

The graph of $B$ is the graph of the bounded injective $\sqrt a$ with its coordinates exchanged, so it is closed. Each cutoff form is closed because its form norm is equivalent to the graph norm of $B$. Now take $Q=\sup_R Q_R$ on the domain where the supremum is finite. A sequence Cauchy in the $Q$ form norm has a common Hilbert limit $x$ at every cutoff. For $n,m$ sufficiently large, $Q_R[x_n-x_m]\le\delta$ uniformly in $R$. First take $m\to\infty$ at fixed $R$, then take the supremum. Thus $Q[x_n-x]\le\delta$, so $x$ lies in the domain and the form is closed. The same lower estimate holds on this domain. [Lean](OrderedClock.lean)

## N84

**Project onto the window.** Use the spectral projection of the clock on the closure of its form domain in each sector. A nonzero projected vector $z$ satisfies

$$
(1-\epsilon)\sqrt{A/(4\pi)}\,\|z\|^2\le Q[z]\le\ell\|z\|^2.
$$

The right inequality integrates $\ell-t\ge0$ on the selected interval. Dividing and squaring excludes every sector with $A>C=4\pi\ell^2/(1-\epsilon)^2$. The zero-area sector satisfies the bound directly. For a section $x$, both $A\|P_\ell x\|^2$ and $A^2\|P_\ell x\|^2$ are integrable by comparison with $C\|P_\ell x\|^2$ and $C^2\|P_\ell x\|^2$. The second estimate puts the projected vector in the area operator domain. Integrating the first proves the displayed compression bound. [Lean](SupportedWindow.lean)

This argument leaves open whether the support is the entire incoming space (C064) and whether the closed sewing limit needed for finite dimension (C034) holds.

# Three inputs to the paper

These calculations use the conventions of V. Chandrasekaran, [An algebraic quantization of gravity from the null cone, v5](https://arxiv.org/abs/2611.34924v5). Line numbers refer to the v5 TeX source.

~~~mermaid
flowchart BT
  A["C007 · Reduced form"] --> B["C008 · Boost charge"]
  C["C018 · Source algebra"] --> D["C019 · Change of action"]
  E["C014 · Corner dressing"] --> F["C049 · Moving reference event"]
~~~

## C008

**Which area generates a boost?** Write $K=\mu/(8\pi G)$ for the area density in units of $8\pi G\ne0$. In the reduced potential of C007, $\Theta=\int K\theta$ with $\theta=\alpha-2\delta J+\delta\Gamma+\Upsilon$. A pure frame boost $B_\eta$ shifts the rapidity $\Gamma$ by a fixed $\eta$ at fixed intrinsic data, angular labels and geometric normals. Thus $\theta(B_\eta)=\eta$, $\delta K(B_\eta)=0$ and the geometric two-forms $\delta\alpha,\delta\Upsilon$ vanish on $(X,B_\eta)$. Expanding $\delta(K\theta)$ gives

$$
\Omega(X,B_\eta)=\int\eta\,\delta K(X),\qquad H_\eta=\Theta(B_\eta)=\int\eta K.
$$

Setting $\eta=1$ gives $A/(8\pi G)$. See lines 722–725 and 784–813. [Lean](CornerBoost.lean)

## C019

**Move the reference action.** Assume C018 for both references, with the same reduced phase space and admissible total actions. Write $S_i(t)$ for the source with total action $t$ measured from $r_i$, where $r_0=I$ and $r_1=I+V$. Use

$$
\beta(S_1(t))=S_0(r_1)^* S_0(t),\qquad \gamma(S_0(t))=S_1(r_0)^* S_1(t).
$$

The first family equals the identity at $r_1$. Left multiplication by a fixed unitary preserves unitarity, shifts and constant phases. In a causal product $S(x)S(n)^*S(y)$ the two middle factors from this change cancel. The remaining left factor is precisely the one on the transformed right side. The same argument works in reverse, so universality gives two contractive star homomorphisms. Each composite fixes every generator by unitarity and hence fixes the completed algebra. The maps are isometric.

Transport the state by $\omega_1=\omega_0\circ\beta$. Then $\omega_1(a^*b)=\omega_0(\beta(a)^*\beta(b))$, including the null vectors. The endpoint phases cancel between the states and propagator by $q^{-1}(qUp^{-1})p=U$. See lines 1048–1083 and 4209–4245. [Lean](Reference.lean)

## C049

**Vary the reference event too.** For the dressing of C014 put $\chi_i=(\delta_i X)\circ X^{-1}$. At fixed reference point the first derivative is $\delta_i(X^*g)=X^*(\delta_i g+\mathcal L_{\chi_i}g)$. Apply the same rule again and use bilinearity of the Lie derivative. We obtain

$$
\delta_j\delta_i(X^*g)=X^*\left(
\delta_j\delta_i g+\mathcal L_{\chi_j}\delta_i g+\mathcal L_{\chi_i}\delta_j g+
\mathcal L_{\delta_j\chi_i}g+\mathcal L_{\chi_j}\mathcal L_{\chi_i}g\right).
$$

Here $\delta_j\chi_i$ at a fixed spacetime point includes variation of the inverse map. The order of the two Lie derivatives matters. See lines 779–783, 939–944 and 3372–3379. [Lean](Pullback.lean)
