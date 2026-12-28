# A joint test for simple and double zeros of the Riemann zeta function

**Cheng Huang**

**Research draft.** The Lean theorem [Joint979.under_RH](../proof/Solution.lean) makes the hypothesis explicit. The [proof map](../guide/ProofMap.md) explains how its analytic arguments relate to the written proofs.

## 1. Statement and idea

Let $N(A,B)$ count the nontrivial zeros of $\zeta$ with $A<\Im\rho\le B$, with multiplicity. Let $N_{\le 2}(A,B)$ use the same convention and restrict to zeros with multiplicity one or two. A double zero contributes two to each count.

**Theorem under RH.** Each of the lower limits

$$
\liminf_{T\to\infty}\frac{N_{\le2}(T,2T)}{N(T,2T)},\qquad
\liminf_{T\to\infty}\frac{N_{\le2}(0,T)}{N(0,T)}
$$

is at least $979/1000$. The rational fit below gives the stronger bound $c=0.97900707233356468\ldots$.

A zero of order at least three kills both $\zeta'$ and $\zeta''$. This allows us to use both derivatives in a single sum of squares on the union of the simple and double zeros. Projecting onto the simple zeros alone would require every row to vanish at double zeros and would invalidate the second derivative rows. The other half of the proof uses the contribution of the central zero to a matrix explicit formula. Reflecting a short interval into the opposite half and conjugating its coefficient adds useful quadratic inequalities without requiring moments of words longer than one.

The method builds on [Xu's local multiplicity test and long mixed moments](https://arxiv.org/abs/2611.34546), the [twisted moment of Heap, Li and Zhao](https://doi.org/10.2140/ant.2022.16.1589) and [Knausgård's public STVA217 proof](https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean). The mixed moment is proved in [Mixed](Mixed.md). For the detector Gram matrix, [Gram](Gram.md) and the independent [Poisson derivation](Poisson.md) give two ways to reach the same formula.

## 2. Height convention and observables

Write $X_0=T/(2\pi)$, $L=\log X_0$ and $u_n=\log n/L$. Fix a nonzero, nonnegative $W\in C_c^\infty((1,2))$. Use the positive linear functional

$$
 E_T A=\frac{1}{X_0 L\int W}
   \sum_{\rho=1/2+i\gamma} W(\gamma/T) A(\rho).
$$

Zeros in this sum are counted with multiplicity. In particular $E_T1=1+O_W(1/L)$ by Riemann–von Mangoldt. In the two supporting notes one may normalize $W$ to have integral one.

Take $0<\psi<1$ and $0<\theta<1/2$ fixed before taking the height limit. In the endpoint calculations we subsequently let $\psi\uparrow1$ and $\theta\uparrow1/2$. All implied constants in the height argument may depend on the fixed lengths and tapers.

A letter of degree $d\ge1$ and kernel $K(t)$ has squarefree version

$$
 A_{K,\psi}(\rho)=\sum_{p_1<\cdots<p_d}
 \psi^{-d}K\left(\frac{\sum u_{p_i}}{\psi}\right)
 \left(\prod u_{p_i}\right)(p_1\cdots p_d)^{-\rho}.
$$

The width is the right endpoint of the support of $K$. For degree one we use the full von Mangoldt version, including prime powers. Its summand for $p^a$ is $\psi^{-1}u_p K(u_{p^a}/\psi)(p^a)^{-\rho}$. In particular the numerator in $u_p$ is $\log p$, even at higher powers.

| Index | Degree | Kernel on $t>0$ | Width |
|---|---:|---|---:|
| $0$ | 0 | constant letter $z_0=1$ | 0 |
| $1$ | 1 | $t\,1_{t\le1/2}$ | $1/2$ |
| $3$ | 2 | $1_{t\le1/2}$ | $1/2$ |
| $4$ | 2 | $(t/2)1_{t\le1/2}$ | $1/2$ |
| $5$ | 3 | $1_{t\le1/2}$ | $1/2$ |
| $7+k$ with $0\le k\le9$ | 1 | $(1/10-\lvert t-k/10\rvert)_+$ | $(k+1)/10$ |

Let $z_i$ denote these letters. Write $J_k=z_{7+k}$ and $d_i$ for the width of $z_i$. The vector $v$ consists of all 70 products $z_i z_j$ with $i\ge j$ and $d_i+d_j\le1$, in increasing lexicographic order. Indices 2 and 6 are unused. Put $S=\{0,1,3,4,5,7,8,9,10,11\}$, the indices of width at most $1/2$.

The 22 detector rows are

$$
 F_{i,m,r}(\rho)=\frac{\zeta^{(i)}(\rho)}{L^i}
 \sum_n\mu(n)n^{-\rho} f_m(u_n) w_r(n),\qquad
 w_0(n)=1,\quad w_r(n)=\sum_{p\mid n}u_p^r\quad(r>0).
$$

Here $f_m$ will approach $(1-u/\theta)_+^m$ for $u\ge0$. First take smooth tapers vanishing in a neighborhood of $\theta$, extended smoothly to the left of zero. The extension has no effect on the coefficients. The ordered triples are

* $(1,m,0)$ for $m=1,\ldots,6$,
* $(1,m,r)$ for $1\le m\le3$ and $r=2,3,4$, in that order with $r$ varying fastest,
* $(2,1,0),(2,3,0),(2,4,0),(2,5,0),(2,1,2),(2,1,4),(2,2,2)$.

In $E_T$, take the real parts of $vv^*$, $Fv^*$, $FF^*$ entrywise. Their limits, with the height limit taken first, smoothing removed second and support endpoints taken last, are denoted $O,B,H$ respectively. Their sizes are $70\times70$, $22\times70$ and $22\times22$. Sections 3–4 justify the limits and the local test. Section 5 uses just these inputs and exact rational arithmetic.


## 3. Justification of the three tables

### 3.1. Word coefficients and prime powers

Every word has support $n\le e^{\psi L}$. Its coefficients $a_n$ satisfy

$$
 |a_n|\ll1,\qquad \omega(n)\le6\ \text{on the support},\qquad
 \sum_n |a_n|/n\ll1.
$$

Indeed each slot contributes at most a constant times $u_p$. Once slots are assigned to the at most six primes of $n$, the choices of exponents for $j$ slots assigned to $p^a$ number at most $O((1+a)^{j-1})$. The weight $u_p^j$ absorbs that number since $a u_p\le\psi$. The absolute harmonic sum is bounded by products of $\sum_{p^a\le T} u_p/p^a\ll1$. The portion with a prime power $a\ge2$ has harmonic sum $O(1/L)$ since $\sum_p\log p/(p(p-1))<\infty$. Tuples having the same prime in two ordinary prime slots cost $O(1/L^2)$ by $\sum_p u_p^2/p^2\ll L^{-2}$. These estimates apply to the coefficients before taking any cancellations.

For two word polynomials with real coefficients $a_n,c_n$, [Xu, Lemma 2.5](https://arxiv.org/pdf/2611.34546v3#page=8) and partial summation give

$$
 E_T(A\overline C)
 =\sum_n\frac{a_nc_n}{n}
 -\sum_{\ell,n}\frac{\Lambda(\ell)}{L\ell n}
 (a_{\ell n}c_n+a_n c_{\ell n}) + o(1).                 \tag{1}
$$

The height error from that lemma after normalization is $O(T^{\psi-1}L^2)$, and the replacement of the mass by one is harmless. All the sums in (1) are bounded in absolute value. For the off-diagonal use $\sum_{\ell\mid m}\Lambda(\ell)=\log m$ or $\sum_{\ell\le T}\Lambda(\ell)/\ell\ll L$ according to which coefficient is held fixed. Thus a portion of either polynomial with absolute harmonic sum $o(1)$ contributes $o(1)$. This justifies working with mutually distinct prime slots within each word in (1). For the mixed table the same deletion follows from the uniform estimate (14) of [Mixed](Mixed.md). The window inequality in Section 4 will still use the original prime-power letters.

### 3.2. Ordinary pairings

At the endpoint, take two products of letters on opposite sides. Their degrees are the numbers of prime slots, counted separately from the widths. For equal total degrees only the diagonal of (1) contributes. Make a $2\times2$ table of numbers $n_{ab}$ of primes shared between left letter $a$ and right letter $b$. Its margins are the four degrees. Each entry $n$ contributes a variable $x$ with measure

$$
 d\nu_0=\delta_0,\qquad
 d\nu_n(x)=\frac{x^{2n-1}}{n!\,(2n-1)!}\,dx\quad(n>0).
$$

Integrate the four kernels, using the two row sums and the two column sums as their respective arguments, against these four measures. Sum over all admissible tables. This follows by ordering the primes inside each group, which supplies $1/n!$, and passing from $\sum_p u_p^2\delta_{u_p}/p$ to $x\,dx$ on each compact interval. Pushing the product of $n$ such measures to the coordinate sum gives the remaining density by the beta integral. Any equality between two otherwise independent primes costs $o(1)$ since the largest atom tends to zero. No additional choice of a permutation inside a group is needed.

If the degree on the left exceeds that on the right by one, the off-diagonal in (1) has one surplus prime on the left. Sum over its possible letters, each with sign minus, and lower that letter from degree $d$ to $d-1$ by replacing its kernel with

$$
    (\mathcal D K)(x)=\int_0^\infty y K(x+y)\,dy.
$$

Its own factor $u_p$ and the explicit formula's $\log p/L$ together supply $y\,dy$. If $d=1$, evaluate at $x=0$. There is one choice of the unmatched prime in each actual pair of squarefree integers with prime ratio. This explains the absence of a factor $d$ when the prime tuples are ordered increasingly. Reverse the two sides if necessary. All larger degree differences give zero.

For strict $\psi$ the same rule uses $\psi^{-d}K(x/\psi)$ for degree $d$ before lowering. The endpoints follow by dominated convergence on compact simplices. The code [ordinary.py](../verification/ordinary.py) expands the kernels into monomials before integrating. It treats each empty group as an atom. If all four groups are nonempty their four cutoffs are $1/2$, and conditioning on which off-diagonal variable is larger gives two beta integrals.

### 3.3. Mixed and detector pairings

For each row and word, [Mixed, Sections 1–5](Mixed.md) evaluate $E_T(F_i\overline{v_a})$. This is where the length of the word can be arbitrarily close to $T$ on a logarithmic scale. The direct argument works with either derivative. It retains the forward-prime term and the zero-extra-prime term separately. In particular, a finite difference of order four annihilates the cubic principal polynomial. For a second derivative and an unmarked taper $f$ the empty word has limit $-f(0)/3-\int_0^\theta f(v)\,dv$.

The separate [Gram calculation](Gram.md) gives $E_T(F_i\overline{F_j})$ for the two possible derivative orders on each side. A divided difference resolves collisions of the shift parameters, and ordinary beta integrals evaluate the resulting coefficients. Both ordered mixed entries with derivative orders $(1,2)$ and $(2,1)$ are retained. The same-prime contribution when both sides have a mark carries a plus sign.

For clarity about the limiting procedure, keep $\theta,\psi$ fixed. Approximate the finitely many polynomial tapers in $H^1(0,\theta)$ by smooth ones zero near the upper endpoint. By the trace condition $f(\theta)=0$ the convergence is uniform on $[0,\theta]$. Consequently the mixed formulas, including the trace at zero, converge. The Gram formulas converge by (7) of [Gram](Gram.md). It is the limiting **numbers** in the inequality that undergo this approximation. We need no uniform height error as the tapers change. Then let the lengths increase to their endpoints. For the mixed integrals the only moving boundaries away from fixed atoms are finitely many hyperplanes of measure zero. Polynomial tapers have a continuous value zero at their upper edge. For the Gram integrals (8) of [Gram](Gram.md) gives continuity explicitly.

The checks [mixed.py](../verification/mixed.py) and [gram.py](../verification/gram.py) reconstruct the two tables with rational arithmetic. A recipe for reducing the mixed table to rational sums appears in [Arithmetic](Arithmetic.md).


## 4. A local inequality on zeros of order at least three

Here we give the orientation, dilation and error term of the window calculation. These matter when some coefficients are conjugated. Take $I_a=[-1/2+a/10,-1/2+(a+1)/10]$, $0\le a<10$. Write

$$
 K_{ab}=\frac{1_{a=b}}{10}-\frac{3}{100}
    -1_{a\ge b}J_{a-b}-1_{a\le b}\overline{J_{b-a}}.         \tag{2}
$$

The $J$'s include prime powers at the strict scale $\psi$. The first term is deliberately written at the endpoint scale.

**Window inequality.** If $\rho=1/2+i\gamma$ has multiplicity at least three and $T\le\gamma\le 2T$, then, for every complex vector $b$,

$$
 \sum_{a,c} K_{ac} b_a\overline{b_c}
 \ \ge\ -\left(\frac{\psi^{-1}-1}{10}+O_\psi(1/L)\right)
            \sum_a |b_a|^2.                                \tag{3}
$$

To see this, take $g(x)=\sum b_a1_{I_a}(x)$ and $g_\psi(x)=\psi^{-1}g(x/\psi)$. Endpoints shared by two intervals have measure zero. Apply [Goldston–Gonek, Lemma 1](https://arxiv.org/pdf/math/0511092#page=3) to the entire continuation of

$$
 h(t)=\left|\int g_\psi(x)\exp(i x(t-\gamma)L)\,dx\right|^2.
$$

The continuation is the product of the transform with its Schwarz reflection. The transform of a box is a difference of exponentials divided by the frequency with a removable singularity. In particular $h$ has quadratic decay in any fixed horizontal strip. RH makes the zero sum nonnegative term by term. The central contribution alone is $m_\rho|\sum b_a|^2/100$.

For the gamma term put $v=(t-\gamma)L/(2\pi)$. Plancherel gives the mass $\sum|b_a|^2/(10\psi)$ in the $v$ variable. The square transform is bounded by $C_\psi(1+|v|)^{-2}\sum |b_a|^2$. On $|t-\gamma|\le T/2$, Stirling's formula gives $\log(T/(2\pi))+O(1)$ for the gamma bracket. The complementary integral contributes $O_\psi(1/L)\sum |b_a|^2$ after normalization, by the displayed decay and the global $O(\log(2+|t|))$ bound for the bracket. The pole terms cost $O_\psi(e^{\psi L/2}/(TL)^2)\sum |b_a|^2$. These estimates are uniform in $b$, allowing the choice to depend on the zero.

For a positive prime frequency the correlation at $u=\log n/L>0$ is

$$
 \int g_\psi(x)\overline{g_\psi(x-u)}\,dx
 =\sum_{a\ge c} b_a\overline{b_c}
   \psi^{-1}\left(1/10-\left|u/\psi-(a-c)/10\right|\right)_+.
$$

Its coefficient in the explicit formula is $-\Lambda(n)n^{-\rho}/L$. The negative frequency gives the conjugate term. These are exactly the two terms in (2), including both orientations when $a=c$. Replacing $m_\rho$ by its lower bound 3 proves (3).

### Applying the matrix inequality

Use the following row lists in order by $i$, then by $a$.

* The full list has the 75 pairs $(a,i)$ with $0\le a<10-10d_i$.
* The half list has the 50 pairs $(a,i)$ with $0\le a<5$ and $i\in S$.

Write $e_a$ for a coordinate vector in ten dimensions, $x_{ai}=e_a z_i$ and $x^\sigma_{ai}=e_a z_i+\sigma e_{9-a}\overline{z_i}$ for $\sigma=+1,-1$. For a real symmetric matrix $D$ and a list $x$ of vectors define

$$
 \mathcal L(D,x)=\sum_{u,v}D_{uv}\Re\sum_{a,c}K_{ac}x_{u,a}\overline{x_{v,c}},
 \qquad
 Q=\mathcal L(L_{\rm full},x)
 +\tfrac12\mathcal L(L_+,x^+)+\tfrac12\mathcal L(L_-,x^-).       \tag{4}
$$

Here $L_{\rm full},L_+,L_-$ are the three rational tables named `Lfull`, `Lp`, `Lm` in the data. For a positive semidefinite $D$ write it as a sum of real rank-one positive semidefinite matrices, and apply (3) to the corresponding linear combinations of rows. There are finitely many fixed coefficients. Equations (1) and (3) imply, with $\chi=1_{m_\rho\ge3}$,

$$
 \liminf_{T\to\infty} E_T(\chi Q)
   \ge -C(\psi^{-1}-1)\sum_i \lim_{T\to\infty} E_T |z_i|^2.       \tag{5}
$$

The constant $C$ depends only on the three fixed matrices and row maps. The sum is bounded as $\psi\uparrow1$ by Section 3. Thus even though we impose no sign on the limiting distribution of individual multiplicities, the negative error in (5) goes to zero.

The reflection simplifies exactly. The half-list entry after the factor $1/2$ in (4) is

$$
 \Re(K_{ab}z_i\overline{z_j})
 +\sigma\,\Re\left(z_i z_j\overline{(-3/100-J_{9-a-b})}\right).
$$

Indeed $K_{9-a,9-b}=\overline{K_{ab}}$, and $9-a>b$ on the half list. The mixed term puts the high-index hat on the opposite side from $z_i z_j$. This avoids a triple product on one side. For the full list $a\ge b$ implies $d_i+(a-b+1)/10\le1$. The corresponding statement holds with the two sides reversed. Every side is therefore represented in the 70 words.


## 5. The certificate and the conclusion

For a real symmetric matrix $A$ write $[A]_y=\sum_{a,b}A_{ab}\Re(y_a\overline{y_b})$. Set $R=(\Re(z_i\overline{z_j}))_{i,j\in S,\,i\ge j}$ and $I=(\Im(z_i\overline{z_j}))_{i,j\in S,\,i>j}$ in lexicographic order. Their dimensions are 55 and 45. The [data](../Finite979.json) and [checker](../verification/check.py) give the following identities for arbitrary complex letters with $z_0=1$.

$$
\begin{aligned}
  [Z]_v-[\Omega]_v+[R_0]_R+[I_0]_I &= 1,\\
  [Z_{\rm bad}]_v-[\Omega]_v+[R_2]_R+[I_2]_I+Q &= 0.
\end{aligned}                                                     \tag{6}
$$

The matrix $\Omega$ can be indefinite. $Z,Z_{\rm bad},R_0,I_0,R_2,I_2$ and the three matrices in (4) are positive definite. The subscript 2 on the last pair of real and imaginary matrices is a zero-based **class index** denoting multiplicity at least three.

For the fixed $22\times70$ rational matrix $X$ in `fit`, form $u=X^\top F$ and define

$$
 A=2\sum_{a,b} Z_{ab}\Re(u_a\overline{v_b})-[Z]_u.
$$

The nonnegativity of $[Z]_{v-u}$ gives $A\le[Z]_v$. If $m_\rho\ge3$ then $F=0$ and $A=0$. Apply the first line of (6) on the good zeros and the second on the others. This gives one pointwise inequality valid on every zero,

$$
                 1_{m_\rho\le2}\ \ge\ A-[\Omega]_v+\chi Q.      \tag{7}
$$

For example, at a bad zero the right side equals $-[Z_{\rm bad}]_v-[R_2]_R-[I_2]_I$. On a double zero the first line is used without requiring the second derivative to vanish.

Average (7) and apply (5) followed by the limits of Section 3. With $\langle A,B\rangle=\sum_{a,b}A_{ab}B_{ab}$ the result for every fixed nonnegative nonzero $W$ is

$$
 \liminf_{T\to\infty}E_T1_{m_\rho\le2}\ge
 c=\left\langle Z,X^\top(2B-HX)\right\rangle-\langle\Omega,O\rangle .
$$

The lower limit on the left does not depend on $\theta,\psi$ or the approximating tapers. The right side has no remaining local error. The checker proves

$$
 c=\frac{197330982474706958729601533343606977031629800518221358809689}
          {201562366658238881722503186528337920000000000000000000000000}
 \ \ge\ 0.979007072333564\ >\ \frac{979}{1000}+\frac{7}{10^6}.
$$

The fit is stored exactly. No correctness assumption on a numerical optimizer or an approximate inverse enters (7). For comparison, for this fixed choice of the other tables, using $H^{-1}B$ gives $0.979007072337045\ldots$. The gain is $\langle Z,(X-H^{-1}B)^\top H(X-H^{-1}B)\rangle$. This comparison does not optimize over other test families or certificates.

Finally choose $0\le W\le1$ with $\int W$ arbitrarily close to 1 from below. Riemann–von Mangoldt gives $N(T,2T)\sim X_0 L$. Thus $N_{\le2}(T,2T)/N(T,2T)$ has lower limit at least $c\int W$, hence at least $c$. Given $\epsilon>0$, add the lower bound with $c-\epsilon$ over the half-open dyadic intervals $(T/2^{j+1},T/2^j]$ whose lower endpoints exceed the fixed height threshold. The uncovered initial range has bounded zero count depending only on the threshold, so division by $N(0,T)$ and passage to the limit yield the cumulative bound as well.
