# Mixed derivative detector Gram from the twisted second moment

**Cheng Huang**

Independent audit of the 22 rows. All zeros in the sums are counted with multiplicity. This note treats detector against detector, including the two different derivative orders in either order. The [long detector–word calculation](Mixed.md) is separate.

## Statement and normalization

Assume RH. Write $L=\log(T/(2\pi))$, $u_n=\log n/L$. Fix $0<\theta<1/2$ and real $f,g\in C_c^\infty(\mathbb R)$ supported below $\theta$. Put
$$
 w_0(n)=1,\qquad w_r(n)=\sum_{p\mid n}u_p^r\quad(r\ge 1),
 \qquad Q_{r,f}(s)=\sum_n\mu(n)w_r(n)f(u_n)n^{-s}.
$$
Here $r,s$ used as mark indices below are nonnegative integers. The extension to negative arguments of $f,g$ is immaterial. For a fixed nonnegative smooth nonzero $W$ supported in $(1,2)$ take the weighted sum over positive ordinates with weights $W(\gamma/T)$ and divide by $(TL/(2\pi))\int W$. Denote this operation by $E_T$. The Riemann–von Mangoldt formula changes this denominator to the weighted zero count with a relative $O(1/L)$ change.

Define $F_{i,r,f}=L^{-i}\zeta^{(i)}(\rho)Q_{r,f}(\rho)$. For fixed nonnegative $i,j$ the following formula holds, in particular for $i,j\in\{1,2\}$.
$$
 E_T F_{i,r,f}\overline{F_{j,s,g}}
 = [\partial_a^i\partial_b^j]_{a=b=0}
 \iint_{(10),(10)} \widehat f(z)\widehat g(w)\,
 K_{rs}(a,b;z,w)\,\frac{dz\,dw}{(2\pi i)^2} + O(1/L),
 \quad \widehat f(z)=\int_{\mathbb R} f(v)e^{zv}\,dv.
 \tag{1}
$$
The constant can depend on the fixed functions, indices and strict length. It need not be uniform along a sequence approaching an endpoint.

Here is one formula for $K$ avoiding any division of bivariate jets. For $d=0,1$ use the node lists $E_0=(-a,b)$ and $E_1=(-a,b,-t)$. For $x\in E_d$ let $U=E_d\setminus\{x\}$ remove that one occurrence. Compute at distinct nodes first. Put
$$
 M_0=N_0=1,\quad
 M_r=(r-1)!\big((z+w)^{-r}-(z+x)^{-r}\big),\quad
 N_s=(s-1)!\left((z+w)^{-s}+d w^{-s}-\sum_{u\in U}(w-u)^{-s}\right)
$$
where the two nonconstant formulas apply only for positive indices. Set
$$
 D_x=M_rN_s+\mathbf 1_{rs>0}\frac{(r+s-1)!}{(z+w)^{r+s}}.
$$
Omit the second summand when either index is zero. Define
$$
 P_d(a,b,t;z,w;r,s)=\frac{zw}{z+w}\sum_{x\in E_d}
 \frac{ e^{x-b}x^d(1+x/z)\prod_{u\in U}(1-u/w)}{\prod_{u\in U}(x-u)}
 D_x .                                                     \tag{2}
$$
Then
$$
 K_{rs}=P_0(a,b,0;z,w;r,s)+
 \partial_t\big(P_1(a,b,t;z,w;r,s)+P_1(b,a,t;w,z;s,r)\big)_{t=0}.   \tag{3}
$$
In (2) replace $\prod_{u\in U}(1-u/w)$ by $\prod_{u\in E_d}(1-u/w)/(1-x/w)$, and $\sum_{u\in U}(w-u)^{-s}$ by $\sum_{u\in E_d}(w-u)^{-s}-(w-x)^{-s}$. The numerator is now the value of a single analytic function of $x$ and all the nodes near zero. The sum is a divided difference, equal to the contour integral of that function divided by $\prod_{u\in E_d}(x-u)$ over $|x|=1$ with measure $dx/(2\pi i)$. This proves joint holomorphy at all colliding nodes, including the evaluation in (3).

## Two ways to obtain the shifted terms

For $i,j\in\{1,2\}$ the [direct Poisson proof](Poisson.md) gives the same principal terms and an independent proof of (1). These are all the orders used by the certificate. For the shorter literature proof, the following checks address the precise published hypotheses.

### Literature route

Use Heap, Li and Zhao, [*Lower bounds for discrete negative moments of the Riemann zeta function*, Algebra & Number Theory 16 (2022), Theorem 5, p. 1605](https://pure.mpg.de/rest/items/item_3368312_4/component/file_3451014/content#page=17), with (5), (6) and (24), [DOI](https://doi.org/10.2140/ant.2022.16.1589). The equivalent version is [arXiv:2003.09368, Theorem 2, (5)–(9)](https://arxiv.org/pdf/2003.09368#page=3). The published Theorem 4 uses a separate smoothed representation that is unnecessary here.

Three details of applicability deserve explicit treatment.

* **Multiplicity.** The paper's introduction discusses simple zeros for negative moments. Its twisted second moment is declared unconditional on p. 1593. The contour on p. 1607 has $\zeta'/\zeta$ and the remaining shifted factors are analytic at every zero in the contour. The residue at an order $m$ zero is $m$ times their value, with no division by $\zeta'(\rho)$. The argument after this identity concerns integrals and arithmetic sums. RH is used here to identify $1-\rho=\bar\rho$.
* **Uniform coefficient bound, including the first coefficient.** In arXiv Theorem 2 take $r_{\rm HLZ}=1$ and the constant polynomial $(\log n)^0=1$ at all $n$. The arXiv statement imposes no strict positivity on this exponent. The published version calls the exponent positive. Its divisor-type bound has the usual large-$n$ meaning with a bounded first coefficient, equivalently using $1+\log n$. If imposed literally with $(\log 1)^C=0$ for $C>0$ at every $n$, the simultaneous submultiplicative bound with $m=1$ would force the entire polynomial to vanish. At $n\ge 2$ one even has $5\le 8\log 2\le \tau_8(n)\log n$, so the issue for bounded coefficients concerns only $n=1$. The bounded case can also be read directly from the proof. Lemma 7 allows zero logarithmic exponents. On pp. 1612–13 the coefficient estimates are sums of divisor bounds with harmonic weights. For $|c(n)|\le 5$ the required bounds in §§5–6 follow from
  $$
  \sum_{n\le y}|c(n)|/n\le 5(1+\log y),\qquad
  (\tau_4*|c|)(m)\le 5\tau_5(m),\qquad
  |c(q)|\le 5q^\epsilon.
  $$
  In §5 the bound for $A(s,r)$ uses submultiplicativity and the first of these estimates. In §6 the coefficient majorants after separation are divisor powers times powers of $\log T$, valid also for $n=1$. In particular the final large-sieve estimate on p. 1623 only requires $g_j(m)\ll \tau_R(m)\tau_R(d)(\log T)^{C'}$. No saving from any factor $\log 1$ is used. These observations justify the bounded-coefficient specialization independently of the endpoint notation for $\log n$.
* **Polarization and length.** On the support $w_r(n)\le u_n^r$ for $r\ge 1$, so all coefficient vectors in (1) are bounded uniformly. At an upper height $X\in[T,2T]$, take the theorem length $X^{\theta'}$ for a fixed $\theta<\theta'<1/2$. Pad the desired vectors with zeros. For each bounded vector $v$ needed in polarization apply the theorem to $4+\epsilon v$, $4-\epsilon v$ and $4$ on that initial segment, where $\epsilon>0$ is fixed so that $|\epsilon v(n)|\le 1$. The modulus is in $[3,5]$. Hence even $|c(mn)|\le |c(m)c(n)|$ holds on extension by zero, since $5\le 3^2$. The second difference divided by $2\epsilon^2$ yields the quadratic form at $v$. For the ordered form $B$ linear in its first vector, $4B(x,y)=Q(x+y)-Q(x-y)+iQ(x+iy)-iQ(x-iy)$ with $Q(v)=B(v,v)$. This identity needs no Hermitian assumption. All constants are uniform in $X,T$ with the chosen fixed bounds. The published estimates for the two error ranges are Propositions 10 and 11, p. 1615, with the logarithmic cutoff chosen there. The shift bounds are uniform on fixed sufficiently small scaled circles, as in §§4.1–4.2, where Cauchy differentiation is explicitly used.

The typeset reflected term is $\overline{\mathcal I(\bar\beta,\bar\alpha,X)}$. With the coefficient $c(gh)\overline{c(gk)}$ in (24) this gives $x(gk)\overline{y(gh)}$ after polarization. The other two terms use $x(gh)\overline{y(gk)}$. Complex conjugation reverses the bars on the shifts in the reflected formula. All arithmetic data in this application are real. This gives precisely the second ordering in (3). One cannot get this ordering by merely interchanging $a,b$ while leaving $z,w,r,s$ fixed.

## From the shifted formula to a convergent Euler product

Take $\alpha=a/L,\ \beta=b/L$, and auxiliary shift $\gamma_{\rm HLZ}=t/L$. Use sufficiently small fixed positive distinct radii $|t|<|a|<|b|<1/30$ on the three circles, and the same circles with $a,b$ interchanged in the reflection. The theorem's remainder $O_A(TL^{-A})$ survives partial summation against $W(X/T)$ by bounded variation, giving $O_A(L^{-A-1})$ after normalization. Here $L$ and the desired coefficients stay fixed through partial summation. The zero-padding and backgrounds cancel separately at each $X$. If an upper endpoint avoiding zeros is used in the contour proof, moving by $O(1)$ costs $O(T^{1/2+\theta'+\epsilon})$ in the zero sum by convexity, the trivial polynomial bound under RH and $O(\log T)$ nearby zeros. This is absorbed for fixed $\theta'<1/2$. The main integrals can be moved by the same amount with a power of $\log T$ loss for the squarefree vectors after polarization, using the estimates below and keeping these vectors fixed.

The factor $\log(y/(2\pi))/L$ in the height integral for $\mathcal J$ equals $1+O(1/L)$ on $T\le y\le 2T$. In $\mathcal I$, $\partial_{\gamma_{\rm HLZ}}=L\partial_t$ cancels the same normalization. The terms for $\mathcal J$ are indexed by the two choices of $x$ in $E_0$. For $\mathcal I$ use the three choices in $E_1$. The singleton right shift is $x/L$ and the left shifts are $-u/L$ for $u\in U$. Thus the three choices $b,-a,-t$ in (24) give exactly its displayed ordering. The height power is
$$
 (y/(2\pi))^{(x-b)/L}=e^{x-b}+O(1/L)
$$
uniformly on these circles. Cauchy's formula in $t$ applies to each term separately on $|t|$ as chosen. In its interior $t$ cannot collide with $a$ or $-b$, and a reciprocal zeta at its pole extends by zero. For the $a,b$ derivatives use Cauchy on the original finite zero sum, analytic in the full bidisc. Only boundary estimates for the main terms and the remainder are needed.

Insert $f(v)=\int_{(10)}\widehat f(z)e^{-zv}\,dz/(2\pi i)$ and similarly for $g$. The vertical transforms have arbitrarily rapid decay, by integration by parts. Outside the original support the inversions vanish, so the two coefficient indices may be summed over all integers. The products below converge absolutely after taking the bare scalar zeta quotient outside the sum, justifying this extension by Fubini. Work in the finite algebra with $\epsilon^2=\delta^2=0$. Tag the left and right coefficients at each prime $p$ by $A_p=1+\epsilon u_p^r$, $B_p=1+\delta u_p^s$ when the corresponding mark is present. When absent, set the variable to zero and take the constant coefficient on that side. Squarefreeness makes the coefficient of the chosen monomial in the global product the desired pair of marks.

For each $x$ in either list the bare scalar is
$$
 G_x=\frac{\prod_{u\in U}\zeta(1+(x-u)/L)}{\zeta(1+x/L)^d}.
$$
This is a meromorphic identity. Its factors are never expanded as global Euler products at arguments to the left of the line of absolute convergence. In the remaining arithmetic sum the indices are $gh,gk$ with $(h,k)=1$. The nonzero Möbius weights force $g,h,k$ to be pairwise coprime and squarefree. The choices $p\mid h$, $p\mid k$, $p\mid g$ give the three corrections in the local factor
$$
 D_p=1-p^{-1-(z+x)/L}A_p-p^{-1-w/L}C_p B_p
          +p^{-1-(z+w)/L}A_p B_p.                          \tag{4}
$$
For $d=0$, $C_p=p^{u/L}$ for the sole $u\in U$. For $d=1$ write $U=(u,v)$ and $S=p^{-1-x/L}$. The convolution in HLZ (6) has local generating function
$$
 F(S)=\frac{1-S}{(1-p^{u/L}S)(1-p^{v/L}S)}.
$$
The ratio in (24) for $p\parallel k$ is exactly
$$
 C_p=\frac{F(S)-1}{SF(S)}
 =\frac{p^{u/L}+p^{v/L}-1-p^{(u+v)/L}S}{1-S}.
$$
In particular $C_p$ is $\sum_{u\in U}p^{u/L}-d$ up to a term $O(p^{-1+1/L})$ uniformly. Each nonconstant term of (4) is bounded by $O((1+u_p^{r+s})p^{-1-9/L})$ in the coefficient norm for fixed large $L$. This proves the asserted absolute convergence.

## Uniform error including prime marks

Let $\zeta_p(v)=(1-p^{-1-v/L})^{-1}$ and set
$$
 Z_p=\frac{\zeta_p(z+w)\zeta_p(w)^d}
 {\zeta_p(z+x)\prod_{u\in U}\zeta_p(w-u)}.
$$
Write $q_v=p^{-1-v/L}$. The tagged first-degree terms of (4), using the first approximation to $C_p$, are
$$
 R_p=\epsilon u_p^r(q_{z+w}-q_{z+x})
 +\delta u_p^s\left(q_{z+w}+d q_w-\sum_{u\in U}q_{w-u}\right)
 +\epsilon\delta u_p^{r+s}q_{z+w}.
$$
Set absent tags to zero as above. Locally factor
$$
 D_p=Z_p\exp(R_p)H_p .
$$
This uses no division by $D_p$ and no logarithm of a potentially vanishing factor. We give bounds in the sum of absolute values of the four coefficients. Uniformly for $\Re z=\Re w=10$ and the specified shift circles,
$$
 H_p=1+O\left(\frac{(1+\log p)^{r+s+1}}{p^{3/2}}
             \min\left(1,\frac{1+|z|+|w|}{L}\right)\right).
 \tag{5}
$$
For the bound without the small factor, expand the finite rational expression for $D_p Z_p^{-1}\exp(-R_p)$ through degree one in $p^{-1}$, holding the exponentials $p^{v/L}$ fixed. The linear terms cancel by construction. More explicitly the denominators can be cleared by $1-S$ when $d=1$ and by $\prod_{v=z+x,w-u}(1-q_v)$, listing each $u$ once. They are uniformly bounded away from zero. The numerator after subtracting one is a finite sum with at least two factors of $p^{-1}$, each exponential bounded by $p^{O(1/L)}$, and tag degree at most $r+s$ in $u_p$. For the second bound scale $a,b,t,z,w$ and each occurrence of $u_p$ in a tag by a common $\lambda\in[0,1]$. At $\lambda=0$ the untagged $D_p$ and $Z_p$ both equal $1-1/p$, the tags vanish, and $H_p=1$. Differentiating that cleared expression and its bounded denominators costs at most a factor $O((1+|z|+|w|)(1+\log p)/L)$ relative to the preceding termwise majorant. A differentiated positive tag power supplies at least one factor $1/L$. Integrating in $\lambda$ proves (5). Summability and the elementary product bound now give $\prod H_p=1+O((1+|z|+|w|)/L)$.

No quantitative prime number theorem is needed. For $j\ge 1$ and $\Re v\ge 9$,
$$
 \sum_p q_v u_p^j
 =(-1)^j L^{-j}(\log\zeta)^{(j)}(1+v/L)+O_j(L^{-j})
 =\frac{(j-1)!}{v^j}+O_j((1+|v|)/L).
 \tag{6}
$$
Indeed the prime powers of exponent at least two are absolutely bounded after removing $L^{-j}$. For $|v|$ at most a sufficiently small fixed multiple of $L$ use the analytic logarithm of $h\zeta(1+h)$ at $h=0$. For larger $|v|$ bound the prime sum by the corresponding sum at $v=9$. This also bounds every tag sum separately by a constant. Since the nilpotent exponential is a polynomial, extracting the desired monomial in $\exp(\sum R_p)$ yields $D_x$ in (2) up to $O((1+|z|+|w|)/L)$. In particular the same-prime contribution has coefficient $(r+s-1)!$ with a plus sign.

For $\Re v\ge 9$ the two uniform estimates needed for the untagged factors are
$$
 L^{-1}\zeta(1+v/L)=v^{-1}+O((1+|v|)/L),\qquad
 L/\zeta(1+v/L)=v+O((1+|v|)^3/L).
$$
For small $|v|/L$ use Laurent series. Otherwise absolute convergence gives bounds $O(1)$ and $O(L^2)$ for the respective left sides, sufficient for the stated errors. For the separated small shifts of $G_x$ the same estimates hold by Laurent expansion. There are equally many zeta and reciprocal zeta factors in $G_x\prod Z_p$, so the $L$ powers cancel. Consequently
$$
 G_x\prod Z_p
 =\frac{x^d(z+x)\prod_{u\in U}(w-u)}
 {w^d(z+w)\prod_{u\in U}(x-u)}
 +O\big((1+|z|+|w|)^{12}/L\big).
$$
The exponent 12 is more than sufficient since there are at most three reciprocal factors depending on $z,w$ and the scaled direct factors are bounded. Combining these estimates with (5), (6) and the height powers gives (2) with error $O((1+|z|+|w|)^{16}/L)$ on the circles before inversion. Rapid decay makes the integrated error $O(1/L)$. Cauchy on the fixed scaled circles preserves this order. This proves (1).

## Polynomial endpoint and finite calculation

Write $X=1/z$, $Y=1/w$, $Z=1/(z+w)$. The coefficient in (3) uses only finitely many monomials $zwZ X^kY^\ell Z^u$ with $k,\ell,u\ge 0$ as shown below. By the integral for $(z+w)^{-1-u}$ and the inversion formulas these pair with
$$
 \int_0^\theta \frac{v^u}{u!}D^{1-k}f(v)D^{1-\ell}g(v)\,dv,
 \qquad D=-\frac{d}{dv},\quad D^{-1}f(v)=\int_v^\theta f(q)\,dq .
 \tag{7}
$$
Each form is continuous on $H^1(0,\theta)$ with vanishing trace at $\theta$. Smooth tapers vanishing in a neighborhood of $\theta$ are dense there by cutting off at $\theta$ and smoothing after extension across zero. For instance the cutoff derivative on an interval of length $\varepsilon$ has $L^2$ cost bounded by a constant times $\|f'\|_{L^2(\theta-\varepsilon,\theta)}$ by Cauchy–Schwarz and $f(\theta)=0$. Thus the polynomial tapers $f_m(v)=(1-v/\theta)^m$ for $m\ge 1$ are available in the closure of the limiting forms. No height asymptotic at the exact endpoint or for a nonsmooth taper is necessary. For $f_m,f_n$ the value of (7) is the elementary beta integral
$$
 C_{mn}(k,\ell,u)=
 \theta^{k+\ell+u-1}
 \frac{m!\,n!\,(A+B)!}{A!\,B!\,(A+B+u+1)!},
 \qquad A=m+k-1,\quad B=n+\ell-1.
 \tag{8}
$$
It extends continuously to $\theta=1/2$.

Here are explicit integer sums to reproduce the coefficients of (2)–(3). They provide an alternative to regularizing by $ab(a+b)$, truncating bivariate jets and dividing back. In the mark factors build triples $(\xi,\eta,u)$ with scalar $c_0$ as follows. The left choices $(\xi,u_1,c_1)$ are $(0,0,1)$ for no mark, or $(0,r,(r-1)!)$ and $(r,0,-(r-1)!)$. The right choices $(\eta,u_2,c_2)$ are $(0,0,1)$ for no mark, or $(0,s,(s-1)!)$ and $(s,0,(s-1)!)$. Pair every left choice with every right choice by $u=u_1+u_2$, $c_0=c_1c_2$. For two positive marks also include $(0,0,r+s)$ with scalar $(r+s-1)!$.

For each choice the summand in (2), excluding $zwZ$, the denominator, the scalar and $x^d e^{x-b}X^\xi Y^\eta Z^u$, contains $(1+xX)^{1-\xi}$ and the right factor
$$
 \frac{\prod_{v\in E_d}(1-vY)}{1-xY}
 \begin{cases}
 1 & \eta=0,\\
 d-\sum_{v\in E_d}(1-vY)^{-\eta}+(1-xY)^{-\eta} & \eta>0 .
 \end{cases}
$$
For a node exponent vector $c=(c_1',\ldots,c_{2+d}')$ write $|c|$ for its sum. Let $e(c)=\prod_i\binom1{c_i'}$ and $e_i(c)$ the same product with the $i$th upper index changed to $1-\eta$. Use generalized integer binomials. The coefficient at $E_d^c x^hY^{|c|+h}$ of this right factor is
$$
 R_\eta(c,h)=(-1)^{|c|}
 \begin{cases}
 e(c)&\eta=0,\\
 (d+\binom{\eta+h}h)e(c)-\sum_i e_i(c)&\eta>0.
 \end{cases}
$$
Expand $e^{x-b}$ as $x^q(-b)^p/(q!p!)$ summed over $p,q\ge 0$ and the left factor using the coefficient $\binom{1-\xi}k$. The divided difference of $x^{d+k+h+q}$ at $2+d$ nodes is the complete homogeneous polynomial $h_{k+h+q-1}(E_d)$, defined as zero for a negative index. This follows by expanding $1/\prod_{v\in E_d}(x-v)$ at infinity. In particular every monomial of that degree has coefficient one.

For the target exponent vector $m_*=(i,j)$ or $(i,j,1)$ use $0\le c\le m_*$, $0\le p\le j-c_2'$ and $k,h,q\ge 0$ with $k+h+q=|m_*|-|c|-p+1$. Sum
$$
 (-1)^{i+d+p}\frac{i!\,j!\,c_0}{p!\,q!}
 \binom{1-\xi}{k} R_\eta(c,h)\,
 C_{mn}(k+\xi,h+|c|+\eta,u).
 \tag{9}
$$
The sign includes substitution of the nodes $-a$ and, if present, $-t$. Call the result $J$ for $d=0$ and $I$ for $d=1$. The Gram matrix is $J+I+I^\top$.

The [standard-library computation](../verification/gram.py) evaluates (9) exactly. The [full checker](../verification/check.py) compares all 484 ordered entries, including both derivative orderings and every joint mark, with the integer table in the certificate.
