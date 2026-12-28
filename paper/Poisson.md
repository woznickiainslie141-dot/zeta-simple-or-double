# A second Gram proof by Poisson summation

**Cheng Huang**

For the derivative orders $i,j\in\{1,2\}$ the following argument recovers (1) of [Gram.md](Gram.md) independently of the twisted second moment theorem, including its coefficient assumptions. It explains which four shifts in the public Lean development are needed. Use the same notation with $X_0=T/(2\pi)$ and $\int W=1$. Write $x_h,y_k$ for the two bounded real mollifier vectors supported on squarefree integers at most $H=T^\theta$. First only these hypotheses are needed. Write $F_{i,x}=L^{-i}\zeta^{(i)}(\rho)\sum_h x_h h^{-\rho}$, $e(v)=\exp(2\pi i v)$, $L=\log X_0$, $u_m=\log m/L$ and $i,j\in\{1,2\}$. Put
$$
 B=nmh/k,\quad Y=Y_{h,k}=X_0 k/h,\quad y=\ell nm/Y ,
$$
$$
 \mathcal A_{ij}(x,y_\bullet;V,c)=
 X_0^{-1}\sum_{h,k\le H}\frac{x_h y_k}{k}
 \sum_{m,n,\ell\ge1} c(n)\,(-u_m)^i(-u_B)^j e(-\ell B)V(y).
 \tag{10}
$$
Here $y_\bullet$ distinguishes the coefficient vector from the scalar argument of $V$. Set $c_0(n)=1_{n=1}$, $\lambda(n)=\Lambda(n)/L$ and $V_0(y)=W(y)(1+\log y/L)$. Then
$$
 E_T F_{i,x}\overline{F_{j,y_\bullet}}
 =\mathcal A_{ij}(x,y_\bullet;V_0,c_0)
 -\mathcal A_{ij}(x,y_\bullet;W,\lambda)
 -\overline{\mathcal A_{ji}(y_\bullet,x;W,\lambda)}
 +O_A(L^{-A}).                                              \tag{11}
$$

## 1. Obtaining (11)

Use the truncation, Gaussian smoothing and explicit formula in §§2.1–2.2 of [the mixed proof](Mixed.md), with truncation parameter $D=T^{3/2}$. Both derivatives have the smoothed polynomials with coefficients $(-u_m)^i\phi(m/D)$ and $(-u_{m'})^j\phi(m'/D)$. This larger truncation is useful since the retained terms have $m\ll T^{1+\theta}$. The same Euler–Maclaurin proof gives arbitrary power accuracy. On the critical line the product of all four polynomials is $O(DH)$. Replacing $W(t/T)$ by its convolution with $\pi^{-1/2}e^{-t^2}$ costs $O(DH/T^2)=o(1)$ after averaging. In the gamma term replace the normalized gamma bracket times this smoothed weight by the Gaussian smoothing of $V_0(t/T)$ with the same cost. Both smoothings differ from their unsmoothed functions by $O(T^{-2})$ and the real gamma bracket is $\log(t/(2\pi))+O(T^{-2})$ on $[T/2,3T]$. Outside this interval Gaussian decay suffices. The poles $\pm i/2$ are exponentially suppressed, and prime powers $n>T^{10}$ have negligible total by Gaussian decay in the log frequency. Use [Goldston and Gonek, Lemma 1](https://arxiv.org/pdf/math/0511092#page=3) separately on the real trigonometric components as in the mixed proof.

The gamma term has $n=1$. In the first prime orientation the Fourier frequency is $T\log(B/m')$ with $n$ multiplying $mh$ as in (10). The other orientation is its conjugate with both sides exchanged. Apply Poisson summation in $m'$. For $B>4D$ the original inner sum is negligible by rapid Fourier decay. Otherwise the integral for $\ell\in\mathbb Z$ after substitution $m'=Be^{-v/T}$ is
$$
 \frac{1}{2\pi}\int_{\mathbb R}\widehat V(v)
 e^{-v/(2T)-v^2/(4T^2)}
 (-u_B+v/(TL))^j\,\phi(Be^{-v/T}/D)\,
 e(-\ell B e^{-v/T})\,dv,
$$
where $\widehat V(v)=\int V(t)e^{-ivt}dt$. The prefactor after Poisson is $1/(X_0 k)$ since $\sqrt B/\sqrt{hmkn}=1/k$. The zero extension in $m'$ is smooth by the Gaussian in the log. Repeated integration by parts gives $O_N((1+|\ell|B/T)^{-N})$ uniformly. Derivatives acting on the reciprocal phase supply exponentials $e^{O_N(|v|/T)}$ absorbed by the Gaussian. The difference from
$$
 (-u_B)^j\phi(B/D)e(-\ell B)V(2\pi\ell B/T)
$$
is $O(T^{-1}(1+|\ell|B/T))$ by the mean value theorem for the amplitude and the quadratic Taylor remainder for the phase, integrated against the rapidly decreasing transform. Here $|\log B|\ll L$ on the retained range.

For $|\ell|B/T\le T^\varepsilon$ the errors have normalized total
$$
 \ll T^{-2+\varepsilon}
 \sum_{h,k\le H}\frac1k
 \sum_{mn\le4D k/h}
 \left(1+\frac{T^{1+\varepsilon} k}{mnh}\right)
 \ll T^{-2+\varepsilon}H(D+T^{1+\varepsilon})L^3=o(1)
$$
for sufficiently small fixed $\varepsilon$. The complementary tail is negligible by the first estimate. The compact height support forces $\ell>0$ and $B\ll T$, $m\ll TH\ll D$. Both cutoffs are then one. The errors save a fixed power of $T$ and hence are $O_A(L^{-A})$ for each fixed $A>0$. This proves (11).

## 2. Passing to the Ramanujan mean

Write $g=(h,k)$, $h=gH_1$, $k=gK$. Replace the phase in all three expressions by
$$
 r_K(M)=\frac1{\varphi(K)}\sum_{a\bmod K}^{*}e(-aM/K),
 \qquad M=\ell nm.
 \tag{12}
$$
This equals the average of the same phase over reduced residue classes modulo $k$. For any fixed $A>0$ the total error is $O_A(L^{-A})$.

For $n=1$, split $m\ell\asymp Y$ at $m\le\sqrt{2Y}$, so $\ell\le\sqrt{2Y}$ in the complementary region. Fix the shorter variable $v$. If $K\mid v$ there is no discrepancy. For any fixed reduced residue $a\bmod K$, the sum in the other variable is $\ll\|av/K\|^{-1}$ by a geometric sum and partial summation, since the log factors and $V_0$ have bounded variation there. Summing over $v$ with $K\nmid v$ costs $O((\sqrt Y+K)\log(2K))$ uniformly in $a$, applicable also to the mean. Since $KH_1\le H^2=o(T)$, $K\le\sqrt Y$ for large $T$. The total error is
$$
 \ll T^{-1/2}\log T\sum_{h,k\le H}(hk)^{-1/2}
 \ll T^{-1/2+\theta}\log T .
$$

For the prime term use the exact identity
$$
 \log B=L+\log y-\log\ell.                                 \tag{13}
$$
It suffices to handle the convolutions $x*(\log^i)*(\log^v)*\Lambda$ with $0\le v\le j\le 2$ and height kernels $W(y)(\log y)^q$, $0\le q\le 2$.

Here is the required variant of §3 of [the mixed proof](Mixed.md). Its outer denominator variable $h$ there is $k$ here, the numerator variable $n$ there is $h$ here, and $m$ there runs over $\ell nm$ here. Use $\psi=\theta$. The separation of the conductor in §3.1 is unchanged up to (7). In its notation fix $g,\Delta,a,E,R$ and set $l=\Delta E$, $M_0=aRT/E$. The sum in the primitive character is over $Pj\asymp M_0$ with $P\le T^\theta$, bounded coefficient at $P$ and coefficient $c(lj)$ at $j$ where $c=(\log^i)*(\log^v)*\Lambda$. Explicitly
$$
 c(lj)=\sum_{d_1d_2d_3=l}\sum_{b_1b_2b_3=j}
 (\log(d_1b_1))^i(\log(d_2b_2))^v\Lambda(d_3b_3)
 1_{(b_1,d_2d_3)=1}1_{(b_2,d_3)=1}.
$$
Take $d_1$ as the gcd of the first convolution factor with $l$ and $d_2$ as the gcd of the second with $l/d_1$. If $d_3>1$, the last factor vanishes unless $d_3$ is prime and $b_3$ is a power of that prime, including the zeroth power.

In the small conductor proof one of the $b_i$ has dyadic length $\gg T^{(1-\theta)/3}$ on the support. For a long free logarithmic factor, use inclusion–exclusion over divisors of $l$ for its coprimality restriction, then complete periods and partial summation. This costs $\ll \tau(l)R L^{O(1)}$. For long $b_3$ use the sparse bound or Siegel–Walfisz as in §3.2. Thus (9) there holds with an extra factor $\tau(l)\tau_3(l)$. For large conductors use the same two-term identity for $\Lambda$ in the case $d_3=1$ and keep all factors independent of the conductor after Mellin separation. There is just one more free variable than in §3.3. The grouping proof only uses the product scale $M_0$ and upper bounds on the individual lengths. For a single long free variable the same inclusion–exclusion followed by Pólya–Vinogradov costs $\ll \tau(l)\sqrt R L^{O(1)}(1+|t|)$ at Mellin frequency $t$. In the remaining large sieve argument the coprimality restrictions can be left in the individual coefficients, as they do not depend on the conductor. The square-sum majorant uses at most seven convolution factors. This proves (11) of that proof with the same extra factor $\tau(l)\tau_3(l)$. Since $l=\Delta E$ is squarefree this factor is $6^{\omega(l)}$, summable with the final harmonic weights at a cost of fixed powers of $L$ by the Euler product. The two cutoff parameters can therefore be chosen to give arbitrary logarithmic savings.

## 3. The common four-shift principal sum

Let $\sigma_\alpha(m)=m^{-\alpha}$. For independent small shifts define
$$
 A_{\alpha,\nu,\beta}={\bf1}*\sigma_\alpha*
             (\mu\,\sigma_\nu)*\sigma_{\nu+\beta},
\quad
 P_V=\frac1{X_0}\sum_{h,k\le H}\frac{x_h y_k}k(k/h)^w
 \sum_{M\ge1}r_K(M)A_{\alpha,\nu,\beta}(M)V(M/Y).
$$
Here $\mathbf 1$ is the constant one function. Substitute
$$
 (\alpha,\nu,\beta,w)=((a+b)/L,b/L,t/L,b/L).                \tag{14}
$$
At $t=0$ the last two convolutions collapse to the convolution unit. Their derivative at zero with respect to $t$ is $-\lambda\,\sigma_\nu$ by $\mu*\log=\Lambda$. For $M=m n\ell$ the remaining power $(k/h)^w m^{-\alpha} n^{-\nu}$ equals $e^{-au_m-bu_B}$. Thus (11) after replacement is obtained by applying $\partial_a^i\partial_b^j$ to the sum of $P_{V_0}|_{t=0}$, $\partial_t P_W|_{t=0}$ and the reflected prime term with the vectors and $a,b$ exchanged. Conjugation disappears after (12) since all derivatives at zero are real. The signs of both prime terms are included by differentiating.

For $\Re z$ sufficiently large the Dirichlet series in $M$ is
$$
 Z(z)\prod_{p\mid K}\left(1-\frac{p}{p-1}Z_p(z)^{-1}\right),
 \qquad Z(z)=\frac{\zeta(z)\zeta(z+\alpha)\zeta(z+\nu+\beta)}{\zeta(z+\nu)},
$$
where $Z_p$ is the Euler factor of $Z$. Indeed $r_p(M)$ is $1$ for $p\mid M$ and $-1/(p-1)$ otherwise. Mellin inversion multiplies this by $Y^z\int V(y)y^{z-1}dy$. Use the separated small circles of [Gram.md](Gram.md). Shift to $\Re z=\sigma=3/4$. RH gives polynomial growth of the reciprocal throughout the swept strip. To see this, apply Borel–Carathéodory to $\log\zeta$ on a disc centered at $2+i\tau$ of radius $1.45$ for $|\tau|\ge 4$, using the polynomial upper bound for $\zeta$ and the bounded center value of its logarithm. A concentric radius $1.35$ suffices, and bounded heights use continuity of the reciprocal. The product over $K$ on the new line is $O_\varepsilon(K^{-\sigma+\varepsilon})$ by direct expansion of each factor. Rapid vertical decay then gives total normalized error
$$
 \ll_\varepsilon T^{\sigma-1}
 \sum_{gH_1,gK\le H}\frac{K^\varepsilon}{g K H_1^\sigma}
 \ll_\varepsilon T^{-(1-\sigma)(1-\theta)+2\varepsilon}.
$$
This is a power saving uniformly on the circles.

The poles are at $z=1+(x-b)/L$, $x\in E_d$ from (2), with $d=0$ for $\beta=0$ and $d=1$ for the prime term. Here $x$ is a node. The scalar residue of $Z$ is exactly $G_x$ of [Gram.md](Gram.md). For $p\mid K$ put $S=p^{-1-x/L}$. At this residue
$$
 1-\frac{p}{p-1}Z_p(z)^{-1}
 =1-\frac{\prod_{u\in E_d\setminus\{x\}}(1-p^{u/L}S)}{(1-S)^d}
 =S C_p
$$
with exactly the two local factors $C_p$ computed there. Moreover
$$
 \frac{(k/h)^{b/L}Y^{1+(x-b)/L}}{kX_0}\prod_{p\mid K}S
  =\frac{e^{x-b}}{gH_1K}H_1^{-x/L}.
$$
The Mellin transforms of $W,V_0$ at these points are $1+O(1/L)$ uniformly. This factor multiplies the whole arithmetic sum, so its error can be taken after the Euler product evaluation. We have recovered the identical terms used on the circles in [Gram.md](Gram.md). Its inversion, local factor estimates, Cauchy argument and endpoint closure now prove the same answer. Only the elementary Euler product calculation in [Gram](Gram.md) is needed from that note after the residues are obtained.
