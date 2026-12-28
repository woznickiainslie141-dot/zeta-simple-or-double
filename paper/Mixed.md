# A mixed moment at the zeros for the first two zeta derivatives

**Cheng Huang**

**Scope.** This note proves the mixed-moment formula used in [the joint test](Proof.md), including the prime marks and the constant word. It also handles products with repeated primes. See also the [detector Gram limits](Gram.md) and the [finite computations](Arithmetic.md).

## 1. Statement

Assume RH. Fix $0<\theta<1/2$, $0<\psi<1$, and write
$$
 X_0=T/(2\pi),\qquad L=\log X_0,\qquad
 u_x=\log x/L,\qquad e(x)=\exp(2\pi i x).
$$
Take $W\in C_c^\infty((1,2))$, nonnegative, with integral one. Use
$$
 \mathcal E_T G=\frac1{X_0L}\sum_{\rho=1/2+i\gamma} W(\gamma/T)G(\rho)
$$
with zeros counted with multiplicity. By Riemann–von Mangoldt the normalization agrees asymptotically with division by the weighted number of zeros.

Let $f$ be bounded, supported on $[0,\theta]$, with finitely many discontinuities. In particular the truncated polynomial tapers are allowed. Put $w_0(h)=1$ and $w_r(h)=\sum_{p\mid h} u_p^r$ for fixed integer $r\ge2$, where $p$ denotes a prime. For $i=1,2$ take
$$
 b(h)=\mu(h)f(u_h)w_r(h),\qquad
 F_{i,f,r}(\rho)=L^{-i}\zeta^{(i)}(\rho)\sum_h b(h)h^{-\rho}.
$$
The coefficients $b(h)$ are uniformly bounded since $\sum_{p\mid h}u_p\le u_h$. For a fixed degree $d\ge0$ let
$$
 A(s)=\sum_{p_1<\cdots<p_d}
    \Big(\prod_{\ell=1}^d u_{p_\ell}\Big)K(u_{p_1},\ldots,u_{p_d})
      (p_1\cdots p_d)^{-s}.
$$
Here $K$ is real, bounded, symmetric, Riemann integrable and supported where $x_\ell\ge0,\ \sum x_\ell\le\psi$. For $d=0$ take $A=K=1$.

Given $S\subseteq\{1,\ldots,d\}$, put
$$
 s=\sum_{\ell\in S}x_\ell,\quad u=\sum_{\ell\notin S}x_\ell,\quad
 V=\sum_{\ell\notin S}x_\ell^2,\quad U=\sum_{\ell\notin S}x_\ell^3,\quad
 I_k(s)=\int_0^\infty v^k f(s+v)\,dv.
$$
Define
$$
 \begin{aligned}
 D_1&=f(s)(1/2-u+u^2/2-V)+(1-u)I_0(s),\\
 D_2&=f(s)(u^2-2u^3/3+2uV-U-1/3)+(u^2-1)I_0(s).
 \end{aligned}
$$
For $r=0$ let $D_{i,0}=D_i$. For $r\ge2$ let $w=\sum_{\ell\in S}x_\ell^r$ and set
$$
 \begin{aligned}
 D_{1,r}&=wD_1+(1-u)I_r(s)-\frac{r-1}{2(r+1)}I_{r+1}(s),\\
 D_{2,r}&=wD_2+(u^2-1)I_r(s)+\frac{r-1}{r+1}I_{r+1}(s)
               -\frac{r-1}{3(r+2)}I_{r+2}(s).
 \end{aligned}
$$
Then
$$
 \boxed{\displaystyle
 \lim_{T\to\infty}\mathcal E_T(F_{i,f,r}\overline{A})
  =\frac1{d!}\int_{\mathbb R_+^d}K(x)
        \sum_{S\subseteq[d]}(-1)^{|S|}D_{i,r}\,dx.}
 \tag{1}
$$
For the empty word use the value at the empty tuple, including $f(0)$ as defined. In particular the unmarked second-derivative mean is $-f(0)/3-I_0(0)$.

The starting point for comparison is [Xu, Theorem 5.1 and Section 5.3](https://arxiv.org/pdf/2611.34546v3#page=14). The proof here uses the explicit formula and Poisson summation in the spirit of the public [Knausgård proof](https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean). One argument treats all numerator lengths up to $T^\psi$. It uses neither a shifted zeta moment nor a zero-free hypothesis for Dirichlet $L$-functions. Constants in estimates may depend on the fixed data. Ineffectivity enters through Siegel–Walfisz.

## 2. Reduction to an exponential sum

Temporarily allow any real coefficients $y_n$ of $A$ with
$$
 n\le T^\psi,\qquad |y_n|\ll1,\qquad
 \omega(n)\ll1\ \text{on the support},\qquad \sum_n |y_n|/n\ll1 .
 \tag{2}
$$
These hold for the word in Section 1 by Mertens' theorem. For each $h,n$ put
$$
 g=(h,n),\quad h=gH,\quad n=gP,\quad D=u_H-u_P,\quad X=HX_0/P .
$$
Only squarefree $h\le T^\theta$ occur, so $(H,n)=1$ and $(H,g)=1$. We permit $(g,P)>1$. With $\lambda(q)=\Lambda(q)/L$ define
$$
 A_k(m)=\sum_{q\mid m}\lambda(q)u_q^k \quad(k=1,2),\quad
 C_1(D,m)=-D^2+A_1(m),\qquad
 C_2(D,m)=-D^3+2D A_1(m)-A_2(m).
$$
We claim
$$
\begin{aligned}
 \mathcal E_T(F_{i,f,r}\overline A)
 &= -\sum_n\frac{y_n}{n}\sum_{h\mid n}b(h)
       \sum_{q\mid n/h}\lambda(q)(-u_{n/(hq)})^i\\
 &\quad+\frac1{X_0}\sum_{h,n}\frac{b(h)y_n}{h}
      \sum_{m\ge1}e(Pm/H)W(m/X) C_i(D,m)+o(1).
\end{aligned}
\tag{3}
$$
In particular no terms supported only on simple zeros have been discarded.

### 2.1. Truncation and explicit formula

Choose $0<\delta<1/10$ and $Y=T^{1+\delta}$. Take a smooth function $\phi$ on $[0,\infty)$ equal to one on $[0,1]$ and zero on $[2,\infty)$. Uniformly on $s=1/2+it,\ T\le t\le2T$, for every fixed $B$,
$$
 L^{-i}\zeta^{(i)}(s)
    =\sum_{\ell\ge1}(-u_\ell)^i\phi(\ell/Y)\ell^{-s}+O_B(T^{-B}).
$$
Indeed apply Euler–Maclaurin to $x^{-s}(1-\phi(x/Y))$ first for $\Re s>1$, then continue. All endpoint derivatives vanish at the lower endpoint. With $k$ derivatives the remainder for $1/4\le\Re s=\sigma\le3/4$ is $O_k(Y^{1-\sigma}((1+|s|)/Y)^k)$. The integral term, continued by one integration by parts, is a multiple of $Y^{1-s}/(1-s)$ times the Mellin transform of a smooth function supported on $[1,2]$, with arbitrarily rapid decay in $t$. Take $k$ large and apply Cauchy's estimate on fixed small circles.

Replace the height weight after truncation by
$$
 W_T(z)=\pi^{-1/2}\int_{\mathbb R} W(t/T)e^{-(t-z)^2}\,dt .
$$
On the real axis the difference is $O(T^{-2})$, and outside $[T/2,3T]$ this new weight has Gaussian decay. The product of the three Dirichlet polynomials is $O((Y T^{\theta+\psi})^{1/2})$ on the critical line. Thus the normalized replacement error is $o(1)$, by Riemann–von Mangoldt. For $\widehat W(v)=\int W(t)e^{-ivt}\,dt$, the Fourier transform of $W_T$ is $T\widehat W(Tv)e^{-v^2/4}$.

Apply [Goldston–Gonek, Lemma 1](https://arxiv.org/pdf/math/0511092#page=3) to $W_T(t)e^{-it\log(\ell h/n)}$. The real-axis condition in that lemma is handled by applying it separately to the cosine and sine factors. The test is entire and has Gaussian decay at both ends in each fixed horizontal strip. Our Fourier convention absorbs $2\pi$ into the frequency argument. The poles at $t=\pm i/2$ are exponentially suppressed. The gamma integrand has factor
$\Re\Gamma'/\Gamma(1/4+it/2)-\log\pi$, which is $\log(t/2\pi)+O(T^{-2})$ on $[T/2,3T]$ and whose derivatives of order $k\ge1$ there are $O_k(T^{-k})$ by Stirling. Unless $\ell h=n$, the frequency has modulus $\gg T^{-\psi}$. Repeated integration by parts, using the corresponding derivative bounds $O_k(T^{-k})$ for $W_T$ and Gaussian tails, saves arbitrary powers after summation. The gamma diagonal gives
$$
 \sum_n\frac{y_n}{n}\sum_{h\mid n} b(h)(-u_{n/h})^i+O(1/L).
 \tag{4}
$$
Here and below the number of squarefree divisors of $n$ in (2) is bounded.

The two prime frequencies are $\log(\ell hq/n)$ and $\log(\ell h/(nq))$, with multiplier $-\Lambda(q)/(2\pi\sqrt q)$ before zero normalization. Terms with $q>T^{10}$ are negligible to arbitrary powers by the Gaussian factor in the transform, since both log frequencies then have size $\gg\log q$. For the first frequency only $\ell hq=n$ survives by the same spacing estimate. This gives precisely the first line of (3).

### 2.2. Poisson summation for the other prime frequency

Write $B=nq/h$. Terms with $B>4Y$ are negligible by rapid decay since $\ell\le2Y$. Apply Poisson summation in $\ell$, extending the summand by zero to the nonpositive axis. The factor $\exp(-\log^2(\ell/B)/4)$ ensures smoothness at zero. With the substitution $\ell=B e^{v/T}$, the contribution becomes
$$
 -\frac1{X_0}\sum_{h,n,q}\frac{b(h)y_n}{h}\lambda(q)
          \sum_{j\in\mathbb Z}J_j(B),
$$
where the stated restrictions on $q,B$ are understood and
$$
 J_j(B)=\frac1{2\pi}\int_{\mathbb R}\widehat W(v)
  e^{v/(2T)-v^2/(4T^2)}(-u_B-v/(TL))^i
  \phi(Be^{v/T}/Y)e(jB e^{v/T})\,dv .
$$
The factor $1/h$ is exactly $\sqrt{B}/\sqrt{hnq}$. The sign of the phase corresponds to writing the Poisson sum with positive integer frequencies and their negatives.

Uniformly in this range,
$$
 \begin{split}
 J_j(B)&\ll_k(1+|j|B/T)^{-k},\\
 J_j(B)&=e(jB)(-u_B)^i\phi(B/Y) W(2\pi jB/T)
                  +O\big(T^{-1}(1+|j|B/T)\big).
 \end{split}
$$
For the first bound, integrate by parts using the reciprocal phase derivative $T e^{-v/T}/(2\pi i j B)$. The Gaussian controls every fixed exponential in $v/T$, the differentiated cutoff is bounded, and $\widehat W$ and its derivatives are rapidly decreasing. For the second bound Taylor expand the nonoscillatory factors about $v/T=0$ and use
$\left| e^{v/T}-1-v/T\right|\le(v/T)^2 e^{|v|/T}$ in the phase. The resulting integral errors are bounded by the displayed bound since $|u_B|\ll1$. Fourier inversion gives the claimed leading term.

As $W(0)=0$, the zero mode costs
$O(T^{\theta-1}Y/T)$ after normalization, using $q\le 4Yh/n$ and (2). For $j\ne0,\ |j|B/T\le T^\delta$, the number of pairs $(q,j)$ at fixed $h,n$ is $O(T^{1+\delta}(h/n)L)$, by the divisor bound for a hyperbola. Their aggregate normalized error is $O(T^{\theta-1+2\delta}L)$. The remaining modes give arbitrarily small powers by the first bound and summation, since $B\ge T^{-\theta}$ and $q\le T^{10}$. The leading term is supported on $j>0$, $B\ll T$, so the cutoffs disappear. Set $m=jq$. The bracket in the resulting exponential sum is
$$
 -\sum_{q\mid m}\lambda(q)(D-u_q)^i
   =C_i(D,m)-D^i\frac{\log(mP/H)}{L},
 \tag{5}
$$
using $\sum_{q\mid m}\Lambda(q)=\log m$.

The last term in (5) is smooth. Put $Q(t)=W(t)(1+\log t/L)$ on the positive axis, zero elsewhere. By Poisson summation
$$
 \sum_m e(Pm/H) Q(m/X)
 =X\left({\bf1}_{H=1}\int Q+O_k((X/H)^{-k})\right)
$$
for $k\ge2$, since every nonzero dual frequency is separated from zero by at least $1/H$. Here $X/H=X_0/P\gg T^{1-\psi}$, $X/h=X_0/n$, so the error is $o(1)$ in total for large $k$. When $H=1$, $h\mid n$ and $D=-u_{n/h}$, giving the negative of (4) up to $O(1/L)$. This proves (3).

## 3. Only the Ramanujan average survives

In the second line of (3) one may replace $e(Pm/H)$ by
$$
 B_H(m)=\frac{c_H(m)}{\varphi(H)}
       =\frac1{\varphi(H)}\sum_{\substack{d\mid H\\d\mid m}}d\,\mu(H/d)
 \tag{6}
$$
with total error $O_A(L^{-A})$ for every fixed $A$. We include the details because the range $\psi$ near one is essential. The estimates use [the multiplicative large sieve and Siegel–Walfisz in Xu, Theorems 2.8–2.9](https://arxiv.org/pdf/2611.34546v3#page=10), and [Pólya–Vinogradov for primitive characters](https://arxiv.org/abs/2001.05114). Only their classical forms suffice. The first bound is a second moment over primitive characters of modulus at most $R$, with factor $R^2+N$ on the coefficient square sum for length $N$. The second gives arbitrary logarithmic savings for prime sums weighted by $\log p$ at nonprincipal primitive conductors at most a fixed power of the logarithm. The third bounds an interval sum by $O(\sqrt r\log(2r))$ at conductor $r>1$.

### 3.1. Separating the conductor

For this section use $r$ for the conductor, unrelated to the mark. Let $\Delta=(m,H)$, $q=H/\Delta$, $m=\Delta m'$. Since $H$ is squarefree, $(m',q)=1$ is the full residual condition. Expand
$$
 e(Pm'/q)=\frac1{\varphi(q)}
       \sum_{\chi\bmod q}\tau(\bar\chi)\chi(Pm').
$$
The principal term is $\mu(q)/\varphi(q)=B_H(m)$, also when $q=1$. Write $q=ar$ for a character induced by a primitive $\chi^*$ of conductor $r>1$. All the factors of $H=\Delta ar$ are pairwise coprime. The Chinese remainder theorem gives
$\tau(\bar\chi)=\mu(a)\bar\chi^*(a)\tau(\bar\chi^*)$, with $|\tau(\bar\chi^*)|=\sqrt r$. Remove $(m',a)=1$ by summing over $E\mid a$ with coefficient $\mu(E)$, writing $m'=Ej$. The remaining coprimality with $r$ is enforced by $\chi^*(j)$.

Fix $g,\Delta,a,E$ and $R\le r<2R$ dyadic, $R\ge2$. The coefficient outside the $P,j$ sums is bounded, before the $1/X_0$ normalization, by
$$
 \frac{L^{O(1)}}{g\Delta a^2 R^{3/2}},
 \tag{7}
$$
from $1/h$, the Gauss sum, and $1/\varphi(ar)\ll L/(ar)$. The latter follows for instance from the Euler product bound for $\prod_{p\le T}(1-1/p)^{-1}$. Conditions that $g\Delta ar$ be squarefree and at most $T^\theta$ involve only fixed variables and $r$. The condition $(P,\Delta ar)=1$ is enforced by $1_{(P,\Delta a)=1}\chi^*(P)$. The coefficient $y_{gP}$ and this indicator are independent of $r$. In particular requiring $(P,g)=1$ is unnecessary. Powers of $D=u_{\Delta ar}-u_P$ split by the binomial theorem into bounded factors depending on $r$ or on $P$. The only remaining smooth weight is
$$
 W\big(PEj/(arX_0)\big),\qquad Pj\asymp M:=aRT/E.
$$
The sums have $P\le T^\psi$ and $j\le Q_0:=4T^{1+\theta}$, since $ar\le T^\theta$. After fixing the variables above, we must estimate sums with character $\chi^*(Pj)$ and $j$-coefficient either $1$ or $A_k(\Delta E j)$.

For any positive integer $l$ the exact identity
$$
 A_k(lj)=A_k(l)+\sum_{b\mid j}\big(\lambda(b)u_b^k+R_{k,l}(b)\big),
 \quad
 R_{k,l}(p^\nu)=u_p^{k+1}\big((\nu+v_p(l))^k-\nu^k\big)
 \tag{8}
$$
holds with $R_{k,l}$ zero off prime powers. It follows by splitting the sum of the first $v_p(l)+v_p(j)$ powers at $v_p(l)$. The correction is supported on powers of primes dividing $l$, at most $O(L^2)$ choices up to $Q_0$ for $l\le T^\theta$, each $O(1)$. This includes $k=1$, when the power difference is exactly $v_p(l)$. It vanishes identically for $l=1$.

### 3.2. Small conductors

For $R<L^B$ and $r>1$, use (8) with $l=\Delta E$. In the constant term, $j\asymp M/P\gg T^{1-\psi}$ and an interval sum of $\chi^*(j)$ costs $O(r)$ by complete periods. In a divisor term write $j=bt$. Partition each variable into dyadic intervals. The length parameters of $b,t$ have product $\gg T^{1-\psi}$ on any contributing block. At least one exceeds $T^{(1-\psi)/3}$ for large $T$. For long $t$ use the same complete-period bound. For long $b$, the sparse term costs at most $O(L^2)$, and Siegel–Walfisz applies to the $\Lambda(b)$ term, with higher prime powers bounded trivially by $O(\sqrt{b_{\max}}L^2)$. It applies uniformly at the relevant endpoints because $\log b\asymp L$ and $2L^B\le(\log b)^{B+1}$ eventually. Partial summation inserts $u_b^k$ and $W$, whose total variations on the interval are bounded. The other variable is estimated trivially. For each character the $P,j$ sum thus costs $O_{A',B}(M L^{-A'})$ with any $A'$, allowing also for the dyadic blocks. This argument uses no cancellation in $y_{gP}$.

There are $O(R^2)$ characters. Multiplying by (7) costs at most
$$
 \frac{T}{g\Delta a E}\, R^{3/2} L^{O(1)-A'} .
 \tag{9}
$$
Here and below the power in $O(1)$ is independent of $B,A'$. Constants can depend on both.

### 3.3. Large conductors

Take $R\ge L^B$. For the ordinary divisor term of (8) use the identity
$$
 \Lambda=2\mu_{\le\sqrt{Q_0}}*\log
   -\mu_{\le\sqrt{Q_0}}*\mu_{\le\sqrt{Q_0}}*{\bf1}*\log
   \quad\text{on }[1,Q_0],
 \tag{10}
$$
where ${\bf1}(n)=1$ and $*$ is Dirichlet convolution. Indeed the convolution square of the convolution unit minus $\mu_{\le\sqrt{Q_0}}*{\bf1}$ vanishes there because each factor is supported above $\sqrt{Q_0}$. Convolve that square with $\Lambda$ and use ${\bf1}*\Lambda=\log$. Expand $(\log b)^k$ by the multinomial theorem on the factors of $b$. Keep the sparse term of (8) separate.

The variables are now $P$ and at most five factors of $j$. Every coefficient is bounded by $L^{O(1)}$, and is of one of the following types.

* The $P$ coefficient is arbitrary, supported below $T^\psi$.
* Each truncated Möbius coefficient is supported below $2T^{(1+\theta)/2}$.
* A free variable has a fixed power of its logarithm, possibly zero.
* In the sparse correction there is a factor $b$ supported on $O(L^2)$ elements.

Use dyadic intervals $[N_\ell,2N_\ell)$ for the individual factors including $P$, starting at 1. There is no hard joint cutoff $j\le Q_0$ to insert after using (10), because the support of $W$ already implies it. All individual variables can be truncated at $Q_0$. A block can contribute only when $\prod N_\ell\asymp M$ with absolute constants. Discard other blocks before separating $W$. Mellin inversion on the imaginary axis separates $W$ into factors of modulus one in $r$ and in each variable. The Mellin transform is rapidly decreasing. Thus the lengths, the groupings below, and the coefficients inside each character sum are independent of the specific conductor $r$. After extracting the factors bounded by (7), taking absolute values is legitimate. The remaining sum over primitive characters can be enlarged to all $R\le r<2R$. In particular no cutoff involving $r$ remains in a coefficient to which the large sieve is applied.

Fix $\eta>0$ such that
$$
 4\eta<\min(1-\psi,\ 1-2\theta,\ 1-\theta).
$$
If a length $N_\ell>T^{1-2\eta}$, it must be a free or sparse variable. At Mellin frequency $t$ its character sum is
$\ll (1+|t|)L^{O(1)}\sqrt R$ by Pólya–Vinogradov and partial summation, or trivially by sparseness. The other variables cost $O(L^{O(1)} M/N_\ell)$. Summing over the $O(R^2)$ characters and integrating gives
$$
 \ll L^{O(1)}M\sqrt R\,\frac{R^2}{N_\ell}
 \ll L^{O(1)}M\sqrt R\, T^{-2\eta}.
$$
The square root saving in Pólya–Vinogradov matters here.

Otherwise group the lengths into two products $U,V$, both at least $RT^\eta$ for sufficiently large $T$. If one length is already at least $RT^\eta$, take it alone. The remainder is $\gg M/T^{1-2\eta}\ge R T^{2\eta}$ up to a constant since $a/E\ge1$. If all lengths are smaller, take factors successively until their product first reaches $RT^\eta$. This product is below $R^2T^{2\eta}$, and the remainder is $\gg T^{1-2\eta}/R$, which exceeds $RT^\eta$ since $R\le T^\theta$. This proves the grouping even in the presence of unit factors.

Each group yields a Dirichlet polynomial of length $O(U)$ or $O(V)$, with coefficient square sum $O(U L^{O(1)})$ or $O(V L^{O(1)})$. Indeed the convolution coefficients are dominated by $L^{O(1)}\tau_s$ with fixed $s\le6$, and $\tau_s(n)^2\le\tau_{s^2}(n)$ by pairing the prime exponents into an $s$-by-$s$ array with prescribed row and column sums. Summing $\tau_{s^2}$ costs at most a fixed power of $L$ times the length by the harmonic series. Cauchy–Schwarz and the multiplicative large sieve bound the character sum of the absolute products by
$$
 \begin{aligned}
 &L^{O(1)}\sqrt{UV(R^2+U)(R^2+V)}\\
 &\quad\ll L^{O(1)} M\sqrt R
 \left(R^{-1/2}+\sqrt{R/U}+\sqrt{R/V}+\sqrt{R^3/M}\right)\\
 &\quad\ll L^{O(1)} M\sqrt R\left(R^{-1/2}+T^{-\eta/2}\right).
 \end{aligned}
$$
The last term uses $M\ge RT$. These bounds are uniform in the Mellin frequency. Multiplying by (7), summing dyadic blocks and integrating gives at most
$$
 \frac{T}{g\Delta a E}\,L^{O(1)}
       (L^{-B/2}+T^{-\eta/2}) .
 \tag{11}
$$
Finally $\sum_{g,\Delta,a\le T^\theta}\sum_{E\mid a}1/(g\Delta aE)\ll L^4$ by harmonic sums, and there are $O(L)$ choices of $R$. Take $B$ sufficiently large in (11), then $A'$ sufficiently large in (9). Division by $X_0$ proves (6) with the asserted total error. For $H=1$ the replacement is an identity from the outset.

## 4. Principal averages by finite differences

The following calculation replaces residues of several interacting shifted poles. It only needs a prime number theorem with a sufficiently small remainder. In the estimates below we use the classical consequence of RH
$\sum_{q\le x}\Lambda(q)=x+O(\sqrt{x}\log^2(2x))$.

### 4.1. Two smoothed means

For $k=1,2$, $X_0/T^\psi\le Z\le T^{1+\theta}$ and squarefree $l\le T^\theta$,
$$
 \frac1Z\sum_{j\ge1}W(j/Z) A_k(lj)
 =P_{k,L}(u_Z)+\sum_{p\mid l} b_k(p)+O(T^{-c}),
 \tag{12}
$$
where $c>0$ depends only on the strict lengths, and
$$
 P_{k,L}(t)=\frac{t^{k+1}}{k+1}+\sum_{a=0}^k O(1/L)t^a,\qquad
 b_k(p)=u_p^{k+1}
 \left(1+\sum_{\nu\ge1}\frac{(\nu+1)^k-\nu^k}{p^\nu}\right).
$$
The coefficients of $P_{k,L}$ are the same for every $Z,l$. This uniformity is important.

To prove (12), put $F(x)=x\sum_{m\ge1} W(mx)$ for $x>0$. Then $F(x)=1+O(x)$ by the mesh estimate for a compactly supported function of bounded variation. Also $F'(x)=\sum_m (tW(t))'|_{t=mx}=O(1)$ because the summand function has zero integral and bounded variation. We have $F(x)=0$ for $x\ge2$. Hence the mean for $l=1$, multiplied by $L^{k+1}$, equals
$$
 \int_{1^-}^\infty \frac{(\log t)^k}{t} F(t/Z)\,d\Psi(t),
 \qquad \Psi(t)=\sum_{q\le t}\Lambda(q).
$$
Replacing $d\Psi(t)$ by $dt$ changes the expression by a constant independent of $Z$, up to $O(Z^{-1/2}\log^{k+3}(2Z))$. Indeed the constant is the convergent improper integral of $(\log t)^k/t$ against $d(\Psi(t)-t)$ from 1. For the difference insert $F(t/Z)-1$ and integrate by parts. Up to $2Z$, the derivative of the resulting weight is $O(\log^k(2t)/(Zt))$. Above $2Z$ it is $O(\log^k(2t)/t^2)$. The stated error follows from the RH bound, with no endpoint contribution at $1$ since $k\ge1$. The ordinary integral is
$$
 \frac{(\log Z)^{k+1}}{k+1}
 +\int_0^2 \frac{(\log Z+\log x)^k}{x}
       (F(x)-1_{x\le1})\,dx + O_k(1/Z).
$$
Extending the lower limit $1/Z$ to zero costs $O_k(1/Z)$ by $F(x)-1=O(x)$. The integral is a polynomial of degree at most $k$ in $\log Z$, proving the assertion for $l=1$.

For general squarefree $l$, (8) adds $A_k(l)F(1/Z)$ and
$\sum_{p\mid l}\sum_{\nu\ge1}R_{k,l}(p^\nu)F(p^\nu/Z)/p^\nu$.
Replacing these $F$'s by 1 costs $O(L^{O(1)}/Z)$. For $p^\nu\le Z$ use the mesh estimate and count $O(L^2)$ terms. Above $Z$, sum a polynomial times a geometric tail starting at $\nu=\lfloor\log Z/\log p\rfloor+1$. The resulting terms are the displayed $b_k(p)$. This proves (12), for example with $c=(1-\psi)/4$ for all sufficiently large $T$. The unweighted mean of $1$ itself is $1+O(1/Z)$.

### 4.2. The prime-divisor table

Fix $g,P$, put $u=u_P,\ \xi=1-u,\ v=u_H$, and hence $D=v-u$. Define
$$
 \Delta_H Q(\xi)=\sum_{d\mid H}\mu(H/d)Q(\xi+u_d).
$$
For squarefree $H$ this is the product over $p\mid H$ of the commuting operators $Q(t)\mapsto Q(t+u_p)-Q(t)$. In particular it kills polynomials of degree below $\omega(H)$. By (6) and (12),
$$
 \begin{aligned}
 \frac{\mu(H)}X \sum_m B_H(m)W(m/X) A_k(m)
 &=\frac1{\varphi(H)}
   \left[\Delta_H P_{k,L}(\xi)-1_{H=p} b_k(p)
        +O(\tau(H)T^{-c})\right].
 \end{aligned}
 \tag{13}
$$
Indeed write $m=dj$ and use $Z=X/d$. Then $u_Z=\xi+u_{H/d}$, so after the substitution $d\mapsto H/d$ the outer $\mu(H)$ gives precisely $\Delta_H$. The additive term $\sum_{p\mid d} b_k(p)$ has zero alternating sum except when $H$ is a single prime, in which case the outer sign is negative. The same calculation with 1 in place of $A_k(m)$ gives $1_{H=1}$ up to $O(\tau(H)T^{-c}/\varphi(H))$.

The remainders are summable since $\sum_{H\le T^\theta}\tau(H)/\varphi(H)\ll L^3$, (2) holds, $g$ ranges over at most $2^{\omega(n)}$ choices, and $X/(X_0h)=1/n$. Lower terms in $P_{k,L}$ cost $O(L^{-1}\prod_{p\mid H}u_p)$ inside the brackets of (13) for $\omega(H)\le k+1$, by iterated integration of the derivative or the binomial theorem. They vanish for larger $H$. Here the bound on $\omega(H)$, rather than a bound on $H$ itself, is intended. Replacing $b_k(p)$ by $u_p^{k+1}$ costs $O(u_p^{k+1}/p)=O(u_p/L)$, since $(\log p)^k/p$ is bounded. The sum of these errors is $O(1/L)$, using
$\sum_{p\le T^\theta}u_p/(p-1)\ll1$.

For the signed brackets $C_i$ the main term of
$\mu(H)X^{-1}\sum_m B_H(m)W(m/X)C_i(D,m)$
is $\prod_{p\mid H}u_p/(p-1)$ times the following table. The empty product equals one.

| $\omega(H)$ | $i=1$ | $i=2$ |
|---|---|---|
| 0 | $1/2-u-u^2/2$ | $u^2+u^3/3-1/3$ |
| 1 | $1-u-v/2$ | $u^2-1+v-v^2/3$ |
| 2 | $1$ | $v-2$ |
| 3 | $0$ | $-2$ |
| $\ge4$ | $0$ | $0$ |

For example, for one prime the finite differences after subtracting $b_k$ and dividing by $v$ are $\xi-v/2$ and $\xi^2+\xi v-2v^2/3$ for $k=1,2$. Combining them as $2(v-u)A_1-A_2$ yields the second entry. For two primes, after dividing by the product of their log coordinates the two differences are $1$ and $2\xi+v$. The third difference of $t^3/3$ is twice the product of the three increments. The zero-prime row includes $-D^{i+1}$.

## 5. From the table to (1)

For general coefficients (2), (3) and the table first imply the useful estimate
$$
 |\mathcal E_T(F_{i,f,r}\overline A)|
 \ll \sum_n |y_n|/n+o(1).
 \tag{14}
$$
The first line of (3) is bounded this way since $\sum_{q\mid P}\lambda(q)=u_P$. In the other line take absolute values only after (6) and (13), and use the bounded prime mass $\sum u_p/(p-1)$ at most three times. All error estimates used above are uniform under fixed bounds in (2).

Now take the squarefree word of Section 1. Its common divisor $g$ corresponds exactly to the selected subset $S$, with $\mu(g)=(-1)^{|S|}$ and $u_g=s$. For $H=1$ the forward prime term in (3) adds $u^2-V$ to the first column and $-u^3+2uV-U$ to the second, multiplied by the value of the mollifier at $g$ including its mark. Thus the terms in $f(s)$ are as asserted. In the principal sum the remaining coefficient is
$\mu(g)f(s+v)w_r(gH)$, since $\mu(H)$ has already entered the table. For $r>0$, $w_r(gH)=w_r(g)+\sum_{p\mid H}u_p^r$.

The prime measures $\sum_{p\le e^{cL}}u_p\,\delta_{u_p}/p$ converge weakly to Lebesgue measure on $[0,c]$ for fixed $c>0$, by partial summation from the prime number theorem. The same holds with $p-1$ in the denominator since the mass difference is $O(1/L)$. The largest atom is $O(1/L)$, so tuples with any equal primes among the fixed number of variables have mass $o(1)$. This also permits omission of the restrictions $(H,n)=1$ after integration. Products of the measures converge on bounded functions continuous almost everywhere, including the present integrands with their hyperplane boundaries. A selected sum with no variables is held fixed at zero, so the corresponding trace $f(0)$ is literal. Symmetry gives a factor $1/d!$ for the word and $1/j!$ for the $j=\omega(H)$ extra primes.

For $j=1,2,3$ push forward the extra Lebesgue variables $t_\ell\ge0$ by $v=\sum t_\ell$. Their unmarked density, including $1/j!$, is $v^{j-1}/(j!(j-1)!)$. Multiplying by $\sum t_\ell^r$ changes it to $r!v^{r+j-1}/((j-1)!(r+j-1)!)$, by a simplex integral. Thus the unmarked weights of rows $1,2,3$ are $1,v/2,v^2/12$, and the extra marked weights are
$$
 v^r,\qquad \frac{v^{r+1}}{r+1},\qquad
          \frac{v^{r+2}}{2(r+1)(r+2)} .
$$
Their dot products with the two columns of the table give $1-u,\ u^2-1$ in the unmarked case, and the two polynomials in the $I_k$ formulas of Section 1 in the extra marked case. Integration against $f(s+v)$ proves (1).

A product of finitely many letters is reduced by symmetrization. For two degrees $d_1,d_2$ the squarefree kernel for the product is the sum over choices of the first $d_1$ indices from the $d_1+d_2$ variables of the product of the two kernels. Repetitions contribute $o(1)$ by (14). Indeed all coefficients are bounded because the number of assignments of a fixed number of prime slots is bounded. The absolute mass $\sum |y_n|/n$ of repeated assignments is bounded by a constant times $\sum_p u_p^2/p^2=O(L^{-2})$ times bounded first powers of the prime masses. This last argument uses strict total length $\psi<1$ and requires no detector Gram estimate.

This proof also permits replacing $L=\log(T/2\pi)$ everywhere by $\log T$. With the latter convention $u_{X_0}=1+O(1/L)$ replaces 1 in the smooth cancellation and in $\xi$ in (13), changing integrated main terms by $O(1/L)$. Strict supports leave room to enlarge each exponent slightly. Polynomial endpoint calculations take the height limit first and then $\theta\uparrow1/2,\ \psi\uparrow1$.

## 6. Two-sided height normalization

This optional transfer uses the smooth-taper Gram bound. Sections 1–5 are independent of it. Let $h$ be a real Schwartz function on $\mathbb R$, $h(x)=O(x^2)$ at zero, $\int h>0$, as in the public proof. Replace $W(\gamma/T)$ by $h(\gamma/T)$ on both signs of the ordinate and divide additionally by $\int h$. For smooth tapers the limits for mixed moments and Gram entries are unchanged.

To match the Lean convention exactly, denote its height by $U$ and its profile by $w$. In this section set $T=2\pi U$ and $h(x)=w(2\pi x)$. Then $X_0=U$, $L=\log U$, $h(\gamma/T)=w(\gamma/U)$, and
$$
 X_0 L \int_{\mathbb R} h(x)\,dx =
 \frac{U\log U}{2\pi}\int_{\mathbb R} w(x)\,dx .
$$
Lean treats the real pairing for polynomial tapers at $\theta=\psi/2<1/2$. The strict-length limit is taken before passing to the endpoint in the constants. This is also the order of limits used in the joint inequality.

Indeed any fixed smooth weight compactly supported away from zero on the positive half-line is allowed in the preceding proof by changing the fixed support constants. The main term then has a factor equal to the integral of that weight by linearity. Negative heights give the conjugate limit, real for real data. For the tails use the uniform estimates
$$
 \sum_{0<\gamma\le X}|F_{i,f,r}(\rho)|^2\ll XL,\qquad
 \sum_{0<\gamma\le X}|A(\rho)|^2\ll XL,\qquad T\le X\le T^2.
 \tag{15}
$$
The second follows from [Xu, Lemma 2.5](https://arxiv.org/pdf/2611.34546v3#page=8). Its diagonal is bounded by (2). In the off-diagonal use $2|ab|\le|a|^2+|b|^2$ and $\sum_{q\mid n}\Lambda(q)=\log n,\ \sum_{q\le X}\Lambda(q)/q\ll\log X$. Its error is $O(T^\psi L^3)$.

For the first estimate use the unsmoothed [Heap–Li–Zhao twisted second moment, Theorem 2, (7)–(9)](https://arxiv.org/pdf/2003.09368#page=4) with the coefficient polarization and convergent Euler-product majorants of the separate [Gram proof](Gram.md). The coefficient vectors, inversion lines and scale $L$ remain fixed. Pad to length $X^{\theta'}$ with fixed $\theta<\theta'<1/2$, and take scaled shift circles small enough for $X\le T^2$. The only change in those estimates is to integrate the absolute height factors over $0<t<X$. They satisfy, for fixed small $c>0$,
$$
 \int_0^X (1+|\log(t/(2\pi))|/L)
 \big((t/(2\pi))^{c/L}+(t/(2\pi))^{-c/L}\big)\,dt\ll_c X
$$
by scaling $t$ by $X$. The unnormalized shift derivative in the arithmetic main terms costs $O(L)$, and the scaled detector derivatives cost bounded factors by Cauchy on fixed circles. This proves (15).

By Cauchy–Schwarz the part below $|\gamma|=\epsilon T$ costs $O(\epsilon^2)$ after normalization, using $X=T$ in (15). From $\epsilon^{-1}T$ to $T^2$ dyadic summation of (15) with Schwartz decay costs $O_B(\epsilon^B)$ for any fixed $B$. One may use the endpoint $X=T^2$ for a final partial block. Above $T^2$, polynomial bounds on fixed zeta derivatives from Euler–Maclaurin and the trivial bounds for both Dirichlet polynomials suffice by another dyadic summation and Schwartz decay. Smooth truncation on $\epsilon\le |x|\le\epsilon^{-1}$ and passage to the limit prove the transfer.
