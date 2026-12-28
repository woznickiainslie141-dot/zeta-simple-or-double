# Ordered Gram moments at derivative orders one and two

The formal target for the projection argument is
$$
 \lim_{T\to\infty}\frac{1}{T\log T/(2\pi)}
 \sum_{\rho}m_\rho\,w(\gamma/T)\,
   \Re(F_a(\rho)\overline{F_b(\rho)})
 =\left(\int_{\mathbb R} w\right)
  \big\{P_{ab,0}(\theta)+P_{ab,1}(\theta)+P_{ba,1}(\theta)\big\}.
$$
Here RH is assumed, $0<\theta<1/2$, both signs of the ordinate occur, and $w$ denotes the real height profile of an element of `BHB.Weight`. Its Fourier kernel is smooth with compact support. The profile is nonnegative on the real line, dominates one on $[1,2]$, and vanishes at least quadratically at zero. The two detector rows are independent. With $i,j\in\{1,2\}$, $L=\log T$, $F_a=L^{-i}\zeta^{(i)}\sum_h b_a(h) h^{-s}$ and similarly for $F_b$, one has
$$
 P_{ab,d}=i!j!\,\Re\operatorname{fixedCoefficient}(i,j,d,a,b,\theta,1).
$$
Every row satisfies the shape condition of at most one prime mark per atom. No separate twisted second moment hypothesis occurs in the Lean statements.

## Sources and imports

The following Lean modules are in dependency order. Their names refer to the module search path of the project.

1. `GramDetector` defines the shared Order and detector, importing Low90.Fourth.
2. `GramOrdered` imports GramDetector and Batteries.Tactic.OpenPrivate. The latter opens a bound from Low90.Third. This file includes the ordered twisted sum, analytic coefficient extraction, and rescaling.
3. `GramPoisson` imports GramOrdered. It includes the generalized character estimate, coefficient identification, weighted explicit formula for arbitrary real finite arrays, and linearization for fixed mollifier indices.
4. `GramIntegral` imports GramPoisson and MixedTruncCore. It sums the estimates, carries out the polarization, transfers the derivative approximations, proves the low and high height estimates and assembles the normalized moment.
5. `GramFinal` imports GramIntegral and Finite979.HBridge. It specializes the moment to the exact 22 rows and applies their real scales.

The reference library is Knausgård's [STVA217 proof](https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean), via the shared checkpoint modules. Adapted code is attributed in the Lean sources. MixedTruncCore is the shared derivative approximation. Finite979.HBridge supplies the row definitions and finite normalization. The evaluation of the fixed contour, the detector–word mixed moments, and the projection inequality are proved in separate modules.

## Scope and assumptions

The theorem `Gram979.Endpoint.gram_mean` takes RH, a real parameter $0<\psi<1$, a public weight and two indices in $\mathrm{Fin}(22)$. The common detector length exponent is $\theta=\psi/2$. The theorem concerns the **real part** of each mixed product. It counts zeros according to multiplicity. Its zero sums include both positive and negative ordinates. The proof of the mean has no assumption that all the zeros are simple and requires no generalized Riemann hypothesis for Dirichlet L-functions. Lean reports exactly `propext`, `Classical.choice` and `Quot.sound` as its axioms, with RH an explicit argument.

The limit at $\psi=1$ is taken only in the finite coefficients after evaluating the mean at each fixed $\psi<1$. Constants in the analytic estimates may grow as $\psi$ approaches one. This proof does not establish a weighted zero mean for a detector of exact length $T^{1/2}$. The one-mark condition on each tap atom is used in estimating the ordered coefficient kernel. The removal of the gamma bracket uses the analyticity and rapid decay available from the full BHB weight conditions.

## Steps in the formal proof

* `Gram979.weightedCoefficients_limit` applies the public twisted sum to the two ordered mollifier sequences, using four independent shifts before restricting to $(a+b,b,t,b)$. Taking the triple coefficients in $a,b,t$ and rescaling all contours gives a fixed radius and a fixed kernel. The almost-colliding unscaled shifts do not require a pointwise error bound on their principal parts.
* In `Gram979.dual_scaledRaw_limit`, the Fourier series with its actual additive character has the same limit as the Ramanujan mean. The $\log m$ factors can have degree two, the von Mangoldt factor can have one additional logarithm, and multiplication of the height by powers of $\log |x|$ is handled before the character estimate. The same estimate covers $d=0$ by $\log r=\sum_{n\mid r}\Lambda(n)$.
* The explicit formula `Gram979.EF.gen_S2D_eq` is for any real coefficient array on the prescribed two finite index ranges. The independent $d=0$ identity `Gram979.EF.main_zero` replaces the gamma bracket by the constant one, allowing a single Fourier sum for the plain continuous integral and the two prime orientations. The weight on $n$ is $1_{n=1}$ or $\Lambda(n)$.
* To linearize a second derivative, replace its additional $\log l$ by $\log A$ on the support of the compact Fourier kernel, where $A=nmh/k$ and $X=T^{3/2}$. The number of possible $l$ is at most $1+8\kappa X/T$ and $|\log l-\log A|\le\kappa/T$. With the first logarithm still inside the original Poisson integral, the error from this substitution, the zero mode and all nonzero modes together have the common majorant
$$
 \frac{C}{kT}(1+|\log A|)^2(X/A)^{1+\varepsilon}.
$$
This is `Gram979.Poisson.packet_linearization`. After the other derivative and prime weights are inserted, an absolutely summable majorant in $m,n$ proves `Gram979.Poisson.pair_estimate`. The two outer sums cost a factor $T^\theta$ and logarithms. Choosing $\varepsilon=(1/2-\theta)/3$ leaves a strict power saving.
* The conjugation in the public Fourier orientation disappears upon taking real parts. Theorem `Gram979.main_limit` accounts for the two signs $(-1)^i,(-1)^j$ from the derivatives. Its remaining factor $(-1)^d$ is canceled in the prime terms by the minus sign of the explicit formula. The bilinear version `Gram979.formula` follows by real polarization before taking the limit. The error in the weighted zero sum from truncating the derivatives is estimated by `Gram979.zero_error_limit`.
* For $|\gamma|\le T^{1-2\delta}$, set $U=T^{1-\delta}$ and $\theta'=\theta/(1-\delta)<1/2$. The two mollifiers have exactly the same cutoff and taper. Analyticity of the Fourier transform near zero gives $w(t/T)\ll w(t/U)$ throughout the low range. At the shifted height, truncation errors are integrable with the same public majorant. The plain square mean at $U$ therefore bounds the low portion by $o(T)$. The high portion $|t|\ge T^{1+\delta}$ uses arbitrary fixed powers of decay. On the central portion the gamma bracket divided by $L$ differs from one by at most $3\delta$. Sending $\delta$ to zero gives the full two-sided equality `Gram979.gamma_limit`.
* The generic `Gram979.Row.moment` supplies the eventual summability and precise scalar limit required by Distinct67.MomentLimit. The row scales in `Gram979.Endpoint.gram_mean` are $m+1$ for the standard taper and $-6(m+1)\theta^r$ for one positive prime mark. The taper uses the dimensionless power $(\log(y/k)/\log y)^m$.

## Independent arithmetic check

The accompanying arithmetic checker uses divided differences of the shifted residue formula to compute all $22^2$ rational entries independently of the Lean contour evaluation. The Gram verification compares every entry in both orderings, including all cross terms between the two derivative orders. This arithmetic comparison is a separate check. The Lean proof uses kernel-verified identities throughout.
