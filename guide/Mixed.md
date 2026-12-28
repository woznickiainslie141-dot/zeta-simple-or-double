# Second-order mixed moment in Lean

The entry point is `Mixed979.xu_mixed₂` in [MixedFinal](../proof/MixedFinal.lean). Its only input before the hypotheses listed in [MixedSpec](../proof/MixedSpec.lean) is the separate Mertens evaluation. [MertensLimit](../proof/Identity979/MertensLimit.lean) supplies that input. All names below are under Mixed979 except where the full upstream namespace is shown.

The formal argument takes a two-sided BHB.Weight and $L=\log T$. Set $\kappa=\int_{\mathbb R}w.h$, $X=T^{3/2}$, $S=T L/(2\pi)$. It uses the explicit formula of the public STVA217 proof at the level of individual index pairs. The compact-height proof in [the mixed moment paper](../paper/Mixed.md) reaches the same mixed constants after normalization. The two proofs differ in the truncation, conductor estimates and treatment of the gamma diagonal.

## What is estimated

Write $Z(G)=\sum_\rho m_\rho w.h(\gamma/T)G(\rho)$, $B(s)=\sum b_k k^{-s}$, $A(s)=\sum a_n n^{-s}$. Here $0<\theta<1/2$, $0<h<1$, $k\le T^\theta$, $n\le T^h$. The sequences can depend on $T$. The outer coefficient is bounded, squarefree-supported, and zero off its range. The label sequence is squarefree-supported and satisfies Distinct67.WPD.CondN with fixed constants. Trace.bound gives absolute summability and
$$
 \big| Z(\zeta'' B\overline A)-\kappa S L^2 \mathrm{MM}_2(T,b,a)\big|
 \ll T L^2 .
$$
The power $L^2$ on the right leaves one logarithm of saving. For this bound the mark sign is positive, so mol₂ uses the negative of the public markedBmol when $r>0$. No vanishing condition at double zeros enters the argument.

## How to inspect the proof

1. **Truncation.** MixedPowers and MixedTruncCore transfer the public critical-line estimate for $\zeta'$ to a first difference with step $1/(16(1+|t|)^6)$ towards the origin. Cauchy's bounds control the Taylor remainder. The error for $\zeta''$ is $O(T^{-8}+T/(1+|t|)^5)$ below $T^{5/4}$, and $O(1+|t|)$ above it. MixedTrace, Zero.replace, inserts this in the zero sum at cost $O(T)$. The truncated coefficient is $(\log m)^2 v(m/X)$ and has positive sign.

2. **Trace and Poisson summation.** MixedTrace, Trace.zero_rowG and Trace.trace_identityG, give the pole plus gamma terms minus the two prime orientations. MixedOff bounds poles and off-diagonal gamma terms by $O(TL^2)$. For the reflected prime orientation, MixedPacket and MixedPoisson move one logarithm from $m$ onto $qn/k$ inside the Fourier support. Poisson.raw_lin_bound in MixedTrace controls the resulting error, including the zero mode and all nonzero modes, by $O_\epsilon(L^3 T^{1/2+2\epsilon}/n)$ for every $1\le k,n\le T$. Taking $\epsilon=(1/2-\theta)/4$ makes the total $O(T)$. This simultaneous bound on both index orders avoids an extra split at $n=k$.

3. **Divisor weight.** Put $D=\log k-\log n$ and $\kappa_j(m)=\sum_{q\mid m}\Lambda(q)(\log q)^j$. Poisson.divisor_row and Residual.dualWeight_eq give the exact reflected coefficient, before subtraction,
$$
 \sum_{q\mid m}\Lambda(q)(\log q-D)^2
 =\kappa_2(m)-2D\kappa_1(m)+D^2\log m .
$$
The gamma diagonal has not been canceled. Its contribution and the forward term are treated in step 6.

4. **Nonprincipal characters.** MixedLog, MixedPeriod, MixedLong and MixedBands prove Residual.mixed_bound with total weighted discrepancy $O(TL)$. Short labels use the identity
$$
 \kappa_2=\log^3-\Lambda*\log^2-2(\Lambda\log)*\log.
$$
The two convolutions fit the existing divisor estimates, and the pure cube uses a periodic zero-mean sequence with an Abel bound. Long labels use Distinct67.WPD.LongDev.lcu_gen3 and scu_gen3. The extra label logarithm is dealt with by normalized_label. This lemma proves bounded variation after multiplication by $\log n/L$, using a clipped affine function of a single prime coordinate.

5. **Principal characters.** With $K=k/(k,n)$ and $Y=kT/(2\pi n)$, MixedHyperbola gives a partial sum for $\kappa_2$ with leading term $x(\log x)^3/3$ and power saving $1/1048576$. The lemma kap_sqfree_mul in MixedArithmetic accounts for repeated primes between the divisor and the summation variable. MixedSmooth, Valuation.smooth_val2, averages $(v_p(m)+1)^2$ with an $O(\sqrt Y)$ remainder uniform in $p$. MixedPrincipal, Principal.I3_approx, gives the smoothed cubic polynomial with error bounded by
$$
 \frac{\tau(K)}{\varphi(K)} (C+C'(\log K)^3)
   K^{1/1048576}Y^{1-1/1048576},\qquad K\le Y .
$$
Here $K/Y\le 2\pi T^{h-1}$. The public quadratic estimate is used once with coefficient $-D/2$. MixedCombine, Principal.mean_identity and Principal.packet_bound, combine the two means and sum the errors.

6. **Local main term.** MixedRows and MixedTable apply exact finite differences to the divisor polynomials and isolate the degree-one corrections from the repeated-prime terms. For the gamma diagonal and forward sum, Trace.gamma_eq and Trace.forward_eq in MixedFinal give a contribution with leading factor $\kappa T/(2\pi n)$ times
$$
 {\bf1}_{k\mid n}\left[
 L(\log z)^2-(\log z)^3+
 2\log z\sum_{p\mid z}(\log p)^2-\sum_{p\mid z}(\log p)^3
 \right], \qquad z=n/k .
$$
Principal.combined in MixedCombine subtracts the positive reflected coefficient of step 3 and identifies the whole answer with the arithmetic functional MM₂ up to $O(TL^2)$. Trace.decomposition in MixedFinal is the exact equality gathering all error terms before taking absolute values.

7. **Kernel approximation.** The normalized estimate trace₂ applies to the constant word as well. Approx.xu_of_trace uses the degree-zero coefficient directly, approximates positive-degree kernels in $L^1$, and uses the supplied detector Gram limit and the public word second moment to bound the approximation error by Cauchy–Schwarz. The Mertens input is used only to identify the limits of the arithmetic functionals for the approximants and the constant kernel.

The public declarations adapted here come from Kristian Muri Knausgård's STVA217 proof, covered by the accompanying Apache-2.0 license and attribution. The compact-height paper also gives a direct proof of the conductor estimates that works with bounded labels, without the bounded-variation condition in the intermediate Lean estimate.
