# Reproducing the rational calculation

**Cheng Huang**

Run `python -B verification/check.py` from the project root with Python 3.10 or newer. No optional packages are used. Keep assertions enabled. This note explains what the arithmetic checks, alongside the [analytic argument](Proof.md).

## 1. A direct evaluation of the mixed table

Notation follows [Mixed](Mixed.md). In the prime-divisor table of Section 4.2, $u$ is the total of the unselected variables, $v$ the sum of the $j$ extra variables. In the $j=0$ row also add the forward-prime contribution

$$
 u^2-V\quad (i=1),\qquad -u^3+2uV-U\quad(i=2),
$$

where $V$ and $U$ are the second and third power sums of the unselected coordinates. Multiply by the taper at the total selected sum plus $v$. For a positive mark also multiply by the sum of $r$th powers over both selected sets and the extras. For no mark the multiplier is one. Keeping $j=0,1,2,3$ separate gives a check on the cancellation leading to the shorter formula in Section 1 of [Mixed](Mixed.md).

All letters are finite sums of $(c+mt)1_{0\le t\le h}$, with $10h$ an integer. For example, the $k$th hat is

$$
 ((k+1)/10-t)_+-2(k/10-t)_++((k-1)/10-t)_+ .
$$

For one letter of degree $d$ choose $a$ selected slots of sum $x$ and $b=d-a$ unselected slots of sum $y$. Include the sign and ordering factor $(-1)^a/(a!b!)$. When $n>0$ variables have fixed sum $s$, their unweighted density in $s$ is $s^{n-1}/(n-1)!$. The conditional mean of the sum of their $r$th powers is

$$
 M(n,r)s^r,\qquad M(n,r)=\frac{n!\,r!}{(n+r-1)!},\qquad r>0.
$$

For $n=0$ the density becomes $\delta_0$ and the marked power sum vanishes. We use $M(n,0)=1$ to denote absence of a mark.

Distribute $u^p$ between letters by the binomial theorem. Each power sum is additive over its groups. A typical term on a single letter contains $y^p$, a $t$th power sum of the unselected variables and an $r$th power sum of the selected variables, with zeros denoting absent factors. Write $q=b+p+t$. Integrating out $y$ for $b>0$ gives

$$
 \frac{M(b,t)}{(b-1)!}
 \int_0^{h-x}y^{q-1}(c+m(x+y))\,dy
 =
 \frac{M(b,t)(q-1)!}{(b-1)!}
 \frac{(h-x)^q}{q!}
 \left(c+\frac{mqh}{q+1}+\frac{mx}{q+1}\right)
$$

for $0\le x\le h$. With $b=0$, only $p=t=0$ survives and the result is just the original kernel. Multiply by $M(a,r)x^{a+r-1}/(a-1)!$ for $a>0$. For $a=0$ evaluate the unmarked expression at zero using the unit atom.

Use the basis of translated measures

$$
 E_{\lambda,n}(dx)=1_{x>\lambda}\frac{(x-\lambda)^{n-1}}{(n-1)!}\,dx
 \quad(n>0),\qquad E_{\lambda,0}=\delta_\lambda.
$$

A polynomial restricted to $[0,h]$ is its expansion on $[0,\infty)$ minus the expansion of the same polynomial about $h$ on $[h,\infty)$. Only its integrals against Lebesgue measure are used in this subtraction. Atoms have already been separated. The beta integral gives $E_{\lambda,n}*E_{\mu,k}=E_{\lambda+\mu,n+k}$.

The $j$ extra primes, with their $1/j!$ and a power $v^\ell$, have coefficient $M(j,r)(j-1+\ell+r)!/((j-1)!j!)$ on $E_{0,j+\ell+r}$ if the mark is assigned there, taking $r=0$ if absent. Use the unit atom when $j=0$ with no power or mark. Combining these measures with the two letter measures and integrating against the taper uses only

$$
 \int (1-2x)_+^m\,E_{\lambda,n}(dx)
     =\frac{2^m m!}{(m+n)!}(1/2-\lambda)_+^{m+n}.
$$

This identity includes $n=0$. It is the final step of [mixed.py](../verification/mixed.py).

## 2. Storage and signs

Each table has a positive integer `den` and rows of integers. The two rectangular arrays $B$ and $X$ use every column in each row. Square arrays use upper triangles, with row $i$ starting at the diagonal. In (6) of [Proof](Proof.md) the subscript 0 denotes the combined good class and 2 the class of multiplicity at least three. The arrays called `R0`, `I0`, `R2`, `I2` act on real vectors.

The earlier scalar full-width test is absorbed into the first ten rows and columns of the full box matrix, $L_{\rm full}=L+\lambda ee^\top/2$ where $e_{a,i}=1_{i=0}$. The three matrices used in (4) are checked in their original scales. Each of the two reflected forms has external multiplier $1/2$. An auxiliary prefix table is cross-checked by expressing every unit box as its terminating prefix minus its starting prefix, with prefix zero omitted. Neither the earlier scalar nor the prefix matrix is an additional term in (6).

[boxes.py](../verification/boxes.py) treats the letters and their complex conjugates as formal variables. It expands ordered monomials, including the four products from every pair of reflected rows. Both identities have zero residual. The Lean verification instead identifies a monomial with its conjugate after taking real parts. It checks partitions of 19,901 and 61,775 summand slots into 2,485 keys per class. A bit mask verifies coverage of all slots and the total length proves that none is repeated. The group labels are untrusted hints. The equality of the keys and cancellation of the integer coefficients are checked in each group.

## 3. Positivity and rounding

The Python check uses fraction-free symmetric elimination. At each step the pivot equals the current leading principal determinant of the numerator matrix. This follows by the bordered-minor identity for adjacent elimination steps. All divisions must be exact and all pivots positive. Hence Sylvester's criterion applies. The script also checks the diagnostic inverse expression by verifying the integer identity $HU=vB$ for the solved numerator matrices and the corresponding integer $v$.

The Lean proof uses a different sufficient condition. For a symmetric integer numerator $A$ it verifies a positive integer scale $s$, a rectangular integer array $Y$ and a nonnegative integer $e$ with

$$
    |(s(A-I)-YY^\top)_{ij}|\le e,\qquad n e < s .
$$

The entrywise error has quadratic form of absolute value at most $e(\sum |x_i|)^2\le ne\sum x_i^2$. This gives strict positivity of $A$. The integer data can be generated by approximate factorization without trusting the program that prepared them.

The stored fit has denominator $10^9$. The projection proof uses it directly, so its accuracy is immaterial once its score is verified. For every real $X$, the difference between the inverse-based and fitted quadratic forms is exactly

$$
  (X-H^{-1}B)^\top H(X-H^{-1}B).
$$

In `Finite979.json` the field `claim` is the initial search threshold $979/1000$. The field `fitScore` is the attained rational bound used in the theorem and in [the candidate fraction](../verification/score.json). The field `score` gives the inverse-based comparison. For the stored data the two scores differ by less than $3.5\cdot10^{-12}$ in fraction units.

## 4. Which rows cross the threshold?

Keep all words, window matrices, $Z$ and $\Omega$ fixed. For a subset $S$ of detector rows, take the principal submatrix $H_S$ and corresponding rows $B_S$. Positive definiteness of $H$ gives $H_S>0$. Completing the same square with these submatrices shows that the best score in this restricted fit is
$$
  \langle Z,B_S^\top H_S^{-1}B_S\rangle-\langle\Omega,O\rangle .
$$
The [row comparison](../verification/compare.py) solves each system over the rationals. With only the first fifteen rows, all from $\zeta'$, the score is $96.2029138914\%$. Adding the four unmarked $\zeta''$ rows gives $97.8608683686\%$. Adding the three marked $\zeta''$ rows gives $97.9007072337\%$. These figures are rounded down.

The last three rows contribute about $0.03984$ percentage points in this order. Even the best fit in the first nineteen rows of this fixed certificate falls short of $97.9\%$. These comparisons impose no upper bound on a method that also varies the pointwise certificate or the words. Only the fixed rational fit enters the proof.

A finite subset check makes this comparison sharper. Number rows from one in the order of the data file. If the optimum of a subset is below $979/1000$, all further deletions also fail, since any fit after deletion extends to the original subset by inserting zero rows. Delete rows in increasing order and stop each failing branch. This tests 342 subspaces over the rationals and covers all $2^{22}$ subsets. The smallest successful size is 19. An optimal choice of that size omits rows 5, 11 and 15. These are the first-derivative rows with degree and mark $(5,0),(2,3),(3,4)$. Every passing subset contains rows 1 through 4 and 16 through 22. Rounding the optimal fit on the indicated 19 rows to the nearest multiple of $10^{-7}$ gives a score exceeding $0.97900093489$. This last check is an independent arithmetic diagnostic. The 22-row proof uses the stored denominator $10^9$.

## 5. A check that detects a missing prime term

The [small-domain tests](../verification/probes.py) independently check the combined second-order formula on the six words $1,z_1,z_1^2,z_3,z_4,z_5$ for all seven tapers. Their 42 integrals use monomials on simplices and a square. Each is also repeated after dropping the forward prime contribution. Both evaluations are compared with exact predictions.

The constant word alone cannot detect this omission. With two unselected primes, of log coordinates $x,y$, the term $-u^3+2uV-U$ equals $-xy(x+y)$. In $z_1^2$ the two assignments cancel the symmetry factor. A nonempty selection leaves at most one unselected prime and the correction then vanishes. Thus for every unmarked second-order row the missing contribution is

$$
 -\int_0^{1/2}\int_0^{1/2}x^2y^2(x+y)\,dx\,dy
 = -2\frac{(1/2)^4}{4}\frac{(1/2)^3}{3}=-\frac{1}{768}.
$$

The marked rows have no contribution here because the selected set is empty. The three-prime word $z_5$ detects the omission for marked rows.
