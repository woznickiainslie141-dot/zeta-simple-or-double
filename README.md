# A joint test for simple and double zeros of the Riemann zeta function

**Cheng Huang** · Analytic number theory and Lean formalization

[中文版](README.zh-CN.md) · [Paper](paper/JointTest.pdf) · [Lean theorem](proof/Solution.lean) · [Proof map](guide/ProofMap.md) · [Reproduction](guide/Replay.md)

**Under the Riemann hypothesis, at least 97.9007072333% of the zeros are simple or double, in the lower-limit sense.** Multiplicities matter. A double zero contributes two to both counts. A triple zero contributes three to the denominator alone.

Let $N(A,B)$ count all nontrivial zeros with ordinate in $(A,B]$ and let $N_{\le 2}(A,B)$ count those of multiplicity at most two. The formal statement allows every positive error and covers both windows.

$$
\min\left\{
 \liminf_{T\to\infty}\frac{N_{\le 2}(T,2T)}{N(T,2T)},\quad
 \liminf_{T\to\infty}\frac{N_{\le 2}(0,T)}{N(0,T)}
\right\}\geq \kappa,
\qquad \kappa=0.97900707233356468061\ldots
$$

The [exact fraction](verification/score.json) exceeds the [29 December 2026 comparison score](verification/reference.json) by about **0.11427362 percentage points**. The [revised proof](guide/Verification.md#gram-matrix-replay) groups 484 exact checks into 28 batches. The [challenge](https://www.riemannzeta.fun/challenges/simple-or-double) admitted this revision for verification on 29 December. Admission does not establish acceptance.

## Where the gain comes from

At a double zero, $\zeta'$ vanishes and $\zeta''$ can still contribute. At multiplicity three or higher both vanish. We combine fifteen first-derivative rows and seven second-derivative rows in a single projection. This keeps the cross terms on the same zero. Ten intervals and their reflections supply a second inequality on the higher multiplicities.

The prime-divisor table in the [mixed moment proof](paper/Mixed.md) has a third difference that is essential for the second derivative. It cancels an otherwise spurious quadratic term. The [Gram calculation](paper/Gram.md) treats both orientations of the shifted moments. A [Poisson summation argument](paper/Poisson.md) gives a separate derivation. Finally, [two polynomial identities](paper/Proof.md) and the [rational fit](paper/Arithmetic.md) turn the limiting matrices into the proportion.

On the same 70 words with the pointwise certificate fixed, the best fit on the first 15 rows gives 96.20291389%. Adding the four unmarked second-derivative rows brings it to 97.86086836%. The three marked second-derivative rows take it past 97.9%. A separate finite search finds a 19-row subset above 97.9%. These comparisons are restricted to this family. The formal theorem uses all 22 rows with fixed rational coefficients.

## Verification

* [Joint979.under_RH](proof/Solution.lean) takes RH explicitly. Lean 4.35.0 reports only `propext`, `Classical.choice` and `Quot.sound` as axioms for this implication.
* The [challenge wrappers](proof/Solution.lean) use the site's compact implementation of RH. The [local verification notes](guide/Verification.md) distinguish source compilation, the linked declaration comparison and the two kernel checks.
* The independent arithmetic check evaluates 4,900 ordinary, 1,540 mixed and 484 Gram entries. It also checks the matrix inequalities, polynomial identities and exact bound. A [separate test](verification/probes.py) checks 42 entries by direct integration with and without the forward prime term. The Lean theorem is independent of the Python checks.

From this directory, with Python 3.10 or newer and assertions enabled, run

~~~sh
python3 -B verification/check.py
python3 -B verification/compare.py --search
python3 -B verification/package.py
~~~

These commands require only the standard library. For full Lean replay with the pinned compiler, project processor and independent checker, see [the instructions](guide/Replay.md). The [LaTeX source](paper/JointTest.tex) and the five supporting Markdown files are included.

## Provenance

The development reuses analytic and arithmetic code from [K. M. Knausgård's public proof](https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean). See the [source notice](NOTICE), [Apache 2.0 license](LICENSE-APACHE-2.0.txt) and [offline reading guide](tools/LOW90.md) for the five modules containing encoded analytic chapters. The paper cites the work of Xu, Heap–Li–Zhao, Goldston–Gonek and others at the points of use.
