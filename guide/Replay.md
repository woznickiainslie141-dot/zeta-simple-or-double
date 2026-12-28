# Reproducing the result

Run these commands at the root of the source tree. The arithmetic and the proof use different evaluation procedures. Neither calls an optimizer.

## Small, offline checks

Use Python 3.10 or newer, with assertions enabled, and the standard library.

~~~sh
python3 -B verification/check.py
python3 -B verification/compare.py --search
python3 -B verification/package.py --zip ../simple-or-double.zip
~~~

The first command checks the finite data against the analytic endpoint formulas. The second tests detector subsets under the **fixed** pointwise certificate and all 70 words. Only the 22-row bound is used by the formal theorem. The third command verifies the [manifest](../verification/sources.json), checks imports and size limits, writes an uncompressed source-only archive and verifies every entry on readback. It requires a new output file. The archive has `Solution.lean` at its root. The argument of the bound is the rational in [score.json](../verification/score.json), supplied separately.

For the expanded analytic sources, follow [the Low90 reading guide](../tools/LOW90.md). Expansion is optional. For a source-level walk through the proof, see [the proof map](ProofMap.md).

## Replaying the challenge locally

The following recipe is for Linux x86-64 with bash, a recent Python 3, Git, curl, tar, zstd and sha256sum. Use an isolated, unprivileged environment for proof replay. Allow several tens of GB for the checked runtime, the compiler and the two declaration exports. The memory required by compilation, comparison and the two kernels varies substantially. They run sequentially. Local timings need not match a hosted run.

The [pinned revision](https://github.com/josusanmartin/riemann/tree/995423b49b3dea304f5521df01cafdd94151cbca/boat/compact) supplies the templates, runtime downloads, project processor and verification programs. The [pin file](../verification/reference.json) also records the exact admitted comparison score. Changing the score or the templates changes the comparison problem.

### Fetch the environment once

The commands create a separate directory outside the source tree. Both installers verify the hashes of the release archives. Inspect the pinned scripts before running them.

~~~bash
set -eu
base=$(mktemp -d ../joint-replay.XXXXXXXX)
base=$(cd "$base" && pwd)
site="$base/site"
rev=995423b49b3dea304f5521df01cafdd94151cbca
git clone --filter=blob:none --no-checkout https://github.com/josusanmartin/riemann.git "$site"
git -C "$site" -c core.autocrlf=false checkout "$rev" -- \
  boat/compact challenge/templates challenge/compact-runtime.json
bash "$site/boat/compact/install-toolchain.sh" "$base/lean"
bash "$site/boat/compact/install-runtime.sh" "$base/runtime" "$site/challenge/compact-runtime.json"
~~~

### Build the proof and check the exports

The following commands need no network access. They use the same shell variables as above and expect the working directory to be the root of this project.

~~~bash
export PATH="$base/lean/bin:$PATH"
ulimit -s unlimited
python3 -B -u verification/replay.py \
  --site "$site" --runtime "$base/runtime" --site-programs \
  --work "$base/build" --check-exports "$base/lean/bin/nanoda_bin"
~~~

Every attempt requires a fresh work directory. The build verifies the local source manifest, Lean revision, comparison files and nanoda checksum. It assumes a trusted installation of the compact runtime. The pinned worker uses Lean 4.35.0 and nanoda 0.4.32. The runner here does not reproduce the worker's systemd restrictions, receipt signing or admission policy.

### Interpreting the checks

1. The program renders the incumbent and candidate fractions into the pinned template. The **reference** file intentionally contains placeholder proofs. It fixes the requested types and is exported separately. It is never imported into the candidate.
2. The option `--site-programs` invokes the site's original ZIP reader and project compiler. The compiler uses Lean's own dependency reader, checks that the source graph is connected, then builds the modules against the narrow RH interface. No object files from the distribution of this proof enter the build.
3. [The root theorem](../proof/Solution.lean) proves the bound with RH as an explicit hypothesis. The challenge wrappers instantiate it using `riemannHypothesis`. The linker replaces the narrow interface by the pinned implementation before exporting the four roots. An elaborator can retain the original interface's axiom list in an object file. Inspect the **linked export** for the actual dependency check.
4. The runtime's compiled matcher compares both bounds, the strict improvement and the RH declaration, including the constants in their types. It checks the axiom dependencies. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Then nanoda and Lean each replay the solution export. The command must exit successfully through the final Lean check.

Omit `--check-exports` to stop after linking. Using `--export` instead runs the comparison and the Lean kernel without nanoda. Without `--site-programs` the script uses its portable builder and the site's `CompareOnly.lean` via `lean --run`. The portable build also accepts `--threads 1`.

## Manuscript

The [PDF](../paper/JointTest.pdf) is typeset from [JointTest.tex](../paper/JointTest.tex). To regenerate the TeX from the five notes and compile it, use a TeX distribution with pdfLaTeX and the New TX fonts.

~~~sh
python3 -B tools/typeset.py
cd paper
pdflatex -no-shell-escape -halt-on-error JointTest.tex
pdflatex -no-shell-escape -halt-on-error JointTest.tex
~~~
