# Authorship and acknowledgments

**Cheng Huang** is the author of *A joint test for simple and double zeros of the Riemann zeta function*. The paper and the accompanying Lean development study the proportion of zeros of multiplicity at most two. Development and verification assistance included OpenAI Codex. For citation details see [CITATION.cff](CITATION.cff).

This repository builds on Kristian Muri Knausgård's [STVA217 proof](https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean), including analytic estimates and rational evaluation code. The [source notice](NOTICE) and [reading guide](tools/LOW90.md) document the reuse, changes and Apache 2.0 license.

The [paper](paper/JointTest.pdf) gives mathematical references. The compact challenge environment supplies external developments, including Zeta23 and the implementation used by the leaderboard to instantiate RH. Those dependencies are separate from the conditional result in [Solution.lean](proof/Solution.lean). See the [challenge's attribution and build notes](https://github.com/josusanmartin/riemann/blob/995423b49b3dea304f5521df01cafdd94151cbca/boat/compact/README.md).
