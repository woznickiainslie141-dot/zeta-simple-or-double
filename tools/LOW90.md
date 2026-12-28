# Reading the Low90 analytic source offline

The [decoder](decode_low90.py) expands the exact UTF-8 text sent to Lean's command parser for chapters 15 through 24. It requires Python 3.8 or later with the standard `lzma` module. It reads local files, performs no network access and never invokes Lean. No downloaded submission, build products, Python packages, project-specific imports or working directory conventions are needed.

## Run from a checkout

Run the commands from the root of this checkout.

```sh
python -I -B tools/decode_low90.py proof/Low90/First.lean --evidence tools/low90-evidence.json --out expanded
```

This checks all five files in import order and writes `expanded/part15.lean` through `expanded/part24.lean`, [transport.diff](transport.diff) and [low90-evidence.json](low90-evidence.json) under the output directory. The ten fragments have no synthetic headers or new imports. Their bytes match the command strings exactly. Interpret the fragments in order, in the context of the imports and declarations from the previous chapters. Each fragment is source for review and may depend on earlier fragments. The original five modules remain the build inputs.

Omit `--out` to check without writing. The program exits unsuccessfully on any failed integrity check. It accepts either LF or CRLF source checkouts by first normalizing module line endings to LF. It writes the original bytes of each expanded body, including its final newline. Existing outputs can be reused only if they match byte for byte. Use an empty directory if you change modes.

When only First.lean is available, the following command recovers all ten fragments. It checks the three `#board_run` directives actually present in that file. It cannot check the seven directives in the absent sibling modules. The resulting report records this reduced scope, so it differs from the five-module evidence file.

```sh
python -I -B tools/decode_low90.py proof/Low90/First.lean --first-only --out from-first
```

## What Lean processes

| Module | Chapters | Role |
|---|---|---|
| Low90.First | 15, 16, 17 | Imports ChallengeDeps.CandidateSpec, Zeta23.Final and Lean, defines the reader and stores the complete text packet |
| Low90.Second | 18, 19, 20 | Imports First |
| Low90.Third | 21, 22 | Imports Second |
| Low90.Fourth | 23 | Imports Third |
| Low90.Core | 24 through Programme | Imports Fourth |

First.lean contains a single `#board_text` directive with 15 string literals. The reader concatenates the literals. Each group of 16 printable base-93 digits gives 13 little-endian bytes. The alphabet omits quotation marks and backslashes. The compressed stream uses raw LZMA1 with lc = 4, lp = 0 and pb = 0. The decoder checks the declared 5,775,552 bytes and the packet's 32-bit FNV-1a checksum 2967090922. It splits the decoded text at byte 0x1e. Each of the first 15 slots contains just a newline, preserving the public chapter numbers. The ten retained bodies contain 5,775,513 bytes. The other 39 bytes are 15 placeholder newlines and 24 separators.

The Lean reader saves each string as a safe declaration named under `BoardSource.chunk`. A `#board_run` command retrieves a numbered string, checks its expanded UTF-8 byte count and FNV-1a checksum, then calls `PackedSource.runCommands`. The upstream reader can substitute numbered table references delimited by section signs. No retained chapter has such a reference. This decoder explicitly checks for their absence. Lean parses commands with the current environment and scope, invokes `elabCommandTopLevel` and collects diagnostics from batches of up to 192 commands with pending tasks. Imports and early termination inside the packed text cause errors. The decoder only reconstructs source strings. Elaboration and kernel checking of the generated declarations are separate steps.

## Authorship and modifications

The source is Kristian Muri Knausgård's STVA217 Wave-2 simple-or-double submission dated 25 December 2026, distributed under [Apache-2.0](../LICENSE-APACHE-2.0.txt). The public source header and modification notices are retained in the Lean files. Preserve the attribution, license and modification history when redistributing expanded fragments.

- [Public Solution.lean at commit b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b](https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean)
- Git blob `5cbe8c75da4a7ed97f6a6e8caff5ad2a4562d092`
- Public file SHA-256 `a2259d80d16f57e9421d28ac52aee9ca31d7199edecd4e70c2b2ecfae65217b4`

The extraction keeps chapters 15 through 23 and the prefix of chapter 24 ending with `end Src_Distinct67_Programme`. It omits the later section `Src_Distinct67_WPF_Digits`, the old numerical certificate, the table loader and the prior score claims. The five modules provide checkpoints to limit the memory needed during compilation. Earlier comments referring to four stages predate the additional checkpoint between chapters 23 and 24.

Three declaration-transport procedures consult the module that supplied a declaration when tracing dependencies. They transform theorem types and proofs or safe definition types and values, then invoke Lean's declaration machinery. A declaration that used to be local can belong to an imported checkpoint after splitting the file. Three narrowly scoped predicate changes keep those declarations eligible. The existing `Solution.Candidate` test and other tests are retained.

| Chapter and line | Additional allowed module names |
|---|---|
| 21, line 7155 | Low90.First, Low90.Second |
| 22, line 6227 | Low90.First, Low90.Second |
| 23, line 9095 | Low90.First, Low90.Second, Low90.Third |

[The unified diff](transport.diff) shows every change within those ten retained bodies relative to their public baselines. The decoder reverses each substitution exactly once and checks all ten resulting lengths and SHA-256 digests. The evidence also lists the locations of transport commands, the wrapper and packet hashes, module order and both chapter hashes. These comparisons identify the retained source precisely. They do not establish the truth of any mathematical conclusion by themselves.

## Optional independent source comparison

If a local copy of the public Solution.lean is already available, the following command also checks its pinned hash, reads its original packet, applies the chapter 24 cutoff and compares the resulting bytes directly with the ten restored public bodies. The shipped evidence is identical with or without this optional comparison.

```sh
python -I -B tools/decode_low90.py proof/Low90 --evidence tools/low90-evidence.json --upstream /path/to/Solution.lean
```
