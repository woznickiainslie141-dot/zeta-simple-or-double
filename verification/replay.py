"""Local check against the compact challenge runtime, with no network access.

Use a fresh work directory. Run this only with sources and a toolchain you
trust. Unlike the official job runner, this does not isolate Lean execution.
"""
from __future__ import annotations
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

from package import ENTRY, MANIFEST, ROOT, manifest, sources, order, pack, require

GOALS = ["riemannHypothesis", "candidate_strict_improvement",
         "candidate_critical_line_bound", "candidate_critical_line_bound_cumulative"]


def read(path):
    return json.loads(path.read_bytes())


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(data, encoding="utf-8", newline="\n")


def digest(path):
    h = sha256()
    with path.open("rb") as f:
        while block := f.read(1 << 20):
            h.update(block)
    return h.hexdigest()


def spec(ref, score, challenge):
    def fraction(q):
        n, d = q["numerator"], q["denominator"]
        for x in (n, d):
            require(x.isascii() and x.isdigit() and 1 <= len(x) <= 200 and x[0] != "0", "bad score")
        return f"({n} : ℝ) / {d}"

    fraction(score)
    tmpl = (challenge / "CandidateSpec.lean.tmpl").read_text(encoding="utf8")
    tmpl = tmpl.replace("{{CURRENT_EXPRESSION}}", fraction(ref["incumbent"]["exactRational"]))
    tmpl = tmpl.replace("{{NUMERATOR}}", score["numerator"]).replace("{{DENOMINATOR}}", score["denominator"])
    require("{{" not in tmpl, "unresolved template parameter")
    return "import LegacyFinsetSyntax\nimport Multiplicity\n" + tmpl


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--runtime", required=True, type=Path, help="unpacked compact runtime")
    p.add_argument("--site", required=True, type=Path, help="pinned challenge checkout")
    p.add_argument("--work", required=True, type=Path, help="new directory for this build")
    p.add_argument("--threads", type=int, choices=[1, 2], default=2)
    p.add_argument("--check-exports", type=Path, metavar="NANODA",
                   help="also compare and check the export with the pinned Linux nanoda binary and Lean")
    p.add_argument("--export", action="store_true", help="write reference and proof exports")
    p.add_argument("--site-programs", action="store_true",
                   help="use the original project processor and compiled matcher on Linux x86-64")
    args = p.parse_args()
    official = args.site_programs
    if official:
        require(sys.platform == "linux" and args.threads == 2,
                "the pinned worker compiles projects on Linux using two threads")
    work, runtime, site = (s.resolve() for s in (args.work, args.runtime, args.site))
    challenge, boat = site / "challenge/templates", site / "boat/compact"
    data = ROOT / "verification"
    ref, score = read(data / "reference.json"), read(data / "score.json")
    for name, expected in ref["sourceHashes"].items():
        require(digest(site / name) == expected, f"wrong site file or line endings: {name}")
    version = subprocess.check_output(["lean", "--githash"], text=True).strip()
    require(version == ref["leanRevision"], "Lean revision mismatch")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    tools = prefix / "bin"
    require((runtime / "foundation/Main.olean").is_file(), "missing RH implementation")
    require((runtime / "interface/Main.olean").is_file(), "missing RH interface")
    files = sources()
    require(manifest(files) == read(MANIFEST), "source manifest mismatch")
    modules = order(files)
    nanoda = args.check_exports.resolve() if args.check_exports else None
    if nanoda:
        require(digest(nanoda) == ref["nanoda"]["linuxX64Sha256"], "nanoda checksum mismatch")
    work.mkdir(parents=True)
    src, obj, sp, link, baseline = (work / x for x in ("src", "obj", "spec", "link", "ref"))
    for d in [obj, sp, link, baseline]:
        d.mkdir()
    base = [runtime / "compat", *sorted(d for d in (runtime / "deps").iterdir() if d.is_dir()),
            prefix / "lib/lean"]
    clean = [sp, runtime / "interface", *base]
    objects = obj / "modules" if official else obj
    linked = [runtime / "foundation", link, sp, *base, objects]
    project = boat / "project.py"
    if official:
        archive = work / "project.zip"
        print(f"{pack(archive, files)}  {archive.name}", flush=True)
        subprocess.run([sys.executable, "-B", project, "unpack", archive, src], check=True)
        (src / "Solution").mkdir()
        (src / ENTRY).rename(src / "Solution/Candidate.lean")
    else:
        for key in modules:
            dest = src / ("Solution/Candidate.lean" if key == ENTRY else key)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(files[key])
    shutil.copyfile(challenge / "Multiplicity.lean", sp / "Multiplicity.lean")
    shutil.copyfile(runtime / "deps/zeta/ChallengeDeps.olean", sp / "ChallengeDeps.olean")
    write(sp / "ChallengeDeps/CandidateSpec.lean", spec(ref, score, challenge))
    shutil.copyfile(challenge / "Low.Candidate.lean", baseline / "Reference.lean")
    write(link / "Bundle.lean", "import Main\nimport Solution.Candidate\n")
    started = time.monotonic()

    def run(name, cmd, cwd, paths, output=None, loader=False):
        env = os.environ.copy()
        env.pop("LEAN_SRC_PATH", None)
        env.pop("LEAN_PATH", None)
        if paths:
            env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
        if loader:
            env["LD_LIBRARY_PATH"] = os.pathsep.join([str(base[-1]), str(prefix / "lib")])
        env["LEAN_NUM_THREADS"] = str(args.threads)
        env["LEAN_ABORT_ON_PANIC"] = "1"
        env["PATH"] = str(tools) + os.pathsep + env.get("PATH", "")
        print(f"[{time.monotonic()-started:.1f}s] {name}", flush=True)
        if output:
            with output.open("xb") as out:
                subprocess.run(cmd, cwd=cwd, env=env, stdout=out, check=True)
        else:
            subprocess.run(cmd, cwd=cwd, env=env, check=True)

    def build(root, key, dest, paths):
        dest.parent.mkdir(parents=True, exist_ok=True)
        run(key, ["lean", f"-j{args.threads}", "--tstack=400000", "-o", dest, key], root, paths)

    for key in ("Multiplicity", "ChallengeDeps/CandidateSpec"):
        build(sp, key + ".lean", sp / (key + ".olean"), clean)
    targets = (boat / "required-targets.txt").read_text().split() + GOALS
    ref_file, sol_file = work / "reference.ndjson", work / "solution.ndjson"
    if args.export or nanoda:
        build(baseline, "Reference.lean", baseline / "Reference.olean", clean)
        run("reference export", ["leanexport", "Reference", "--", *targets],
            baseline, [baseline, *clean], ref_file)
    if official:
        run("project build", [sys.executable, "-B", project, "compile", obj], src, clean)
        (link / "Solution").mkdir()
        shutil.copyfile(obj / "Uploaded.olean", link / "Solution/Candidate.olean")
    else:
        for key in modules:
            if key == ENTRY:
                build(src, "Solution/Candidate.lean", link / "Solution/Candidate.olean", [*clean, obj])
            else:
                build(src, key, (obj / key).with_suffix(".olean"), [*clean, obj])
    run("bundle link", ["lean", "-j1", "-o", link / "Bundle.olean", "Bundle.lean"], link, linked)
    print("Local build with the compact foundation completed.", flush=True)
    if not (args.export or nanoda):
        return
    run("linked export", ["leanexport", "Bundle", "--", *targets], link, linked, sol_file)
    for path in [ref_file, sol_file]:
        print(f"{digest(path)}  {path.name}", flush=True)
    if official:
        matcher = runtime / "checker/matchrunner"
        run("comparison and axiom whitelist", [matcher, ref_file, sol_file, *GOALS],
            work, [], loader=True)
    else:
        run("comparison and axiom whitelist",
            ["lean", "--run", boat / "CompareOnly.lean", ref_file, sol_file, *GOALS], work, [])
    if nanoda:
        config = work / "nanoda.json"
        write(config, json.dumps({
            "export_file_path": str(sol_file), "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True, "num_threads": 4,
            "nat_extension": True, "string_extension": True,
            "pp_to_stdout": True, "print_axioms": True, "print_success_message": True
        }))
        run("nanoda", [nanoda, config], work, [])
    run("Lean kernel", ["leanchecker", "--from-export", sol_file], work, [])
    print(f"Finished in {time.monotonic()-started:.1f}s", flush=True)

if __name__ == "__main__":
    main()
