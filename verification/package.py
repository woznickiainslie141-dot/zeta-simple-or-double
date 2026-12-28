"""Reproducible source-only ZIP for the simple-or-double verifier.

Run from any directory. The archive is independent of the local Lean cache.
Checks file paths, budgets, UTF-8, relative imports, reachability, checksums
and a deterministic readback. Verification of proofs is a separate step.
"""
from __future__ import annotations

import argparse
from collections import Counter
from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile, ZIP_STORED, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
PROOF = ROOT / "proof"
MANIFEST = ROOT / "verification" / "sources.json"
ENTRY = "Solution.lean"
RESERVED = set("""
solution main bundle reference challenge challengedeps multiplicity
zeta23 mathlib lean lake init std legacyfinsetsyntax
""".split())
PINNED = {"ChallengeDeps", "Zeta23", "LegacyFinsetSyntax", "Lean", "Init",
          "Mathlib", "Std", "Main", "Multiplicity", "Batteries", "Aesop", "Qq",
          "Plausible", "ProofWidgets", "ImportGraph"}
NAME = re.compile(r"(?:[A-Za-z][A-Za-z0-9_']*/)*[A-Za-z][A-Za-z0-9_']*\.lean")
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|meta|private|all)[ \t]+)*import[ \t]+([A-Za-z0-9_.']+)")

def require(yes, reason: str):
    if not yes:
        raise ValueError(reason)

def sources() -> dict[str, bytes]:
    files = {}
    require(PROOF.is_dir(), "missing proof directory")
    for p in sorted(PROOF.rglob("*")):
        require(not p.is_symlink(), f"symlink in proof tree: {p}")
        if p.is_dir():
            continue
        key = p.relative_to(PROOF).as_posix()
        require(p.is_file() and NAME.fullmatch(key), f"invalid source path {key}")
        root = key.split("/")[0].removesuffix(".lean").lower()
        require(key == ENTRY or root not in RESERVED, f"reserved module {key}")
        require(len(key) <= 240 and p.name.lower() != "lakefile.lean", f"invalid name {key}")
        data = p.read_bytes()
        require(len(data) <= 2_000_000 and b"\0" not in data, f"invalid contents {key}")
        require(b"\r" not in data, f"use LF line endings for {key}")
        data.decode("utf-8")
        files[key] = data
    require(ENTRY in files, f"missing {ENTRY}")
    require(len(files) <= 1_000, "more than 1,000 source files")
    require(sum(map(len, files.values())) <= 20_000_000, "source size above 20 MB")
    require(max(Counter(k.lower() for k in files).values()) == 1, "path collision")
    return files

def imports(text: str):
    for name in IMPORT.findall(text):
        if name.split(".", 1)[0] not in PINNED:
            yield name.replace(".", "/") + ".lean"

def order(files: dict[str, bytes]):
    graph = {key: sorted(set(imports(data.decode()))) for key, data in files.items()}
    for key, edges in graph.items():
        for dep in edges:
            require(dep in files, f"missing dependency {dep} of {key}")
    todo = [ENTRY]
    seen = set()
    while todo:
        key = todo.pop()
        if key not in seen:
            seen.add(key)
            todo.extend(graph[key])
    require(seen == set(graph), f"unreachable sources {sorted(set(graph) - seen)}")
    return list(TopologicalSorter(graph).static_order())

def manifest(files):
    return {key: {"bytes": len(data), "sha256": sha256(data).hexdigest()}
            for key, data in files.items()}

def pack(dest: Path, files: dict[str, bytes]):
    dest = dest.resolve()
    require(dest.suffix.lower() == ".zip", "archive path should have a .zip suffix")
    require(PROOF.resolve() not in dest.parents, "put the ZIP outside proof/")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(dest, "x", compression=ZIP_STORED, allowZip64=False) as out:
        for key, data in sorted(files.items()):
            record = ZipInfo(key, date_time=(1980, 1, 1, 0, 0, 0))
            record.create_system = 3
            record.external_attr = 0o100644 << 16
            out.writestr(record, data)
    require(dest.stat().st_size <= 21_000_000, "ZIP size above 21 MB")
    with ZipFile(dest) as check:
        require(check.namelist() == sorted(files), "ZIP entry mismatch")
        for info in check.infolist():
            require(info.compress_type == ZIP_STORED and check.read(info) == files[info.filename],
                    f"readback failed for {info.filename}")
    return sha256(dest.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zip", type=Path, help="write a new ZIP, refusing to overwrite an existing file")
    parser.add_argument("--list", action="store_true", help="show the dependency order")
    parser.add_argument("--write-manifest", action="store_true", help="maintainers only, update sources.json")
    args = parser.parse_args()
    files = sources()
    names = order(files)
    expected = manifest(files)
    if args.write_manifest:
        MANIFEST.write_text(json.dumps(expected, sort_keys=True, indent=2) + "\n",
                            encoding="utf8", newline="\n")
    require(json.loads(MANIFEST.read_bytes()) == expected, "source manifest mismatch")
    print(f"Checked {len(names)} UTF-8 sources, {sum(map(len, files.values())):,} bytes")
    if args.list:
        print("\n".join(names))
    if args.zip:
        digest = pack(args.zip, files)
        print(f"{digest}  {args.zip.name}")

if __name__ == "__main__":
    main()
