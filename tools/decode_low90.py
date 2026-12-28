#!/usr/bin/env python3
"""Expand and audit this project's Low90 chapters using only the Python standard library.

No Lean code is invoked. No network, shell, or project-local imports are used.
Run --help for the interface. For interpretation see LOW90.md.
SPDX-License-Identifier: Apache-2.0
"""
import argparse
import difflib
import hashlib
import json
import lzma
from pathlib import Path
import re
import sys


UPSTREAM = (
    "https://github.com/josusanmartin/riemann/blob/"
    "b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/"
    "submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean"
)
UPSTREAM_SHA256 = "a2259d80d16f57e9421d28ac52aee9ca31d7199edecd4e70c2b2ecfae65217b4"
UPSTREAM_BLOB = "5cbe8c75da4a7ed97f6a6e8caff5ad2a4562d092"

# Canonical LF hashes of the local source modules, in dependency order.
MODULES = (
    ("First", (15, 16, 17,), "6c9e1c83b388587b57d01ef7777d6d5335518e94c07b33cc6335d7ce4f384a4a"),
    ("Second", (18, 19, 20,), "d67166214752c2022da8dc37984acb73ad6413313223ba90ad3582383e40b466"),
    ("Third", (21, 22,), "1046f1da93258073e93a4b8f31872e9775905bc46aeee440dd6adf131306f4c7"),
    ("Fourth", (23,), "014b57eee97e2dff30e7bd5ba0248105cdb01c9c2f5d6d7528b82a1797596300"),
    ("Core", (24,), "a7704cbdd3448ff2e89c9746735e02132ab9c3f13c864683e5307a2ef7d86891"),
)
# Baselines from the archived public chapters. Chapter 24 is the retained prefix
# through end Src_Distinct67_Programme, before section Src_Distinct67_WPF_Digits.
PUBLIC = {
    15: (628189, "7c1bc1c95190600de86f47728a2ab9c05f92f3b320e7b0195ab13fd7ea1b5e18"),
    16: (718032, "bcbf71e7899dda1ebcbcadbdcf1a831a7d0fb46535759d4b8c019fc0f39cc6d1"),
    17: (486724, "ec0418d1522fc8413fb504c3af4ba726065ae4733bcd40d2efe332e14cc187d9"),
    18: (718793, "353bf34c6bbcc066068ec8c6fe9decd4361b1a1d2c860548157d4bc3871e4aed"),
    19: (542250, "1d719df569368c5ad59004eb5a100826bf3a9a496551b77e75dd597659937b39"),
    20: (82517, "5c0affd4622275fb812e6fc7df56a35c2f30f11f5edb7a790c924081b0cb32db"),
    21: (701645, "ba98c39105b8b857c3ce0f03f299b9b74c7d86b2eaf2ffa3ebea5db17724b7bf"),
    22: (671902, "cafc9da17fd2398512b7b957ec57d902eff967ded8b9ab3f49edb158f3b96fa6"),
    23: (637459, "950569793a51195c5f7a1326028d31261fe42d2b608578282ba32eddb884d7e3"),
    24: (587846, "2c5f36e9bf134357030f639408748e83780220af22da980d347ac5ac69daadb0"),
}
# Chapters 21 and 22 are in Third. Chapter 23 is in Fourth.
PREDECESSORS = {
    21: ("First", "Second"),
    22: ("First", "Second"),
    23: ("First", "Second", "Third"),
}
PUBLIC_TEST = b"m == \x60Solution.Candidate"
DIGITS = {c: d for d, c in enumerate(c for c in range(32, 127) if c not in (34, 92))}
MARK = b"section Src_Distinct67_WPF_Digits"
RUN = re.compile(rb"^#board_run ([0-9]+) ([0-9]+) ([0-9]+)$", re.M)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fnv(data):
    """PackedSource.checksum, with UInt32 wraparound."""
    h = 2166136261
    for c in data:
        h = ((h ^ c) * 16777619) & 0xffffffff
    return h


def read_pinned(path, expected):
    require(path.stat().st_size <= 5_000_000, f"oversized input {path}")
    data = path.read_bytes().replace(b"\r\n", b"\n")
    require(sha(data) == expected, f"SHA-256 mismatch for {path}")
    return data


def unpack93(text):
    """BoardSource.sourceBytes consumes 16 base-93 digits per 13 little-endian bytes."""
    require(len(text) % 16 == 0, "incomplete base-93 block")
    compressed = bytearray()
    for offset in range(0, len(text), 16):
        n = 0
        for c in text[offset:offset+16]:
            require(c in DIGITS, f"invalid character in block at {offset}")
            n = 93 * n + DIGITS[c]
        require(n < 1 << 104, "base-93 value exceeds 13 bytes")
        compressed.extend(n.to_bytes(13, "little"))
    return bytes(compressed)


def unpack(source):
    """Read the sole #board_text directive. Pinned literals contain no Lean escapes."""
    matches = list(re.finditer(rb"^#board_text ([0-9]+) ([0-9]+)\n", source, re.M))
    require(len(matches) == 1, "expected one #board_text directive")
    header = matches[0]
    count, checksum = map(int, header.groups())
    require(0 < count <= 8_000_000, "unexpected decoded size")
    literals = []
    cursor = header.end()
    while source[cursor:cursor+1] == b'"':
        end = source.index(b"\n", cursor)
        require(source[end-1:end] == b'"', "unterminated string")
        literals.append(source[cursor+1:end-1])
        cursor = end + 1
    compressed = unpack93(b"".join(literals))
    filters = [dict(id=lzma.FILTER_LZMA1, dict_size=1 << 23, lc=4, lp=0, pb=0)]
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_RAW, filters=filters)
    data = decoder.decompress(compressed, max_length=count)
    require(len(data) == count and fnv(data) == checksum, "#board_text size or FNV mismatch")
    data.decode("utf-8", "strict")
    info = {
        "byte_count": count, "fnv1a32": checksum, "sha256": sha(data),
        "wrapper_sha256": sha(source[:header.start()]),
        "string_literals": len(literals), "base93_characters": sum(map(len, literals)),
        "packed_bytes_including_padding": len(compressed),
    }
    return data.split(b"\x1e"), info


def restore_public(index, data):
    """Undo exactly the module provenance test added at the three indicated sites."""
    if index not in PREDECESSORS:
        require(PUBLIC_TEST not in data, f"unexpected provenance test in {index}")
        return data
    terms = [PUBLIC_TEST]
    terms.extend(b"m == \x60Low90." + name.encode("ascii") for name in PREDECESSORS[index])
    local_test = b"(" + b" || ".join(terms) + b")"
    require(data.count(local_test) == data.count(PUBLIC_TEST) == 1,
            f"wrong number of provenance tests in {index}")
    return data.replace(local_test, PUBLIC_TEST)


def read_modules(first, only_first):
    records, directives = [], {}
    for pos, (name, indices, digest) in enumerate(MODULES):
        if pos and only_first:
            break
        path = first if not pos else first.with_name(name + ".lean")
        data = read_pinned(path, digest)
        if not pos:
            first_data = data
        else:
            predecessor = "import Low90." + MODULES[pos-1][0]
            require(predecessor.encode("ascii") in data.splitlines(), f"missing import in {name}")
        commands = [tuple(map(int, row)) for row in RUN.findall(data)]
        require(tuple(row[0] for row in commands) == indices, f"#board_run order mismatch in {name}")
        directives.update((i, (n, h)) for i, n, h in commands)
        records.append({"name": "Low90." + name, "sha256_lf": digest,
                        "bytes_lf": len(data), "runs": list(indices)})
    return first_data, records, directives


def extract(first, only_first=False, upstream_path=None):
    source, modules, directives = read_modules(first, only_first)
    chunks, packet = unpack(source)
    require(len(chunks) == 25 and chunks[:15] == [b"\n"] * 15,
            "unexpected placeholder chapters")
    upstream = None
    if upstream_path:
        upstream_source = read_pinned(upstream_path, UPSTREAM_SHA256)
        upstream, _ = unpack(upstream_source)
        require(len(upstream) > 24 and upstream[24].count(MARK) == 1,
                "missing public Programme boundary")
        upstream[24] = upstream[24].split(MARK, 1)[0]

    files = {}
    parts = []
    changes = []
    for name, indices, _ in MODULES:
        for i in indices:
            body = chunks[i]
            # The upstream command can substitute a BoardSource.data table reference
            # between section signs. No such reference exists in these ten chapters.
            require("§".encode("utf-8") not in body, f"unexpected table reference in {i}")
            require(b"BoardSource.data" not in body, f"unexpected data dependency in {i}")
            require(body.endswith(b"\n"), f"missing line boundary in {i}")
            n, check = len(body), fnv(body)
            if i in directives:
                require(directives[i] == (n, check), f"#board_run mismatch in {i}")
            original = restore_public(i, body)
            require((len(original), sha(original)) == PUBLIC[i],
                    f"public baseline mismatch in chapter {i}")
            if upstream is not None:
                require(original == upstream[i], f"upstream byte mismatch in chapter {i}")
            if i == 24:
                require(body.rstrip().endswith(b"end Src_Distinct67_Programme"),
                        "chapter 24 does not end at Programme")
            filename = f"part{i:02d}.lean"
            files[filename] = body
            part = {
                "chapter": i, "filename": filename, "module": "Low90." + name,
                "bytes": n, "sha256": sha(body), "fnv1a32": check,
                "checked_board_run": i in directives,
                "public_bytes": len(original), "public_sha256": sha(original),
                "public_scope": "through Programme" if i == 24 else "whole chapter",
                "transport_calls": [
                    {"line": j, "command": m.group(0).decode("ascii")}
                    for j, line in enumerate(body.split(b"\n"), 1)
                    if (m := re.match(rb"#(?:gt|mk|wpd)_transport\b", line))
                ],
            }
            if i in PREDECESSORS:
                part["changed_line"] = body[:body.index(PUBLIC_TEST)].count(b"\n") + 1
                part["added_modules"] = ["Low90." + s for s in PREDECESSORS[i]]
                changes.extend(difflib.diff_bytes(
                    difflib.unified_diff, original.splitlines(True), body.splitlines(True),
                    fromfile=("public/" + filename).encode("ascii"),
                    tofile=("expanded/" + filename).encode("ascii"), n=2))
            parts.append(part)

    files["transport.diff"] = b"".join(changes)
    report = {
        "schema": 1, "author": "Kristian Muri Knausgård", "license": "Apache-2.0",
        "upstream": UPSTREAM, "upstream_git_blob": UPSTREAM_BLOB,
        "upstream_sha256": UPSTREAM_SHA256,
        "input_mode": "first-only" if only_first else "five-modules",
        "modules": modules, "packet": packet, "parts": parts,
        "transport_diff_sha256": sha(files["transport.diff"]),
    }
    files["low90-evidence.json"] = (
        json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    ).encode("utf-8")
    return files, report


def output(files, destination):
    # Only the fixed output names are written. Re-running the command on
    # identical outputs is harmless. Different existing files are never replaced.
    destination.mkdir(parents=True, exist_ok=True)
    pending = []
    for name, data in files.items():
        path = destination / name
        require(not path.is_symlink(), f"refusing a symbolic link at {path}")
        if path.exists():
            require(path.is_file() and path.read_bytes() == data, f"existing output differs at {path}")
        else:
            pending.append((path, data))
    for path, data in pending:
        with path.open("xb") as f:
            f.write(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=Path, help="Low90/First.lean, or the Low90 directory")
    parser.add_argument("--first-only", action="store_true",
                        help="decode all ten chapters, checking #board_run only for chapters 15–17")
    parser.add_argument("--upstream", type=Path, metavar="SOLUTION",
                        help="optionally compare with an existing local public Solution.lean")
    parser.add_argument("--evidence", type=Path, metavar="JSON",
                        help="compare recomputed evidence with a previously saved JSON report")
    parser.add_argument("--out", type=Path, metavar="DIR",
                        help="write the exact ten chapter bodies, a unified diff and evidence")
    args = parser.parse_args()
    first = args.first / "First.lean" if args.first.is_dir() else args.first
    files, report = extract(first, args.first_only, args.upstream)
    if args.evidence:
        old = json.loads(args.evidence.read_bytes())
        require(report == old, "evidence mismatch")
    if args.out:
        output(files, args.out)
    for p in report["parts"]:
        print(f'{p["chapter"]}  {p["bytes"]:>6}  {p["sha256"]}  {p["module"]}')
    confirmed = sum(int(p["checked_board_run"]) for p in report["parts"])
    print(f"Verified {len(report['parts'])} chapter baselines and {confirmed} #board_run directives.")
    if args.upstream:
        print("All retained public bodies match the pinned local upstream source byte for byte.")
    if args.evidence:
        print("The evidence report matches.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, lzma.LZMAError) as exc:
        print(f"decode_low90: {exc}", file=sys.stderr)
        sys.exit(1)
