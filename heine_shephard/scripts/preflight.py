#!/usr/bin/env python3
"""Source and release checks. Run from anywhere with Python 3.8 or newer."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PAPER = "3184cfe7056eaf0b26020127087cb0c5a14e5dc3845e4e1413a36d78051d2fe4"
SKIP = {".git", ".lake", "__pycache__"}
HEADER = re.compile(r"\s*module(?![\w'])")
BANNED = re.compile(
    r"(?<![\w'])(?:axiom|axioms|sorry|sorryAx|admit|native_decide|ofReduceBool|"
    r"ofReduceNat|unsafe|(?<!\.)partial|implemented_by|extern|run_cmd|run_elab|"
    r"debug\.skipKernelTC|debug\.skipKernelTC')(?![\w'])"
)
ARTIFACT = re.compile(r"\.(?:o|obj|a|so|dylib|bc|dll|trace|ilean|olean(?:\..*)?)$", re.I)


def require(condition: bool, msg: str) -> None:
    if not condition:
        raise SystemExit(msg)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_json(name: str):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


def plain(text: str) -> str:
    """Ignore nested comments, line comments and ordinary string literals.

    This is a source hygiene check. The environment traversal in Audit.lean
    and kernel replays check the elaborated declarations independently.
    """
    out = []
    here = depth = 0
    markers = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"')
    comment = re.compile(r'/-|-/')
    while match := (comment if depth else markers).search(text, here):
        if not depth:
            out.extend((text[here:match.start()], " "))
        if match[0] == "/-":
            depth += 1
        elif match[0] == "-/" and depth:
            depth -= 1
        here = match.end()
    require(depth == 0, "Unclosed comment")
    out.append(text[here:])
    return "".join(out)


def files():
    for base, dirs, names in os.walk(ROOT):
        dirs[:] = sorted(d for d in dirs if d not in SKIP)
        for name in dirs + sorted(names):
            path = Path(base) / name
            require(not path.is_symlink(), f"Symbolic link {path}")
            if path.is_file() and name != ".DS_Store":
                yield path.relative_to(ROOT).as_posix(), path.read_bytes()


def check_sources() -> tuple[set[str], dict[str, str]]:
    modules, hashes = set(), {}
    lines = {}
    for name, data in files():
        require(not ARTIFACT.search(name), f"Compiled artifact {name}")
        require(not data.startswith(b"version https://git-lfs.github.com/spec/"), f"LFS pointer {name}")
        hashes[name] = sha(data)
        if not name.endswith(".lean"):
            continue
        text = data.decode("utf-8")
        lines[name] = text.count("\n") + int(bool(text) and not text.endswith("\n"))
        require(lines[name] <= 10000, f"Over 10,000 lines in {name}")
        source = plain(text)
        require(HEADER.match(source) is not None, f"Expected module header in {name}")
        if name == "source/Challenge.lean":
            require(lines[name] <= 1000 and len(data) <= 102400, "Challenge exceeds a hard limit")
            source = source.replace(":= by sorry", ":=")
        elif not name.startswith("source/verification/"):
            require(name.startswith("source/"), f"Unexpected Lean source {name}")
            modules.add(name[len("source/"):-5].replace("/", "."))
        if name == "source/verification/Assertions.lean":
            source = source.replace("#print axioms", "")
        if hit := BANNED.search(source):
            raise SystemExit(f"Inspect token {hit[0]!r} in {name}")
    longest = max(lines, key=lines.get)
    print(f"{len(lines)} Lean files, longest {longest} ({lines[longest]} lines)")
    return modules, hashes


def check_targets() -> None:
    cfg = read_json("comparator.json")
    require(set(cfg) == {"challenge_module", "solution_module", "theorem_names",
                         "definition_names", "permitted_axioms"}, "Unexpected configuration")
    require((cfg["challenge_module"], cfg["solution_module"]) == ("Challenge", "Solution"),
            "Unexpected modules")
    require(cfg["definition_names"] == [], "Unexpected definition hole")
    require(set(cfg["permitted_axioms"]) == ALLOWED, "Wrong axiom set")
    challenge = (ROOT / "source/Challenge.lean").read_text(encoding="utf-8")
    solution = (ROOT / "source/Solution.lean").read_text(encoding="utf-8")
    imports = re.findall(r"(?m)^\s*(?:(?:public|meta|private) +)*import +([^\n]+)", plain(challenge))
    require(imports == ["Mathlib"], "Challenge must import only Mathlib")
    names = cfg["theorem_names"]
    require(len(set(names)) == len(names) == 29, "Unexpected target list")
    statements = re.findall(r"(^theorem (\w+) .*?) := by sorry\b", challenge, re.M | re.S)
    require(["HeineShephard.Entry.Results." + n for _, n in statements] == names,
            "The compared results must be exactly the Challenge theorem placeholders")
    for signature, name in statements:
        require(solution.count(signature + " := ") == 1, "Check statement text for " + name)
    require(plain(challenge).count(":= by sorry") == len(names), "Unexpected hole")
    metadata = (ROOT / "formalization.yaml").read_text(encoding="utf-8")
    require(re.findall(r"(?m)^    - declaration: (\S+)$", metadata) == names,
            "Metadata and Comparator disagree")
    checks = (ROOT / "source/verification/Assertions.lean").read_text(encoding="utf-8")
    queries = re.findall(r"(?m)^#print axioms (\S+)$", checks)
    require(len(queries) == len(set(queries)) and queries[:len(names)] == names,
            "Named axiom checks must include each public theorem once")
    require(re.findall(r"(?m)^      file: (\S+)$", metadata) == ["source/Solution.lean"] * len(names),
            "Metadata proof paths disagree")
    count = len(challenge.splitlines())
    print(f"{len(names)} matching statements, no definition holes. "
          f"Challenge has {count} lines and {len(challenge.encode())} bytes.")
    if count > 300 or len(challenge.encode()) > 32768:
        print("Advisory: Challenge exceeds the short-file recommendation.")


def check_pins(hashes: dict[str, str]) -> None:
    for dep in read_json("lake-manifest.json")["packages"]:
        require(dep["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", dep["rev"]) is not None
                and re.fullmatch(r"https://github.com/[\w.-]+/[\w.-]+", dep["url"]) is not None,
                f"Unpinned or noncanonical dependency {dep['name']}")
    pins = read_json("licenses/source-manifest.json")
    edits = read_json("licenses/adapted-source.json")
    for path, record in edits.items():
        require(path not in pins, f"Ambiguous provenance for {path}")
        pins[path] = record["adapted_sha256"]
    vendored = {k[len("source/"):] for k in hashes
                if k.startswith(("source/PaperLib/", "source/TauCeti/")) and k.endswith(".lean")}
    require(vendored == set(pins), "Incomplete PaperLib/Tau Ceti manifest")
    for path, value in pins.items():
        require(hashes.get("source/" + path) == value, f"Source digest mismatch for {path}")
    print(f"{len(vendored)} pinned library files, including {len(edits)} recorded adaptation(s).")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--owners", type=Path, help="module owner list from Audit.lean")
    parser.add_argument("--release", action="store_true", help="also verify the paper and every checksum")
    args = parser.parse_args()
    modules, hashes = check_sources()
    check_targets()
    check_pins(hashes)
    if args.owners:
        owners = set(args.owners.read_text(encoding="utf-8").splitlines())
        require(owners == modules, f"Import closure differs from source tree: {sorted(owners ^ modules)}")
        print(f"All {len(owners)} proof modules occur in the Solution environment.")
    if args.release:
        require(hashes.get("docs/formalised.pdf") == PAPER,
                "docs/formalised.pdf must match the manuscript used for the Lean statements")
        expected = {}
        for row in (ROOT / "CHECKSUMS.sha256").read_text(encoding="utf-8").splitlines():
            digest, path = row.split("  ", 1)
            require(path not in expected, f"Duplicate checksum {path}")
            expected[path] = digest
        hashes.pop("CHECKSUMS.sha256")
        issues = [n for n in sorted(set(hashes) | set(expected)) if hashes.get(n) != expected.get(n)]
        require(not issues, f"Missing, changed or additional paths: {issues}")
        print(f"Paper and {len(expected)} release digests match.")
    print("Preflight passed.")


if __name__ == "__main__":
    main()
