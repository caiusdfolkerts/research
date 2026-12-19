#!/usr/bin/env python3
"""Compare Lake and direct Challenge builds with the actual Solution export.

Run after lake build Solution Challenge. This is a regression test, separate
from the sandboxed Comparator and from the proof checkers.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
# Kernel primitives in Lake/CLI/Check.lean for the pinned Lean 4.36.0 toolchain.
PRIMITIVES = (
    "Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land "
    "Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce "
    "Nat String String.mk Char optParam autoParam semiOutParam outParam"
).split()


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def run(*args: object, **kw) -> None:
    subprocess.run([str(x) for x in args], cwd=ROOT, check=True, **kw)


def compare(work: Path) -> None:
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    names = config["theorem_names"]
    if config["definition_names"] or set(config["permitted_axioms"]) != {
        "propext", "Classical.choice", "Quot.sound"
    }:
        raise ValueError("This check expects the published axioms and no definition holes")
    targets = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *names,
               *config["permitted_axioms"], *PRIMITIVES]
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    lean = prefix / "bin" / "lean"
    exporter = prefix / "bin" / "leanexport"
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = ROOT / manifest["packagesDir"]
    # No project build directory is visible to this compilation.
    paths = [prefix / "lib" / "lean"]
    for dep in sorted(manifest["packages"], key=lambda p: p["name"].lower()):
        paths.append(packages / dep["name"] / ".lake" / "build" / "lib" / "lean")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    direct = work / "Direct" / "Challenge.olean"
    direct.parent.mkdir()
    run(lean, "-o", direct, ROOT / "source" / "Challenge.lean", env=env)
    print("Direct Challenge.olean", digest(direct), flush=True)
    env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
    solution = work / "Solution.ndjson"
    with solution.open("wb") as stream:
        run("lake", "env", exporter, config["solution_module"], "--", *targets, stdout=stream)
    print("Solution export", digest(solution), flush=True)
    for label in ("Lake", "Direct"):
        path = work / (label + ".ndjson")
        with path.open("wb") as stream:
            if label == "Direct":
                run(exporter, "Direct.Challenge", "--", *targets, stdout=stream, env=env)
            else:
                run("lake", "env", exporter, config["challenge_module"], "--", *targets, stdout=stream)
        print(label, "Challenge export", digest(path), flush=True)
        run(lean, "--run", "source/verification/Compare.lean", path, solution, *names)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake", prefix="compare-") as directory:
        compare(Path(directory))
