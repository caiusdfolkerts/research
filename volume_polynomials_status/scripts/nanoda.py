#!/usr/bin/env python3
"""Create the configuration for the optional bundled Nanoda replay."""
import json
import sys
from pathlib import Path

if len(sys.argv) != 3:
    raise SystemExit("usage: python3 scripts/nanoda.py INPUT.ndjson CONFIG.json")
graph = Path(sys.argv[1]).resolve(strict=True)
config = Path(sys.argv[2])
if graph == config.resolve():
    raise SystemExit("configuration must not overwrite the input")
config.write_text(json.dumps({
    "use_stdin": False,
    "export_file_path": str(graph),
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "num_threads": 4,
    "nat_extension": True,
    "string_extension": True,
}, indent=2) + "\n", encoding="utf-8")
