"""Keep the two historical GitHub URLs in sync with the single Lean project."""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
PROJECT = ROOT / "heine_shephard"
OLD_PATHS = ("diagonal_mixed_volumes", "volume_polynomials")


def pages():
    # The same index, with repository-relative links into the canonical project.
    # Leave external links, the build badge and in-page anchors alone.
    readme = (PROJECT / "README.md").read_text(encoding="utf-8")
    readme = re.sub(r"\]\((?!#|https?://)(?:\./)?", "](../heine_shephard/", readme)
    return {"README.md": readme.encode("utf-8"), "paper.pdf": (PROJECT / "paper.pdf").read_bytes()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sync", action="store_true", help="refresh the historical pages")
    args = parser.parse_args()
    expected = pages()
    for name in OLD_PATHS:
        folder = ROOT / name
        if folder.is_symlink() or any((folder / f).is_symlink() for f in expected):
            raise SystemExit(f"Unexpected symbolic link in {name}/")
        if args.sync:
            folder.mkdir(exist_ok=True)
            for filename, data in expected.items():
                (folder / filename).write_bytes(data)
        if not folder.is_dir() or {p.name for p in folder.iterdir()} != set(expected):
            raise SystemExit(f"{name}/ must contain just the current README and paper")
        for filename, data in expected.items():
            path = folder / filename
            if not path.is_file() or path.read_bytes() != data:
                raise SystemExit(f"Stale {name}/{filename}. Run python3 .github/scripts/heine_shephard_pages.py --sync")
        print(f"{name}/ matches heine_shephard/")


if __name__ == "__main__":
    main()
