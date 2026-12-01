"""Regenerate the sources and replay the Lean proof with the project's pinned mathlib."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

PACKAGE = Path(__file__).resolve().parent
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
FINAL = "A057905GroupedEndpoint.lean"


def generate(output):
    output.mkdir(parents=True, exist_ok=True)
    scratch = output / "generated"
    scratch.mkdir(exist_ok=True)
    scripts = PACKAGE / "generators"
    for name, arg in [("colors", scratch / "colors.jsonl"), ("rows", scratch),
                      ("joins", scratch), ("ranges", scratch)]:
        subprocess.run([sys.executable, str(scripts / (name + ".py")), str(arg)], check=True)
    files = []
    for line in (PACKAGE / "sources.sha256").read_text().splitlines():
        digest, rel = line.split("  ", 1)
        if rel.startswith("A057905ColorM"):
            source = scratch / "modules" / rel
        elif rel.startswith("A057905Range") or rel == FINAL:
            source = scratch / "range" / rel
        else:
            source = PACKAGE / "sources" / rel
        if hashlib.sha256(source.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Source differs from the checked file: {rel}")
        dest = output / rel
        dest.parent.mkdir(exist_ok=True)
        shutil.copyfile(source, dest)
        files.append(rel)
    print(f"Matched all {len(files)} checked module sources.", flush=True)
    return files


def check(mathlib, output, files):
    def read(*args):
        return subprocess.check_output(args, cwd=mathlib, text=True).strip()
    if read("git", "rev-parse", "HEAD") != MATHLIB:
        raise ValueError("The mathlib checkout must match the revision in the README.")
    if read("git", "status", "--porcelain", "--untracked-files=no"):
        raise ValueError("Tracked mathlib files have local changes.")
    lean = read("lake", "env", "which", "lean")
    version = read(lean, "--version")
    if not re.search(r"version 4\.33\.1\b", version):
        raise ValueError(f"Unexpected Lean version: {version}")
    library = [str((mathlib / path).resolve()) for path in
               read("lake", "env", "printenv", "LEAN_PATH").split(os.pathsep) if path]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(output), *library]))
    logs = output / "logs"
    logs.mkdir(exist_ok=True)
    for i, name in enumerate(files, 1):
        print(f"[{i}/{len(files)}] {name}", flush=True)
        log = logs / (Path(name).stem + ".log")
        with log.open("w") as stream:
            result = subprocess.run([lean, "-j1", "-DElab.async=false", "-DautoImplicit=false",
                                     "-DrelaxedAutoImplicit=false", "-o", str(Path(name).with_suffix(".olean")), name],
                                    cwd=output, env=env, stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError(f"Lean failed on {name}. See {log}")
    report = (logs / (Path(FINAL).stem + ".log")).read_text()
    found = re.search(r"'A057905Batch.main' depends on axioms:\s*\[([^\]]*)\]", report)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    if not found or not {s.strip() for s in found[1].split(",")}.issubset(allowed):
        raise ValueError("Missing or unexpected final axiom report.")
    print(found[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="A new directory for this build")
    parser.add_argument("--mathlib", type=Path, help="A built checkout of the project's pinned mathlib")
    parser.add_argument("--sources-only", action="store_true", help="Only generate and compare the sources")
    args = parser.parse_args()
    if not args.sources_only and not args.mathlib:
        parser.error("Full replay needs --mathlib.")
    output = args.output.resolve()
    if output.exists() and any(output.iterdir()):
        parser.error("--output must be empty.")
    files = generate(output)
    if not args.sources_only:
        check(args.mathlib.resolve(), output, files)


if __name__ == "__main__":
    main()
