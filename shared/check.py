"""Build the monorepo once and compare each proof audit to its committed report."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def parse(text):
    records = {}
    for name, deps in re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", text):
        if name in records:
            raise ValueError(f"duplicate audit for {name}")
        axioms = {s.strip() for s in deps.split(",") if s.strip()}
        if axioms - ALLOWED:
            raise ValueError(f"{name} uses {axioms - ALLOWED}")
        records[name] = axioms
    return records


def audit():
    for report in sorted(ROOT.glob("*/lean/axioms.txt")):
        entries = [report.with_name("Audit.lean"), *report.parent.glob("*/VerifyAxioms.lean")]
        source, = (path for path in entries if path.is_file())
        expected = parse(report.read_text(encoding="utf-8-sig"))
        run = subprocess.run(["lean", str(source.relative_to(ROOT))], cwd=ROOT,
                             stdout=subprocess.PIPE, text=True, encoding="utf-8")
        if run.returncode:
            sys.exit(run.stdout)
        actual = parse(run.stdout)
        count = len(re.findall(r"(?m)^#print axioms\s+", source.read_text(encoding="utf-8-sig")))
        if not actual or len(actual) != count or actual != expected:
            changed = {n for n in actual.keys() | expected.keys() if actual.get(n) != expected.get(n)}
            sys.exit(f"{source}: expected {count} declarations, got {len(actual)}, differences {changed}")
        print(f"{source.relative_to(ROOT)}: {len(actual)} checked", flush=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--in-lake-env"]:
        audit()
    else:
        subprocess.run(["lake", "build"], cwd=ROOT, check=True)
        subprocess.run(["lake", "env", sys.executable, str(Path(__file__).resolve()),
                        "--in-lake-env"], cwd=ROOT, check=True)
