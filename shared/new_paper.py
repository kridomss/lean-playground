"""Create one Lean library in the current monorepo, sharing the root Lake cache."""

import argparse
import json
from pathlib import Path
import re
import tomllib


ROOT = Path(__file__).resolve().parents[1]


def create(root, name, directory=None):
    if not re.fullmatch(r"[A-Z][A-Za-z0-9]*", name):
        raise ValueError("Use a Lean name like MyNextPaper")
    folder = directory or re.sub(r"(?<=[a-z0-9])(?=[A-Z])", "-", name).lower()
    if not re.fullmatch(r"[a-z][a-z0-9]*(?:-[a-z0-9]+)*", folder):
        raise ValueError("Use a directory like my-next-paper")
    config = root / "lakefile.toml"
    old = config.read_text(encoding="utf-8")
    data = tomllib.loads(old)
    taken = {lib["name"].lower() for lib in data["lean_lib"]}
    taken.update(dep["name"].lower() for dep in data["require"])
    if name.lower() in taken or name.lower() in {"lean", "init", "std", "lake"}:
        raise ValueError(f"Library already in use: {name}")
    if any(path.name.lower() == folder for path in root.iterdir()):
        raise ValueError(f"Directory already in use: {folder}")

    # Keep the other Lake settings, comments and dependency pins untouched.
    targets = [*data["defaultTargets"], name]
    new, count = re.subn(r"(?m)^defaultTargets\s*=\s*\[[^\n]*\][ \t]*$",
                         "defaultTargets = " + json.dumps(targets), old)
    if count != 1:
        raise ValueError("Expected one single-line defaultTargets array")
    new = new.rstrip() + f'\n\n[[lean_lib]]\nname = "{name}"\nsrcDir = "{folder}/lean"\n'
    parsed = tomllib.loads(new)
    if parsed["defaultTargets"] != targets or parsed["require"] != data["require"]:
        raise ValueError("Unexpected Lake settings")

    project = root / folder
    source = project / "lean" / f"{name}.lean"
    project.mkdir()
    source.parent.mkdir()
    with source.open("x", encoding="utf-8", newline="\n") as stream:
        stream.write(f"module\n\npublic import Playground\n\n"
                     f"@[expose] public section\nnamespace {name}\n\n"
                     f"-- Add definitions and proofs here.\n\nend {name}\n")
    if config.read_text(encoding="utf-8") != old:
        raise ValueError("Lake settings changed while creating the source file")
    temp = config.with_name("lakefile.toml.new")
    with temp.open("x", encoding="utf-8", newline="\n") as stream:
        stream.write(new)
    temp.replace(config)
    return source


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", help="Lean library name, e.g. MyNextPaper")
    parser.add_argument("--dir", help="Optional directory, e.g. my-next-paper")
    args = parser.parse_args()
    try:
        path = create(ROOT, args.name, args.dir)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print(f"Created {path.relative_to(ROOT)}")
    print(f"From the repository root run: lake build {args.name}")
