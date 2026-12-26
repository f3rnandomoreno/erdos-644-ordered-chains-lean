"""Compare Lean's printed declarations in two separate module environments."""
import difflib
import json
from pathlib import Path
import subprocess
import sys


def main():
    build = Path(sys.argv[1])
    config = json.loads(Path("comparator.json").read_text())
    prefix = "PalomarErdos644."
    # These are concrete definitions, so they are not Comparator definition holes.
    definitions = [prefix + name for name in (
        "Vertex", "Edge", "Family", "ground", "Transversal", "Local",
        "HasNoEmptyEdge", "Shifted", "tau", "Admissible",
        "Admissible.transversalNumber", "extremalValues", "Fw", "Unrestricted",
        "Unrestricted.transversalNumber", "unrestrictedValues", "unrestrictedF",
        "ratio", "fixedLimit", "commonLimit",
    )]
    helpers = [
        prefix + name for name in
        ("exists_transversal", "Admissible.noEmptyEdge", "Unrestricted.noEmptyEdge")
    ]
    signatures = config["theorem_names"] + helpers
    commands = [
        "set_option pp.all true",
        *(f"#print {name}" for name in definitions),
        *(f"#print sig {name}" for name in signatures),
    ]
    outputs = {}
    for key in ("challenge_module", "solution_module"):
        module = config[key]
        directory = build / module
        directory.mkdir(exist_ok=True)
        source = directory / "Interface.lean"
        source.write_text("\n".join(["module", "", f"import {module}", "", *commands]) + "\n")
        result = subprocess.run(
            ["lean", "+leanprover/lean4:v4.36.0", "Interface.lean"],
            cwd=directory,
            capture_output=True,
            text=True,
            check=False,
        )
        output = result.stdout + result.stderr
        (directory / "interface.log").write_text(output)
        if result.returncode or "<not imported>" in output:
            sys.exit(output)
        outputs[module] = output.splitlines(keepends=True)
    challenge = config["challenge_module"]
    solution = config["solution_module"]
    diff = list(difflib.unified_diff(outputs[challenge], outputs[solution], challenge, solution))
    if diff:
        sys.exit("".join(diff))
    print(f"Matching Lean declarations: {len(definitions)} definitions and structures, "
          f"{len(signatures)} theorem signatures.")


if __name__ == "__main__":
    main()
