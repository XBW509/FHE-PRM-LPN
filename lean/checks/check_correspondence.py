"""Check paper tags, source pointers, PDF links and the Lean manifest for drift."""
import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pinned_locations(text, names):
    """Resolve PDF destinations against the linked commit, even after a merge."""
    pin = re.search(r"\\newcommand\{\\leanrepo\}\{[^}]+/blob/([0-9a-f]{40})/lean\}", text)
    require(pin, "Expected a full commit hash in the Lean repository URL")
    revision = pin[1]
    result = subprocess.run(
        ["git", "grep", "--no-color", "-n", "-E",
         "^(noncomputable )?(theorem|lemma|def|abbrev|structure|inductive) ",
         revision, "--", "RMCompactHE/*.lean"],
        cwd=ROOT, capture_output=True, encoding="utf-8")
    require(result.returncode == 0,
            f"Cannot read pinned Lean sources at {revision}. {result.stderr.strip()}")
    locations = {}
    for line in result.stdout.splitlines():
        _, path, number, source = line.split(":", 3)
        name = source.removeprefix("noncomputable ").split()[1]
        if name in names:
            require(name not in locations, f"Ambiguous pinned declaration {name}")
            locations[name] = (path, int(number))
    require(names == locations.keys(), f"Missing pinned declarations {names - locations.keys()}")
    return locations


def source_map(names, write):
    """Update only the generated lines. The commit pin is set at release time."""
    macro = ROOT.parent / "macro.tex"
    text = macro.read_text(encoding="utf-8")
    locations = pinned_locations(text, names)
    start, end = "% BEGIN LEAN SOURCE MAP", "% END LEAN SOURCE MAP"
    require(text.count(start) == text.count(end) == 1, "Missing Lean source map delimiters")
    before, body = text.split(start)
    existing, after = body.split(end)
    lines = []
    for name in sorted(names):
        file, number = locations[name]
        tex = name.replace("_", r"\_")
        lines.append(r"\LeanLocation{%s}{%s}{%d}" % (tex, Path(file).stem, number))
    expected = "\n" + "\n".join(lines) + "\n"
    if existing != expected:
        require(write, "Outdated Lean source map in macro.tex. Run with --write-links.")
        macro.write_bytes((before + start + expected + end + after).encode("utf-8"))
    print(f"Matched {len(names)} PDF source links.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-links", action="store_true",
                        help="Regenerate the declaration locations in macro.tex")
    options = parser.parse_args()
    modules = ROOT / "RMCompactHE"
    manifest = (modules / "AxiomAudit.lean").read_text(encoding="utf-8")
    audited = set(re.findall(r"^example := @RMCompactHE\.(\S+)", manifest, re.M))
    table = (ROOT / "CORRESPONDENCE.md").read_text(encoding="utf-8")
    sources = {p.name: p.read_text(encoding="utf-8").splitlines() for p in modules.glob("*.lean")}
    expected = {}
    locations = {}

    for row in table.splitlines():
        if not row.startswith("| **"):
            continue
        fields = row.split("|")
        def get(j):
            return re.findall(r"\x60([^\x60]+)\x60", fields[j])
        label, = get(1)
        status, = get(4)
        names = get(2)
        require(label not in expected, f"Repeated label {label}")
        expected[label] = status, set(names)
        pointers = []
        for entry in get(3):
            path, numbers = entry.split(":")
            pointers.extend((Path(path).name, int(s)) for s in numbers.split(","))
        require(len(names) == len(pointers), f"Missing source location for {label}")
        for name, (file, number) in zip(names, pointers):
            require(1 <= number <= len(sources[file]), f"Invalid source line for {name}")
            line = sources[file][number - 1]
            require(re.search(r"(?<!\w)" + re.escape(name) + r"(?!\w)", line),
                    f"{file}:{number} does not declare {name}")
            require(locations.setdefault(name, (file, number)) == (file, number),
                    f"Conflicting locations for {name}")
    require(locations.keys() == audited, f"Manifest mismatch {locations.keys() ^ audited}")

    # Prose can link directly to the additional proofs in the selective build.
    paper = (modules / "Paper.lean").read_text(encoding="utf-8")
    refinements = {n.rsplit(".", 1)[-1] for n in
                   re.findall(r"^example := @(\S+)", paper, re.M)}
    actual = {}
    linked = set()
    for file in ROOT.parent.glob("*.tex"):
        src = "\n".join(s for s in file.read_text(encoding="utf-8").splitlines()
                        if not s.lstrip().startswith("%"))
        for m in re.finditer(r"\\lean(variant|partial)?\{([^}]+)\}", src):
            label = re.findall(r"\\label\{([^}]+)\}", src[:m.start()])[-1]
            require(label not in actual, f"Duplicate tag for {label}")
            actual[label] = m[1] or "plain"
            shown = {x.strip().replace(r"\_", "_") for x in m[2].split(",")}
            status, names = expected[label]
            require(shown <= names and actual[label] == status, f"Tag mismatch for {label}")
            linked.update(shown)
        for m in re.finditer(r"\\leanproof\{([A-Za-z0-9_\\]+)\}", src):
            name = m[1].replace(r"\_", "_")
            require(name in refinements, f"Missing Paper.lean reference for {name}")
            linked.add(name)
    require(actual.keys() == expected.keys(), f"Unpaired labels {actual.keys() ^ expected.keys()}")
    source_map(linked, options.write_links)
    print(f"Matched {len(actual)} paper tags and {len(audited)} declarations.")
    print(dict(Counter(actual.values())))


if __name__ == "__main__":
    main()
