#!/usr/bin/env python3
"""Check the Markdown dependency graph and resolve the TeX citations in Lean."""

from graphlib import CycleError, TopologicalSorter
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "blueprint" / "src"


def check_sources():
    names, nodes, edges = set(), set(), set()
    for chapter in re.findall(r"\\input\{(chapter/[^}]+)\}", (SRC / "content.tex").read_text()):
        source = (SRC / (chapter + ".tex")).read_text()
        source = re.sub(r"(?<!\\)%.*", "", source)
        target = None
        for command, value in re.findall(r"\\(label|uses)\{([^}]*)\}", source):
            if command == "label":
                target = value
                if ":" not in value:  # Chapter and section labels are not DAG nodes.
                    if value in nodes:
                        sys.exit(f"Duplicate blueprint node {value} in {chapter}")
                    nodes.add(value)
            else:
                edges.update((name.strip(), target) for name in value.split(","))
        for block in re.findall(r"\\lean\{([^}]*)\}", source):
            for value in block.split(","):
                name = value.strip()
                if not re.fullmatch(r"Anderson4D(?:\.[\w']+)+", name):
                    sys.exit(f"Invalid Lean reference in {chapter}: {name!r}")
                names.add(name)
    if not names:
        sys.exit("No blueprint declarations found")

    md = (ROOT / "BLUEPRINT.md").read_text().split('<a id="complete-dag"></a>')[-1]
    graph = md.split("flowchart TB", 1)[-1].split("```", 1)[0]
    labels = dict(re.findall(r'^\s*(\w+)\["([^"]+)"\]', graph, re.M))
    if set(labels.values()) != nodes:
        sys.exit(f"Blueprint nodes differ: {set(labels.values()) ^ nodes}")
    links = {(labels[a], labels[b]) for a, b in re.findall(r"(\w+) --> (\w+)", graph)}
    if links != edges:
        sys.exit(f"Blueprint dependencies differ: {links ^ edges}")
    order = TopologicalSorter()
    for dependency, target in edges:
        order.add(target, dependency)
    try:
        order.prepare()
    except CycleError as error:
        sys.exit(f"Cyclic blueprint dependencies: {error.args[1]}")
    for path in ["BLUEPRINT.md", "docs/PAPER_TO_LEAN.md"]:
        # Some proof ranges link to the paper map only. Count TeX links here.
        indexed = set(re.findall(
            r"\[([A-Za-z]+-[A-Za-z0-9.-]+)\]\((?:\.\./)?blueprint/src/chapter/[^)]+\.tex#L\d+\)",
            (ROOT / path).read_text(),
        ))
        if indexed != nodes:
            sys.exit(f"Blueprint entries differ in {path}: {indexed ^ nodes}")
    print(f"Blueprint graph matches TeX: {len(nodes)} nodes, {len(edges)} dependencies")

    page = (ROOT / "website/index.html").read_text()
    missing = set(re.findall(r'href="docs/find/#doc/([^"]+)"', page)) - names
    if missing:
        sys.exit(f"Landing page names absent from the blueprint: {missing}")
    return sorted(names)


def main():
    names = check_sources()
    source = "module\n\nimport Anderson4D\n" + "".join(f"#check {name}\n" for name in names)
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=ROOT, input=source,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        sys.exit(result.stdout)
    print(f"Blueprint references resolved in Lean: {len(names)}")


if __name__ == "__main__":
    main()
