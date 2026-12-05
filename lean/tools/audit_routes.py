"""Classify the constant graph extracted from the built Lean environment."""

import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
EVIDENCE = ROOT / "evidence"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ANALYTIC_MODULES = {
    "Wiener.CutSum",
    "Wiener.CompactArithmetic",
    "Wiener.CompactComparison",
    "Wiener.CompactQuadratics",
    "Wiener.CompactLevels",
    "Wiener.CompactStructure",
    "Wiener.CompactTransfer",
    "Wiener.CompactIntervalArithmetic",
    "Wiener.CompactInterval",
    "Wiener.CompactThresholdArithmetic",
    "Wiener.CompactThreshold",
    "Wiener.CompactReentry",
    "Wiener.CompactExceptional",
    "Wiener.CompactSmall",
    "Wiener.CompactAffine",
    "Wiener.CompactLevelTrees",
    "Wiener.CompactEarlyScores",
    "Wiener.CompactEvenCompatibility",
    "Wiener.CompactEquality",
    "Wiener.CompactEarlyClassification",
    "Wiener.CompactBoundaryClassification",
    "Wiener.CompactTailShape",
    "Wiener.CompactTailRoots",
    "Wiener.CompactAlgorithm",
    "Wiener.CompactV6",
}
OPTIMISATION_MODULES = {
    "Wiener.AllThresholds", "Wiener.EndBounds", "Wiener.EndMaximum",
    "Wiener.Example101", "Wiener.Example75", "Wiener.Exceptions", "Wiener.FiniteDP",
    "Wiener.PublishedBoundary", "Wiener.Reentry", "Wiener.SmallEnd",
    "Wiener.SmallGlobal", "Wiener.VerifiedWindows", "Wiener.Window",
}
SHORTCUTS = {
    "Wiener.Paper.exact_threshold", "Wiener.Paper.exact_threshold_large",
    "Wiener.Paper.above_large", "Wiener.Ties.at_sharp_boundary",
    "Wiener.Ends.doubleEnd_classify", "Wiener.Ends.doubleEnd_classify_both",
    "Wiener.Ends.doubleEnd_above", "Wiener.Fork.fork_budget",
    "Wiener.Fork.saturated_fork", "Wiener.Ends.extremal_end",
    "Wiener.Paper.exact_threshold_one", "Wiener.Paper.exact_threshold_two",
    "Wiener.Paper.diameter_three_unique", "Wiener.EndCheck.uniqueCheck_sound",
}
END_PATTERN_ROOTS = {
    "Wiener.CompactV6.finite_patterns_cover",
    "Wiener.CompactV6.tail_cutoff_iff",
    "Wiener.CompactV6.fixed_deficit_with_correct",
    "Wiener.CompactV6.fixed_deficit_algorithm_correct",
}
END_SCORE_NAMES = {
    "Wiener.EndCheck.Stats",
    "Wiener.EndCheck.attach",
    "Wiener.EndCheck.stats",
    "Wiener.EndCheck.stats_eq",
}

def end_score_primitive(name):
    return any(name == prefix or name.startswith(prefix + ".") for prefix in END_SCORE_NAMES)

CONTROLS = {
    "Wiener.Paper.exact_threshold": "Wiener.FiniteDP",
    "Wiener.Paper.fixed_diameter_reentry_v6": "Wiener.EndBounds",
    "Wiener.Example75.order101": "Wiener.EndBounds",
}


def manifest(filename):
    for line in (ROOT / filename).read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            yield line.split(maxsplit=1)


def classification(node, reviewed):
    name, module = node["name"], node["module"]
    if module.split(".")[0] in {"Init", "Std", "Lean"}:
        return "toolchain"
    if name in SHORTCUTS or module in OPTIMISATION_MODULES or module.startswith("Wiener.EndCases."):
        return "legacy global proof or optimisation"
    if module in ANALYTIC_MODULES:
        return "new analytic module"
    if reviewed.get(name) == module:
        return "reviewed legacy primitive"
    return "unclassified"


def closure(graph, root):
    pending = [root]
    visited = set()
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        if name not in graph:
            raise ValueError(f"Missing declaration {name} from root {root}")
        visited.add(name)
        pending.extend(graph[name]["edges"])
    return visited


def main():
    reviewed = {name: module for module, name in manifest("RouteAllowlist.txt")}
    with (EVIDENCE / "dependency-graph.jsonl").open(encoding="utf-8") as source:
        nodes = [json.loads(line) for line in source]
    graph = {node["name"]: node for node in nodes}
    if len(graph) != len(nodes):
        raise ValueError("Duplicate names in dependency graph")

    reports = []
    passed = True
    for scope, root in manifest("RouteRoots.txt"):
        reachable = closure(graph, root)
        axioms = sorted(name for name in reachable if graph[name]["kind"] == "axiom")
        categories = {}
        errors = []
        for name in sorted(reachable):
            node = graph[name]
            category = classification(node, reviewed)
            if category != "toolchain":
                categories.setdefault(category, []).append(name)
            if node["unsafe"] or node["partial"]:
                errors.append(f"unsafe or partial: {name}")
            if scope == "analytic" and category in {"unclassified", "legacy global proof or optimisation"}:
                errors.append(f"{category}: {node['module']} {name}")
            if (scope == "analytic" and node["module"] == "Wiener.EndCheck"
                    and root not in END_PATTERN_ROOTS and not end_score_primitive(name)):
                errors.append(f"fixed-deficit pattern enumeration outside its proof: {name}")
        errors.extend(f"unapproved axiom: {name}" for name in sorted(set(axioms) - ALLOWED_AXIOMS))
        reports.append({"scope": scope, "root": root, "reachable_count": len(reachable),
                        "axioms": axioms, "project_dependencies": categories, "errors": errors})
        passed = passed and not errors
        print(f"{'FAIL' if errors else 'PASS'} {scope} {root} ({len(reachable)} declarations)")
        for error in errors:
            print(f"  {error}")
    controls = []
    for root, expected in sorted(CONTROLS.items()):
        hits = sorted(name for name in closure(graph, root) if graph[name]["module"] == expected)
        valid = bool(hits) and all(classification(graph[name], reviewed) == "legacy global proof or optimisation"
                                   for name in hits)
        passed = passed and valid
        controls.append({"root": root, "expected_optimisation_module": expected, "hits": hits, "passed": valid})
        print(f"{'PASS' if valid else 'FAIL'} negative control {root} reaches {expected}")
    (EVIDENCE / "dependency-report.json").write_text(json.dumps(
        {"passed": passed, "roots": reports, "negative_controls": controls}, indent=2
    ) + "\n", encoding="utf-8")
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
