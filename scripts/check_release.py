"""Check release contents and statement agreement using Python 3.11+."""
import hashlib
import json
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parent.parent
ORIGINAL = ROOT / "Lean/Original"
RESERVATIONS = ROOT / "Lean/Reservations"

def require(condition, reason):
    if not condition:
        raise SystemExit(reason)

def text(name):
    return (ORIGINAL / name).read_text(encoding="utf-8")

def signature(filename):
    start = "theorem permutation_tour_bound"
    s = text(filename)
    require(s.count(start) == 1 and "namespace PaperAudit" in s, filename)
    return s.split(start)[1].split(" := by")[0].strip()

def check_hashes(base, manifest):
    hashes = {}
    for line in (base / manifest).read_text(encoding="utf-8").splitlines():
        digest, name = line.split(maxsplit=1)
        require(name not in hashes, f"Duplicate checksum for {name}")
        f = base / name
        require(f.resolve().is_relative_to(base), f"Out-of-tree file: {name}")
        require(f.is_file() and hashlib.sha256(f.read_bytes()).hexdigest() == digest,
                f"Missing or changed file: {name}")
        hashes[name] = digest
    require(hashes, f"Empty checksum file: {manifest}")
    return hashes

def check_reservations():
    for name in ("Ratio", "Algorithm"):
        project = RESERVATIONS / name
        hashes = check_hashes(project, "SourceHashes.txt")
        if name == "Algorithm":
            check_hashes(project, "THIRD_PARTY/SHA256SUMS")
        modules = (project / "AuditModules.txt").read_text(encoding="utf-8").splitlines()
        require(modules and len(modules) == len(set(modules)), f"Invalid {name} module list")
        for module in modules:
            require(module.replace(".", "/") + ".lean" in hashes, f"Missing {module} in {name}")
        print(f"Checked {name} sources for {len(modules)} audit modules.")

def main():
    hashes = check_hashes(ROOT, "SHA256SUMS")
    for name in ("Ratio", "Algorithm"):
        require(f"Lean/Reservations/{name}/SourceHashes.txt" in hashes, f"Missing {name} manifest")
    check_reservations()
    modules = {str(f.relative_to(ORIGINAL)) for f in (ORIGINAL / "RecursiveTSP").rglob("*.lean")}
    imports = {m.replace(".", "/") + ".lean" for m in
               re.findall(r"^import (RecursiveTSP[.][^\s]+)", text("RecursiveTSP.lean"), re.M)}
    require(modules == imports and all(f"Lean/Original/{m}" in hashes for m in modules), "Check the list of project imports.")
    cfg = json.loads(text("comparator.json"))
    require(cfg["theorem_names"] == ["PaperAudit.permutation_tour_bound"], "Unexpected target")
    require(set(cfg["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
            "Unexpected comparator axiom list")
    require(cfg["challenge_module"] == "Challenge" and cfg["solution_module"] == "Solution",
            "Unexpected comparator modules")
    require(signature("Challenge.lean") == signature("Solution.lean"), "Statements differ")
    require("14999999 : ℝ) / 10000000" in signature("Solution.lean"), "Unexpected ratio")
    require("3/2 - 1 / 10^7" in text("RecursiveTSP/Main.lean"), "Unexpected ratio in Main")
    require(re.findall(r"^import (.+)$", text("Challenge.lean"), re.M) == ["Mathlib"],
            "Challenge should import only Mathlib")
    lake = tomllib.loads(text("lakefile.toml"))
    require("Challenge" not in lake["defaultTargets"], "Challenge belongs outside the proof")
    for path in modules | {"RecursiveTSP.lean", "Solution.lean"}:
        require(not re.search(r"\b(sorry|sorryAx|admit|native_decide)\b|^\s*(?:public |private )?axiom\s|^import Challenge\b",
                              text(path), re.M), f"Unexpected assumption or import in {path}")
    for dep in json.loads(text("lake-manifest.json"))["packages"]:
        require(re.fullmatch("[a-f0-9]{40}", dep["rev"]), f"Check {dep['name']} pin")
    require("## Overview" in (ROOT / "README.md").read_text(encoding="utf-8"), "Missing overview")
    require({"paper/main.pdf", "paper/main.tex", "paper/references.bib"} <= set(hashes),
            "Missing paper or source")
    for p in [ROOT / "README.md", ORIGINAL / "README.md", ORIGINAL / "RecursiveTSP/README.md",
              ORIGINAL / "verification/README.md", ORIGINAL / "verification/Proof_map.md",
              RESERVATIONS / "README.md"]:
        for url in re.findall(r"\]\(([^)]+)\)", p.read_text(encoding="utf-8")):
            if url.startswith("https://"):
                continue
            name, _, anchor = url.partition("#")
            target = (p.parent / name).resolve() if name else p
            require(target.is_relative_to(ROOT) and target.exists(), f"Missing {url} in {p}")
            if not anchor:
                continue
            lines = target.read_text(encoding="utf-8").splitlines()
            match = re.fullmatch(r"L([0-9]+)(?:-L([0-9]+))?", anchor)
            if match:
                first, last = match.groups()
                require(1 <= int(first) <= int(last or first) <= len(lines), f"Invalid lines: {url}")
            else:
                headings = {line.lstrip("# ").lower().replace(" ", "-")
                            for line in lines if line.startswith("#")}
                require(anchor in headings, f"Missing section: {url}")
    print(f"Checked {len(modules)} proof modules and {len(hashes)} file digests.")
    print("The challenge and solution have identical statement text. Run Lean for kernel verification.")

if __name__ == "__main__":
    main()
