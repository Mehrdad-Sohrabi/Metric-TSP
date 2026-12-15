"""Check release contents and statement agreement using Python 3.11+."""
import hashlib
import json
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parent.parent

def require(condition, reason):
    if not condition:
        raise SystemExit(reason)

def text(name):
    return (ROOT / name).read_text(encoding="utf-8")

def signature(filename):
    start = "theorem permutation_tour_bound"
    s = text(filename)
    require(s.count(start) == 1 and "namespace PaperAudit" in s, filename)
    return s.split(start)[1].split(" := by")[0].strip()

def main():
    hashes = {}
    for line in text("SHA256SUMS").splitlines():
        digest, name = line.split(maxsplit=1)
        require(name not in hashes, f"Duplicate checksum for {name}")
        f = ROOT / name
        require(f.is_file() and hashlib.sha256(f.read_bytes()).hexdigest() == digest,
                f"Missing or changed file: {name}")
        hashes[name] = digest
    modules = {str(f.relative_to(ROOT)) for f in (ROOT / "RecursiveTSP").rglob("*.lean")}
    imports = {m.replace(".", "/") + ".lean" for m in
               re.findall(r"^import (RecursiveTSP[.][^\s]+)", text("RecursiveTSP.lean"), re.M)}
    require(modules == imports and modules <= set(hashes), "Check the list of project imports.")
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
    require("## Overview" in text("README.md"), "Missing overview")
    require({"paper/main.pdf", "paper/main.tex", "paper/references.bib"} <= set(hashes),
            "Missing paper or source")
    for p in [ROOT / "README.md", ROOT / "RecursiveTSP/README.md",
              ROOT / "verification/README.md", ROOT / "verification/Proof_map.md"]:
        for url in re.findall(r"\]\(([^)]+)\)", p.read_text(encoding="utf-8")):
            if url.startswith(("https://", "#")):
                continue
            require((p.parent / url.split("#")[0]).exists(), f"Missing {url} in {p.name}")
    print(f"Checked {len(modules)} proof modules and {len(hashes)} file digests.")
    print("The challenge and solution have identical statement text. Run Lean for kernel verification.")

if __name__ == "__main__":
    main()
