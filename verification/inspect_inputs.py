"""Run from the extracted MetricTSP directory after a build. Standard library only."""
import hashlib
import json
import pathlib
import subprocess

root = pathlib.Path.cwd()
def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

print(subprocess.check_output(["lean", "--version"], text=True).strip())
print("Pinned toolchain", (root / "lean-toolchain").read_text().strip())
manifest = json.loads((root / "lake-manifest.json").read_text())
for entry in manifest["packages"]:
    path = root / manifest["packagesDir"] / entry["name"]
    head = git(path, "rev-parse", "HEAD")
    if head != entry["rev"] or git(path, "diff", "HEAD", "--name-only"):
        raise RuntimeError(f"Revision or tracked files differ for {entry['name']}")
    print(entry["name"], head, "pinned and tracked files clean")
print("SHA256SUMS hash",digest(root / "SHA256SUMS"))
lines = (root / "SHA256SUMS").read_text().splitlines()
checked = set()
for item in lines:
    sha, path = item.split(maxsplit=1)
    f = pathlib.Path(path)
    if sha != digest(f):
        raise RuntimeError("SHA256 mismatch for "+str(f))
    checked.add(f)
print("Files matching SHA256SUMS",len(checked))
files = sorted(pathlib.Path("RecursiveTSP").rglob("*.lean"))
expected = {"RecursiveTSP." + f.stem for f in files}
imports = {s.split()[1] for s in pathlib.Path("RecursiveTSP.lean").read_text().splitlines()
           if s.startswith("import RecursiveTSP.")}
if expected != imports or not set(files).issubset(checked):
    raise RuntimeError("Unexpected difference in module list")
print("All",len(imports),"project source modules are listed in the root file and in the manifest")
