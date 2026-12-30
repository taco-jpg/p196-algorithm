from collections import Counter
from pathlib import Path
import csv
import hashlib
import os
import json
import re
import subprocess
import sys

work = Path(".")
prepared = json.loads(Path(sys.argv[1]).read_bytes())
groups = {
    "Agent102AffineBoundary",
    "Agent102AffineParameterIntervals",
    "Agent102AffineRuns",
    "Agent102AffineScalar",
    "Agent102AllParameterDecisions",
    "Agent105AffineComponents",
    "Agent105NormalizeReview",
    "Agent105UniformIntegerReturn",
    "Agent105UniformSafeReturn",
}
proof_receipt = json.loads(Path("docs/audit/preservation_changes.json").read_bytes())
published = {row["original_prefix"]: row["current_prefix"] for row in proof_receipt["path_mappings"]}
moves = {}
for row in prepared["moves"]:
    old, new = row["old_path"], row["new_path"]
    if old.startswith("lean/P196/") and groups.intersection(Path(old).parts[:-1]):
        current = published.get(old, old)
        if current != new:
            assert Path(current).is_file(), current
            assert not Path(new).exists(), new
            moves[current] = new
assert len(moves) > 0

def module(path):
    return path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")

modules = {module(old): module(new) for old, new in moves.items()}
module_pattern = re.compile(
    r"(?<![\w.])(?:" + "|".join(map(re.escape, sorted(modules, key=len, reverse=True))) + r")(?![\w])"
)
commands = re.compile(r"(?m)^([ \t]*(?:(?:private|public)\s+)?import[ \t]+[^\r\n]*)$")
private_origin = re.compile(r'(_private\.|Name\.str[^\r\n]*|getMainModule[^\r\n]*)')
sha256 = lambda data: hashlib.sha256(data).hexdigest()

changed = []
for path in sorted((work / "lean/P196").rglob("*.lean")):
    relative = path.relative_to(work).as_posix()
    original = path.read_bytes()
    source = original.decode("utf-8")
    if relative not in moves and not any(prefix in original for prefix in
            (b"P196.Agent", b"P196.Drafts.Agent", b"P196.Affine", b"P196.AllParameterDecisions")):
        continue
    rewritten = commands.sub(lambda match: module_pattern.sub(lambda t: modules[t[0]], match[0]), source)
    leftovers = [m.group() for m in module_pattern.finditer(rewritten)]
    if leftovers:
        for line in rewritten.splitlines():
            if module_pattern.search(line):
                if private_origin.search(line):
                    raise ValueError(f"Review reflected module names in {relative}: {line}")
                if line.lstrip().startswith("import "):
                    raise ValueError(f"Review alternative import syntax in {relative}: {line}")
    dst = work / moves.get(relative, relative)
    if dst != path:
        if dst.exists():
            raise ValueError(f"Destination already exists: {dst}")
        dst.parent.mkdir(parents=True, exist_ok=True)
        path.rename(dst)
    if rewritten != source:
        dst.write_bytes(rewritten.encode("utf-8"))
    if dst != path or rewritten != source:
        changed.append({"from": relative, "to": dst.relative_to(work).as_posix(),
                        "original_sha256": sha256(original), "current_sha256": sha256(dst.read_bytes())})

registry_paths = [work / "lean/registry.json", *sorted((work / "lean/registry.d").glob("*.json"))]
for path in registry_paths:
    original = path.read_bytes()
    source = original.decode("utf-8")
    rewritten = re.sub(
        r'(?<=")(?:' + "|".join(map(re.escape, modules)) + r')(?=")',
        lambda match: modules[match[0]],
        source,
    )
    if rewritten == source:
        continue
    before, after = json.loads(source), json.loads(rewritten)
    if path.name == "registry.json":
        assert {k: v for k, v in before.items() if k != "projects"} == {k: v for k, v in after.items() if k != "projects"}
        before, after = before["projects"], after["projects"]
    assert before.keys() == after.keys()
    for name, prior in before.items():
        current = after[name]
        assert prior.keys() == current.keys()
        for key in prior:
            if key in ("roots", "modules"):
                expected = [modules.get(item, item) for item in prior[key]]
            elif key == "endpoint_modules":
                expected = {k: modules.get(v, v) for k, v in prior[key].items()}
            elif key == "endpoint_audit_batches":
                expected = json.loads(re.sub(r'(?<=")(?:' + "|".join(map(re.escape, modules)) + r')(?=")',
                                               lambda m: modules[m[0]], json.dumps(prior[key])))
            else:
                expected = prior[key]
            assert current[key] == expected, (name, key)
    path.write_text(rewritten)
    relative = path.relative_to(work).as_posix()
    changed.append({"from": relative, "to": relative, "original_sha256": sha256(original),
                    "current_sha256": sha256(path.read_bytes())})

assert set(moves) <= {row["from"] for row in changed}
receipt = {"taxonomy_source": "f1456b7c541ac609c61e2124121ae82f9aeb8712",
           "module_moves": moves, "changes": changed}
archive_dir = work / "docs/history/dynamics"
archive_dir.mkdir(parents=True, exist_ok=True)
(archive_dir / "affine-run-source-moves.json").write_text(json.dumps(receipt, indent=2) + "\n")

with Path("docs/audit/original-tree.tsv").open(newline="") as stream:
    baseline = {r["original_path"]: r for r in csv.DictReader(stream, delimiter="\t")}
preservation_path = Path("docs/audit/preservation_changes.json")
preservation = json.loads(preservation_path.read_bytes())
reviewed = {row["path"]: row for row in preservation["changes"]}
path_rules = preservation["path_mappings"]
by_current = {}
for original in baseline:
    targets = [r["current_prefix"] + original[len(r["original_prefix"]):]
               for r in path_rules if original.startswith(r["original_prefix"])]
    assert len(targets) <= 1, original
    target = targets[0] if targets else original
    by_current[target] = original

def git(*args):
    return subprocess.check_output(["git", *args], text=True)

def register_change(old, current):
    original = by_current.get(old)
    if original is None:
        return
    data = Path(current).read_bytes()
    oid = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if old != current:
        reason = "Group affine-run dynamics, interval proofs and return interfaces under a shared subject."
        if old == original:
            path_rules.append({"original_prefix": old, "current_prefix": current, "reason": reason})
        else:
            exact = [rule for rule in path_rules if rule["original_prefix"] == original
                     and rule["current_prefix"] == old]
            assert len(exact) == 1, (old, original)
            exact[0].update(current_prefix=current, reason=reason)
    prior = baseline[original]["git_blob_sha1"]
    if oid == prior:
        reviewed.pop(original, None)
    else:
        reviewed[original] = {"path": original, "current_path": current, "original_git_blob": prior,
                              "current_sha256": sha256(data),
                              "reason": "Update imports, registry module paths or active references for the same declarations."}

for row in changed:
    register_change(row["from"], row["to"])

document_extensions = {".md", ".py", ".sh", ".yaml", ".yml", ".toml"}
historical = {"audit", "catalog", "history", "archives", "checkpoints", "originals"}
sources = []
for path in git("ls-files").splitlines():
    f = Path(path)
    if not f.is_file() or f.suffix not in document_extensions or any(p in historical for p in f.parts[:-1]):
        continue
    sources.append(f)
for path in sources:
    try:
        original = path.read_bytes().decode()
    except UnicodeDecodeError:
        continue
    if not any(prefix in original for prefix in ("Agent10", "P196.Affine", "P196.AllParameter",
                                                   "AffineBoundary/", "AffineParameterIntervals/", "AffineRuns/", "AffineScalar/")):
        continue
    current = module_pattern.sub(lambda m: modules[m[0]], original)
    for old, new in moves.items():
        current = current.replace(old, new)
        if path.parent != Path("."):
            former_link = os.path.relpath(old, path.parent)
            if former_link.startswith("../"):
                current = current.replace(former_link, os.path.relpath(new, path.parent))
    if current != original:
        path.write_bytes(current.encode())
        register_change(path.as_posix(), path.as_posix())
preservation["changes"] = [reviewed[key] for key in sorted(reviewed)]
preservation_path.write_text(json.dumps(preservation, indent=2, sort_keys=True) + "\n")

print(f"Moved {len(moves)} Lean modules; updated {len(changed) - len(moves)} additional source or registry files")
print(dict(Counter(path.split("/")[2] for path in moves.values())))
