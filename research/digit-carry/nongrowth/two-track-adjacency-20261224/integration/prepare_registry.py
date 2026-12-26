"""Prepare an exact frozen registry candidate from accepted evidence only."""

from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
REPO = PACKET.parents[2]
NS = "P196.Actual196NongrowthAdjacency"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def read(name):
    return json.loads((PACKET / name).read_text())

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

main = read("verification.json")
profiles = read("profiles-verification.json")
nines = read("neutral_run_manifest.json")
factor = read("factorization/manifest.json")

names = {
    "Basic": ["edgeB_of_local", "edgeB_adjacent", "adjacent_local_compatible",
              "scalar_label_count", "compatible_pair_count", "excluded_scalar_pair_count",
              "two_nine_excluded"],
    "Paths": ["path_pair_adjacent"],
    "Constraints": ["compatible_iff_constraints"],
    "Words": ["actualFiber_pair_adjacent"],
    "Profiles": profiles["endpoints"],
    "NineRuns": [s.removeprefix(NS + ".") for s in nines["modules"]["NineRuns"]["endpoints"]],
    "NineRunProfiles": [s.removeprefix(NS + ".") for s in nines["modules"]["NineRunProfiles"]["endpoints"]],
    "NineRunFactorization": [s.removeprefix(NS + ".") for s in factor["endpoints"]],
}
observed = {NS + "." + k: v for k, v in main["observed_axioms"].items()}
observed.update(profiles["axioms"])
observed.update(factor["endpoints"])
for endpoint, axioms in observed.items():
    assert set(axioms) <= ALLOWED, (endpoint, axioms)

modules = []
bindings = {}
endpoints = []
endpoint_modules = {}
for short, local_endpoints in names.items():
    module = NS + "." + short
    source = REPO / "lean/P196/Actual196NongrowthAdjacency" / (short + ".lean")
    snapshot = PACKET / "sources" / (short + ".lean.txt")
    obj = REPO / "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency" / (short + ".olean")
    accepted = factor if short == "NineRunFactorization" else main["modules"][short]
    assert digest(source) == accepted["source_sha256"] == digest(snapshot), short
    assert digest(obj) == accepted["object_sha256"], short
    text = source.read_text()
    modules.append(module)
    bindings[module] = {
        "source_path": str(source.relative_to(REPO)),
        "snapshot": str(snapshot.relative_to(REPO)),
        "source_sha256": digest(source),
        "object_sha256": digest(obj),
    }
    for name in local_endpoints:
        assert "theorem " + name in text or "lemma " + name in text, (short, name)
        endpoint = NS + "." + name
        assert endpoint not in endpoint_modules
        endpoints.append(endpoint)
        endpoint_modules[endpoint] = module

assert len(modules) == 8
assert len(endpoints) == 37
entry = {
    "Actual196NongrowthAdjacency": {
        "id": "actual196-three-nongrowth-shared-carry-adjacency",
        "title": "Shared-carry adjacent-column and positive-nine-run restrictions for actual196",
        "scope": "Reuses the original inverse Local and Path relations. Two temporal carry tracks with the same adjacent-column states imply an exact necessary 169-pair coefficient table, excluding 56 of the 225 scalar-allowed pairs. The actual all-column adapter includes odd centres and carries this restriction to canonical orbit196(t) histories having three genuine nongrowth additions and a palindrome at t+3. Positive coefficient-nine runs contract and expand with identical finite endpoint states for every positive length; the exact 108-pair finite flank table gives further necessary actual-history obstructions, including 12,9^k,0 or 12,9^k,1 with k>0. An even-mirror ActualFiber consumer is explicitly separate from the parity-free original-column consumer. Finite transition witnesses do not establish physical realizability, general word sufficiency, a perpetual invariant, or the P196 conjecture. The separate ExactTable module is not part of this accepted registry candidate.",
        "roots": [NS + "." + n for n in ["Constraints", "Words", "NineRunProfiles", "NineRunFactorization"]],
        "modules": modules,
        "endpoints": endpoints,
        "endpoint_modules": endpoint_modules,
    }
}
(HERE / "Actual196NongrowthAdjacency.json").write_text(json.dumps(entry, indent=2) + "\n")
manifest = {
    "status": "FROZEN_STANDALONE_ACCEPTED_SOURCE_REGISTRY_CANDIDATE",
    "canonical_changed_source_gate": "pending",
    "catalog_maintenance": "pending complete inventory",
    "source_checkpoint_commit": "f3bce8d90d8e3bae045966eab1ca76d7a777d4be",
    "registry_target": "lean/registry.d/Actual196NongrowthAdjacency.json",
    "registry_sha256": digest(HERE / "Actual196NongrowthAdjacency.json"),
    "module_count": len(modules),
    "endpoint_count": len(endpoints),
    "modules": bindings,
    "pending_outside_candidate": ["ExactTable official replay and imported audit"],
}
(HERE / "frozen-activation-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({"module_count": len(modules), "endpoint_count": len(endpoints),
                  "registry_sha256": manifest["registry_sha256"]}))
