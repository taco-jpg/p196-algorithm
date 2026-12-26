"""First-gate support: restore only already accepted dependencies and preserve exact evidence."""
import argparse, hashlib, io, json, os
from pathlib import Path
import tarfile
ROOT = Path(".")
TEMP = Path(os.environ["RUNNER_TEMP"])
PROJECT = "W20ScalarT240Outer53Consequences"
PACKAGES = [
  {
    "project": "W20ScalarT240OuterSecondDomains",
    "source_commit": "6a38fd47827958cdb56e84e84193ee3860acf9be",
    "receipt_sha256": "daaddc544174d4e73cacda3cc4d3a271888efac880259e7e1d406de3259913dc",
    "archive_sha256": "0f4c882d6cd029b72aca3103f4e5af962d00ce8418d617f7308215d39dfbf423",
    "archive_bytes": 436319,
    "expected_keys": {
      "P196.W20ScalarT240.OuterSecond53": "86ab3be907131ad6108522c8fea5e12406db135258eeb94bd529392aefa17942",
      "P196.W20ScalarT240.OuterSecond53Finite": "6222d9f315550b2ff905727d038d7218f1100d72725bf03a2a2c105933aff57d",
      "P196.W20ScalarT240.OuterSecond57": "4e8778352f3b2c4c19fa9410021205cfb5cc88d5cd8a465aa39efd4980a86415"
    },
    "fresh_replays": 3,
    "endpoint_audits": 9,
    "verification_script_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "verification_support_sha256": {
      "lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
    }
  },
  {
    "project": "W20ScalarT240OuterJoint53To61",
    "source_commit": "eae1efdeedf824aa795c7ab8eff11713138589dc",
    "receipt_sha256": "03ed279b118bd7e9fb120981430fd7b9d79ea32d438b15ce689bbe8947c6d3a8",
    "archive_sha256": "382f60040c940391faf167dad89ef3b7b4c25b2bd55bcad7d7cc37707f895b64",
    "archive_bytes": 278920,
    "expected_keys": {
      "P196.W20ScalarT240.OuterJoint53To61": "ea45e28350fd5854e2bba0ad0cc04de6156c9821c416039dede8d031150ebada",
      "P196.W20ScalarT240.OuterJoint53To61Finite": "4df52b6fd87e1d40cc6ac31fd38e0aa4c912ca7a5577ce4fa8221fa10c5f2217"
    },
    "fresh_replays": 2,
    "endpoint_audits": 3,
    "verification_script_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "verification_support_sha256": {
      "lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
    }
  }
]
NEW_SOURCES = {
  "P196.W20ScalarT240.OuterThird53PortsFinite": "1c06a5ad88019492cf253c0ed09be4af2ce9918831d99671d04a8440007b7db9",
  "P196.W20ScalarT240.OuterThird53Ports": "a06ba011a4ad95012b0e3cf271a2aad3c99cc69abe8235c8b5767493a7d27fab",
  "P196.W20ScalarT240.OuterJoint53Bits": "936d1c0e587e542a0248446c8c1990dadbefd75b6a618ef4229708002345aa60"
}
ENDPOINTS = [
  "W20ScalarT240.OuterThird53Ports.history_of_check",
  "W20ScalarT240.OuterThird53Ports.history_of_four_edges",
  "W20ScalarT240.OuterThird53Ports.caps_high_port_history",
  "W20ScalarT240.OuterThird53Ports.caps_fourth_obstructions",
  "W20ScalarT240.OuterJoint53Bits.joint_pair_bit_predicate",
  "W20ScalarT240.OuterJoint53Bits.caps_bit_predicate"
]
POLICY = {
 "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
 "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
 "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
}
PREFIX = "outer53-consequences"

# Only original accepted archives are restored; no new kernel acceptance is fabricated.
PORTS = {
  "project": "W20ScalarT240Outer53Consequences",
  "source_commit": "099380380100fb3d8b279f6f66fbf19eaef8a5be",
  "receipt_sha256": "2e334fb5d19a6c5b7f80ddf6841fce3e2bcc92a52c22b9bb8f71130030c1c0c0",
  "archive_sha256": "efe114b8a6caca4eb20ee92ac70b34cd2ea764f40ff083dd2f07e064973fc10b",
  "archive_bytes": 409560,
  "expected_keys": {
    "P196.W20ScalarT240.OuterThird53PortsFinite": "62e89117118113e23f260b169f8f55c4c47988aaf9947f0faa9d4d356099ef45",
    "P196.W20ScalarT240.OuterThird53Ports": "7bbd3fc487d8d9131c1d39189d779e54483bc7a18a9d29ac7b849ede4a1bb6b1",
    "P196.W20ScalarT240.OuterJoint53Bits": "99a9278f91a884829ebb6a509987bd5a5bfcf4710f63bf4deff85abf3b2a5a1a"
  },
  "fresh_replays": 3,
  "endpoint_audits": 6,
  "verification_script_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
  "verification_support_sha256": {
    "lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
  }
}
PACKAGES.append(PORTS)
PORTS_SOURCES = NEW_SOURCES
NEW_SOURCES = {}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def check_sources_and_policy():
    for path, expected in POLICY.items():
        assert digest((ROOT / path).read_bytes()) == expected, path
    for module, expected in NEW_SOURCES.items():
        path = ROOT / ("lean/" + module.replace(".", "/") + ".lean")
        assert digest(path.read_bytes()) == expected, module
    return (ROOT / "lean/lean-toolchain").read_text().strip()

def accepted_dependencies():
    toolchain = check_sources_and_policy()
    restore, all_keys, bindings = {}, {}, []
    for spec in PACKAGES:
        evidence = ROOT / "reports/research" / spec["project"]
        raw = (evidence / "verification.json").read_bytes()
        assert digest(raw) == spec["receipt_sha256"]
        receipt = json.loads(raw)
        assert receipt["source_commit"] == spec["source_commit"]
        assert receipt["status"] == "passed" and receipt["errors"] == []
        assert receipt["toolchain"] == toolchain
        assert receipt["verification_script_sha256"] == POLICY["tools/verify.py"]
        assert receipt["verification_support_sha256"] == {"lean_source.py": POLICY["tools/lean_source.py"]}
        replay = receipt["phases"]["kernel_replay"]
        assert replay["status"] == "passed" and replay["errors"] == []
        assert replay["accepted_module_keys"] == spec["expected_keys"]
        assert replay["requested_replay_count"] == spec["fresh_replays"]
        assert replay["accepted_unchanged_count"] == 0 and replay["incomplete_count"] == 0
        assert receipt["phases"]["axioms"]["endpoint_entries_checked"] == spec["endpoint_audits"]
        archive = (evidence / "accepted-objects.tar.gz").read_bytes()
        assert len(archive) == spec["archive_bytes"] and digest(archive) == spec["archive_sha256"]
        needed = set()
        for module in spec["expected_keys"]:
            stem = module.replace(".", "/")
            needed.add("lean/" + stem + ".lean")
            for suffix in (".olean", ".ilean", ".trace"):
                needed.add("lean/.lake/build/lib/lean/" + stem + suffix)
        with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as tf:
            members = tf.getmembers()
            assert len(members) == len(needed) + 1 and all(m.isfile() for m in members)
            assert set(tf.getnames()) == needed | {"manifest.json"}
            meta = json.loads(tf.extractfile("manifest.json").read())
            assert meta["source_commit"] == receipt["source_commit"]
            declared = {e["path"]: e for e in meta["files"]}
            assert set(declared) == needed and len(meta["files"]) == len(needed)
            data = {name: tf.extractfile(name).read() for name in needed}
        for name, blob in data.items():
            assert len(blob) == declared[name]["bytes"] and digest(blob) == declared[name]["sha256"], name
        for module, key in spec["expected_keys"].items():
            assert module not in all_keys and module not in NEW_SOURCES
            stem = module.replace(".", "/")
            source = "lean/" + stem + ".lean"
            assert (ROOT / source).read_bytes() == data[source], module
            assert digest(data[source]) == receipt["source_modules_sha256"][module], module
            obj = "lean/.lake/build/lib/lean/" + stem
            assert digest(toolchain.encode() + data[obj + ".olean"] + data[obj + ".trace"]) == key, module
            for suffix in (".olean", ".ilean", ".trace"):
                assert obj + suffix not in restore
                restore[obj + suffix] = data[obj + suffix]
            all_keys[module] = key
        bindings.append({"project": spec["project"], "source_commit": spec["source_commit"],
            "receipt_sha256": spec["receipt_sha256"], "archive_sha256": spec["archive_sha256"],
            "archive_bytes": spec["archive_bytes"], "accepted_module_keys": spec["expected_keys"]})
    assert len(all_keys) == 8 and len(restore) == 24
    return restore, all_keys, bindings, toolchain

def restore_dependencies():
    # Validate BOTH archives, all actual source bytes and all keys before any write.
    restore, keys, bindings, _toolchain = accepted_dependencies()
    ledger_path = ROOT / "lean/.lake/kernel-replay-ok.json"
    ledger = json.loads(ledger_path.read_text()) if ledger_path.exists() else {}
    assert isinstance(ledger, dict)
    old_other = {k: v for k, v in ledger.items() if k not in keys}
    for name, blob in restore.items():
        destination = ROOT / name
        if not destination.exists() or destination.read_bytes() != blob:
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(blob)
    for name, blob in restore.items():
        assert (ROOT / name).read_bytes() == blob, name
    ledger.update(keys)
    assert {k: v for k, v in ledger.items() if k not in keys} == old_other
    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    temporary = ledger_path.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(ledger, sort_keys=True) + "\n")
    temporary.replace(ledger_path)
    result = {"status": "EIGHT_ORIGINAL_ACCEPTED_KEYS_RESTORED",
        "source_commit": os.environ["GITHUB_SHA"], "packages": bindings,
        "restored_objects": 24, "existing_accepted_keys": 8,
        "other_ledger_entries_preserved": len(old_other), "new_acceptance_created": False}
    write_json(TEMP / (PREFIX + "-dependencies.json"), result)
    print(json.dumps(result, sort_keys=True))

def guard_dependencies():
    _restore, keys, _bindings, toolchain = accepted_dependencies()
    ledger = json.loads((ROOT / "lean/.lake/kernel-replay-ok.json").read_text())
    for module, key in keys.items():
        stem = ROOT / "lean/.lake/build/lib/lean" / Path(*module.split("."))
        actual = digest(toolchain.encode() + stem.with_suffix(".olean").read_bytes()
                        + stem.with_suffix(".trace").read_bytes())
        assert actual == key and ledger.get(module) == key, module
    print("All eight original accepted object keys remain unchanged.")

def verify_integration():
    guard_dependencies()
    raw = (TEMP / "outer53-consequences-integration-verification.json").read_bytes()
    receipt = json.loads(raw)
    assert receipt["source_commit"] == os.popen("git rev-parse HEAD").read().strip()
    assert receipt["status"] == "passed" and receipt["errors"] == []
    assert set(receipt["requested_build_modules"]) == set(PORTS_SOURCES)
    replay = receipt["phases"]["kernel_replay"]
    assert replay["status"] == "passed" and replay["errors"] == []
    assert replay["accepted_module_keys"] == PORTS["expected_keys"]
    assert replay["requested_replay_count"] == 0 and replay["accepted_unchanged_count"] == 3
    assert replay["incomplete_count"] == 0
    assert receipt["phases"]["axioms"]["endpoint_entries_checked"] == 6
    assert receipt["phases"]["axioms"]["status"] == "passed"
    audit = receipt["endpoint_audits"][PROJECT]
    assert set(audit["requested"]) == set(ENDPOINTS)
    assert all(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"} for axioms in audit["observed_axioms"].values())
    out = ROOT / "reports/research" / PROJECT
    assert digest((out / "verification.json").read_bytes()) == PORTS["receipt_sha256"]
    assert digest((out / "accepted-objects.tar.gz").read_bytes()) == PORTS["archive_sha256"]
    (out / "integration-verification.json").write_bytes(raw)
    print("Integration: three original keys reused, zero fresh replays, six audits.")
if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("restore", "guard", "integration"))
    args = parser.parse_args()
    {"restore":restore_dependencies,"guard":guard_dependencies,"integration":verify_integration}[args.mode]()
