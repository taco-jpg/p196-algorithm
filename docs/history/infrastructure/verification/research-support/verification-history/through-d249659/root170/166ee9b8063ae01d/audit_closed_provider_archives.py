"""Inspect exact historical provider transports without proof or network execution."""
from collections import Counter
import json
from pathlib import Path
import re
import stat
import subprocess
import audit_root797_original254 as original
import git_evidence_reuse as git

SCHEMA = "p196-closed-accepted-object-carriers-v1"
BINDINGS = {
  "research/checkpoints/base-one-eleven-nine-continuation-core-hosted260/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 100455,
      "sha256": "b7fb6e447be7567a855d3924ab49d1ae19ccc91587e62c1e40e71b7d50cc3c85",
      "git_blob": "7c54582d64b173660a1ffe03c397ee1adec99403"
    },
    "provider_count": 39,
    "part_count": 103,
    "targets": [
      "OneEightLow111BaseOneElevenNineContinuationCore"
    ],
    "declared_raw_bytes": 91766368
  },
  "research/checkpoints/base-one-fifteen-four-exclusion-core-hosted266/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 128205,
      "sha256": "44be33ed4992e1ca5c839221269699e7c49b8db984669d17a2b5f0caae777d85",
      "git_blob": "f3e47e4efd80181d4c7a3d12e0935bac59dc28b7"
    },
    "provider_count": 43,
    "part_count": 146,
    "targets": [
      "OneEightLow111BaseOneFifteenFourExclusionCore"
    ],
    "declared_raw_bytes": 99752504
  },
  "research/checkpoints/base-one-fifteen-next-ports-core-hosted264/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 113515,
      "sha256": "834df1867e3ad9f54ad83feefdd5e01f5c0062ba42e95b40e05353067b138e85",
      "git_blob": "c8f29d29bcbd30258a0cf2ce7101d82db0fd6a1d"
    },
    "provider_count": 41,
    "part_count": 123,
    "targets": [
      "OneEightLow111BaseOneFifteenNextPortsCore"
    ],
    "declared_raw_bytes": 95434480
  },
  "research/checkpoints/base-one-five-zero-lower-four-return-core-hosted268/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 128208,
      "sha256": "27f79bcbd0b261115911d042e5902269f14cb94411af146315e7921efceb4e94",
      "git_blob": "1b0956b9b141b79a0781f2d8f79598c23fa2f7c6"
    },
    "provider_count": 43,
    "part_count": 146,
    "targets": [
      "OneEightLow111BaseOneFiveZeroLowerFourReturnCore"
    ],
    "declared_raw_bytes": 99752504
  },
  "research/checkpoints/base-one-fourteen-next-port-core-hosted265/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 138246,
      "sha256": "9d392b7966af04594a2337c85f8f8d1e248d3fa39c81fb1bc4815ec802cbc9e2",
      "git_blob": "b99d2b67f0936da2c08880e9f38c2ee2e4d2d526"
    },
    "provider_count": 52,
    "part_count": 146,
    "targets": [
      "OneEightLow111BaseOneFourteenNextPortCore"
    ],
    "declared_raw_bytes": 108168136
  },
  "research/checkpoints/base-one-matched-one-next-ports-core-hosted261/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 105593,
      "sha256": "3d56c96a96b43247c1d32a881d71f3582f39da1ed70f0ed4d5bfddda6029e6a0",
      "git_blob": "a4e762ca653836ef68d8fc67c065d55a7c11a091"
    },
    "provider_count": 40,
    "part_count": 110,
    "targets": [
      "OneEightLow111BaseOneMatchedOneNextPortsCore"
    ],
    "declared_raw_bytes": 92971896
  },
  "research/checkpoints/base-one-seven-branch-contraction-core-hosted267/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 164628,
      "sha256": "290b0ad44c8e806e04f10a743a433b191505f78344d4d05459141ae6b36ac99b",
      "git_blob": "0f08160a7336237c2b8b442e0d0a6d43b25eec30"
    },
    "provider_count": 56,
    "part_count": 189,
    "targets": [
      "OneEightLow111BaseOneSevenBranchContractionCore"
    ],
    "declared_raw_bytes": 116154272
  },
  "research/checkpoints/base-one-six-eight-nine-exclusion-core-hosted269/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 124602,
      "sha256": "ba493d494c5a387a0d6e780ea9413cbbe786817f8642b798d95ef9912ae0e9eb",
      "git_blob": "438b7c3dd83a1a46549aca17a3061f20f6b8152c"
    },
    "provider_count": 42,
    "part_count": 142,
    "targets": [
      "OneEightLow111BaseOneSixEightNineExclusionCore"
    ],
    "declared_raw_bytes": 99007888
  },
  "research/checkpoints/base-one-six-fourteen-finite-high-return-core-hosted270/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 130815,
      "sha256": "035c58c2deac94e48e86d331f881a3c9231d7c2311b2f32407f4ac8a2e11292e",
      "git_blob": "a7133725ce79b32b9ce03b88e463edee3447679c"
    },
    "provider_count": 43,
    "part_count": 150,
    "targets": [
      "OneEightLow111BaseOneSixFourteenFiniteHighReturnCore"
    ],
    "declared_raw_bytes": 101842096
  },
  "research/checkpoints/base-one-ten-next-port-core-hosted263/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 100907,
      "sha256": "dee7648963d6181803b961c98ed94a05719480132945963650809a03df204721",
      "git_blob": "a6fdb1112730cd47428ca817390712a08aa40f45"
    },
    "provider_count": 39,
    "part_count": 103,
    "targets": [
      "OneEightLow111BaseOneTenNextPortCore"
    ],
    "declared_raw_bytes": 91766368
  },
  "research/checkpoints/four-base-two-exclusion-native254-admitted/control_author/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 98508,
      "sha256": "6b518cfb3316fd0e77f0fe21d4c18dc3528d516c13e81fb14f32e8353fc6531c",
      "git_blob": "0c77d20bd4bc5e93c9ccbcfba33c8e2a18cf7e89"
    },
    "provider_count": 39,
    "part_count": 99,
    "targets": [
      "OneEightLow111FourBaseTwoExclusion"
    ],
    "declared_raw_bytes": 91934472
  },
  "research/checkpoints/four-outcome-immediate-matched-contraction-core-hosted259/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 100470,
      "sha256": "f24d6dfeaf8ea33aff7f728e1b362fe60956183de96a775c20448d093e716067",
      "git_blob": "61b91587b33c4ec31a718fdb9dea66ec889b8d54"
    },
    "provider_count": 39,
    "part_count": 103,
    "targets": [
      "OneEightLow111FourOutcomeMatchedContractionCore"
    ],
    "declared_raw_bytes": 91766368
  },
  "research/checkpoints/four-outcome-terminal-exclusion-core-hosted262/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 109821,
      "sha256": "5f9a1923b5bb39e33c5e593bd7ef9291404d5e49ad8bd95f9be6fa6fd9e768ff",
      "git_blob": "478fd90b10789b674fd6e995a7a7b96ef0bbb75a"
    },
    "provider_count": 40,
    "part_count": 118,
    "targets": [
      "OneEightLow111FourOutcomeTerminalExclusionCore"
    ],
    "declared_raw_bytes": 94524024
  },
  "research/checkpoints/global-small-eleven-eighteen-port-core-hosted257/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 7537,
      "sha256": "b65a8638fee19069c3735149a127222fa5d8bf3e587db174aff1426e1530a34c",
      "git_blob": "5e0f62a5fae04d724c38464eed4479431afd6783"
    },
    "provider_count": 1,
    "part_count": 11,
    "targets": [
      "OneEightLow111GlobalSmallZeroOnePortFilterCore"
    ],
    "declared_raw_bytes": 13922984
  },
  "research/checkpoints/global-small-four-immediate-exit-attached-core-hosted256/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 134480,
      "sha256": "09dfe58c4edd662c22112d7b3827a9e2b008acbda59d3253003f742545516722",
      "git_blob": "eb56dadcc66e29b3a7737a15ef4094a6a47d9264"
    },
    "provider_count": 52,
    "part_count": 141,
    "targets": [
      "OneEightLow111GlobalSmallFourImmediateExitAttached"
    ],
    "declared_raw_bytes": 107242200
  },
  "research/checkpoints/global-small-four-immediate-exit-core-hosted256/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 93593,
      "sha256": "7addd933480933a2e8c05996a1ec132c12879869895a5455b15f54a7cbbcaea3",
      "git_blob": "40af85a482aa7f9fae1c8ea00227b3b2bd8e14db"
    },
    "provider_count": 38,
    "part_count": 94,
    "targets": [
      "OneEightLow111GlobalSmallFourImmediateExitCore"
    ],
    "declared_raw_bytes": 90095816
  },
  "research/checkpoints/global-small-mod-five-declaration-diagnostic-hosted258diag1/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 94598,
      "sha256": "d48169ff31f5cf48223faa1f3d06d7e7e66eaab6935ddc8438038473c43268bd",
      "git_blob": "cff96a341c1136bf335cf83490233798784c2fe8"
    },
    "provider_count": 38,
    "part_count": 94,
    "targets": [
      "OneEightLow111GlobalSmallModFiveCore"
    ],
    "declared_raw_bytes": 90095816
  },
  "research/checkpoints/global-small-mod-five-next-port-core-hosted258-repair01/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 94598,
      "sha256": "d48169ff31f5cf48223faa1f3d06d7e7e66eaab6935ddc8438038473c43268bd",
      "git_blob": "cff96a341c1136bf335cf83490233798784c2fe8"
    },
    "provider_count": 38,
    "part_count": 94,
    "targets": [
      "OneEightLow111GlobalSmallModFiveCore"
    ],
    "declared_raw_bytes": 90095816
  },
  "research/checkpoints/global-small-mod-five-next-port-core-hosted258/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 94598,
      "sha256": "d48169ff31f5cf48223faa1f3d06d7e7e66eaab6935ddc8438038473c43268bd",
      "git_blob": "cff96a341c1136bf335cf83490233798784c2fe8"
    },
    "provider_count": 38,
    "part_count": 94,
    "targets": [
      "OneEightLow111GlobalSmallModFiveCore"
    ],
    "declared_raw_bytes": 90095816
  },
  "research/checkpoints/six-fourteen-high-port-continuation-core-hosted271/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 137019,
      "sha256": "de3ac285c6301498859b71c52518814cf81f154f1709fe38e9b42d2805fbfe63",
      "git_blob": "21030b26b7e82ed8280902346dc75aaf310fe859"
    },
    "provider_count": 44,
    "part_count": 160,
    "targets": [
      "OneEightLow111SixFourteenHighPortContinuationCore"
    ],
    "declared_raw_bytes": 103621384
  },
  "research/checkpoints/three-local-first-exit-witnesses-core-hosted255/CLOSED_ACCEPTED_OBJECT_MANIFEST.json": {
    "pin": {
      "bytes": 93584,
      "sha256": "70ba563944706d789f39a7ba4ecf61e4be3e55f970cf8a24d87189d3876ecfc4",
      "git_blob": "bf8e261b6fb18b551b2a96bd162c5f1e8337f094"
    },
    "provider_count": 38,
    "part_count": 94,
    "targets": [
      "OneEightLow111RemainingFirstExitWitnesses"
    ],
    "declared_raw_bytes": 90095816
  }
}
MAX_MANIFEST_BYTES = 1 << 20
MAX_JOINED_BYTES = 128 << 20

def require(condition, message):
    if not condition:
        raise ValueError(message)

def parse(raw):
    def bad(value):
        raise ValueError("Non-finite JSON value: " + value)
    return json.loads(raw, object_pairs_hook=git.unique_object, parse_constant=bad)

def read_fixed(root, name, pin):
    path = root / git.safe_path(name)
    require(path.resolve() == path and not path.is_symlink(), "Aliased retained manifest")
    info = path.stat()
    require(stat.S_ISREG(info.st_mode) and not (info.st_mode & 0o111),
            "Nonregular retained manifest")
    require(type(pin["bytes"]) is int and 0 < pin["bytes"] <= MAX_MANIFEST_BYTES
            and info.st_size == pin["bytes"], "Retained manifest size differs")
    with path.open("rb") as stream:
        raw = stream.read(pin["bytes"] + 1)
    expected = {"bytes": pin["bytes"], "sha256": pin["sha256"],
                "git_blob_sha1": pin["git_blob"]}
    require(original.identity(raw) == expected, "Retained manifest identity differs")
    return raw

def part_bytes(root, row):
    original.validate_identity(row)
    path = git.safe_path(row["path"])
    require(path.startswith("research/checkpoints/")
            and re.fullmatch(r"[0-9a-f]{40}", row["commit"]) is not None
            and row.get("mode", "100644") == "100644", "Unsafe carrier pin")
    expected = {key: row[key] for key in ("bytes", "sha256", "git_blob_sha1")}
    local = root / path
    if local.exists() or local.is_symlink():
        require(local.resolve() == local and not local.is_symlink(), "Aliased live carrier")
        info = local.stat()
        require(stat.S_ISREG(info.st_mode) and not (info.st_mode & 0o111)
                and info.st_size == row["bytes"], "Live carrier type/size differs")
        with local.open("rb") as stream:
            raw = stream.read(row["bytes"] + 1)
        status = "live-exact-bytes"
    else:
        mode, oid = git.lookup(root, row["commit"], path)
        require((mode, oid) == ("100644", row["git_blob_sha1"]),
                "Retained carrier path/mode/blob differs")
        try:
            size = int(git.git(root, "cat-file", "-s", oid).strip())
        except subprocess.CalledProcessError:
            return None, "historical-tree-metadata-only"
        require(size == row["bytes"], "Historical carrier size differs")
        raw = git.git(root, "cat-file", "blob", oid)
        status = "historical-exact-bytes"
    require(original.identity(raw) == expected, "Carrier byte identity differs")
    return raw, status

def validate_graph(value, binding):
    require(value["schema"] == SCHEMA and value["complete"] is True
            and value["unresolved"] == [] and value["activation_enabled"] is False,
            "Original closed/unactivated boundary differs")
    require(value["target_order"] == binding["targets"], "Original target order differs")
    objects = value["objects"]
    require(isinstance(objects, list) and len(objects) == binding["provider_count"],
            "Original provider count differs")
    modules = [row["module"] for row in objects]
    require(len(set(modules)) == len(modules)
            and all(isinstance(m, str) and re.fullmatch(r"[A-Za-z][A-Za-z0-9_.]*", m)
                    for m in modules), "Malformed or duplicate module")
    imports = value["accepted_imports"]
    require(isinstance(imports, dict) and set(imports) == set(modules),
            "Provider/import keys differ")
    require(re.fullmatch(r"[0-9a-f]{64}", value["physical_custody_sha256"]) is not None,
            "Missing historical custody descriptor")
    active, done = set(), set()
    def visit(module):
        if module in ("Std", "Lean"):
            return
        require(module in imports and module not in active, "Unclosed or cyclic provider graph")
        if module in done:
            return
        deps = imports[module]
        require(isinstance(deps, list) and len(deps) == len(set(deps))
                and all(isinstance(d, str) for d in deps), "Malformed provider imports")
        active.add(module)
        for dep in deps:
            visit(dep)
        active.remove(module)
        done.add(module)
    for module in modules:
        visit(module)
    require(done == set(modules), "Provider graph coverage differs")
    return objects

def _verify(root, name, value, binding):
    root = Path(root).resolve(strict=True)
    raw = read_fixed(root, name, binding["pin"])
    require(parse(raw) == value, "Exact and supplied manifest values differ")
    objects = validate_graph(value, binding)
    seen = set()
    statuses, side_statuses = Counter(), Counter()
    decoded, total_bytes, part_count = 0, 0, 0
    for row in objects:
        expected = row["expected_object"]
        original.validate_identity(expected)
        require(expected.get("module", row["module"]) == row["module"]
                and expected["permissions"] == 0o644
                and row["encoding"] in ("gzip", "base64-gzip", "base64"),
                "Object identity, mode or codec differs")
        parts = row["parts"]
        require(isinstance(parts, list) and parts and
                [p["order"] for p in parts] == list(range(1, len(parts)+1)),
                "Missing or reordered carrier parts")
        joined_size = sum(p["bytes"] for p in parts)
        require(joined_size <= MAX_JOINED_BYTES, "Carrier bundle exceeds bounded size")
        payload, offset = [], 0
        for part in parts:
            key = (part["commit"], part["path"])
            require(key not in seen, "Repeated original carrier path")
            seen.add(key)
            if "offset" in part:
                require(part["offset"] == offset, "Declared part offset differs")
            offset += part["bytes"]
            data, status = part_bytes(root, part)
            statuses[status] += 1
            payload.append(data)
            part_count += 1
        total_bytes += expected["bytes"]
        if all(data is not None for data in payload):
            original.decode_object(row, b"".join(payload))
            decoded += 1
    require(part_count == binding["part_count"]
            and total_bytes == binding["declared_raw_bytes"],
            "Original part/object totals differ")
    for row in original.declarations(value):
        key = (row["commit"], row["path"])
        if key not in seen:
            _, status = part_bytes(root, row)
            side_statuses[status] += 1
            seen.add(key)
    return {"declared_provider_count": len(objects),
            "original_target_order": value["target_order"],
            "exact_manifest_identity": original.identity(raw),
            "encoded_parts": part_count, "declared_decoded_bytes": total_bytes,
            "decoded_objects_rehashed": decoded,
            "all_payload_bytes_rehashed": decoded == len(objects),
            "carrier_status_counts": dict(statuses),
            "receipt_status_counts": dict(side_statuses),
            "original_activation_enabled": False,
            "target_import_closure_reproved": False,
            "compiler_acceptance_claimed": False, "proofs_rerun": False,
            "qualification": "Exact historical unactivated transport and closed provider "
                             "graph. External missing payloads receive metadata-only "
                             "status; no fresh target or provider admission."}

def inspect(name, value, rows, *, root):
    if name == original.NAME:
        return None
    if name not in BINDINGS and not (
            isinstance(value, dict) and value.get("schema") == SCHEMA):
        return None
    result = {"path": name, "schema": SCHEMA, "status": "needs-schema-review",
              "compiler_acceptance_claimed": False}
    try:
        require(name in BINDINGS, "Unreviewed historical closed-provider path")
        result.update(_verify(root, name, value, BINDINGS[name]))
        result["status"] = "inspected-archive-metadata"
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        result["error"] = str(error)
    return result
